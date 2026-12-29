#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Full read-only offline verifier for matrix-multiplication-boundary-border-rank.

Usage:
    python3 -I -B verify.py                                   # fast verify_all.py checks
    python3 -I -B verify.py --with-lean                       # + Lean 4.37.0 build, --fresh Audit, controls, 22 mutants
    python3 -I -B verify.py --with-lean --toolchain DIR       # + explicit Lean 4.37.0 release or elan shim directory
    python3 -I -B verify.py --with-lean --out FILE            # + write deterministic JSON summary to FILE

With --with-lean, inside a writable temporary copy of lean/ (never touching this directory):
  1. lake --wfail build BoundaryBorderRank Audit (zero warnings allowed);
  2. #print axioms for all 252/252 public theorems in Audit.lean match lean_verification_receipt.json
     and use only standard axioms {propext, Classical.choice, Quot.sound};
  3. lake env leanchecker -v --fresh Audit (independent kernel replay including Init);
  4. fail-closed kernel controls: leanchecker refuses a planted False theorem (compiled with
     debug.skipKernelTC=true) and refuses a corrupted .olean file;
  5. all 16 paired accepted twins (T01-T10, KT1-KT6) compile with exit code 0, and all 22 false or
     corrupted mutants (M01-M10, K1-K6, M11-M12, S1-S4) in lean_mutants.json are refused for their
     intended diagnostic / theorem.

Environment variables ELAN_TOOLCHAIN, LEAN_PATH, LEAN_SYSROOT, and LEAN_SRC_PATH are stripped before
resolving Lean 4.37.0. Read-only safe (0555/0444 from /).
Exit codes: 0 = PASS, 1 = check failed, 2 = missing file/toolchain, bad CLI args, or damaged copy.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True

_va_path = Path(__file__).resolve().with_name("verify_all.py")
if not _va_path.is_file():
    print(f"MISSING: missing file: {_va_path.name}", file=sys.stderr)
    raise SystemExit(2)
_spec = importlib.util.spec_from_file_location("verify_all", _va_path)
if _spec is None or _spec.loader is None:
    print(f"MISSING: unable to load {_va_path.name}", file=sys.stderr)
    raise SystemExit(2)
va = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(va)

ROOT, need, Failed, Missing = va.ROOT, va.need, va.Failed, va.Missing
CLEAN_LEAN_ENV_VARS = ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SYSROOT", "LEAN_SRC_PATH")

PLANTED_FALSE_SRC = """import Lean
import BoundaryBorderRank
open Lean BoundaryBorderRank

def Claim : Prop := HasBorderRankGen (shTensor (F := GF2) 1 1 1 0) 4

run_cmd Elab.Command.liftCoreM <| withOptions (debug.skipKernelTC.set · true) <|
  addDecl (.thmDecl { name := `planted, levelParams := [], type := mkConst ``Claim, value := mkConst ``True.intro })

theorem contradiction : False := by
  have h := (sh0_11c_exact_border_rank (F := GF2) 1 (Nat.le_refl 1)).2 4 planted
  omega

#print axioms contradiction
"""


def _say(t0: float, msg: str) -> None:
    print(f"[{time.monotonic() - t0:6.1f} s] {msg}", flush=True)


def _tail(text: str) -> str:
    return " | ".join(text.strip().splitlines()[-4:])[-500:]


def _writable_copy(src: Path, dst: Path) -> Path:
    shutil.copytree(src, dst, copy_function=shutil.copyfile, ignore=shutil.ignore_patterns(".lake"))
    for cur, _dirs, files in os.walk(dst):
        os.chmod(cur, 0o700)
        for fn in files:
            os.chmod(os.path.join(cur, fn), 0o600)
    return dst


def _clean_rmtree(path: Path) -> None:
    if not path.exists():
        return
    for cur, _dirs, files in os.walk(path):
        try:
            os.chmod(cur, 0o700)
        except OSError:
            pass
        for fn in files:
            try:
                os.chmod(os.path.join(cur, fn), 0o600)
            except OSError:
                pass
    shutil.rmtree(path, ignore_errors=True)


def _axioms_in(text: str) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for m in re.finditer(r"'([A-Za-z0-9_.']+)'\s+depends on axioms:\s*\[([^\]]*)\]", text):
        found[m.group(1)] = sorted(a.strip() for a in m.group(2).split(",") if a.strip())
    for m in re.finditer(r"'([A-Za-z0-9_.']+)'\s+does not depend on any axioms", text):
        found[m.group(1)] = []
    return found


def _validate_out_path(out_path: Path | None) -> Path | None:
    if out_path is None:
        return None
    resolved = out_path.expanduser().resolve()
    need(resolved.parent.is_dir(), f"--out parent directory does not exist: {resolved.parent}", Missing)
    return resolved


def _validate_toolchain_upfront(toolchain_arg: str | None, threads: int) -> tuple[dict[str, str], Path, str]:
    """Fail-closed upfront Lean 4.37.0 toolchain validation (< 0.5 s exit 2 on any missing/bad path)."""
    tc_pin = ROOT / "lean/lean-toolchain"
    need(tc_pin.is_file(), f"missing lean-toolchain pin: {tc_pin}", Missing)

    env = dict(os.environ, NO_COLOR="1", PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS=str(threads))
    for var in CLEAN_LEAN_ENV_VARS:
        env.pop(var, None)

    if toolchain_arg is not None:
        tc = Path(toolchain_arg).expanduser().resolve()
        need(tc.is_dir(), f"--toolchain directory does not exist: {tc}", Missing)
        tc_bin = (tc / "bin") if (tc / "bin").is_dir() else tc
        lean_exe = tc_bin / "lean"
        lake_exe = tc_bin / "lake"
        need(lean_exe.is_file() and os.access(lean_exe, os.X_OK), f"--toolchain lacks executable lean: {lean_exe}", Missing)
        need(lake_exe.is_file() and os.access(lake_exe, os.X_OK), f"--toolchain lacks executable lake: {lake_exe}", Missing)
        env["PATH"] = str(tc_bin) + os.pathsep + env.get("PATH", "")
        lean_cmd, lake_cmd = str(lean_exe), str(lake_exe)
    else:
        lean_found = shutil.which("lean", path=env.get("PATH", ""))
        lake_found = shutil.which("lake", path=env.get("PATH", ""))
        need(lean_found is not None and os.access(lean_found, os.X_OK), "executable `lean` not found on PATH; pass --toolchain DIR", Missing)
        need(lake_found is not None and os.access(lake_found, os.X_OK), "executable `lake` not found on PATH; pass --toolchain DIR", Missing)
        lean_cmd, lake_cmd = lean_found, lake_found

    probe_dir = Path(tempfile.mkdtemp(prefix="bbr_tc_probe_"))
    try:
        shutil.copyfile(tc_pin, probe_dir / "lean-toolchain")
        try:
            ver = subprocess.run([lean_cmd, "--version"], cwd=probe_dir, env=env, capture_output=True, text=True, timeout=30)
        except (OSError, subprocess.SubprocessError) as exc:
            raise Missing(f"failed to execute lean ({lean_cmd}): {exc}") from exc
        need(ver.returncode == 0 and "version 4.37.0" in ver.stdout,
             f"requires Lean 4.37.0; got rc={ver.returncode}: {(ver.stdout + ver.stderr).strip()[:200]}", Missing)

        try:
            pref = subprocess.run([lean_cmd, "--print-prefix"], cwd=probe_dir, env=env, capture_output=True, text=True, timeout=30)
        except (OSError, subprocess.SubprocessError) as exc:
            raise Missing(f"failed to run lean --print-prefix: {exc}") from exc
        prefix_str = pref.stdout.strip()
        need(pref.returncode == 0 and bool(prefix_str) and Path(prefix_str).is_dir(),
             f"invalid lean --print-prefix: {(pref.stdout + pref.stderr).strip()[:200]}", Missing)
        prefix = Path(prefix_str).resolve()

        try:
            lk = subprocess.run([lake_cmd, "--version"], cwd=probe_dir, env=env, capture_output=True, text=True, timeout=30)
        except (OSError, subprocess.SubprocessError) as exc:
            raise Missing(f"failed to execute lake ({lake_cmd}): {exc}") from exc
        need(lk.returncode == 0, f"lake --version failed: {(lk.stdout + lk.stderr).strip()[:200]}", Missing)

        lc_bin = prefix / "bin/leanchecker"
        need(lc_bin.is_file() and os.access(lc_bin, os.X_OK), f"executable leanchecker missing in {prefix / 'bin'}", Missing)
        # Ensure real toolchain bin (resolved via elan shim or direct release) leads PATH
        env["PATH"] = str(prefix / "bin") + os.pathsep + env.get("PATH", "")
        return env, prefix, ver.stdout.strip()
    finally:
        _clean_rmtree(probe_dir)


def run_with_lean(env: dict[str, str], lean_version: str, t0: float) -> dict:
    receipt_path = ROOT / "lean_verification_receipt.json"
    mutants_path = ROOT / "lean_mutants.json"
    need(receipt_path.is_file(), f"missing {receipt_path}", Missing)
    need(mutants_path.is_file(), f"missing {mutants_path}", Missing)
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    mutants_data = json.loads(mutants_path.read_text(encoding="utf-8"))

    work_root = Path(tempfile.mkdtemp(prefix="bbr_lean_verify_"))
    secs: dict[str, float] = {}
    try:
        proj = _writable_copy(ROOT / "lean", work_root / "lean")

        def run_cmd(cmd: list[str], cwd: Path = proj, stdin_text: str | None = None) -> tuple[int, str, float]:
            ts = time.monotonic()
            p = subprocess.run(cmd, cwd=cwd, env=env, input=stdin_text, capture_output=True, text=True, encoding="utf-8", errors="replace")
            return p.returncode, p.stdout + p.stderr, time.monotonic() - ts

        # 1. Build warning-free with --wfail
        _say(t0, "lake --wfail build BoundaryBorderRank Audit")
        rc, out, dt = run_cmd(["lake", "--wfail", "build", "BoundaryBorderRank", "Audit"])
        secs["build"] = round(dt, 3)
        need(rc == 0 and "warning" not in out.lower(), f"lake --wfail build failed/warned (rc={rc}): {_tail(out)}")
        _say(t0, f"build PASS ({dt:.1f} s)")

        # 2. Axiom audit (252/252 theorems)
        _say(t0, "checking 252/252 #print axioms in Audit.lean")
        rc, out, dt = run_cmd(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"])
        secs["axioms"] = round(dt, 3)
        need(rc == 0, f"Audit.lean failed (rc={rc}): {_tail(out)}")
        used = _axioms_in(out)
        want_ax = {k: sorted(v) for k, v in receipt["axioms"].items()}
        need(len(used) == 252 and used == want_ax and all(set(v) <= va.AXIOMS for v in used.values()),
             f"axiom audit mismatch: got {len(used)} theorems")
        axioms_sha = va.sha256_text(json.dumps(used, sort_keys=True))
        _say(t0, f"axioms PASS (252/252 match receipt, standard axioms only)")

        # 3. Cold-start kernel replay: lake env leanchecker -v --fresh Audit
        _say(t0, "lake env leanchecker -v --fresh Audit")
        rc, out, dt = run_cmd(["lake", "env", "leanchecker", "-v", "--fresh", "Audit"])
        secs["leanchecker_fresh"] = round(dt, 3)
        need(rc == 0 and "with --fresh" in out, f"leanchecker --fresh Audit failed (rc={rc}): {_tail(out)}")
        _say(t0, f"leanchecker --fresh Audit PASS ({dt:.1f} s)")

        # 4a. Planted-false control (debug.skipKernelTC=true -> leanchecker MUST refuse)
        _say(t0, "fail-closed control 1: planted-false theorem refused by leanchecker")
        planted_src = proj / "Planted.lean"
        planted_olean = proj / ".lake/build/lib/lean/Planted.olean"
        planted_src.write_text(PLANTED_FALSE_SRC, encoding="utf-8")
        try:
            rc_p, out_p, _ = run_cmd(["lake", "env", "lean", "-o", str(planted_olean), "Planted.lean"])
            need(rc_p == 0 and set(_axioms_in(out_p).get("contradiction", ["?"])) <= va.AXIOMS,
                 f"could not plant false theorem control: {_tail(out_p)}")
            rc_lc, out_lc, dt = run_cmd(["lake", "env", "leanchecker", "Planted"])
            secs["planted_control"] = round(dt, 3)
            need(rc_lc != 0 and "planted" in out_lc, f"leanchecker ACCEPTED planted false theorem: rc={rc_lc} {_tail(out_lc)}")
        finally:
            planted_src.unlink(missing_ok=True)
            planted_olean.unlink(missing_ok=True)

        # 4b. Corrupted .olean control -> leanchecker --fresh Audit MUST refuse
        _say(t0, "fail-closed control 2: corrupted Witnesses.olean refused by leanchecker")
        wit_olean = proj / ".lake/build/lib/lean/BoundaryBorderRank/Witnesses.olean"
        orig_bytes = wit_olean.read_bytes()
        try:
            wit_olean.write_bytes(bytes(16) + orig_bytes[16:])
            rc_c, out_c, dt = run_cmd(["lake", "env", "leanchecker", "-v", "--fresh", "Audit"])
            secs["corrupt_olean_control"] = round(dt, 3)
            need(rc_c != 0 and "Witnesses" in out_c, f"leanchecker ACCEPTED corrupted .olean: rc={rc_c} {_tail(out_c)}")
        finally:
            wit_olean.write_bytes(orig_bytes)

        # 5. All 16 paired accepted twins + 22 false/source mutants
        _say(t0, f"running 16 paired accepted twins + {len(mutants_data['mutants'])} semantic/source mutants")
        t_mut = time.monotonic()
        twins_ok, twins_total, refused_ok = 0, 0, 0
        begins = mutants_data["begins_with"]
        for m in mutants_data["mutants"]:
            if "text" in m:
                twins_total += 1
                pair_file = proj / "Pair.lean"
                try:
                    pair_file.write_text(begins + m["text"].replace("<?>", m["accepted_with"]), encoding="utf-8")
                    rc_t, out_t, _ = run_cmd(["lake", "env", "lean", "Pair.lean"])
                    need(rc_t == 0, f"accepted twin {m['twin_id']} ({m['id']}) failed: {_tail(out_t)}")
                    twins_ok += 1

                    pair_file.write_text(begins + m["text"].replace("<?>", m["refused_with"]), encoding="utf-8")
                    rc_m, out_m, _ = run_cmd(["lake", "env", "lean", "Pair.lean"])
                    need(rc_m != 0 and "error: " in out_m and m["message"] in out_m,
                         f"paired mutant {m['id']} not refused with {m['message']!r}: rc={rc_m} {_tail(out_m)}")
                    refused_ok += 1
                finally:
                    pair_file.unlink(missing_ok=True)
            else:
                src_text = (proj / m["file"]).read_text(encoding="utf-8")
                need(src_text.count(m["old"]) == 1, f"source mutant {m['id']} anchor count != 1")
                changed = src_text.replace(m["old"], m["new"], 1)
                chg_file = proj / "Changed.lean"
                try:
                    chg_file.write_text(changed, encoding="utf-8")
                    rc_s, out_s, _ = run_cmd(["lake", "env", "lean", "Changed.lean"])
                    m_ln = re.search(r"^Changed\.lean:(\d+):\d+: error: ", out_s, re.M)
                    thms_before = (
                        re.findall(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+(\S+)",
                                   "\n".join(changed.splitlines()[: int(m_ln.group(1))]), re.M)
                        if m_ln
                        else []
                    )
                    need(rc_s != 0 and bool(thms_before) and thms_before[-1] == m["breaks"],
                         f"source mutant {m['id']} did not break {m['breaks']!r}: rc={rc_s} got={thms_before[-1] if thms_before else None} {_tail(out_s)}")
                    refused_ok += 1
                finally:
                    chg_file.unlink(missing_ok=True)
        secs["mutants"] = round(time.monotonic() - t_mut, 3)
        _say(t0, f"mutants PASS ({twins_ok}/{twins_total} paired twins accepted, {refused_ok}/{len(mutants_data['mutants'])} mutants refused in {secs['mutants']:.1f} s)")

        return {
            "isa": platform.machine(),
            "lean_version": lean_version,
            "theorems_audited": len(used),
            "axioms_sha256": axioms_sha,
            "leanchecker_fresh_pass": True,
            "planted_false_refused": True,
            "corrupted_olean_refused": True,
            "twins_accepted": f"{twins_ok}/{twins_total}",
            "mutants_refused": f"{refused_ok}/{len(mutants_data['mutants'])}",
            "seconds": secs,
        }
    finally:
        _clean_rmtree(work_root)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--with-lean", action="store_true", help="build Lean 4.37.0 package, run --fresh leanchecker, controls, and all 22 mutants")
    ap.add_argument("--toolchain", metavar="DIR", help="Lean 4.37.0 release directory or elan shim directory (requires --with-lean)")
    ap.add_argument("--threads", type=int, default=2, help="LEAN_NUM_THREADS for Lean build (default: 2)")
    ap.add_argument("--out", metavar="FILE", type=Path, help="optional JSON summary output path")
    args = ap.parse_args()

    if args.toolchain and not args.with_lean:
        ap.error("--toolchain requires --with-lean")
    if args.threads < 1:
        ap.error("--threads must be >= 1")

    t0 = time.monotonic()
    try:
        out_path = _validate_out_path(args.out)
        lean_env = None
        lean_version = ""
        if args.with_lean:
            lean_env, _prefix, lean_version = _validate_toolchain_upfront(args.toolchain, args.threads)

        base_summary = va.run_all(ROOT, verbose=True)
        lean_summary = None
        if args.with_lean:
            assert lean_env is not None
            lean_summary = run_with_lean(lean_env, lean_version, t0)
        else:
            print("SKIP  Lean live build (pass --with-lean to run Lean 4.37.0 checks)", flush=True)

        v = va.FileView(ROOT)
        same = {
            "sources_sha256_of_sums": va.lean_sums_digest(v),
            "lean_mutants_sha256": v.sha256("lean_mutants.json"),
            "expected_output_sha256": v.sha256("expected_output.json"),
            "theorems_audited": lean_summary["theorems_audited"] if lean_summary else 252,
            "axioms_sha256": lean_summary["axioms_sha256"] if lean_summary else None,
            "twins_accepted": lean_summary["twins_accepted"] if lean_summary else None,
            "mutants_refused": lean_summary["mutants_refused"] if lean_summary else None,
            "verdict": "PASS",
        }
        digest = hashlib.sha256(json.dumps(same, sort_keys=True).encode("utf-8")).hexdigest()
        report = {
            "isa": platform.machine(),
            "exit_code": 0,
            "verdict": "PASS",
            "digest": digest,
            "verify_all": base_summary,
            "lean": lean_summary,
            "total_s": round(time.monotonic() - t0, 3),
        }
        if out_path is not None:
            out_path.write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8")
        print(f"VERDICT: PASS ({time.monotonic() - t0:.1f} s)", flush=True)
        return 0
    except Missing as exc:
        print(f"MISSING: {exc}", file=sys.stderr)
        return 2
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
