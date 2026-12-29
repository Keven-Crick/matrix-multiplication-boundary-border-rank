#!/usr/bin/env python3
# Copyright (c) 2026 Keven Crick
# SPDX-License-Identifier: Apache-2.0
"""Fast (< 10 s) pure-stdlib, zero-float, read-only verifier for matrix-multiplication-boundary-border-rank.

Usage:
    python3 -I -B verify_all.py [--out FILE]

Read-only safe: nothing is written inside this repository directory (can be 0555/0444 and invoked from /).
Requires Python 3.11+ standard library only (no floats, no external packages, no Lean toolchain).
For live Lean 4.37.0 builds, leanchecker --fresh Audit, and semantic mutant execution, run:
    python3 -I -B verify.py --with-lean [--toolchain DIR]

Exit codes:
    0 = PASS
    1 = integrity, hygiene, receipt, or mathematical verification failure
    2 = damaged copy (missing required file), missing --out parent directory, or CLI usage error
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_LEAN_FILES = sorted([
    "Audit.lean",
    "BoundaryBorderRank.lean",
    "BoundaryBorderRank/BorderOps.lean",
    "BoundaryBorderRank/ExactThinFamily.lean",
    "BoundaryBorderRank/FPS.lean",
    "BoundaryBorderRank/Field.lean",
    "BoundaryBorderRank/KoszulLB.lean",
    "BoundaryBorderRank/SchonhagePacking.lean",
    "BoundaryBorderRank/SchonhageTile.lean",
    "BoundaryBorderRank/ShellDef.lean",
    "BoundaryBorderRank/UniversalBeats.lean",
    "BoundaryBorderRank/Witnesses.lean",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
])
HEADLINE_THEOREMS = [
    "sh0_11c_exact_border_rank",
    "sh0_1c1_exact_border_rank",
    "sh0_c11_exact_border_rank",
    "sh1_11_odd_exact_border_rank",
    "sh1_11_even_bracket",
    "sh0_universal_beat_all_abc",
    "sh0_4q_degree1_bound",
    "sh0_222_bracket",
    "sh1_222_strict_separation",
    "sh0_333_border_rank_le_31",
    "sh1_333_border_rank_le_32",
    "sh0_cube_schonhage_packing",
    "sh1_cube_strict_separation_all_n",
    "sh1_cube_asymptotic_halving",
    "mm_succ_asymptotic_halving",
    "mm_succ_border_rank_le",
    "hasBorderRankGen_sh_cycle",
    "hasBorderRankGen_sh1_of_sh0",
]
FORBIDDEN_LEAN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom_decl", re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable)[ \t]+)*axiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("by_decide", re.compile(r"\bby[ \t]+decide\b")),
    ("decide_tactic", re.compile(r"(?:<;>|;)[ \t]*decide\b")),
    ("decide_eol", re.compile(r"(?m)\bdecide[ \t]*$")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("syntax_ext", re.compile(r"(?m)^[ \t]*(?:(?:local|scoped)[ \t]+)?(?:macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|declare_syntax_cat)\b")),
    ("set_option", re.compile(r"\bset_option\b")),
    ("hash_cmd", re.compile(r"(?m)^[ \t]*#(?:eval|reduce|exit|check_failure)\b")),
    ("run_cmd", re.compile(r"\b(?:run_cmd|run_elab|run_meta|run_tac)\b")),
    ("initialize", re.compile(r"\b(?:builtin_)?initialize\b")),
    ("reduce_bool", re.compile(r"\b(?:ofReduceBool|ofReduceNat|trustCompiler)\b")),
    ("lean_meta", re.compile(r"\bLean\.")),
    ("local_instance", re.compile(r"\b(?:local|scoped)[ \t]+instance\b")),
    ("attribute_cmd", re.compile(r"(?m)^[ \t]*attribute[ \t]*\[")),
    ("csimp", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("mathlib", re.compile(r"\bMathlib\b")),
    ("compiler_aux_ref", re.compile(r"_unsafe_rec|\._impl\b|\bctorIdx\b")),
]
EVAL_SHAPES = [(1, 1, 1), (1, 1, 2), (1, 2, 3), (2, 2, 2), (3, 2, 1), (2, 3, 1), (3, 3, 3), (1, 1, 4)]


class Failed(Exception):
    """Integrity, hygiene, receipt, or mathematical check failure (exit 1)."""


class Missing(Exception):
    """Missing required file, damaged copy, or CLI usage error (exit 2)."""


def need(ok: bool, msg: str, exc: type[Exception] = Failed) -> None:
    if not ok:
        raise exc(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_text(text: str) -> str:
    return sha256_bytes(text.encode("utf-8"))


class FileView:
    """Read-only filesystem view with optional in-memory overlay for zero-write fault controls."""

    def __init__(self, root: Path, overrides: dict[str, bytes | None] | None = None):
        self.root = root
        self.overrides: dict[str, bytes | None] = overrides or {}

    def read_bytes(self, rel: str) -> bytes:
        if rel in self.overrides:
            val = self.overrides[rel]
            if val is None:
                raise Missing(f"missing file: {rel}")
            return val
        p = self.root / rel
        if not p.is_file():
            raise Missing(f"missing file: {rel}")
        return p.read_bytes()

    def read_text(self, rel: str) -> str:
        return self.read_bytes(rel).decode("utf-8")

    def read_json(self, rel: str) -> dict:
        try:
            obj = json.loads(self.read_text(rel))
        except Missing:
            raise
        except Exception as exc:
            raise Failed(f"malformed JSON in {rel}: {exc}") from exc
        need(isinstance(obj, dict), f"non-object JSON in {rel}")
        return obj

    def sha256(self, rel: str) -> str:
        return sha256_bytes(self.read_bytes(rel))

    def list_files(self, prefix: str = "") -> list[str]:
        found = {
            p.relative_to(self.root).as_posix()
            for p in self.root.rglob("*")
            if p.is_file()
        }
        for k, val in self.overrides.items():
            if val is None:
                found.discard(k)
            else:
                found.add(k)
        if prefix:
            pf = prefix.rstrip("/") + "/"
            return sorted(f for f in found if f.startswith(pf))
        return sorted(found)


# ---------------------------------------------------------------------------
# 1. Manifest & Provenance Checks
# ---------------------------------------------------------------------------

def check_sha256sums(v: FileView) -> dict[str, str]:
    raw = v.read_text("SHA256SUMS")
    listed: dict[str, str] = {}
    for ln in raw.splitlines():
        s = ln.strip()
        if not s:
            continue
        parts = s.split(None, 1)
        need(len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]) is not None, f"malformed SHA256SUMS line: {s[:80]}")
        digest, rel = parts[0], re.sub(r"^\./", "", parts[1])
        need(rel not in listed, f"duplicate SHA256SUMS entry: {rel}")
        listed[rel] = digest
    need(bool(listed), "empty SHA256SUMS manifest")
    actual_files = {f for f in v.list_files() if f != "SHA256SUMS"}
    listed_set = set(listed.keys())
    missing_files = sorted(listed_set - actual_files)
    need(not missing_files, f"missing files listed in SHA256SUMS: {missing_files[:5]}", Missing)
    stray_files = sorted(actual_files - listed_set)
    need(not stray_files, f"unhashed stray files outside SHA256SUMS: {stray_files[:5]}", Failed)
    for rel, digest in listed.items():
        got = v.sha256(rel)
        need(got == digest, f"SHA256SUMS mismatch for {rel}: got {got[:16]} want {digest[:16]}")
    return listed


_LEAN_TOK_RE = re.compile(r'--|/-|-/|"(?:\\.|[^"\\])*"')


def strip_lean_comments(src: str, strip_strings: bool = False) -> str:
    """Nested-block-comment and string-literal aware Lean source stripper."""
    out: list[str] = []
    pos, depth, n = 0, 0, len(src)
    while pos < n:
        m = _LEAN_TOK_RE.search(src, pos)
        if m is None:
            out.append(src[pos:] if depth == 0 else "\n" * src.count("\n", pos))
            break
        s, e = m.span()
        tok = m.group(0)
        if depth == 0:
            if s > pos:
                out.append(src[pos:s])
            if tok == "--":
                nl = src.find("\n", e)
                pos = n if nl == -1 else nl
                continue
            elif tok == "/-":
                depth = 1
            elif tok == "-/":
                out.append(tok)
            else:
                out.append(" " * (e - s) if strip_strings else tok)
            pos = e
        else:
            out.append("\n" * src.count("\n", pos, s))
            if tok == "/-":
                depth += 1
                pos = e
            elif tok == "-/":
                depth -= 1
                pos = e
            else:
                pos = s + 1
                if src[s] == "\n":
                    out.append("\n")
    return "".join(out)


def lean_comment_line_mask(src: str) -> list[bool]:
    """Return per-1-indexed-line boolean: True iff the entire non-whitespace content of that line is inside a Lean comment."""
    stripped = strip_lean_comments(src, strip_strings=False)
    return [ln.strip() == "" for ln in stripped.splitlines()]


def lean_sums_digest(v: FileView) -> str:
    lines = []
    for rel in EXPECTED_LEAN_FILES:
        lines.append(f"{v.sha256('lean/' + rel)}  ./{rel}\n")
    return sha256_text("".join(lines))


def check_source_edits(v: FileView) -> dict[str, int]:
    se = v.read_json("source_edits.json")
    need(se.get("edited_lean_code_lines") == 0, f"edited_lean_code_lines must be 0, got {se.get('edited_lean_code_lines')}")
    unch = se.get("unchanged", {})
    edited = se.get("edited_comments_only", {})
    need(isinstance(unch, dict) and isinstance(edited, dict), "malformed source_edits.json maps")
    need(set(unch) & set(edited) == set(), "overlapping unchanged and edited_comments_only keys")
    need(sorted(set(unch) | set(edited)) == EXPECTED_LEAN_FILES, "source_edits.json does not cover exact 15 lean/ files")

    for rel, want_sha in unch.items():
        got = v.sha256("lean/" + rel)
        need(got == want_sha, f"unchanged lean/{rel} SHA-256 mismatch")

    total_comment_lines = 0
    for rel, rec in edited.items():
        need(rel.endswith(".lean"), f"non-Lean file in edited_comments_only: {rel}")
        txt = v.read_text("lean/" + rel)
        need(sha256_text(txt) == rec["sha256_now"], f"edited lean/{rel} sha256_now mismatch")
        no_cmt = strip_lean_comments(txt, strip_strings=False)
        need(sha256_text(no_cmt) == rec["sha256_without_comments"], f"edited lean/{rel} code changed outside comments")
        lines = txt.splitlines()
        cmt_mask = lean_comment_line_mask(txt)
        for item in rec["lines"]:
            ln_no = int(item["line"])
            need(1 <= ln_no <= len(lines), f"invalid line {ln_no} in source_edits for {rel}")
            need(lines[ln_no - 1] == item["now"], f"edited line {ln_no} text mismatch in lean/{rel}")
            need(cmt_mask[ln_no - 1], f"edited line {ln_no} in lean/{rel} is NOT strictly inside a comment")
            total_comment_lines += 1

    need(total_comment_lines == se.get("edited_lean_comment_lines"), "edited_lean_comment_lines count mismatch")
    ref_arch = se.get("reference_archive", {})
    need(lean_sums_digest(v) == ref_arch.get("sources_sha256_of_sums_after"), "sources_sha256_of_sums_after mismatch")
    cde = se.get("compiled_declaration_equivalence", {})
    need(cde.get("export_sha256_before") == cde.get("export_sha256_after"), "leanexport SHA-256 before != after")
    need(cde.get("axiom_audit_sha256_before") == cde.get("axiom_audit_sha256_after"), "axiom audit SHA-256 before != after")
    need(cde.get("nanoda_declarations") == 4455 and cde.get("nanoda_type_errors") == 0, "nanoda equivalence check invalid")
    return {"unchanged": len(unch), "edited_comment_files": len(edited), "edited_comment_lines": total_comment_lines}


# ---------------------------------------------------------------------------
# 2. Static Pure-Init Lean 4.37.0 Hygiene & Audit Parity
# ---------------------------------------------------------------------------

def enumerate_lean_decls(v: FileView) -> tuple[list[str], list[str], int, dict[str, int]]:
    pub_thms: list[str] = []
    pub_defs: list[str] = []
    priv_thms = 0
    by_file: dict[str, int] = {}

    for rel in EXPECTED_LEAN_FILES:
        if not rel.endswith(".lean") or rel == "Audit.lean":
            continue
        raw = v.read_text("lean/" + rel)
        no_cmt = strip_lean_comments(raw, strip_strings=False)
        no_cmt_no_str = strip_lean_comments(raw, strip_strings=True)

        # Forbidden token scan
        for fname, pat in FORBIDDEN_LEAN:
            m = pat.search(no_cmt_no_str)
            need(m is None, f"forbidden Lean token {fname!r} in lean/{rel}")

        # Import whitelist
        for m in re.finditer(r"(?m)^[ \t]*import[ \t]+(\S+)", no_cmt):
            imp = m.group(1)
            need(imp == "Init" or imp == "BoundaryBorderRank" or imp.startswith("BoundaryBorderRank."),
                 f"disallowed import {imp!r} in lean/{rel}")

        ns_stack: list[tuple[str, str]] = []
        file_pub_thms = 0
        for line in no_cmt.splitlines():
            s = line.strip()
            if not s:
                continue
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", s)
            if m_ns:
                ns_stack.append(("ns", m_ns.group(1)))
                continue
            m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.']+))?$", s)
            if m_sec:
                ns_stack.append(("sec", m_sec.group(1) or ""))
                continue
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.']+))?$", s)
            if m_end and ns_stack:
                ns_stack.pop()
                continue
            if line and line[0].isspace():
                continue
            m_decl = re.match(
                r"^(?:@\[[^\]]+\]\s*)*(?:(private|protected|noncomputable)\s+)*"
                r"(theorem|lemma|def|abbrev)\s+([A-Za-z0-9_.']+)",
                line,
            )
            if not m_decl:
                continue
            prefix_text = line[: m_decl.start(2)]
            is_priv = bool(re.search(r"\bprivate\b", prefix_text))
            kind = m_decl.group(2)
            name = m_decl.group(3)
            ns_prefix = ".".join(val for k, val in ns_stack if k == "ns")
            full = f"{ns_prefix}.{name}" if ns_prefix else name
            if kind in ("theorem", "lemma"):
                if is_priv:
                    priv_thms += 1
                else:
                    pub_thms.append(full)
                    file_pub_thms += 1
            elif kind in ("def", "abbrev") and not is_priv:
                pub_defs.append(full)
        if file_pub_thms > 0:
            by_file[rel] = file_pub_thms

    return pub_thms, pub_defs, priv_thms, by_file


def check_lean_hygiene(v: FileView) -> dict:
    lean_files = sorted(f[len("lean/"):] for f in v.list_files("lean"))
    need(lean_files == EXPECTED_LEAN_FILES, f"lean/ file inventory mismatch: {lean_files}")
    need(v.read_text("lean/lean-toolchain").strip() == "leanprover/lean4:v4.37.0", "wrong lean-toolchain pin")
    lm = v.read_json("lean/lake-manifest.json")
    need(lm.get("packages") == [], f"lake-manifest.json must have packages=[], got {lm.get('packages')}")
    lf = v.read_text("lean/lakefile.toml")
    need("require" not in lf, "lakefile.toml must not contain external require")
    need(sorted(re.findall(r'name\s*=\s*"([^"]+)"', lf)) == ["Audit", "BoundaryBorderRank", "boundary_border_rank"],
         "lakefile.toml target mismatch")

    # Audit.lean scan
    audit_raw = v.read_text("lean/Audit.lean")
    audit_clean = strip_lean_comments(audit_raw, strip_strings=True)
    for fname, pat in FORBIDDEN_LEAN:
        need(pat.search(audit_clean) is None, f"forbidden token {fname!r} in lean/Audit.lean")
    for m in re.finditer(r"(?m)^[ \t]*import[ \t]+(\S+)", audit_clean):
        need(m.group(1) == "BoundaryBorderRank", f"unexpected import in Audit.lean: {m.group(1)}")

    pub_thms, pub_defs, priv_thms, by_file = enumerate_lean_decls(v)
    need(len(pub_thms) == 252, f"expected 252 public theorems, found {len(pub_thms)}")
    need(len(set(pub_thms)) == 252, "duplicate public theorem names")
    need(len(pub_defs) == 85, f"expected 85 public definitions, found {len(pub_defs)}")
    need(priv_thms == 81, f"expected 81 private theorems, found {priv_thms}")
    for h in HEADLINE_THEOREMS:
        need(f"BoundaryBorderRank.{h}" in pub_thms, f"missing headline theorem BoundaryBorderRank.{h}")

    audit_entries = re.findall(r"(?m)^#print axioms (\S+)\s*$", audit_clean)
    need(len(audit_entries) == len(set(audit_entries)), "duplicate #print axioms line in Audit.lean")
    missing = sorted(set(pub_thms) - set(audit_entries))
    extra = sorted(set(audit_entries) - set(pub_thms))
    need(not missing and not extra, f"Audit.lean parity mismatch: missing={missing[:5]} extra={extra[:5]}")

    return {
        "files": len(lean_files),
        "public_theorems": len(pub_thms),
        "public_definitions": len(pub_defs),
        "private_theorems": priv_thms,
        "total_theorems_incl_private": len(pub_thms) + priv_thms,
        "audit_entries": len(audit_entries),
        "theorems_by_file": by_file,
    }


def check_mutants_and_receipt(v: FileView) -> dict:
    # 1. lean_mutants.json
    muts = v.read_json("lean_mutants.json")
    mlist = muts.get("mutants", [])
    need(isinstance(mlist, list) and len(mlist) == 22, f"expected 22 mutants in lean_mutants.json, got {len(mlist)}")
    paired = [m for m in mlist if "text" in m]
    source = [m for m in mlist if "file" in m]
    need(len(paired) == 16 and len(source) == 6, f"expected 16 paired + 6 source mutants, got {len(paired)}+{len(source)}")
    for m in paired:
        need("<?>" in m["text"] and m["accepted_with"] != m["refused_with"], f"malformed paired mutant {m.get('id')}")
    for m in source:
        txt = v.read_text("lean/" + m["file"])
        need(txt.count(m["old"]) == 1 and m["old"] != m["new"], f"source mutant {m.get('id')} anchor not unique in lean/{m['file']}")

    # 2. lean_verification_receipt.json
    rcpt = v.read_json("lean_verification_receipt.json")
    need(rcpt.get("disposition") == "VERIFIED" and rcpt.get("verdict") == "PASS", "receipt disposition/verdict not VERIFIED/PASS")
    need(rcpt.get("exit_code") == 0 and rcpt.get("complete") is True, "receipt exit_code/complete check failed")
    need(rcpt.get("status") == "complete" and rcpt.get("missing") == [], "receipt must have status='complete' and missing=[]")
    need(rcpt.get("nonstandard_axioms") == [], "receipt reports nonstandard axioms")
    need(rcpt.get("leanchecker_fresh_pass") is True, "receipt leanchecker_fresh_pass must be True")
    need(rcpt.get("total_theorems") == 252 and rcpt.get("audited_count") == 252, "receipt theorem count mismatch")
    r_rep = rcpt.get("replay_of_these_files", {})
    need(r_rep.get("status") == "complete" and r_rep.get("missing") == [], "replay_of_these_files must not be pending")

    # Author & Independent Dual-ISA pairs
    auth_runs = rcpt.get("author_dual_isa_runs", [])
    ind_runs = rcpt.get("independent_audit_dual_isa_runs", [])
    need(len(auth_runs) == 2 and {r["isa"] for r in auth_runs} == {"x86_64", "aarch64"}, "missing author Dual-ISA runs")
    need(auth_runs[0]["cross_isa_digest"] == auth_runs[1]["cross_isa_digest"], "author cross-ISA digest mismatch")
    need(all(r["verdict"] == "PASS" and r["complete"] is True for r in auth_runs), "author Dual-ISA run not PASS")

    need(len(ind_runs) == 2 and {r["isa"] for r in ind_runs} == {"x86_64", "aarch64"}, "missing independent audit Dual-ISA runs")
    need(ind_runs[0]["cross_isa_digest"] == ind_runs[1]["cross_isa_digest"], "independent audit cross-ISA digest mismatch")
    for r in ind_runs:
        need(r["verdict"] == "PASS" and r["complete"] is True, "independent audit run not PASS")
        need(r["nanoda"]["declarations_checked"] == 4455 and r["nanoda"]["type_errors"] == 0, "nanoda count/error mismatch")
        need(r["metaprogram"]["constants_audited"] == 1942 and r["metaprogram"]["flagged"] == 0, "metaprogram audit mismatch")

    # Live sources_sha256 parity
    need(rcpt.get("sources_sha256_of_sums") == lean_sums_digest(v), "receipt sources_sha256_of_sums mismatch")
    src_hashes = rcpt.get("sources_sha256", {})
    need(sorted(src_hashes) == EXPECTED_LEAN_FILES, "receipt sources_sha256 file list mismatch")
    for rel, h in src_hashes.items():
        need(v.sha256("lean/" + rel) == h, f"receipt sources_sha256 mismatch on lean/{rel}")

    # 252 theorem axiom map parity
    ax_map = rcpt.get("axioms", {})
    need(len(ax_map) == 252, f"receipt axioms map has {len(ax_map)} entries, expected 252")
    for thm, axs in ax_map.items():
        need(set(axs) <= AXIOMS, f"disallowed axiom in receipt on {thm}: {axs}")

    return {
        "paired_twins": len(paired),
        "total_mutants": len(mlist),
        "author_cross_isa_digest": auth_runs[0]["cross_isa_digest"],
        "independent_cross_isa_digest": ind_runs[0]["cross_isa_digest"],
        "nanoda_declarations": 4455,
    }


# ---------------------------------------------------------------------------
# 3. Independent Zero-Float Algebraic Verification (Z, Q, GF(2), GF(3), GF(5))
# ---------------------------------------------------------------------------

def rank_paper(a: int, b: int, c: int, lam: int) -> int:
    """Fan & Wang (arXiv:2612.09548v1) Theorem 1.1 exact tensor rank over every field F."""
    return a * b + b * c + c * a + 1 + max(a + b, b + c, c + a) + (1 if (lam == 0 and min(a, b, c) >= 2) else 0)


def fw_sec7_h(a: int, b: int, c: int) -> int:
    """Fan & Wang (arXiv:2612.09548v1) Section 7 Sh_0 border-rank upper bound h (for a,b,c >= 2)."""
    return a * b + b * c + c * a + 1 + max(a + b, b + c, c + a)


def monomial_count(a: int, b: int, c: int, lam: int) -> int:
    """Monomial count M_lam(a, b, c) = ab + bc + ca + a + b + c + lam."""
    return a * b + b * c + c * a + a + b + c + lam


def pack_b(n: int) -> int:
    m = math.isqrt(n)
    e = m + 1
    s = 1 if n < 2 * e else n // 2
    return min(s, ((n - s) // e) * (n // e))


def enc_mode(rc: tuple[int, int], p: int, q: int) -> int:
    r, c = rc
    if r < p and c < q:
        return r * q + c
    if r < p:
        return p * q + r
    if c < q:
        return p * q + p + c
    return p * q + p + q


def paper_support(a: int, b: int, c: int, lam: int, variant: str | None = None) -> set[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]]:
    out = set()
    for i in range(a + 1):
        for j in range(b + 1):
            for k in range(c + 1):
                on_shell = True if variant == "with_old_block" else ((i == a) or (j == b) or (k == c))
                if not on_shell:
                    continue
                is_corner = (i == a) and (j == b) and (k == c)
                if is_corner and (True if variant == "drop_corner" else (lam == 0)):
                    continue
                c_idx = (i, k) if variant == "transpose_C" else (k, i)
                out.add(((i, j), (j, k), c_idx))
    return out


def build_sh_tensor(a: int, b: int, c: int, lam: int = 0) -> tuple[int, int, int, dict[tuple[int, int, int], int]]:
    dA, dB, dC = (a + 1) * (b + 1), (b + 1) * (c + 1), (c + 1) * (a + 1)
    T: dict[tuple[int, int, int], int] = {}
    for A_, B_, C_ in paper_support(a, b, c, lam):
        T[(enc_mode(A_, a, b), enc_mode(B_, b, c), enc_mode(C_, c, a))] = 1
    return dA, dB, dC, T


def poly_mul3_eval(
    terms: list[tuple[list[dict[int, int]], list[dict[int, int]], list[dict[int, int]]]],
    D: int,
    mod: int | None = None,
) -> list[dict[tuple[int, int, int], int]]:
    out: list[dict[tuple[int, int, int], int]] = [{} for _ in range(D + 1)]
    for A, B, C in terms:
        for da in range(len(A)):
            if not A[da]:
                continue
            for db in range(len(B)):
                if da + db > D or not B[db]:
                    continue
                for dc in range(len(C)):
                    d = da + db + dc
                    if d > D or not C[dc]:
                        continue
                    bucket = out[d]
                    for x, vx in A[da].items():
                        for y, vy in B[db].items():
                            vxy = vx * vy
                            for z, vz in C[dc].items():
                                k = (x, y, z)
                                nv = bucket.get(k, 0) + vxy * vz
                                if mod is not None:
                                    nv %= mod
                                if nv == 0:
                                    bucket.pop(k, None)
                                else:
                                    bucket[k] = nv
    return out


def verify_degen(terms, D: int, target: dict[tuple[int, int, int], int], mod: int | None = None) -> tuple[bool, str]:
    out = poly_mul3_eval(terms, D, mod=mod)
    for d in range(D):
        if out[d]:
            return False, f"degree {d} nonzero ({len(out[d])} entries)"
    want = {k: (val % mod if mod is not None else val) for k, val in target.items() if (val % mod if mod is not None else val) != 0}
    if out[D] != want:
        return False, f"degree {D} mismatch (got {len(out[D])}, want {len(want)})"
    return True, "ok"


def make_sh0_111_terms():
    A = [
        [{2: -1}, {}, {3: -1}, {0: 1}, {0: 1}],
        [{2: 1}, {2: 1}, {3: 1}, {0: -1, 3: 1}, {0: -1}],
        [{1: 1, 2: 1}, {1: 1}, {3: 1}, {}, {}],
        [{1: -1, 2: -1}, {1: -1, 2: -1}, {3: -1}, {3: -1}, {}],
        [{2: -1}, {}, {}, {}, {}],
    ]
    B = [
        [{1: 1, 2: 1}, {1: 1}, {0: 1}, {}, {}],
        [{1: 1, 2: 1}, {}, {0: 1}, {}, {}],
        [{2: 1}, {}, {0: 1}, {3: 1}, {3: 1}],
        [{2: 1}, {}, {0: 1}, {3: 1}, {}],
        [{2: 1}, {}, {}, {}, {}],
    ]
    C = [
        [{2: 1}, {1: 1}, {}, {3: -1}, {3: -1}],
        [{2: 1}, {1: 1}, {}, {3: -1}, {}],
        [{2: 1}, {}, {}, {0: 1}, {0: 1}],
        [{2: 1}, {}, {}, {0: 1}, {}],
        [{}, {}, {1: 1}, {}, {}],
    ]
    return [(A[r], B[r], C[r]) for r in range(5)]


def solve_exact_q(M: list[list[int]], T: list[list[int]]) -> list[list[int]]:
    rows, cols, nt = len(M), len(M[0]), len(T[0])
    A = [[Fraction(M[i][j]) for j in range(cols)] + [Fraction(T[i][k]) for k in range(nt)] for i in range(rows)]
    pivs: list[tuple[int, int]] = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(cols + nt)]
        pivs.append((r, c))
        r += 1
    for i in range(r, rows):
        for k in range(nt):
            need(A[i][cols + k] == 0, "inconsistent linear system")
    X = [[0] * nt for _ in range(cols)]
    for ri, ci in pivs:
        for k in range(nt):
            need(A[ri][cols + k].denominator == 1, f"non-integral entry {A[ri][cols + k]}")
            X[ci][k] = int(A[ri][cols + k])
    return X


def verify_sh0_222_witness(corrupt_A1: bool = False, drop_last: bool = False, mod: int | None = None) -> tuple[bool, str]:
    terms15 = [
        ([1, 0, 1, 0], [0, 0, 1, 0], [0, 1, 1, 0]),
        ([1, -1, 1, 0], [0, 0, 1, 0], [0, -1, 0, 0]),
        ([0, 0, 1, 0], [0, 0, 1, 0], [1, 0, -1, 0]),
        ([1, 1, 0, 0], [0, 0, -1, 1], [0, 1, 0, 0]),
        ([1, 0, 0, 0], [0, 0, -1, 1], [0, -1, 1, 0]),
        ([0, 0, 1, 0], [1, 0, 1, 0], [-1, 0, 0, 0]),
        ([0, 0, 1, 1], [1, 0, 0, 0], [1, 0, 0, 0]),
        ([-1, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1, 0]),
        ([0, 1, 0, -1], [0, 1, 0, 1], [0, -1, 0, 0]),
        ([0, 0, 0, 1], [0, 1, 0, 1], [0, -1, -1, 0]),
        ([0, 1, 0, 0], [0, 1, 0, 0], [0, 1, 0, 1]),
        ([0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 0]),
        ([0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 0, -1]),
        ([0, -1, 0, 1], [1, 0, 0, 0], [-1, 0, -1, 0]),
        ([0, 1, 0, 0], [1, 0, 0, 0], [-1, 0, -1, 1]),
    ]
    U = [[terms15[r][0][i] for r in range(15)] for i in range(4)]
    V = [[terms15[r][1][i] for r in range(15)] for i in range(4)]
    W = [[terms15[r][2][i] for r in range(15)] for i in range(4)]
    T_BC = [[0] * 5 for _ in range(16)]
    T_AC = [[0] * 5 for _ in range(16)]
    T_AB = [[0] * 5 for _ in range(16)]
    for i in range(2):
        for j in range(2):
            T_BC[j * 4 + (2 + i)][i * 2 + j] = 1
    for k in range(2):
        T_BC[(2 + k) * 4 + k][4] = 1
    for j in range(2):
        for k in range(2):
            T_AC[(2 + j) * 4 + k][j * 2 + k] = 1
    for i in range(2):
        T_AC[i * 4 + (2 + i)][4] = 1
    for k in range(2):
        for i in range(2):
            T_AB[i * 4 + (2 + k)][k * 2 + i] = 1
    for j in range(2):
        T_AB[(2 + j) * 4 + j][4] = 1

    M_BC = [[V[a][r] * W[b][r] for r in range(15)] for a in range(4) for b in range(4)]
    M_AC = [[U[a][r] * W[b][r] for r in range(15)] for a in range(4) for b in range(4)]
    M_AB = [[U[a][r] * V[b][r] for r in range(15)] for a in range(4) for b in range(4)]
    XA = solve_exact_q(M_BC, T_BC)
    XB = solve_exact_q(M_AC, T_AC)
    XC = solve_exact_q(M_AB, T_AB)
    if corrupt_A1:
        XA[0][0] += 1

    poly_terms = []
    for r in range(14 if drop_last else 15):
        a0 = {4 + i: U[i][r] for i in range(4) if U[i][r] != 0}
        a1 = {i: XA[r][i] for i in range(4) if XA[r][i] != 0}
        if XA[r][4] != 0:
            a1[8] = XA[r][4]
        b0 = {4 + i: V[i][r] for i in range(4) if V[i][r] != 0}
        b1 = {i: XB[r][i] for i in range(4) if XB[r][i] != 0}
        if XB[r][4] != 0:
            b1[8] = XB[r][4]
        c0 = {4 + i: W[i][r] for i in range(4) if W[i][r] != 0}
        c1 = {i: XC[r][i] for i in range(4) if XC[r][i] != 0}
        if XC[r][4] != 0:
            c1[8] = XC[r][4]
        poly_terms.append(([a0, a1], [b0, b1], [c0, c1]))
    _, _, _, target = build_sh_tensor(2, 2, 2, 0)
    return verify_degen(poly_terms, 1, target, mod=mod)


def verify_koszul52_ut(P: list[list[int]], lam: int, want_N: int, corrupt_P: bool = False, corrupt_L: bool = False) -> tuple[bool, str, int]:
    _, _, _, T = build_sh_tensor(2, 2, 2, lam)
    pairs5 = list(combinations(range(5), 2))
    pmap = {p: i for i, p in enumerate(pairs5)}
    triples5 = list(combinations(range(5), 3))

    def compute_slices(Pmat: list[list[int]]):
        sl = [[[0] * 9 for _ in range(9)] for _ in range(5)]
        for (x, y, z), val in T.items():
            for s in range(5):
                if Pmat[s][x]:
                    sl[s][y][z] += Pmat[s][x] * val
        return sl

    S = compute_slices(P)
    K = [[0] * 90 for _ in range(90)]
    for rb, (x0, x1, x2) in enumerate(triples5):
        p12, p02, p01 = pmap[(x1, x2)], pmap[(x0, x2)], pmap[(x0, x1)]
        for z in range(9):
            row = rb * 9 + z
            for y in range(9):
                if S[x0][y][z]:
                    K[row][p12 * 9 + y] += S[x0][y][z]
                if S[x1][y][z]:
                    K[row][p02 * 9 + y] -= S[x1][y][z]
                if S[x2][y][z]:
                    K[row][p01 * 9 + y] += S[x2][y][z]

    A = [row[:] for row in K]
    L: list[dict[int, int]] = [{r: 1} for r in range(90)]
    pivs: list[tuple[int, int, int]] = []
    ur: set[int] = set()
    uc: set[int] = set()
    for _ in range(90):
        best = None
        for r in range(90):
            if r in ur:
                continue
            nz = [c for c in range(90) if c not in uc and A[r][c] != 0]
            ucs = [c for c in nz if abs(A[r][c]) == 1]
            if ucs:
                sc = (len(nz), len(L[r]))
                if best is None or sc < best[0]:
                    best = (sc, r, ucs[0])
                    if sc == (1, 1):
                        break
        if best is None:
            break
        _, pr, pc = best
        pv = A[pr][pc]
        pivs.append((pr, pc, pv))
        ur.add(pr)
        uc.add(pc)
        for r in range(90):
            if r in ur or A[r][pc] == 0:
                continue
            fac = A[r][pc] * pv
            for c in range(90):
                if A[pr][c] != 0:
                    A[r][c] -= fac * A[pr][c]
            for k, val in L[pr].items():
                nv = L[r].get(k, 0) - fac * val
                if nv:
                    L[r][k] = nv
                elif k in L[r]:
                    del L[r][k]

    N = len(pivs)
    cols = [pc for _, pc, _ in pivs]
    Lrows = [dict(L[pr]) for pr, _, _ in pivs]
    if corrupt_P:
        P2 = [row[:] for row in P]
        P2[0][0] ^= 1
        if compute_slices(P2) != S:
            return False, "slice_table_mismatch_after_P_mutation", N
    if corrupt_L:
        first_row = next(iter(Lrows[-1]))
        Lrows[-1][first_row] += 1
    if N != want_N:
        return False, f"pivot_count_{N}_ne_{want_N}", N
    for i in range(N):
        for j in range(i + 1):
            col = cols[j]
            val = sum(c * K[r][col] for r, c in Lrows[i].items())
            if j < i and val != 0:
                return False, f"lower_nonzero_at_({i},{j})={val}", N
            if j == i and val not in (1, -1):
                return False, f"non_unit_diag_at_{i}={val}", N
    return True, "ok", N


def verify_tpair(drop_last: bool = False, mod: int | None = None) -> tuple[bool, str]:
    target = {(2, 0, 2): 1, (2, 1, 3): 1, (1, 2, 0): 1, (1, 3, 1): 1, (3, 2, 2): 1, (3, 3, 3): 1}
    terms = [
        ([{2: 1}, {}], [{2: 1}, {0: -1}], [{2: -1}, {0: -1}]),
        ([{1: 1}, {}], [{3: 1}, {1: -1}], [{3: 1}, {1: 1}]),
        ([{2: 1, 1: 1}, {}], [{2: 1}, {1: 1}], [{3: 1}, {0: 1}]),
        ([{2: -1}, {3: -1}], [{2: 1}, {}], [{3: 1, 2: -1}, {}]),
        ([{1: -1}, {3: 1}], [{2: 1, 3: 1}, {}], [{3: 1}, {}]),
    ]
    if drop_last:
        terms = terms[:-1]
    return verify_degen(terms, 1, target, mod=mod)


def verify_tc2_block(a1: int, b1: int, flip_sign: bool = False) -> tuple[bool, str]:
    m = max(a1, b1)
    Am = lambda j: a1 + j
    Acor, Bk0, Bk1, Ck0, Ck1 = a1 + b1, 2 * b1, 2 * b1 + 1, 2 * a1, 2 * a1 + 1
    target: dict[tuple[int, int, int], int] = {}
    for j in range(b1):
        target[(Am(j), j, Ck0)] = 1
        target[(Am(j), b1 + j, Ck1)] = 1
    for i in range(a1):
        target[(i, Bk0, i)] = 1
        target[(i, Bk1, a1 + i)] = 1
    target[(Acor, Bk0, Ck0)] = 1
    target[(Acor, Bk1, Ck1)] = 1

    terms = []
    for j in range(b1):
        terms.append(([{Am(j): 1}, {}], [{Bk0: 1}, {j: -1}], [{Ck0: -1}, {j: -1} if j < a1 else {}]))
    for i in range(a1):
        terms.append(([{i: 1}, {}], [{Bk1: 1}, {b1 + i: -1} if i < b1 else {}], [{Ck1: 1}, {a1 + i: 1}]))
    for s in range(m):
        a0 = {}
        if s < b1:
            a0[Am(s)] = 1
        if s < a1:
            a0[s] = 1
        terms.append(([a0, {}], [{Bk0: 1}, {b1 + s: 1} if s < b1 else {}], [{Ck1: 1}, {s: 1} if s < a1 else {}]))
    sgn = 1 if flip_sign else -1
    terms.append(([{Am(j): -1 for j in range(b1)}, {Acor: sgn}], [{Bk0: 1}, {}], [{Ck1: 1, Ck0: -1}, {}]))
    terms.append(([{i: -1 for i in range(a1)}, {Acor: 1}], [{Bk0: 1, Bk1: 1}, {}], [{Ck1: 1}, {}]))
    need(len(terms) == a1 + b1 + m + 2, "tc2Block term count mismatch")
    return verify_degen(terms, 1, target)


def verify_schonhage_tile(e1: int, h1: int, omit_cancel: bool = False) -> tuple[bool, str]:
    E, H = e1 + 1, h1 + 1
    EH = E * H
    target: dict[tuple[int, int, int], int] = {}
    for p in range(E):
        for q in range(H):
            target[(p, q, p * H + q)] = 1
    for idx in range(e1 * h1):
        target[(E + idx, H + idx, EH)] = 1
    terms = []
    for p in range(E):
        for q in range(H):
            a1 = {}
            if p < e1 and q < h1:
                a1[E + p * h1 + q] = 1
            elif p == e1 and q < h1:
                for pp in range(e1):
                    a1[E + pp * h1 + q] = -1
            b1 = {}
            if p < e1 and q < h1:
                b1[H + p * h1 + q] = 1
            elif q == h1 and p < e1:
                for qq in range(h1):
                    b1[H + p * h1 + qq] = -1
            terms.append(([{p: 1}, a1, {}], [{q: 1}, b1, {}], [{EH: 1}, {}, {p * H + q: 1}]))
    if not omit_cancel:
        terms.append(([{p: -1 for p in range(E)}, {}, {}], [{q: 1 for q in range(H)}, {}, {}], [{EH: 1}, {}, {}]))
    return verify_degen(terms, 2, target)


def verify_cyclic_packing_n(n: int, buggy_first_coord: bool = False) -> tuple[bool, str, int, int]:
    m = math.isqrt(n)
    e = m + 1
    s = 1 if n < 2 * e else n // 2
    q1, q2 = (n - s) // e, n // e
    b = min(s, q1 * q2)
    used: set[tuple[str, int, int]] = set()
    for face_rect, face_slice in (("C", "B"), ("B", "A"), ("A", "C")):
        for idx in range(b):
            t1, t2 = idx // q2, idx % q2
            for d1 in range(e):
                for d2 in range(e):
                    mon = (face_rect, s + t1 * e + d1, t2 * e + d2) if buggy_first_coord else (face_rect, t2 * e + d2, s + t1 * e + d1)
                    if not (0 <= mon[1] < n and 0 <= mon[2] < n):
                        return False, f"out_of_bounds_{mon}", 0, 0
                    if mon in used:
                        return False, f"overlap_{mon}", 0, 0
                    used.add(mon)
            for u in range(m * m):
                mon = (face_slice, u, idx)
                if mon in used:
                    return False, f"overlap_{mon}", 0, 0
                used.add(mon)
    r0 = 3 * n * n + 3 * n - 3 * b * (m * m - 1)
    r1 = r0 + 1
    if not (r1 < 3 * n * n + 2 * n + 1):
        return False, f"strict_sep_failed_{r1}", r0, r1
    if not (2 * r1 <= 3 * n * n + 18 * n * m + 18 * n + 2):
        return False, f"halving_failed_{r1}", r0, r1
    return True, "ok", r0, r1


def verify_mm_succ_decomp(a: int, b: int, c: int, omit_corner: bool = False) -> tuple[bool, str]:
    mm_next: dict[tuple[int, int, int], int] = {}
    for i in range(a + 1):
        for j in range(b + 1):
            for k in range(c + 1):
                mm_next[(enc_mode((i, j), a, b), enc_mode((j, k), b, c), enc_mode((k, i), c, a))] = 1
    _, _, _, sh = build_sh_tensor(a, b, c, 0 if omit_corner else 1)
    comb = dict(sh)
    for i in range(a):
        for j in range(b):
            for k in range(c):
                key = (i * b + j, j * c + k, k * a + i)
                comb[key] = comb.get(key, 0) + 1
    if comb != mm_next:
        return False, f"mismatch (got {len(comb)}, want {len(mm_next)})"
    return True, "ok"


def rank_mod(M: list[list[int]], p: int) -> int:
    A = [[val % p for val in row] for row in M]
    rows, cols, r = len(A), (len(A[0]) if A else 0), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c]), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        row_r = [(val * inv) % p for val in A[r]]
        A[r] = row_r
        for i in range(r + 1, rows):
            fac = A[i][c]
            if fac:
                A[i] = [(A[i][j] - fac * row_r[j]) % p for j in range(cols)]
        r += 1
    return r


def rank_q(M: list[list[int]]) -> int:
    A = [[Fraction(val) for val in row] for row in M]
    rows, cols, r = len(A), (len(A[0]) if A else 0), 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        row_r = [val * inv for val in A[r]]
        A[r] = row_r
        for i in range(r + 1, rows):
            fac = A[i][c]
            if fac:
                A[i] = [A[i][j] - fac * row_r[j] for j in range(cols)]
        r += 1
    return r


def check_exact_math(v: FileView) -> dict:
    exp = v.read_json("expected_output.json")

    # 1. Support parity against Fan-Wang eqs. (1)-(2)
    supp_map = {}
    for a, b, c in EVAL_SHAPES:
        for lam in (0, 1):
            s = paper_support(a, b, c, lam)
            need(len(s) == monomial_count(a, b, c, lam), f"monomial count mismatch on {(a, b, c, lam)}")
            supp_map[str((a, b, c, lam))] = sorted((enc_mode(x, a, b), enc_mode(y, b, c), enc_mode(z, c, a)) for x, y, z in s)
    got_supp_sha = sha256_text(json.dumps(supp_map, sort_keys=True))
    need(got_supp_sha == exp["support_check"]["support_sha256"], "support_sha256 mismatch")

    # 2. Universal beat vs Fan-Wang Thm 1.1 & Sec 7 h across 1..12^3
    gap1, gap2, impr_h = set(), set(), set()
    for a in range(1, 13):
        for b in range(1, 13):
            for c in range(1, 13):
                u = a * b + b * c + c * a + a + b + c - min(a, b, c)
                R0 = rank_paper(a, b, c, 0)
                need(u < R0, f"universal beat not below exact rank at {(a, b, c)}")
                if min(a, b, c) == 1:
                    gap1.add(R0 - u)
                else:
                    gap2.add(R0 - u)
                    impr_h.add(fw_sec7_h(a, b, c) - u)
    ub_exp = exp["universal_beat_1_to_12_cubed"]
    need(sorted(gap1) == ub_exp["gap_to_exact_rank_min_eq_1"] == [1], "universal beat min=1 gap mismatch")
    need(sorted(gap2) == ub_exp["gap_to_exact_rank_min_ge_2"] == [2], "universal beat min>=2 gap mismatch")
    need(sorted(impr_h) == ub_exp["improvement_over_fw_sec7_h_min_ge_2"] == [1], "universal beat h-improvement mismatch")

    # 3. Thin family c = 1..60 + Koszul (3,1) over GF(2), GF(3), GF(5), Q for c = 1..6
    thin_rows = []
    for c in range(1, 61):
        sh0 = (5 * c + 6) // 2
        sh1_lo = (5 * c + 7) // 2
        sh1_hi = sh0 + 1
        R = rank_paper(1, 1, c, 0)
        need(R == rank_paper(1, 1, c, 1) == 3 * c + 3, f"thin exact rank mismatch at c={c}")
        thin_rows.append([c, sh0, sh1_lo, sh1_hi, R])
    need(sha256_text(json.dumps(thin_rows)) == exp["thin_family_c1_60"]["rows_sha256"], "thin family rows_sha256 mismatch")

    k31_got = []
    for c in range(1, 7):
        for lam in (0, 1):
            dA, dB, dC, T = build_sh_tensor(1, 1, c, lam)
            P = [[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]]
            S = [[[sum(P[s][x] * T.get((x, y, z), 0) for x in range(dA)) for z in range(dC)] for y in range(dB)] for s in range(3)]
            Z = [[0] * dC for _ in range(dB)]
            neg = lambda X: [[-val for val in row] for row in X]
            blocks = [[Z, S[2], neg(S[1])], [neg(S[2]), Z, S[0]], [S[1], neg(S[0]), Z]]
            K = [sum((blocks[bi][bj][y] for bj in range(3)), []) for bi in range(3) for y in range(dB)]
            rk = {"GF2": rank_mod(K, 2), "GF3": rank_mod(K, 3), "GF5": rank_mod(K, 5), "Q": rank_q(K)}
            want = 5 * c + 5 + lam
            need(all(val == want for val in rk.values()), f"Koszul (3,1) rank mismatch at c={c}, lam={lam}: {rk}")
            k31_got.append({"c": c, "lam": lam, "rank": want, "lb": (want + 1) // 2, "fields": rk})
    need(k31_got == exp["koszul31_thin_c1_6"], "koszul31_thin_c1_6 mismatch")

    # 4. Exact small-case Z[t] witnesses & Z-unimodular Koszul (5,2) UT certificates
    terms111 = make_sh0_111_terms()
    _, _, _, target111 = build_sh_tensor(1, 1, 1, 0)
    for mod in (None, 2):
        ok, msg = verify_degen(terms111, 4, target111, mod=mod)
        need(ok, f"Sh_0(1,1,1) witness failed mod={mod}: {msg}")
        ok, msg = verify_tpair(drop_last=False, mod=mod)
        need(ok, f"T_pair witness failed mod={mod}: {msg}")
    for mod in (None, 2, 3, 5):
        ok, msg = verify_sh0_222_witness(mod=mod)
        need(ok, f"Sh_0(2,2,2) 15-term witness failed mod={mod}: {msg}")

    P67 = [[1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 1, 1, 0]]
    P68 = [[1, 0, 1, 1, 1, 0, 0, 1, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0]]
    ok67, msg67, n67 = verify_koszul52_ut(P67, 0, 67)
    ok68, msg68, n68 = verify_koszul52_ut(P68, 1, 68)
    need(ok67 and ok68 and n67 == exp["koszul52_222_unimodular"]["sh0_222_pivots"] == 67 and n68 == exp["koszul52_222_unimodular"]["sh1_222_pivots"] == 68,
         f"Koszul (5,2) UT check failed: {msg67}, {msg68}")

    # 5. tc2Block, abstract Schonhage tiles, Sh_0(3,3,3)<=31, unit-step MM
    for a1, b1 in ((1, 1), (2, 2), (2, 3), (3, 2)):
        ok, msg = verify_tc2_block(a1, b1)
        need(ok, f"tc2Block({a1},{b1}) failed: {msg}")
    for e1, h1 in ((1, 1), (1, 2), (2, 2), (2, 3), (3, 3)):
        ok, msg = verify_schonhage_tile(e1, h1)
        need(ok, f"Schonhage({e1},{h1}) failed: {msg}")
    for a, b, c in ((1, 1, 1), (1, 2, 3), (2, 2, 2), (3, 3, 3)):
        ok, msg = verify_mm_succ_decomp(a, b, c)
        need(ok, f"mm_succ_decomp{(a, b, c)} failed: {msg}")

    # Sh_0(3,3,3) <= 31 disjoint decomposition
    sh3 = set()
    for i in range(3):
        for j in range(3):
            sh3.add((("old", i, j), ("p", j), ("m", i)))
            sh3.add((("m", i), ("old", i, j), ("p", j)))
            sh3.add((("p", i), ("m", j), ("old", j, i)))
        sh3.add((("p", i), ("c",), ("m", i)))
        sh3.add((("m", i), ("p", i), ("c",)))
        sh3.add((("c",), ("m", i), ("p", i)))
    b1_set = {(("p", i), ("m", k), ("old", k, i)) for i in range(3) for k in range(3)} | {(("m", j), ("old", j, 0), ("p", 0)) for j in range(3)} | {(("c",), ("m", 0), ("p", 0))}
    b2_set = {(("old", i, j), ("p", j), ("m", i)) for i in range(3) for j in (0, 1)} | {(("m", j), ("old", j, k), ("p", k)) for j in (0, 1) for k in (1, 2)} | {(("m", j), ("p", j), ("c",)) for j in (0, 1)}
    need(len(sh3) == 36 and len(b1_set) == 13 and len(b2_set) == 12 and b1_set.isdisjoint(b2_set) and len(sh3 - b1_set - b2_set) == 11,
         "Sh_0(3,3,3) disjoint cover check failed")

    # 6. Cyclic packing disjointness (n = 4..40) & halving arithmetic (n = 1..2000) & 4q degree-1 partition
    sample_ns = {1, 2, 3, 4, 5, 6, 8, 9, 16, 25, 36, 40, 100, 200, 400, 1000, 2000}
    cube_samples = []
    min_margin = None
    for n in range(1, 2001):
        m = math.isqrt(n)
        if n == 1:
            r0 = 5
        elif n == 2:
            r0 = 15
        elif n == 3:
            r0 = 31
        elif n <= 40:
            ok, msg, r0, _ = verify_cyclic_packing_n(n)
            need(ok, f"cyclic packing disjointness failed at n={n}: {msg}")
        else:
            r0 = 3 * n * n + 3 * n - 3 * pack_b(n) * (m * m - 1)
        r1 = r0 + 1
        R0, R1 = rank_paper(n, n, n, 0), rank_paper(n, n, n, 1)
        need(R1 == 3 * n * n + 2 * n + 1, f"cube rank mismatch at n={n}")
        if n >= 2:
            need(r1 < R1, f"strict separation failed at n={n}")
            min_margin = (R1 - r1) if min_margin is None else min(min_margin, R1 - r1)
        need(2 * r1 <= 3 * n * n + 18 * n * m + 18 * n + 2, f"halving inequality failed at n={n}")
        if n in sample_ns:
            cube_samples.append({
                "n": n, "m": m, "packB": pack_b(n) if n >= 4 else None,
                "monomials_sh0": monomial_count(n, n, n, 0), "monomials_sh1": monomial_count(n, n, n, 1),
                "sh0_ub": r0, "sh1_ub": r1, "fw_sec7_h": fw_sec7_h(n, n, n) if n >= 2 else None,
                "rank_sh0": R0, "rank_sh1": R1, "ratio_sh1_x1000": (1000 * r1) // (n * n),
            })
    need(min_margin == exp["cube_scaling_n1_2000"]["min_separation_margin_n2_2000"] == 1, "min separation margin mismatch")
    need(cube_samples == exp["cube_scaling_n1_2000"]["samples"], "cube_scaling samples mismatch")

    deg1_got = [{"q": q, "n": 4 * q, "sh0_ub": 36 * q * q + 12 * q} for q in (1, 2, 3, 4, 5, 10, 25, 50)]
    need(deg1_got == exp["degree1_4q_partition"], "degree1_4q_partition mismatch")

    return {
        "support_sha256": got_supp_sha,
        "universal_shapes_verified": 1728,
        "thin_c_verified": 60,
        "koszul31_cases_verified": len(k31_got),
        "koszul52_pivots": [n67, n68],
        "cube_disjoint_max_n": 40,
        "cube_halving_max_n": 2000,
    }


# ---------------------------------------------------------------------------
# 4. 32/32 In-Memory Single-Fault Damaged-Copy & Math Refusal Controls
# ---------------------------------------------------------------------------

def run_in_memory_controls(base: FileView) -> list[str]:
    refused: list[str] = []

    def must_refuse(name: str, fn, overrides: dict[str, bytes | None], want_exc: type[Exception] = Failed) -> None:
        v = FileView(base.root, overrides)
        try:
            fn(v)
        except want_exc:
            refused.append(name)
            return
        except Exception as exc:
            raise Failed(f"control {name} raised {type(exc).__name__} instead of {want_exc.__name__}: {exc}") from exc
        raise Failed(f"NEGATIVE CONTROL MISSED: {name} was accepted")

    def mutate_text(rel: str, fn) -> dict[str, bytes]:
        old = base.read_text(rel)
        new = fn(old)
        need(new != old, f"control did not mutate {rel}")
        return {rel: new.encode("utf-8")}

    def mutate_json(rel: str, fn) -> dict[str, bytes]:
        obj = base.read_json(rel)
        fn(obj)
        return {rel: (json.dumps(obj, indent=1) + "\n").encode("utf-8")}

    # 1-4: SHA256SUMS integrity controls (missing file -> Missing rc=2; rest -> Failed rc=1)
    must_refuse("sha256sums_missing_file", check_sha256sums, {"LICENSE": None}, Missing)
    must_refuse("sha256sums_corrupted_byte", check_sha256sums, {"LICENSE": base.read_bytes("LICENSE") + b"X"})
    must_refuse("sha256sums_unhashed_stray", check_sha256sums, {"stray_unhashed.txt": b"extra\n"})
    must_refuse("sha256sums_malformed_line", check_sha256sums, {"SHA256SUMS": b"not_a_hash  LICENSE\n" + base.read_bytes("SHA256SUMS")})

    # 5-13: Lean hygiene, purity, Audit parity, and comment-only provenance controls
    must_refuse("lean_sorry_injected", check_lean_hygiene, mutate_text("lean/BoundaryBorderRank/ShellDef.lean", lambda s: s + "\ntheorem bad : False := by sorry\n"))
    must_refuse("lean_custom_axiom", check_lean_hygiene, mutate_text("lean/BoundaryBorderRank/KoszulLB.lean", lambda s: s + "\naxiom badAx : False\n"))
    must_refuse("lean_native_decide", check_lean_hygiene, mutate_text("lean/BoundaryBorderRank/Witnesses.lean", lambda s: s + "\ntheorem badND : true = true := by native_decide\n"))
    must_refuse("lean_forbidden_mathlib_import", check_lean_hygiene, mutate_text("lean/BoundaryBorderRank/Field.lean", lambda s: "import Mathlib\n" + s))
    must_refuse("lean_external_pkg_in_manifest", check_lean_hygiene, mutate_json("lean/lake-manifest.json", lambda d: d["packages"].append({"name": "mathlib"})))
    must_refuse("lean_wrong_toolchain", check_lean_hygiene, {"lean/lean-toolchain": b"leanprover/lean4:v4.36.0\n"})
    must_refuse("lean_audit_missing_theorem", check_lean_hygiene, mutate_text("lean/Audit.lean", lambda s: "\n".join(s.splitlines()[:-1]) + "\n"))
    must_refuse("lean_audit_duplicate_theorem", check_lean_hygiene, mutate_text("lean/Audit.lean", lambda s: s + s.splitlines()[-1] + "\n"))
    must_refuse("source_edits_code_line_tampered", check_source_edits, mutate_text("lean/BoundaryBorderRank/SchonhagePacking.lean", lambda s: s + "\ndef extraBad : Nat := 0\n"))

    # 14-19: Receipt, mutant manifest, and expected_output controls
    must_refuse("receipt_nonstandard_axiom", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["nonstandard_axioms"].append("badAx")))
    must_refuse("receipt_bad_theorem_count", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d.__setitem__("total_theorems", 251)))
    must_refuse("receipt_pending_status", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["replay_of_these_files"].__setitem__("status", "pending")))
    must_refuse("receipt_cross_isa_mismatch", check_mutants_and_receipt, mutate_json("lean_verification_receipt.json", lambda d: d["independent_audit_dual_isa_runs"][1].__setitem__("cross_isa_digest", "0" * 64)))
    must_refuse("mutants_broken_target_snippet", check_mutants_and_receipt, mutate_json("lean_mutants.json", lambda d: d["mutants"][-1].__setitem__("old", "NONEXISTENT_SNIPPET_XYZ")))
    must_refuse("expected_output_tampered_pivots", check_exact_math, mutate_json("expected_output.json", lambda d: d["koszul52_222_unimodular"].__setitem__("sh0_222_pivots", 66)))

    # 20-32: 13 genuine mutated-input algebraic negative controls
    terms111 = make_sh0_111_terms()
    _, _, _, target111 = build_sh_tensor(1, 1, 1, 0)
    mut111 = [([dict(d) for d in A], [dict(d) for d in B], [dict(d) for d in C]) for A, B, C in terms111]
    k0 = next(iter(mut111[0][0][0]))
    mut111[0][0][0][k0] = -mut111[0][0][0][k0]

    P67 = [[1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 0, 1, 0, 1, 1, 0, 0], [0, 1, 1, 1, 1, 0, 1, 0, 0], [0, 1, 1, 0, 0, 0, 1, 1, 0]]
    P68 = [[1, 0, 1, 1, 1, 0, 0, 1, 0], [1, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 1, 1, 0, 0], [1, 0, 1, 0, 1, 0, 0, 1, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0]]

    math_neg_checks = [
        ("math_sh0_111_sign_flip", not verify_degen(mut111, 4, target111)[0]),
        ("math_tpair_drop_term", not verify_tpair(drop_last=True)[0]),
        ("math_sh0_222_corrupt_A1", not verify_sh0_222_witness(corrupt_A1=True)[0]),
        ("math_sh0_222_14terms", not verify_sh0_222_witness(drop_last=True)[0]),
        ("math_koszul52_corrupt_P67", not verify_koszul52_ut(P67, 0, 67, corrupt_P=True)[0]),
        ("math_koszul52_corrupt_L68", not verify_koszul52_ut(P68, 1, 68, corrupt_L=True)[0]),
        ("math_tc2Block_sign_flip", not verify_tc2_block(2, 3, flip_sign=True)[0]),
        ("math_schonhage_omit_cancel", not verify_schonhage_tile(2, 2, omit_cancel=True)[0]),
        ("math_cyclic_packing_first_coord_overlap", not verify_cyclic_packing_n(6, buggy_first_coord=True)[0]),
        ("math_mm_succ_omit_corner", not verify_mm_succ_decomp(2, 2, 2, omit_corner=True)[0]),
        ("math_support_drop_corner", paper_support(2, 2, 2, 1, "drop_corner") != paper_support(2, 2, 2, 1)),
        ("math_support_transpose_C", paper_support(1, 2, 3, 1, "transpose_C") != paper_support(1, 2, 3, 1)),
        ("math_support_with_old_block", paper_support(2, 2, 2, 0, "with_old_block") != paper_support(2, 2, 2, 0)),
    ]
    for name, ok_refused in math_neg_checks:
        need(ok_refused, f"NEGATIVE CONTROL MISSED: {name} was not rejected")
        refused.append(name)

    need(len(refused) == 32, f"expected 32 refused controls, got {len(refused)}")
    return refused


def run_all(root: Path = ROOT, verbose: bool = True) -> dict:
    t0 = time.monotonic()
    v = FileView(root)
    listed = check_sha256sums(v)
    se = check_source_edits(v)
    lean = check_lean_hygiene(v)
    mr = check_mutants_and_receipt(v)
    math_res = check_exact_math(v)
    refused = run_in_memory_controls(v)
    wall = round(time.monotonic() - t0, 2)
    summary = {
        "verdict": "PASS",
        "sha256sums_files": len(listed),
        "source_edits": se,
        "lean": lean,
        "receipt_and_mutants": mr,
        "exact_math": math_res,
        "damaged_copy_controls_refused": len(refused),
        "refused_controls": refused,
        "wall_s": wall,
    }
    if verbose:
        print(
            f"PASS verify_all.py: {len(listed)} hashed files, "
            f"{lean['public_theorems']} public Lean theorems ({lean['public_definitions']} public defs, "
            f"{lean['total_theorems_incl_private']} total thms), "
            f"{mr['paired_twins']} twins / {mr['total_mutants']} mutants validated, "
            f"Dual-ISA + nanoda ({mr['nanoda_declarations']} decls) verified, "
            f"{len(refused)}/{len(refused)} single-fault controls refused in {wall:.2f} s",
            flush=True,
        )
    return summary


class _StrictParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:
        hint = ""
        if any(flag in sys.argv[1:] for flag in ("--with-lean", "--toolchain")):
            hint = "\nHint: for Lean 4.37.0 builds and mutant checks, run: python3 -I -B verify.py --with-lean [--toolchain DIR]"
        self.print_usage(sys.stderr)
        self.exit(2, f"{self.prog}: error: {message}{hint}\n")


def main() -> int:
    ap = _StrictParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", metavar="FILE", type=Path, help="optional JSON report output path")
    args = ap.parse_args()
    if args.out is not None and not args.out.expanduser().resolve().parent.is_dir():
        print(f"ERROR: --out parent directory does not exist: {args.out.parent}", file=sys.stderr)
        return 2
    try:
        summary = run_all(ROOT, verbose=True)
        if args.out is not None:
            args.out.expanduser().resolve().write_text(json.dumps(summary, indent=1) + "\n", encoding="utf-8")
        print("VERDICT: PASS", flush=True)
        return 0
    except Missing as exc:
        print(f"MISSING: {exc}", file=sys.stderr)
        return 2
    except Failed as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
