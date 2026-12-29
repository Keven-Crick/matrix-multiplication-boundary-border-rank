# Algebraic Border Rank of the One-Layer Boundary Shell of Matrix Multiplication

Version `1.0.0` (2026-12-29, Apache-2.0, Copyright 2026 Keven Crick). Version DOI: `10.5281/zenodo.25769232` | Concept DOI: `10.5281/zenodo.25769231`.

Reproducibility repository for **matrix-multiplication-boundary-border-rank**. Contains a zero-dependency pure-`Init` Lean `4.37.0` proof package (`lean/`, `BoundaryBorderRank`, `252` public theorems and `85` public definitions across `10` library modules plus root and `Audit.lean`), localized paired-twin and source-mutant suites (`lean_mutants.json`), complete Dual-ISA / dual-kernel (`leanchecker --fresh` and Rust `nanoda`) verification receipts (`lean_verification_receipt.json`), exact provenance (`source_edits.json`), and read-only offline verifiers (`verify_all.py` and `verify.py`).

## Contribution Classification and Compounding Leverage

Following a four-category contribution classification (*Original Discovery*, *Formalization*, *Independent Verification*, *Rediscovery + Extension*), with a dated public literature check on 2026-12-29 (arXiv, Crossref, GitHub, Zenodo; paywalled venues not exhaustively audited):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Exact thin-family border rank `R_bar_F(Sh_0(1,1,c)) = floor((5c+6)/2)` (+ cyclic) and odd `R_bar_F(Sh_1(1,1,2k+1)) = 5k+6`; sharp even bracket `[5k+3, 5k+4]` | **Original Discovery**, **Formalization** | Partially answers the open border-rank question in Fan and Wang (`arXiv:2612.09548v1`, Section 7, "Consequences and scope", paragraph "Specialization"). Note `Sh_0(1,1,1) = 5` has classical precedent in Bini, Capovani, Romani, and Lotti (1979) and `Sh_1(1,1,1) >= 6` over `C` follows from Landsberg (2006); our Koszul `(3, 1)` proof and degree-1 `T_pair` recursion hold over every field `F` including `GF(2)`. Even cornered gap `[5k+3, 5k+4]` remains open. |
| Cornered cubic strict separation `R_bar_F(Sh_1(n,n,n)) < 3n^2 + 2n + 1` for all `n >= 2` (`Sh_1(2,2,2) <= 16 < 17`, `Sh_1(3,3,3) <= 32 < 34`, all `n >= 4`) | **Original Discovery**, **Formalization** | Fan and Wang Section 7 established strict separation only for cornerless `Sh_0(a,b,c)` (`a,b,c >= 2`); the cornered shell `Sh_1` was left untouched. Exact-rank comparison values `R_F(Sh_lam)` are imported from Fan and Wang Theorem 1.1 (proved on paper, outside Lean). |
| Cyclic 3-family Schönhage packing (`packB`) and asymptotic `(3/2) n^2` halving `2r <= 3n^2 + 18n floor(sqrt(n)) + 18n + 2` (plus pure degree-1 `(9/4) n^2 + 3n` at `n = 4q`) | **Original Discovery**, **Rediscovery + Extension**, **Formalization** | Realizes Schönhage's (1981) partial-MM tile via a denominator-free `{-1, 0, 1}` degree-2 `Z[t]` degeneration valid over every field, and packs `3 * packB(n)` disjoint tiles cyclically using second-coordinate separation (`< s` vs. `>= s`). Halves the `3n^2 + O(n)` exact-rank and Fan-Wang Section 7 leading constant on unit-step increments; does not alter the asymptotic matrix-multiplication exponent `omega`. |
| Universal `Sh_0(a,b,c) <= ab+bc+ca+a+b+c-min(a,b,c)` improving Fan-Wang Section 7 by 1 (`min >= 2`) and extending to `min = 1`; improved small cubes `Sh_0(2,2,2) <= 15` (vs. `h = 17`) and `Sh_0(3,3,3) <= 31` (vs. `h = 34`) | **Rediscovery + Extension**, **Formalization** | Explicitly builds on Fan and Wang Section 7's `R_bar(Sh_0(a,b,c)) <= h = ab+bc+ca+1+max(a+b,b+c,c+a)` (`a,b,c >= 2`, valid over every field via integral `t, t^{-1}` scaling). Monomial count is denoted `M_lam(a,b,c) = ab+bc+ca+a+b+c+lam` to avoid colliding with Fan and Wang's `h`. |
| Characteristic-free Koszul `(3, 1)` (`5c+5+lam <= 2r`) and `Z`-unimodular Koszul `(5, 2)` lower bounds (`67`/`68` unit pivots giving `R_bar_F(Sh_lam(2,2,2)) >= 12`), plus random-projection rank probes | **Rediscovery + Extension**, **Formalization**, **Independent Verification** | Specializes Strassen (1983) and Landsberg-Ottaviani (2013, 2015) over `F[[t]]` without division (valid in characteristic 2 and 3). Exact fixed-projection ranks over `GF(2), GF(3), GF(5), Q` (`verify_all.py`) and exploratory random `GF(10007)` audit probes (run during the independent audit, outside `verify_all.py`: `12` projections for `K_{3,1}` at `c <= 6` and `16` projections for `K_{5,2}` at `(2,2,2)`) observe best ranks `5c+5+lam` and `67`/`68`, matching the certified lower bounds `5k+3` and `12` (below the `90 x 90` dimension cap `15`) and pointing to beyond-weak border apolarity (Mańdziuk, `arXiv:2609.12121v1`) for open gaps. |

**Compounding leverage:** (1) `Field`, `FPS`, and `BorderOps` form a standalone, zero-dependency pure-`Init` Lean 4 algebraic border-rank library over arbitrary fields including characteristic 2; (2) `KoszulLB` and `koszul52_lb_of_ut_cert` provide a reusable characteristic-free Koszul `(3, 1)` / `(5, 2)` flattening engine with division-free `Z`-unimodular elimination verification; (3) `SchonhageTile` provides an abstract `{-1, 0, 1}` degree-2 Schönhage partial-MM tile reusable across structured bilinear tensors; and (4) second-coordinate face separation (`< s` vs. `>= s`) yields a general cyclic-packing template for symmetric 3-face shells.

## Headline Formally Verified Results (Every Field `F`, Including `GF(2)`)

All Lean theorems formalize **algebraic (formal-power-series) border rank** `HasBorderRankGen` over an arbitrary field `F` (`BoundaryBorderRank/FPS.lean`). Over `C` (and any algebraically closed field), algebraic border rank coincides with Zariski-closure border rank. Exact-rank values `R` below are imported from Fan and Wang (`arXiv:2612.09548v1`, Theorem 1.1) and their Section 7 cornerless upper bound is `h = ab + bc + ca + 1 + max(a+b, b+c, c+a)`.

| Case / Family | Kernel-Checked Bound (`BoundaryBorderRank.*`) | Fan-Wang Exact `R` / Sec. 7 `h` | Status / Gap |
|---|---|---|---|
| `Sh_0(1, 1, c)` (`c >= 1`, + cyclic) | Exact `floor((5c + 6) / 2)` (`sh0_11c_exact_border_rank`) | `R = 3c + 3` | **Exact** (`gap = ceil(c / 2)`) |
| `Sh_1(1, 1, 2k+1)` (`k >= 0`) | Exact `5k + 6` (`sh1_11_odd_exact_border_rank`) | `R = 6k + 6` | **Exact** (`gap = k`; `Sh_1(1,1,1) = 6`) |
| `Sh_1(1, 1, 2k)` (`k >= 1`) | `[5k + 3, 5k + 4]` (`sh1_11_even_bracket`) | `R = 6k + 3` | Open 1-unit gap (certified `K_{3,1}` LB `5k + 3`; best observed rank `10k + 6` across `12` random `GF(10007)` probes for `c <= 6`) |
| `Sh_0(a, b, c)` (`a,b,c >= 1`) | `<= ab + bc + ca + a + b + c - min(a,b,c)` (`sh0_universal_beat_all_abc`) | `h - 1` (`min >= 2`), `R - 1` (`min = 1`) | Universal 1-unit beat over Sec. 7 `h` |
| `Sh_0(2, 2, 2)` | `[12, 15]` (`sh0_222_bracket`) | `R = 18`, Sec. 7 `h = 17` | Open in `{12..15}` (certified `K_{5,2}` LB `12` via `67` unimodular pivots; best observed rank `67` across `16` random `GF(10007)` probes) |
| `Sh_1(2, 2, 2)` | `[12, 16]` (`sh1_222_strict_separation`) | `R = 17` | **New strict separation** (`<= 16 < 17`); certified `K_{5,2}` LB `12` via `68` unimodular pivots (best observed rank `68` across `16` random `GF(10007)` probes) |
| `Sh_0(3, 3, 3)` | `<= 31` (`sh0_333_border_rank_le_31`) | `R = 35`, Sec. 7 `h = 34` | Upper bound in this package (mode flattening gives `>= 16`; follow-up sharpens to `<= 30`) |
| `Sh_1(3, 3, 3)` | `<= 32` (`sh1_333_border_rank_le_32`) | `R = 34` | **New strict separation** (`<= 32 < 34`; `<= 31` not established in this package; follow-up sharpens to `<= 30`) |
| `Sh_0(4q, 4q, 4q)` | `<= 36q^2 + 12q = (9/4) n^2 + 3n` (`sh0_4q_degree1_bound`) | `R = 48q^2 + 8q + 2` (`q >= 1`) | Pure degree-1 `{-1, 0, 1}` cyclic partition |
| `Sh_1(n, n, n)` (`n >= 2`) | `< 3n^2 + 2n + 1` (`sh1_cube_strict_separation_all_n`) | `R = 3n^2 + 2n + 1` | **Strict separation for all `n >= 2`** |
| `Sh_1(n, n, n)` (`n >= 1`) | `2r <= 3n^2 + 18n floor(sqrt(n)) + 18n + 2` (`sh1_cube_asymptotic_halving`) | `R ~ 3n^2`, `h ~ 3n^2` | **Asymptotic `(3/2) n^2` halving** (`c_* in [1, 3/2]`) |
| `<n+1, n+1, n+1>` step | `R_bar(<n+1>) <= R_bar(<n>) + r_1` (`mm_succ_asymptotic_halving`) | exact step `3n^2 + 2n + 1` | Unit-step increment halving (does not change `omega`) |

## Lean 4.37.0 Verification and Provenance

- **Pure `Init` zero-dependency build:** `lean/lean-toolchain` pins `leanprover/lean4:v4.37.0`, `lean/lake-manifest.json` has `"packages": []`, zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `unsafe`, zero `partial`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.
- **Complete inventory:** `252` public theorems (`100%` audited in `lean/Audit.lean`) and `85` public definitions (`333` total theorems including `81` private lemmas) across `10` library modules (`Field`, `FPS`, `BorderOps`, `KoszulLB`, `ShellDef`, `ExactThinFamily`, `UniversalBeats`, `Witnesses`, `SchonhageTile`, `SchonhagePacking`), root `BoundaryBorderRank.lean`, and `Audit.lean`.
- **Pre-comment-scrub Dual-ISA and dual-kernel settlement:** Verified independently across both `x86_64` and `aarch64` on the frozen pre-scrub reference archive (`a0c42dc1...`) by both the author replay (`cross_isa_digest` `91697c66...`) and an independent hostile audit (`cross_isa_digest` `79a5fc21...`), including a `1,942`-constant environment metaprogram (`0` flagged constants, `19` standard compiler auxiliaries with `0` references), `leanchecker --fresh` (replaying `Init`), and the independent Rust kernel **`nanoda`** checking all **`4,455`** reachable declarations with `0` type errors on both architectures.
- **Post-comment-scrub `x86_64`-only equivalence and offline replay (`source_edits.json`):** Zero Lean code, definition, theorem statement, proof, import, or option lines were altered relative to the settled Dual-ISA archive (`edited_lean_code_lines = 0`). Only `11` comment lines across `10` files were updated for public release (removing pre-publication internal tags from `10` author header comments and correcting `SchonhagePacking.lean:12` from Section 6 to Section 7). On **`x86_64` only**, independent `leanexport` dumps before and after those `11` comment edits are `100%` byte-for-byte identical (`58,674,168` bytes, `1,162,605` lines, SHA-256 `fcd6f8dc...`), post-scrub `nanoda` re-verified all `4,455` declarations with `0` errors (`x86_64` only), and offline `verify.py --with-lean` replayed the released `0555`/`0444` tree from `/` in `716.5 s` (`x86_64` only, digest `ae40068f...`, `16/16` twins, `22/22` mutants, `32/32` controls).

## Repository Layout

- `lean/` - Pure-`Init` Lean `4.37.0` package (`BoundaryBorderRank`, `15` files).
- `lean_mutants.json` - `16` paired accepted-twin / refused-false-mutant tests (`M01`-`M10`, `K1`-`K6`) plus `6` deep source-module proof mutants (`M11`, `M12`, `S1`-`S4`) = `22` genuine fail-closed Lean mutants.
- `lean_verification_receipt.json` - Complete Dual-ISA, dual-kernel (`leanchecker --fresh` and Rust `nanoda`), `leanexport` equivalence, and local `verify.py --with-lean` receipt with full `252`-theorem axiom table.
- `expected_output.json` - Deterministic exact integer targets for all Python mathematical cross-checks.
- `source_edits.json` - Exact file-by-file and comment-line provenance with comment-stripped SHA-256 invariants.
- `verify_all.py` - Fast (`< 10 s`) Python `3.11+` stdlib-only, zero-float, read-only offline verifier (integrity, static Lean hygiene, comment-only provenance, independent zero-float algebraic cross-checks, and `32/32` in-memory single-fault damaged-copy and algebraic refusals).
- `verify.py` - Full read-only offline verifier adding live Lean `4.37.0` build (`lake --wfail build BoundaryBorderRank Audit`), `252/252` `#print axioms`, `lake env leanchecker -v --fresh Audit`, planted-false and corrupted-`.olean` refusals, and all `16` paired twins + `22` mutants.
- `ATTRIBUTION.md` - Complete prior-art citations, companion DOIs, and license disclosures.
- `LICENSE` - Apache License, Version 2.0.
- `SHA256SUMS` - SHA-256 checksum manifest for all files in this directory.

## Verification Commands

All commands require Python `3.11+` (standard library only), are strictly read-only safe (this directory may be `0555`/`0444` and commands may be run from `/`), and write no `__pycache__` or residual temporary files.

```bash
# 1. Fast pure-stdlib verification (< 10 s, no Lean toolchain required)
python3 -I -B verify_all.py

# 2. Full verification including Lean 4.37.0 build, --fresh leanchecker, and all 22 mutants
python3 -I -B verify.py --with-lean

# 3. Full verification with an explicit Lean 4.37.0 release or elan shim directory
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0

# 4. Write deterministic JSON summary of full Lean verification
python3 -I -B verify.py --with-lean --toolchain /path/to/lean-4.37.0 --out /tmp/repro_summary.json
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant check failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unknown CLI flag (for example passing `--with-lean` to `verify_all.py`, which directs users to `verify.py --with-lean`).

## License

Apache License, Version 2.0 (`LICENSE`). See `ATTRIBUTION.md` for prior-art citations and companion release DOIs. No GitHub Actions workflows are included.
