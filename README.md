# Algebraic Border Rank of the One-Layer Boundary Shell of Matrix Multiplication: Exact Thin Families, Cornered Strict Separation, and Asymptotic Halving

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205), Independent Researcher)
**Version:** 1.0.0 (December 29, 2026) | **License:** Apache-2.0
**Version DOI:** [10.5281/zenodo.25769232](https://doi.org/10.5281/zenodo.25769232) | **Concept DOI:** [10.5281/zenodo.25769231](https://doi.org/10.5281/zenodo.25769231)
**Repository:** [https://github.com/Keven-Crick/matrix-multiplication-boundary-border-rank](https://github.com/Keven-Crick/matrix-multiplication-boundary-border-rank)

This repository archives the camera-ready manuscript (`latex/main.tex`, `latex/references.bib`, `latex/main.pdf`, 27 pages, 39 references in exact 1:1 BibTeX parity, 3 inline vector TikZ/PGFPlots figures, zero embedded rasters, zero Type-3 fonts) and the complete zero-dependency offline reproducibility suite (`repro/`: 24 hashed files plus `repro/SHA256SUMS`, zero external Lean dependencies, zero precompiled `.olean` binaries, and zero `.github/workflows/` CI files).

## Contribution Classification, Prior Art, and Compounding Leverage

Following a four-category contribution taxonomy (*Original Discovery*, *Rediscovery + Extension*, *Formalization*, *Independent Verification*), with a dated public literature check on 2026-12-29 UTC across arXiv, Crossref, GitHub, and Zenodo (paywalled venues and unindexed manuscripts are not exhaustively audited, so global priority beyond the inspected public record is not claimed):

| Result Cluster | Contribution Badge(s) | Scope, Key Prior Art, and Explicit Boundaries |
|---|---|---|
| Exact thin-family `R_bar_F(Sh_0(1,1,c)) = floor((5c+6)/2)` (+ cyclic), odd `R_bar_F(Sh_1(1,1,2k+1)) = 5k+6`, and sharp even bracket `[5k+3, 5k+4]` | **Original Discovery**, **Formalization** | Partially answers the open border-rank question in Fan and Wang ([arXiv:2612.09548v1](https://arxiv.org/abs/2612.09548v1), Section 7, "Consequences and scope", paragraph "Specialization"). Historical precedents at `c = 1`: `Sh_0(1,1,1) = 5` in Bini, Capovani, Romani, and Lotti (1979) and `R_bar_C(Sh_1(1,1,1)) >= 6` implied by Landsberg (2006) (`R_bar_C(M_2) = 7`). Our Koszul `(3, 1)` proof and degree-1 `T_pair` recursion hold over every field `F` including `GF(2)`. Linear separation on `Sh_0(1,1,c)` is `gap = ceil(c / 2)`. Even gap `[5k+3, 5k+4]` stays open. |
| Cornered cubic strict separation `R_bar_F(Sh_1(n,n,n)) < 3n^2 + 2n + 1` for all `n >= 2`, including `Sh_1(2,2,2) <= 16 < 17` and `Sh_1(3,3,3) <= 32 < 34` | **Original Discovery**, **Formalization** | Fan and Wang Section 7 established strict separation only for cornerless `Sh_0(a,b,c)` (`a,b,c >= 2`), leaving `Sh_1` untouched. Exact-rank comparison values `R_F(Sh_lam)` are imported from Fan and Wang Theorem 1.1 (paper-level, outside the Lean kernel). Within this package, `Sh_0(3,3,3) <= 31` and `Sh_1(3,3,3) <= 32` are established (no `<= 31` bound for `Sh_1(3,3,3)` is formalized here; subsequent follow-up work by the author sharpens both `3 x 3 x 3` shells uniformly to `<= 30` over every field, while exact `3 x 3 x 3` border ranks remain open). |
| Cyclic 3-family Schönhage packing (`packB`) and asymptotic `(3/2) n^2` halving `2r <= 3n^2 + 18n floor(sqrt(n)) + 18n + 2`, plus pure degree-1 `(9/4) n^2 + 3n` at `n = 4q` | **Original Discovery**, **Rediscovery + Extension**, **Formalization** | Lifts Schönhage's (1981) partial-MM tile (`doi:10.1137/0210032`) to a denominator-free `{-1, 0, 1}` degree-2 `Z[t]` degeneration valid over every field, and packs `3 * packB(n)` disjoint tiles cyclically via second-coordinate face separation (`< s` vs. `>= s`). Halves the `3n^2 + O(n)` leading constant on unit-step increments; does not alter the asymptotic matrix-multiplication exponent `omega`. |
| Universal `Sh_0(a,b,c) <= ab + bc + ca + a + b + c - min(a,b,c)` improving Fan-Wang Section 7 `h` by 1 (`min >= 2`) and extending to `min = 1`; `Sh_0(2,2,2) <= 15` (vs. `h = 17`) and `Sh_0(3,3,3) <= 31` (vs. `h = 34`) | **Rediscovery + Extension**, **Formalization** | Explicitly builds on Fan and Wang Section 7's `R_bar(Sh_0(a,b,c)) <= h = ab + bc + ca + 1 + max(a+b, b+c, c+a)` (`a,b,c >= 2`, valid over every field via integral `t, t^{-1}` rescaling). Monomial count is denoted `M_lam(a,b,c) = ab + bc + ca + a + b + c + lam` to avoid colliding with `h`. Fan and Wang's companion repo (`Surd-AI-Research/matrix-multiplication-boundary-rank` at `acf91920`) contains 44 Lean 4.30.0 + Mathlib modules for a rank-22 `3 x 3` companion study and does not formalize shell border rank. |
| Characteristic-free Koszul `(3, 1)` (`5c + 5 + lam <= 2r`) and `Z`-unimodular Koszul `(5, 2)` lower bounds (`67`/`68` unit pivots giving `R_bar_F(Sh_lam(2,2,2)) >= 12`), plus random-projection rank probes | **Rediscovery + Extension**, **Formalization**, **Independent Verification** | Specializes Strassen (1983, `doi:10.1016/0024-3795(83)80041-X`) and Landsberg-Ottaviani (2013, `doi:10.1007/s10231-011-0238-6`; 2015, `doi:10.4086/toc.2015.v011a011`) over `F[[t]]` without division (valid in characteristics 2 and 3); shell support fits Vrana ([arXiv:2408.15728v1](https://arxiv.org/abs/2408.15728v1)). Fixed-projection ranks over `GF(2), GF(3), GF(5), Q` (`verify_all.py`) and exploratory random `GF(10007)` audit probes (outside `verify_all.py`: `12` probes for `K_{3,1}` at `c <= 6`, best observed rank `5c + 5 + lam`; `16` probes for `K_{5,2}` at `(2,2,2)`, best observed ranks `67`/`68`) match our certified lower bounds `5k + 3` and `12` (below the `90 x 90` dimension cap `15`) and point to beyond-weak border apolarity (Tomasz Mańdziuk, [arXiv:2609.12121v1](https://arxiv.org/abs/2609.12121v1)) for the open gaps. |

- **Compounding Leverage:** (1) `Field`, `FPS`, and `BorderOps` form a standalone zero-dependency pure-`Init` Lean 4 algebraic border-rank library over arbitrary fields including characteristic 2; (2) `KoszulLB` and `koszul52_lb_of_ut_cert` provide a reusable characteristic-free Koszul `(3, 1)` / `(5, 2)` flattening engine with division-free `Z`-unimodular elimination; (3) `SchonhageTile` provides an abstract `{-1, 0, 1}` degree-2 Schönhage partial-MM tile reusable across structured bilinear tensors; and (4) second-coordinate face separation (`< s` vs. `>= s`) yields a general cyclic-packing template for symmetric 3-face shells.

## Headline Formally Verified Results (Every Field `F`, Including `GF(2)`)

All Lean theorems formalize **algebraic (formal-power-series) border rank** `HasBorderRankGen` over an arbitrary commutative field `F` (`Field (F : Type)` at Lean universe level 0). Over `C` and any algebraically closed field, algebraic border rank coincides with Zariski-closure border rank (cited from Bürgisser-Clausen-Shokrollahi 1997 and Landsberg 2012, outside Lean). Exact-rank comparisons `R` and Section 7 bounds `h` are imported from Fan and Wang (`arXiv:2612.09548v1`, Theorem 1.1 and Section 7) at paper level.

| Case / Family | Kernel-Checked Bound (`BoundaryBorderRank.*`) | Fan-Wang Exact `R` / Sec. 7 `h` | Status / Gap |
|---|---|---|---|
| `Sh_0(1, 1, c)` (`c >= 1`, + cyclic) | Exact `floor((5c + 6) / 2)` (`sh0_11c_exact_border_rank`) | `R = 3c + 3` | **Exact** (`gap = ceil(c / 2)`) |
| `Sh_1(1, 1, 2k+1)` (`k >= 0`) | Exact `5k + 6` (`sh1_11_odd_exact_border_rank`) | `R = 6k + 6` | **Exact** (`gap = k`; `Sh_1(1,1,1) = 6`) |
| `Sh_1(1, 1, 2k)` (`k >= 1`) | `[5k + 3, 5k + 4]` (`sh1_11_even_bracket`) | `R = 6k + 3` | Open 1-unit gap (certified `K_{3,1}` LB `5k + 3`; best observed rank `10k + 6` across `12` random `GF(10007)` probes for `c <= 6`) |
| `Sh_0(a, b, c)` (`a,b,c >= 1`) | `<= ab + bc + ca + a + b + c - min(a,b,c)` (`sh0_universal_beat_all_abc`) | `h - 1` (`min >= 2`), `R - 1` (`min = 1`) | Universal 1-unit beat over Sec. 7 `h` |
| `Sh_0(2, 2, 2)` | `[12, 15]` (`sh0_222_bracket`) | `R = 18`, Sec. 7 `h = 17` | Open in `{12..15}`; certified `K_{5,2}` LB `12` (`67` pivots; best observed rank `67` across `16` random `GF(10007)` probes) |
| `Sh_1(2, 2, 2)` | `[12, 16]` (`sh1_222_strict_separation`) | `R = 17` | **New strict separation** (`<= 16 < 17`); certified `K_{5,2}` LB `12` (`68` pivots; best observed rank `68` across `16` random `GF(10007)` probes) |
| `Sh_0(3, 3, 3)` | `<= 31` (`sh0_333_border_rank_le_31`) | `R = 35`, Sec. 7 `h = 34` | Upper bound in this package (mode flattening `>= 16`; follow-up reaches `<= 30`) |
| `Sh_1(3, 3, 3)` | `<= 32` (`sh1_333_border_rank_le_32`) | `R = 34` | **New strict separation** (`<= 32 < 34`; `<= 31` not in this package; follow-up reaches `<= 30`) |
| `Sh_0(4q, 4q, 4q)` | `<= 36q^2 + 12q = (9/4) n^2 + 3n` (`sh0_4q_degree1_bound`) | `R = 48q^2 + 8q + 2` (`q >= 1`) | Pure degree-1 `{-1, 0, 1}` cyclic partition |
| `Sh_1(n, n, n)` (`n >= 2`) | `< 3n^2 + 2n + 1` (`sh1_cube_strict_separation_all_n`) | `R = 3n^2 + 2n + 1` | **Strict separation for all `n >= 2`** |
| `Sh_1(n, n, n)` (`n >= 1`) | `2r <= 3n^2 + 18n floor(sqrt(n)) + 18n + 2` (`sh1_cube_asymptotic_halving`) | `R, h ~ 3n^2` | **Asymptotic `(3/2) n^2` halving** (`c_* in [1, 3/2]`) |
| `<n+1, n+1, n+1>` step | `R_bar(<n+1>) <= R_bar(<n>) + r_1` (`mm_succ_asymptotic_halving`) | exact step `3n^2 + 2n + 1` | Unit-step increment halving (does not change `omega`) |

## Pure-`Init` Lean 4.37.0 Verification and Provenance

- **Zero-dependency library (`repro/lean/`):** Pins `leanprover/lean4:v4.37.0` with `"packages": []` in `lake-manifest.json` (`12` Lean files, `9,557` lines): **`252` public audited theorems** (all `252` checked by `#print axioms` in `Audit.lean`), **`85` public definitions**, and **`81` private lemmas** (`333` theorems total), zero Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`, zero `decide` tactic, zero `unsafe`/`partial`, and standard axioms `{propext, Classical.choice, Quot.sound}` only.
- **Stage 1 — Pre-comment-scrub Dual-ISA (`x86_64` and `aarch64`) settlement:** Two independent Dual-ISA runs on the frozen reference archive (`a0c42dc1...`) produced byte-identical cross-ISA digests: the author suite (`91697c66...`, `leanchecker -v --fresh Audit`) and an independent hostile audit (`79a5fc21...`, `1,942`-constant metaprogram with `0` flagged constants, `leanchecker --fresh`, `39` statement pins, and the independent Rust kernel **`nanoda`** verifying all **`4,455`** reachable declarations with `0` type errors on both `x86_64` and `aarch64`).
- **Stage 2 — Post-comment-scrub `x86_64`-only equivalence and offline replay (`repro/source_edits.json`):** Exactly `0` lines of Lean code were altered (`edited_lean_code_lines = 0`; strictly `11` comment-only lines across `10` files). On **`x86_64` only**, `leanexport` confirmed `100%` byte-identical compiled declarations before and after the comment edits (`58,674,168` bytes, `1,162,605` lines, SHA-256 `fcd6f8dc...`), post-scrub `nanoda` re-verified all `4,455` declarations with `0` errors (`x86_64` only), and offline `verify.py --with-lean` replayed the released `0555`/`0444` tree from `/` in `716.5 s` (`x86_64` only, digest `ae40068f...`, `16/16` paired twins, `22/22` mutants, `32/32` controls).

## Repository Layout

- `latex/main.tex`, `latex/references.bib`, `latex/main.pdf` - Camera-ready 27-page manuscript (`39/39` exact 1:1 BibTeX parity, 3 inline vector TikZ/PGFPlots figures).
- `repro/` - Standalone read-only offline verification directory (`24` hashed files + `repro/SHA256SUMS`), containing `lean/` (`BoundaryBorderRank`, `15` files), `lean_mutants.json` (`16` paired twins + `22` mutants), `lean_verification_receipt.json`, `source_edits.json`, `expected_output.json`, `verify_all.py`, `verify.py`, `ATTRIBUTION.md`, `README.md`, and `LICENSE`.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `README.md`, `SHA256SUMS` - Release metadata, Apache-2.0 license, and root SHA-256 manifest covering every file including `repro/SHA256SUMS`.

## Quick Verification Commands

All commands require Python `3.11+` (standard library only), are strictly read-only safe (compatible with `0555`/`0444` trees invoked from `/`), and write no `__pycache__` or residual temporary files:

```bash
# 1. Verify root and repro SHA-256 manifests
sha256sum -c --strict SHA256SUMS
(cd repro && sha256sum -c --strict SHA256SUMS)

# 2. Fast pure-stdlib offline verification (< 10 s, 32/32 fault controls, no Lean required)
python3 -I -B repro/verify_all.py

# 3. Full offline Lean 4.37.0 replay (build --wfail, 252/252 axioms, --fresh leanchecker, 16 twins + 22 mutants)
python3 -I -B repro/verify.py --with-lean

# 4. Full replay with an explicit Lean 4.37.0 release or elan shim directory
python3 -I -B repro/verify.py --with-lean --toolchain /path/to/lean-4.37.0 --out /tmp/repro_summary.json
```

### Exit-Code Contract

- `0` - All checks passed (`VERDICT: PASS`).
- `1` - Integrity mismatch, malformed manifest/JSON, unhashed stray file, Lean hygiene failure, mathematical mismatch, or mutant check failure.
- `2` - Missing required file listed in `SHA256SUMS` (damaged copy, including missing `verify_all.py` or `lean-toolchain`), missing or invalid `--toolchain` / Lean `4.37.0` binaries, missing `--out` parent directory, or unrecognized CLI flag.

## License

Apache License, Version 2.0 (`LICENSE`). See `repro/ATTRIBUTION.md` for full prior-art attributions and companion release DOIs. No GitHub Actions workflows are included.
