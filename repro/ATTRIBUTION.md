# Attribution, Prior Art, and License Disclosures

Copyright (c) 2026 Keven Crick. All code, Lean 4 proof modules, verification scripts, and documentation in this repository are released under the **Apache License, Version 2.0** (`LICENSE`). No third-party code or Lean dependencies (`lake-manifest.json` has `"packages": []`) are bundled in this repository. Complete bibliographic metadata for all `39` cited references appears in `../latex/references.bib`.

## Primary Problem Source and Direct Contemporary Prior Art

1. **Shuyang Fan and Ze Wang (2026), *Exact Rank of the One-Layer Boundary of Matrix Multiplication*, `arXiv:2612.09548v1` (6 Dec 2026):**
   - Defines the one-layer matrix-multiplication boundary shell `Sh_lam(a, b, c) = H(a, b, c) + K_lam(a, b, c)` (equations (1)-(2)) and its unit-step identity `<a+1, b+1, c+1> = <a, b, c>^{embed} + Sh_1(a, b, c)`.
   - Theorem 1.1 determines the exact tensor rank over every field `F`:
     `R_F(Sh_lam(a, b, c)) = ab + bc + ca + 1 + max(a+b, b+c, c+a) + 1_{lam = 0 and min(a,b,c) >= 2}`.
   - **Section 7 ("Consequences and scope", paragraph "Specialization")** proves the first rank-vs.-border-rank strict separation for the cornerless shell: for `a, b, c >= 2`, `R_bar(Sh_0(a, b, c)) <= h = ab + bc + ca + 1 + max(a+b, b+c, c+a)` via integral `t, t^{-1}` rescaling (hence holding for algebraic border rank over every field `F`, not only over an algebraic closure), and explicitly leaves the exact border rank open.
   - **Associated repository:** `Surd-AI-Research/matrix-multiplication-boundary-rank` (commit `acf91920fb40f89cdc4b73ea0c718d37f53e94fd`, 30 Nov 2026), which includes full-square multiplication counts, exponent thresholds, manuscript source (`paper/main.tex`, Section 7 specialization), and 44 Lean 4.30.0 + Mathlib modules for a rank-22 `3 x 3` companion study (including `SymmetricTwoKoszul.lean`); it does not formalize border rank of the boundary shell.
   - All strict-separation comparisons in this work import Fan and Wang's exact tensor rank `R_F(Sh_lam(a, b, c))` from Theorem 1.1 (proved on paper, outside the Lean kernel).

2. **Tomasz Mańdziuk (2026), *Border rank lower bounds beyond weak border apolarity*, `arXiv:2609.12121v1` (10 Sep 2026):**
   - Sole author. Develops border apolarity methods beyond weak border apolarity (including a Schönhage triple sum `<1, u, 2v> + <v, 2, u> + <2u, v, 1>` at `(u, v) = (1, 2)` of border rank 12). Directly relevant to closing the open lower-bound gaps for even cornered thin shells `Sh_1(1, 1, 2k)` and `(2, 2, 2)`.

3. **Péter Vrana (2024), *Partial and weighted matrix multiplication*, `arXiv:2408.15728v1` (28 Aug 2024):**
   - Reduces weighted matrix multiplication to powers of partial matrix multiplication via the support-rank exponent; the one-layer boundary shell support is an instance of Vrana's partial matrix multiplication definition.

## Classical Algebraic-Complexity and Formal-Verification Lineage

4. **D. Bini, M. Capovani, F. Romani, and G. Lotti (1979), *O(n^{2.7799}) complexity for n x n approximate matrix multiplication*, Information Processing Letters 8(5):234-235 (`doi:10.1016/0020-0190(79)90113-3`):**
   - Classical 6-monomial restriction of `2 x 2` matrix multiplication with border rank 5 (historical precedent for `Sh_0(1, 1, 1)`).

5. **A. Schönhage (1981), *Partial and Total Matrix Multiplication*, SIAM Journal on Computing 10(3):434-455 (`doi:10.1137/0210032`):**
   - Originates the partial matrix multiplication direct-sum degeneration `<e_1 + 1, 1, h_1 + 1> + <1, e_1 h_1, 1>` of border rank `(e_1 + 1)(h_1 + 1) + 1`. This package formalizes a denominator-free `{-1, 0, 1}` degree-2 `Z[t]` realization (`schonhage_abstract`) valid over every field including `GF(2)`, and packs `3 * packB(n)` disjoint copies cyclically across all three faces of `Sh_0(n, n, n)` via second-coordinate separation.

6. **V. Strassen (1983), *Rank and optimal computation of generic tensors*, Linear Algebra and its Applications 52-53:645-685 (`doi:10.1016/0024-3795(83)80041-X`):**
   - Originates Strassen's equations (the Koszul `(3, 1)` flattening).

7. **J. M. Landsberg (2006), *The border rank of the multiplication of 2 x 2 matrices is seven*, Journal of the American Mathematical Society 19(2):447-459 (`doi:10.1090/S0894-0347-05-00506-0`):**
   - Proves `R_bar_C(M_2) = 7`, which over `C` already implies `R_bar_C(Sh_1(1, 1, 1)) >= 6` via `<2, 2, 2> = <1, 1, 1> + Sh_1(1, 1, 1)` (cf. Fan and Wang, Appendix B). Our Koszul `(3, 1)` proof establishes `R_bar_F(Sh_1(1, 1, 1)) = 6` over every field `F` including `GF(2)`.

8. **J. M. Landsberg and G. Ottaviani (2013), *Equations for secant varieties of Veronese and other varieties*, Annali di Matematica Pura ed Applicata 192(4):569-606 (`doi:10.1007/s10231-011-0238-6`); and *New Lower Bounds for the Border Rank of Matrix Multiplication*, Theory of Computing 11(11):285-298 (2015, `doi:10.4086/toc.2015.v011a011`):**
   - Originate generalized Koszul `(2p + 1, p)` Young-flattening border-rank lower bounds and apply them to matrix multiplication. This package formalizes characteristic-free `(3, 1)` and `(5, 2)` flattenings over `F[[t]]` paired with a division-free `Z`-unimodular triangular elimination verifier.

9. **P. Bürgisser, M. Clausen, and M. A. Shokrollahi (1997), *Algebraic Complexity Theory*, Springer (`doi:10.1007/978-3-662-03338-8`); and J. M. Landsberg (2012), *Tensors: Geometry and Applications*, AMS (`doi:10.1090/gsm/128`):**
   - Standard references for algebraic (formal-power-series) border rank and its equivalence with Zariski-closure border rank over algebraically closed fields.

10. **L. de Moura and S. Ullrich (2021), *The Lean 4 Theorem Prover and Programming Language*, CADE-28, LNCS 12699:625-635 (`doi:10.1007/978-3-030-79876-5_37`):**
    - Lean 4 theorem prover and kernel (`leanprover/lean4:v4.37.0`) used for formalization, together with the independent Rust typechecker `nanoda`.

## Companion Pure-Init Lean 4 Tensor-Rank Releases

- Keven Crick (2026), *Exact Border Rank of the Exterior Product Tensor wedge_n Over Every Field of Characteristic Not 2: ceil(n^2/2), Characteristic-2 Koszul Kernel, and Linear Rank Separation*, Zenodo v1.0.1 (`doi:10.5281/zenodo.25737912`, Concept DOI `doi:10.5281/zenodo.25728689`).
- Keven Crick (2026), *Exact Characteristic-2 Border Rank of the Exterior Product Tensor wedge_n and the All-Characteristic Rank Dichotomy of Alternating and Hollow Symmetric Tensors*, Zenodo v1.0.1 (`doi:10.5281/zenodo.25737918`, Concept DOI `doi:10.5281/zenodo.25733615`).
- Keven Crick (2026), *Exact General-Product Complexity g(4, 2) = 10 for Recursive Block-Gram Multiplication in Lean 4*, Zenodo v1.0.0 (`doi:10.5281/zenodo.25416093`, Concept DOI `doi:10.5281/zenodo.25416092`).
