import BoundaryBorderRank.ExactThinFamily
import BoundaryBorderRank.Witnesses
import BoundaryBorderRank.SchonhageTile

/-!
# All-`n` Cyclic Schönhage Packing, Strict Separation (`n ≥ 2`), & Asymptotic `(3/2) n^2` Halving (`SchonhagePacking`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves the all-`n` characteristic-free theorems for `Sh_λ(n, n, n)` over EVERY field `F`
(including `GF2`), partially answering the open border-rank question in `arXiv:2612.09548v1` (Sec. 7):
1. **`sh0_cube_schonhage_packing`**: for ALL `n ≥ 4` and EVERY field `F`,
   `R_bar_F(Sh_0(n, n, n)) ≤ 3 * n^2 + 3 * n - 3 * packB n * (natSqrt n * natSqrt n - 1)`.
2. **`sh1_cube_strict_separation_all_n`**: for ALL `n ≥ 2` and EVERY field `F`,
   `∃ r, HasBorderRankGen (shTensor n n n 1) r ∧ r < 3 * n^2 + 2 * n + 1`.
3. **`sh1_cube_asymptotic_halving`**: for ALL `n ≥ 1` and EVERY field `F`,
   `∃ r, HasBorderRankGen (shTensor n n n 1) r ∧ 2 * r ≤ 3 * n^2 + 18 * n * natSqrt n + 18 * n + 2`.
4. **`mm_succ_asymptotic_halving`**: unit-step matrix-multiplication border-rank corollary.
-/

namespace BoundaryBorderRank

private theorem div_mul_add_lt {a b c : Nat} (hb : 0 < b) (hc : c < b) :
    (a * b + c) / b = a := by
  rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem mod_mul_add_lt {a b c : Nat} (hc : c < b) :
    (a * b + c) % b = c := by
  rw [Nat.mul_comm a b, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- Explicit tile count `b = min s (((n - s) / e) * (n / e))` for cyclic Schönhage packing of `Sh_0(n, n, n)`. -/
def packB (n : Nat) : Nat :=
  let m := natSqrt n
  let e := m + 1
  let s := if n < 2 * e then 1 else n / 2
  min s (((n - s) / e) * (n / e))

private theorem pack_params_valid {n : Nat} (hn : 4 ≤ n) :
    2 ≤ natSqrt n ∧
    natSqrt n * natSqrt n ≤ n ∧
    natSqrt n + 1 ≤ n ∧
    (if n < 2 * (natSqrt n + 1) then 1 else n / 2) ≤ n ∧
    1 ≤ (n - (if n < 2 * (natSqrt n + 1) then 1 else n / 2)) / (natSqrt n + 1) ∧
    1 ≤ n / (natSqrt n + 1) ∧
    1 ≤ packB n ∧
    packB n ≤ (if n < 2 * (natSqrt n + 1) then 1 else n / 2) ∧
    packB n ≤ ((n - (if n < 2 * (natSqrt n + 1) then 1 else n / 2)) / (natSqrt n + 1)) * (n / (natSqrt n + 1)) ∧
    (if n < 2 * (natSqrt n + 1) then 1 else n / 2) +
      ((n - (if n < 2 * (natSqrt n + 1) then 1 else n / 2)) / (natSqrt n + 1)) * (natSqrt n + 1) ≤ n ∧
    (n / (natSqrt n + 1)) * (natSqrt n + 1) ≤ n := by
  let m := natSqrt n
  let e := m + 1
  let s := if n < 2 * e then 1 else n / 2
  let q1 := (n - s) / e
  let q2 := n / e
  have hm2 : 2 ≤ m := natSqrt_ge_two hn
  have hmsq : m * m ≤ n := natSqrt_sq_le n
  have he_le : e ≤ n := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
    dsimp only [e]; omega
  have hs_le : s ≤ n := by dsimp only [s]; split <;> omega
  have he_pos : 0 < e := by dsimp only [e]; omega
  have hq2 : 1 ≤ q2 := by
    dsimp only [q2]
    exact (Nat.le_div_iff_mul_le he_pos).mpr (by rw [Nat.one_mul]; exact he_le)
  have hns_ge_e : e ≤ n - s := by
    dsimp only [s]
    split
    · have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
      dsimp only [e]; omega
    · omega
  have hq1 : 1 ≤ q1 := by
    dsimp only [q1]
    exact (Nat.le_div_iff_mul_le he_pos).mpr (by rw [Nat.one_mul]; exact hns_ge_e)
  have hs_pos : 1 ≤ s := by dsimp only [s]; split <;> omega
  have hq1q2 : 1 ≤ q1 * q2 := Nat.mul_le_mul hq1 hq2
  have hb1 : 1 ≤ packB n := Nat.le_min.mpr ⟨hs_pos, hq1q2⟩
  have hq1e : q1 * e ≤ n - s := by
    dsimp only [q1]; rw [Nat.mul_comm]; exact Nat.mul_div_le (n - s) e
  have hsq1e : s + q1 * e ≤ n := by omega
  have hq2e : q2 * e ≤ n := by
    dsimp only [q2]; rw [Nat.mul_comm]; exact Nat.mul_div_le n e
  exact ⟨hm2, hmsq, he_le, hs_le, hq1, hq2, hb1, Nat.min_le_left _ _, Nat.min_le_right _ _, hsq1e, hq2e⟩

section SchonhagePackingSection

variable {F : Type} [Field F]

/-- **Main Packing Theorem (`sh0_cube_schonhage_packing`):**
For ALL `n ≥ 4` and EVERY field `F` (including `GF2`),
`R_bar_F(Sh_0(n, n, n)) ≤ 3 * n^2 + 3 * n - 3 * packB n * (natSqrt n * natSqrt n - 1)`. -/
theorem sh0_cube_schonhage_packing {n : Nat} (hn : 4 ≤ n) :
    HasBorderRankGen (shTensor (F := F) n n n 0)
      (3 * n * n + 3 * n - 3 * packB n * (natSqrt n * natSqrt n - 1)) := by
  let m := natSqrt n
  let e := m + 1
  let s := if n < 2 * e then 1 else n / 2
  let q1 := (n - s) / e
  let q2 := n / e
  let b := packB n
  have hpar : 2 ≤ m ∧ m * m ≤ n ∧ e ≤ n ∧ s ≤ n ∧ 1 ≤ q1 ∧ 1 ≤ q2 ∧ 1 ≤ b ∧
              b ≤ s ∧ b ≤ q1 * q2 ∧ s + q1 * e ≤ n ∧ q2 * e ≤ n := pack_params_valid hn
  rcases hpar with ⟨hm2, hmsq, he_le, hs_le, hq1, hq2, hb1, hbs, hbq, hsq1e, hq2e⟩
  have he_pos : 0 < e := by dsimp only [e]; omega
  have hq2_pos : 0 < q2 := by omega
  have hmsq_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  have hbn : b ≤ n := Nat.le_trans hbs hs_le
  have ht1_lt : ∀ idx : Fin b, idx.val / q2 < q1 := fun idx =>
    (Nat.div_lt_iff_lt_mul hq2_pos).mpr (Nat.lt_of_lt_of_le idx.isLt hbq)
  have ht2_lt : ∀ idx : Fin b, idx.val % q2 < q2 := fun idx => Nat.mod_lt idx.val hq2_pos
  have hi_lt : ∀ (idx : Fin b) (p : Fin e), s + (idx.val / q2) * e + p.val < n := fun idx p => by
    have h1 : idx.val / q2 + 1 ≤ q1 := ht1_lt idx
    have h2 : (idx.val / q2 + 1) * e ≤ q1 * e := Nat.mul_le_mul_right e h1
    have h3 : (idx.val / q2 + 1) * e = (idx.val / q2) * e + e := Nat.succ_mul _ e
    have hp := p.isLt; omega
  have hk_lt : ∀ (idx : Fin b) (q : Fin e), (idx.val % q2) * e + q.val < n := fun idx q => by
    have h1 : idx.val % q2 + 1 ≤ q2 := ht2_lt idx
    have h2 : (idx.val % q2 + 1) * e ≤ q2 * e := Nat.mul_le_mul_right e h1
    have h3 : (idx.val % q2 + 1) * e = (idx.val % q2) * e + e := Nat.succ_mul _ e
    have hq := q.isLt; omega
  -- 1. Build `b` disjoint Schönhage `(m, m)` C-tiles (total border rank `b * (e * e + 1)`):
  let cTile : Fin b → Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → F :=
    fun idx x y z =>
      (finSum e fun p => finSum e fun q =>
        if x = modeToFin n n (.plus ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩) ∧
           y = modeToFin n n (.minus ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩) ∧
           z = modeToFin n n (.old ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩
                                   ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩)
        then (1 : F) else 0) +
      (finSum (m * m) fun u =>
        if x = modeToFin n n (.minus ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩) ∧
           y = modeToFin n n (.old ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩
                                   ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩) ∧
           z = modeToFin n n (.plus ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩)
        then (1 : F) else 0)
  have hcTiles_br : HasBorderRankGen (fun x y z => finSum b (fun idx => cTile idx x y z)) (b * (e * e + 1)) := by
    have h := hasBorderRankGen_finSum b cTile (fun _ => e * e + 1) (fun idx =>
      schonhage_embed_sum (F := F) m m
        (fun p => modeToFin n n (.plus ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩))
        (fun q => modeToFin n n (.minus ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩))
        (fun p q => modeToFin n n (.old ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩
                                        ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩))
        (fun u => modeToFin n n (.minus ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩))
        (fun u => modeToFin n n (.old ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩
                                      ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩))
        (modeToFin n n (.plus ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩)))
    rw [finSumNat_const] at h; exact h
  -- 2. Boolean coverage predicates on Face C `(k, i) ∈ Fin n × Fin n`:
  let isRectB : Fin n → Fin n → Bool := fun k i =>
    decide (s ≤ i.val ∧ ((i.val - s) / e) * q2 + (k.val / e) < b ∧ k.val / e < q2)
  let isSliceB : Fin n → Fin n → Bool := fun k i =>
    decide (i.val < b ∧ k.val < m * m)
  let isCov : Fin (n * n) → Bool := fun idx =>
    isRectB (finToProd n n idx).1 (finToProd n n idx).2 ||
    isSliceB (finToProd n n idx).1 (finToProd n n idx).2
  let gCov : Fin (b * (e * e) + b * (m * m)) → Fin (n * n) := fun idx =>
    if h1 : idx.val < b * (e * e) then
      let tile : Fin b := ⟨idx.val / (e * e), (Nat.div_lt_iff_lt_mul (Nat.mul_pos he_pos he_pos)).mpr h1⟩
      let rem := idx.val % (e * e)
      let p : Fin e := ⟨rem / e, (Nat.div_lt_iff_lt_mul he_pos).mpr (Nat.mod_lt _ (Nat.mul_pos he_pos he_pos))⟩
      let q : Fin e := ⟨rem % e, Nat.mod_lt _ he_pos⟩
      prodToFin n n (⟨(tile.val % q2) * e + q.val, hk_lt tile q⟩,
                     ⟨s + (tile.val / q2) * e + p.val, hi_lt tile p⟩)
    else
      let off := idx.val - b * (e * e)
      have hoff : off < b * (m * m) := by have := idx.isLt; omega
      let tile : Fin b := ⟨off / (m * m), (Nat.div_lt_iff_lt_mul hmsq_pos).mpr hoff⟩
      let u : Fin (m * m) := ⟨off % (m * m), Nat.mod_lt _ hmsq_pos⟩
      prodToFin n n (⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩,
                     ⟨tile.val, Nat.lt_of_lt_of_le tile.isLt hbn⟩)
  have hgCov_inj : ∀ u v, gCov u = gCov v → u = v := by
    intro u v huv
    have hpr := congrArg (finToProd n n) huv
    dsimp only [gCov] at hpr
    by_cases hu : u.val < b * (e * e) <;> by_cases hv : v.val < b * (e * e)
    · simp only [hu, hv, ↓reduceDIte, finToProd_prodToFin] at hpr
      have hk_eq := congrArg (fun pr => pr.1.val) hpr
      have hi_eq := congrArg (fun pr => pr.2.val) hpr
      dsimp only at hk_eq hi_eq
      have hrem_u : u.val % (e * e) < e * e := Nat.mod_lt _ (Nat.mul_pos he_pos he_pos)
      have hrem_v : v.val % (e * e) < e * e := Nat.mod_lt _ (Nat.mul_pos he_pos he_pos)
      have hqu_lt : u.val % (e * e) % e < e := Nat.mod_lt _ he_pos
      have hqv_lt : v.val % (e * e) % e < e := Nat.mod_lt _ he_pos
      have hpu_lt : u.val % (e * e) / e < e := (Nat.div_lt_iff_lt_mul he_pos).mpr hrem_u
      have hpv_lt : v.val % (e * e) / e < e := (Nat.div_lt_iff_lt_mul he_pos).mpr hrem_v
      have ht2_eq : u.val / (e * e) % q2 = v.val / (e * e) % q2 := by
        have h1 := congrArg (· / e) hk_eq
        rw [div_mul_add_lt he_pos hqu_lt, div_mul_add_lt he_pos hqv_lt] at h1; exact h1
      have hq_eq : u.val % (e * e) % e = v.val % (e * e) % e := by
        have h1 := congrArg (· % e) hk_eq
        rw [mod_mul_add_lt hqu_lt, mod_mul_add_lt hqv_lt] at h1; exact h1
      have hi_eq' : (u.val / (e * e) / q2) * e + u.val % (e * e) / e =
                    (v.val / (e * e) / q2) * e + v.val % (e * e) / e := by omega
      have ht1_eq : u.val / (e * e) / q2 = v.val / (e * e) / q2 := by
        have h1 := congrArg (· / e) hi_eq'
        rw [div_mul_add_lt he_pos hpu_lt, div_mul_add_lt he_pos hpv_lt] at h1; exact h1
      have hp_eq : u.val % (e * e) / e = v.val % (e * e) / e := by
        have h1 := congrArg (· % e) hi_eq'
        rw [mod_mul_add_lt hpu_lt, mod_mul_add_lt hpv_lt] at h1; exact h1
      have htile_eq : u.val / (e * e) = v.val / (e * e) := by
        have hdu := Nat.div_add_mod (u.val / (e * e)) q2
        have hdv := Nat.div_add_mod (v.val / (e * e)) q2
        rw [ht1_eq, ht2_eq] at hdu; omega
      have hrem_eq : u.val % (e * e) = v.val % (e * e) := by
        have hdu := Nat.div_add_mod (u.val % (e * e)) e
        have hdv := Nat.div_add_mod (v.val % (e * e)) e
        rw [hp_eq, hq_eq] at hdu; omega
      exact Fin.ext (by
        have hdu := Nat.div_add_mod u.val (e * e)
        have hdv := Nat.div_add_mod v.val (e * e)
        rw [htile_eq, hrem_eq] at hdu; omega)
    · simp only [hu, hv, ↓reduceDIte, finToProd_prodToFin] at hpr
      have hi_eq := congrArg (fun pr => pr.2.val) hpr; dsimp only at hi_eq
      have hv_lt : (v.val - b * (e * e)) / (m * m) < b :=
        (Nat.div_lt_iff_lt_mul hmsq_pos).mpr (by have := v.isLt; omega)
      have hb_le : b ≤ (v.val - b * (e * e)) / (m * m) := by
        rw [← hi_eq]; exact Nat.le_trans hbs (Nat.le_trans (Nat.le_add_right s _) (Nat.le_add_right _ _))
      exact absurd (Nat.lt_of_lt_of_le hv_lt hb_le) (Nat.lt_irrefl _)
    · simp only [hu, hv, ↓reduceDIte, finToProd_prodToFin] at hpr
      have hi_eq := congrArg (fun pr => pr.2.val) hpr; dsimp only at hi_eq
      have hu_lt : (u.val - b * (e * e)) / (m * m) < b :=
        (Nat.div_lt_iff_lt_mul hmsq_pos).mpr (by have := u.isLt; omega)
      have hb_le : b ≤ (u.val - b * (e * e)) / (m * m) := by
        rw [hi_eq]; exact Nat.le_trans hbs (Nat.le_trans (Nat.le_add_right s _) (Nat.le_add_right _ _))
      exact absurd (Nat.lt_of_lt_of_le hu_lt hb_le) (Nat.lt_irrefl _)
    · simp only [hu, hv, ↓reduceDIte, finToProd_prodToFin] at hpr
      have hk_eq := congrArg (fun pr => pr.1.val) hpr
      have hi_eq := congrArg (fun pr => pr.2.val) hpr
      dsimp only at hk_eq hi_eq
      have hdu := Nat.div_add_mod (u.val - b * (e * e)) (m * m)
      have hdv := Nat.div_add_mod (v.val - b * (e * e)) (m * m)
      rw [hi_eq, hk_eq] at hdu
      exact Fin.ext (by omega)
  have hgCov_im : ∀ idx : Fin (n * n), isCov idx = true ↔ ∃ w : Fin (b * (e * e) + b * (m * m)), gCov w = idx := by
    intro idx
    dsimp only [isCov, isRectB, isSliceB]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      rcases h with ⟨hsi, htb, hkq2⟩ | ⟨hib, hkm⟩
      · let t1 := (finToProd n n idx).2.val - s
        let tile := (t1 / e) * q2 + (finToProd n n idx).1.val / e
        let p := t1 % e
        let q := (finToProd n n idx).1.val % e
        have hp_lt : p < e := Nat.mod_lt _ he_pos
        have hq_lt : q < e := Nat.mod_lt _ he_pos
        have hrem_lt : p * e + q < e * e := by
          have hm : (p + 1) * e ≤ e * e := Nat.mul_le_mul_right e hp_lt
          have hs : (p + 1) * e = p * e + e := Nat.succ_mul p e
          omega
        have hw_lt1 : tile * (e * e) + (p * e + q) < b * (e * e) := by
          have hm : (tile + 1) * (e * e) ≤ b * (e * e) := Nat.mul_le_mul_right (e * e) htb
          have hs : (tile + 1) * (e * e) = tile * (e * e) + e * e := Nat.succ_mul tile (e * e)
          omega
        refine ⟨⟨tile * (e * e) + (p * e + q), by omega⟩, ?_⟩
        have hpr : finToProd n n (gCov ⟨tile * (e * e) + (p * e + q), by omega⟩) = finToProd n n idx := by
          dsimp only [gCov]
          simp only [hw_lt1, ↓reduceDIte, finToProd_prodToFin]
          have hdiv1 : (tile * (e * e) + (p * e + q)) / (e * e) = tile :=
            div_mul_add_lt (Nat.mul_pos he_pos he_pos) hrem_lt
          have hmod1 : (tile * (e * e) + (p * e + q)) % (e * e) = p * e + q :=
            mod_mul_add_lt hrem_lt
          have hdiv_p : (p * e + q) / e = p := div_mul_add_lt he_pos hq_lt
          have hmod_q : (p * e + q) % e = q := mod_mul_add_lt hq_lt
          have hdiv_t1 : tile / q2 = t1 / e := div_mul_add_lt hq2_pos hkq2
          have hmod_t2 : tile % q2 = (finToProd n n idx).1.val / e := mod_mul_add_lt hkq2
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [hdiv1, hmod1, hmod_t2, hmod_q]
            have := Nat.div_add_mod (finToProd n n idx).1.val e
            dsimp only [q]; rw [Nat.mul_comm]; exact this
          · rw [hdiv1, hmod1, hdiv_t1, hdiv_p]
            have := Nat.div_add_mod t1 e
            dsimp only [p, t1] at this ⊢; rw [Nat.mul_comm]; omega
        have hpr2 := congrArg (prodToFin n n) hpr
        rw [prodToFin_finToProd, prodToFin_finToProd] at hpr2
        exact hpr2
      · let tile := (finToProd n n idx).2.val
        let u := (finToProd n n idx).1.val
        have hoff_lt : tile * (m * m) + u < b * (m * m) := by
          have hm : (tile + 1) * (m * m) ≤ b * (m * m) := Nat.mul_le_mul_right (m * m) hib
          have hs : (tile + 1) * (m * m) = tile * (m * m) + m * m := Nat.succ_mul tile (m * m)
          omega
        refine ⟨⟨b * (e * e) + (tile * (m * m) + u), by omega⟩, ?_⟩
        have hpr : finToProd n n (gCov ⟨b * (e * e) + (tile * (m * m) + u), by omega⟩) = finToProd n n idx := by
          dsimp only [gCov]
          have hnot : ¬ (b * (e * e) + (tile * (m * m) + u) < b * (e * e)) := by omega
          simp only [hnot, ↓reduceDIte, finToProd_prodToFin]
          have hsub : b * (e * e) + (tile * (m * m) + u) - b * (e * e) = tile * (m * m) + u := by omega
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [hsub, mod_mul_add_lt hkm]
          · rw [hsub, div_mul_add_lt hmsq_pos hkm]
        have hpr2 := congrArg (prodToFin n n) hpr
        rw [prodToFin_finToProd, prodToFin_finToProd] at hpr2
        exact hpr2
    · intro ⟨w, hw⟩
      subst hw
      dsimp only [gCov]
      by_cases hw1 : w.val < b * (e * e)
      · left
        simp only [hw1, ↓reduceDIte, finToProd_prodToFin]
        have hrem_lt : w.val % (e * e) < e * e := Nat.mod_lt _ (Nat.mul_pos he_pos he_pos)
        have hq_lt : w.val % (e * e) % e < e := Nat.mod_lt _ he_pos
        have hp_lt : w.val % (e * e) / e < e := (Nat.div_lt_iff_lt_mul he_pos).mpr hrem_lt
        have htile_lt : w.val / (e * e) < b := (Nat.div_lt_iff_lt_mul (Nat.mul_pos he_pos he_pos)).mpr hw1
        have hdiv_i : (s + w.val / (e * e) / q2 * e + w.val % (e * e) / e - s) / e = w.val / (e * e) / q2 := by
          have hs' : s + w.val / (e * e) / q2 * e + w.val % (e * e) / e - s =
                     (w.val / (e * e) / q2) * e + w.val % (e * e) / e := by
            rw [Nat.add_assoc, Nat.add_sub_cancel_left]
          rw [hs', div_mul_add_lt he_pos hp_lt]
        have hdiv_k : (w.val / (e * e) % q2 * e + w.val % (e * e) % e) / e = w.val / (e * e) % q2 :=
          div_mul_add_lt he_pos hq_lt
        refine ⟨Nat.le_trans (Nat.le_add_right s _) (Nat.le_add_right _ _), ?_, ?_⟩
        · rw [hdiv_i, hdiv_k]
          have hdm := Nat.div_add_mod (w.val / (e * e)) q2
          rw [Nat.mul_comm] at hdm; omega
        · rw [hdiv_k]; exact Nat.mod_lt _ hq2_pos
      · right
        simp only [hw1, ↓reduceDIte, finToProd_prodToFin]
        exact ⟨(Nat.div_lt_iff_lt_mul hmsq_pos).mpr (by have := w.isLt; omega), Nat.mod_lt _ hmsq_pos⟩
  have hcnt_cov : countTrue (n * n) isCov = b * (e * e) + b * (m * m) :=
    countTrue_of_inj gCov hgCov_inj isCov hgCov_im
  have hcnt_rem : countTrue (n * n) (fun idx => !isCov idx) = n * n - (b * (e * e) + b * (m * m)) := by
    have hadd := countTrue_add_neg (n * n) isCov
    omega
  -- 3. Remainder Face-C singletons (`remFaceC`) + Edge-C singletons (`edgeC`)!
  let remFaceC : Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → F :=
    fun x y z => finSum (n * n) (fun idx => if !isCov idx then
      (if x = modeToFin n n (.plus (finToProd n n idx).2) then (1 : F) else 0) *
      (if y = modeToFin n n (.minus (finToProd n n idx).1) then 1 else 0) *
      (if z = modeToFin n n (.old (finToProd n n idx).1 (finToProd n n idx).2) then 1 else 0)
      else 0)
  have hremC_br : HasBorderRankGen remFaceC (n * n - (b * (e * e) + b * (m * m))) := by
    rw [← hcnt_rem]
    exact hasBorderRankGen_filtered_singletons (fun idx => !isCov idx)
      (fun idx => modeToFin n n (.plus (finToProd n n idx).2))
      (fun idx => modeToFin n n (.minus (finToProd n n idx).1))
      (fun idx => modeToFin n n (.old (finToProd n n idx).1 (finToProd n n idx).2))
  let edgeC : Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → F :=
    fun x y z => finSum n (fun k => if true then
      (if x = modeToFin n n .corner then (1 : F) else 0) *
      (if y = modeToFin n n (.minus k) then 1 else 0) *
      (if z = modeToFin n n (.plus k) then 1 else 0)
      else 0)
  have hedgeC_br : HasBorderRankGen edgeC n := by
    have h := hasBorderRankGen_filtered_singletons (F := F) (fun _ : Fin n => true)
      (fun _ => modeToFin n n .corner) (fun k => modeToFin n n (.minus k)) (fun k => modeToFin n n (.plus k))
    have hc : countTrue n (fun _ => true) = n := by
      have h0 := countTrue_add_neg n (fun _ => true)
      have h1 : countTrue n (fun _ : Fin n => !true) = 0 := countTrue_false n
      omega
    rw [hc] at h; exact h
  -- 4. Combine `oneThird := cTilesSum + remFaceC + edgeC` and cycle twice!
  let oneThird : Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → Fin ((n + 1) * (n + 1)) → F :=
    fun x y z => finSum b (fun idx => cTile idx x y z) + remFaceC x y z + edgeC x y z
  have hcov_le : b * (e * e) + b * (m * m) ≤ n * n := by
    have := countTrue_add_neg (n * n) isCov; omega
  have hone_br : HasBorderRankGen oneThird (n * n + n - b * (m * m - 1)) := by
    have h := hasBorderRankGen_add (hasBorderRankGen_add hcTiles_br hremC_br) hedgeC_br
    have hrank_eq : b * (e * e + 1) + (n * n - (b * (e * e) + b * (m * m))) + n =
                    n * n + n - b * (m * m - 1) := by
      have h1 : b * (e * e + 1) = b * (e * e) + b := Nat.mul_add_one b (e * e)
      have h2 : b * (m * m - 1) + b = b * (m * m) := by
        have hmsq1 : 1 ≤ m * m := by omega
        have : m * m - 1 + 1 = m * m := by omega
        rw [← Nat.mul_add_one, this]
      omega
    rw [hrank_eq] at h; exact h
  have hcyc1 := hasBorderRankGen_cycle_ABC hone_br
  have hcyc2 := hasBorderRankGen_cycle_ABC hcyc1
  have htot := hasBorderRankGen_add (hasBorderRankGen_add hone_br hcyc1) hcyc2
  have hrank3 : (n * n + n - b * (m * m - 1)) + (n * n + n - b * (m * m - 1)) + (n * n + n - b * (m * m - 1)) =
                3 * n * n + 3 * n - 3 * packB n * (natSqrt n * natSqrt n - 1) := by
    have hle : b * (m * m - 1) ≤ n * n + n := by
      have : b * (m * m - 1) ≤ b * (m * m) := Nat.mul_le_mul_left b (Nat.sub_le _ 1)
      omega
    have h3m : 3 * (b * (m * m - 1)) = 3 * b * (m * m - 1) := (Nat.mul_assoc 3 b _).symm
    have h3n : 3 * (n * n) = 3 * n * n := (Nat.mul_assoc 3 n n).symm
    change (n * n + n - b * (m * m - 1)) + (n * n + n - b * (m * m - 1)) + (n * n + n - b * (m * m - 1)) =
           3 * n * n + 3 * n - 3 * b * (m * m - 1)
    omega
  rw [hrank3] at htot
  -- 5. Evaluate `oneThird` explicitly on every `ModeIdx n n` triple!
  have hmode_inj : ∀ (x : Fin ((n + 1) * (n + 1))) (mx : ModeIdx n n),
      (x = modeToFin n n mx) ↔ (finToMode n n x = mx) := fun x mx =>
    ⟨fun h => by subst h; exact finToMode_modeToFin n n mx,
     fun h => by rw [← modeToFin_finToMode n n x, h]⟩
  have hrect_eval : ∀ (i k k' i' : Fin n),
      finSum b (fun idx => finSum e (fun p => finSum e (fun q =>
        if i = ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩ ∧
           k = ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩ ∧
           k' = ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩ ∧
           i' = ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩
        then (1 : F) else 0))) =
      if k = k' ∧ i = i' ∧ isRectB k i = true then 1 else 0 := by
    intro i k k' i'
    by_cases hcond : k = k' ∧ i = i' ∧ isRectB k i = true
    · rcases hcond with ⟨rfl, rfl, hrect⟩
      simp only [and_self, hrect, ↓reduceIte]
      dsimp only [isRectB] at hrect; simp only [decide_eq_true_eq] at hrect
      rcases hrect with ⟨hsi, htb, hkq2⟩
      let idx0 : Fin b := ⟨((i.val - s) / e) * q2 + k.val / e, htb⟩
      let p0 : Fin e := ⟨(i.val - s) % e, Nat.mod_lt _ he_pos⟩
      let q0 : Fin e := ⟨k.val % e, Nat.mod_lt _ he_pos⟩
      have hdiv_t1 : idx0.val / q2 = (i.val - s) / e := div_mul_add_lt hq2_pos hkq2
      have hmod_t2 : idx0.val % q2 = k.val / e := mod_mul_add_lt hkq2
      have hi0 : i = ⟨s + (idx0.val / q2) * e + p0.val, hi_lt idx0 p0⟩ := by
        apply Fin.ext; dsimp only [p0]; rw [hdiv_t1]
        have := Nat.div_add_mod (i.val - s) e; rw [Nat.mul_comm]; omega
      have hk0 : k = ⟨(idx0.val % q2) * e + q0.val, hk_lt idx0 q0⟩ := by
        apply Fin.ext; dsimp only [q0]; rw [hmod_t2]
        have := Nat.div_add_mod k.val e; rw [Nat.mul_comm]; exact this.symm
      rw [finSum_congr (g := fun idx : Fin b => if idx = idx0 then (1 : F) else 0)]
      · exact finSum_ite_eq b idx0 (fun _ => 1)
      · intro idx
        by_cases hidx : idx = idx0
        · subst hidx; simp only [↓reduceIte]
          rw [finSum_congr (g := fun p : Fin e => if p = p0 then (1 : F) else 0)]
          · exact finSum_ite_eq e p0 (fun _ => 1)
          · intro p
            by_cases hp : p = p0
            · subst hp; simp only [↓reduceIte]
              rw [finSum_congr (g := fun q : Fin e => if q = q0 then (1 : F) else 0)]
              · exact finSum_ite_eq e q0 (fun _ => 1)
              · intro q
                by_cases hq : q = q0
                · subst hq; simp [hi0, hk0]
                · have hne : k ≠ ⟨(idx0.val % q2) * e + q.val, hk_lt idx0 q⟩ := by
                    intro he; apply hq; apply Fin.ext
                    have hv1 := congrArg Fin.val (hk0.symm.trans he); dsimp at hv1; omega
                  simp only [hq, hne, false_and, and_false, ↓reduceIte]
            · simp only [hp, ↓reduceIte]
              rw [finSum_congr (g := fun _ => (0 : F))]
              · exact finSum_const_zero e
              · intro q
                have hne : i ≠ ⟨s + (idx0.val / q2) * e + p.val, hi_lt idx0 p⟩ := by
                  intro he; apply hp; apply Fin.ext
                  have hv1 := congrArg Fin.val (hi0.symm.trans he); dsimp at hv1; omega
                simp only [hne, false_and, ↓reduceIte]
        · simp only [hidx, ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero e
          · intro p
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero e
            · intro q
              have hnot : ¬ (i = ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩ ∧
                             k = ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩ ∧
                             k = ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩ ∧
                             i = ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩) := by
                intro ⟨hei, hek, _, _⟩
                apply hidx; apply Fin.ext
                have hvi := congrArg Fin.val hei; have hvk := congrArg Fin.val hek; dsimp at hvi hvk
                have h1 : (i.val - s) / e = idx.val / q2 := by
                  have : i.val - s = (idx.val / q2) * e + p.val := by omega
                  rw [this, div_mul_add_lt he_pos p.isLt]
                have h2 : k.val / e = idx.val % q2 := by
                  have : k.val = (idx.val % q2) * e + q.val := by omega
                  rw [this, div_mul_add_lt he_pos q.isLt]
                dsimp only [idx0]; rw [h1, h2]
                have := Nat.div_add_mod idx.val q2; rw [Nat.mul_comm]; exact this.symm
              simp only [hnot, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero b
      · intro idx
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero e
        · intro p
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero e
          · intro q
            have hnot : ¬ (i = ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩ ∧
                           k = ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩ ∧
                           k' = ⟨(idx.val % q2) * e + q.val, hk_lt idx q⟩ ∧
                           i' = ⟨s + (idx.val / q2) * e + p.val, hi_lt idx p⟩) := by
              intro ⟨hei, hek, hek', hei'⟩
              apply hcond
              refine ⟨hek.trans hek'.symm, hei.trans hei'.symm, ?_⟩
              dsimp only [isRectB]; simp only [decide_eq_true_eq]
              have hvi := congrArg Fin.val hei; have hvk := congrArg Fin.val hek; dsimp at hvi hvk
              have h1 : (i.val - s) / e = idx.val / q2 := by
                have : i.val - s = (idx.val / q2) * e + p.val := by omega
                rw [this, div_mul_add_lt he_pos p.isLt]
              have h2 : k.val / e = idx.val % q2 := by
                have : k.val = (idx.val % q2) * e + q.val := by omega
                rw [this, div_mul_add_lt he_pos q.isLt]
              refine ⟨by omega, ?_, by rw [h2]; exact ht2_lt idx⟩
              rw [h1, h2]
              have := Nat.div_add_mod idx.val q2; rw [Nat.mul_comm] at this; have := idx.isLt; omega
            simp only [hnot, ↓reduceIte]
  have hslice_eval : ∀ (j j' k k' : Fin n),
      finSum b (fun idx => finSum (m * m) (fun u =>
        if j = ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩ ∧
           j' = ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩ ∧
           k = ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩ ∧
           k' = ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩
        then (1 : F) else 0)) =
      if j = j' ∧ k = k' ∧ isSliceB j k = true then 1 else 0 := by
    intro j j' k k'
    by_cases hcond : j = j' ∧ k = k' ∧ isSliceB j k = true
    · rcases hcond with ⟨rfl, rfl, hsl⟩
      simp only [and_self, hsl, ↓reduceIte]
      dsimp only [isSliceB] at hsl; simp only [decide_eq_true_eq] at hsl
      rcases hsl with ⟨hkb, hjm⟩
      let idx0 : Fin b := ⟨k.val, hkb⟩
      let u0 : Fin (m * m) := ⟨j.val, hjm⟩
      rw [finSum_congr (g := fun idx : Fin b => if idx = idx0 then (1 : F) else 0)]
      · exact finSum_ite_eq b idx0 (fun _ => 1)
      · intro idx
        by_cases hidx : idx = idx0
        · subst hidx; simp only [↓reduceIte]
          rw [finSum_congr (g := fun u : Fin (m * m) => if u = u0 then (1 : F) else 0)]
          · exact finSum_ite_eq (m * m) u0 (fun _ => 1)
          · intro u
            by_cases hu : u = u0
            · subst hu; simp [idx0, u0]
            · have hne : j ≠ ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩ := fun h => hu (Fin.ext (congrArg Fin.val h).symm)
              simp only [hu, hne, false_and, ↓reduceIte]
        · simp only [hidx, ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (m * m)
          · intro u
            have hne : k ≠ ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩ :=
              fun hk => hidx (Fin.ext (congrArg Fin.val hk).symm)
            simp [hne]
    · simp only [hcond, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero b
      · intro idx
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (m * m)
        · intro u
          have hnot : ¬ (j = ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩ ∧
                         j' = ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmsq⟩ ∧
                         k = ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩ ∧
                         k' = ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt hbn⟩) := by
            intro ⟨hj, hj', hk, hk'⟩
            apply hcond
            refine ⟨hj.trans hj'.symm, hk.trans hk'.symm, ?_⟩
            dsimp only [isSliceB]; simp only [decide_eq_true_eq]
            have hvj := congrArg Fin.val hj; have hvk := congrArg Fin.val hk; dsimp at hvj hvk
            exact ⟨by rw [hvk]; exact idx.isLt, by rw [hvj]; exact u.isLt⟩
          simp only [hnot, ↓reduceIte]
  have hrem_eval : ∀ (i k k' i' : Fin n),
      finSum (n * n) (fun idx => if !isCov idx then
        (if i = (finToProd n n idx).2 then (1 : F) else 0) *
        (if k = (finToProd n n idx).1 then 1 else 0) *
        (if k' = (finToProd n n idx).1 ∧ i' = (finToProd n n idx).2 then 1 else 0) else 0) =
      if k = k' ∧ i = i' ∧ isRectB k i = false ∧ isSliceB k i = false then 1 else 0 := by
    intro i k k' i'
    let idx0 := prodToFin n n (k, i)
    have hpr0 : finToProd n n idx0 = (k, i) := finToProd_prodToFin n n (k, i)
    have hisCov0 : isCov idx0 = (isRectB k i || isSliceB k i) := by
      dsimp only [isCov]; rw [hpr0]
    have hcov0 : (!isCov idx0 = true) ↔ (isRectB k i = false ∧ isSliceB k i = false) := by
      rw [hisCov0]; cases isRectB k i <;> cases isSliceB k i <;> simp
    rw [finSum_congr (g := fun idx : Fin (n * n) =>
        if idx = idx0 then (if k = k' ∧ i = i' ∧ isRectB k i = false ∧ isSliceB k i = false then (1 : F) else 0) else 0)]
    · exact finSum_ite_eq (n * n) idx0 _
    · intro idx
      by_cases hidx : idx = idx0
      · subst hidx
        cases hcov : isCov idx0 with
        | false =>
          have hff : isRectB k i = false ∧ isSliceB k i = false := hcov0.mp (by simp [hcov])
          rw [hpr0]
          simp only [Bool.not_false, ↓reduceIte, hff.1, hff.2, and_true]
          by_cases hk : k = k' <;> by_cases hi : i = i'
          · subst hk; subst hi; simp [Field.one_mul]
          · have hi' : i' ≠ i := fun h => hi h.symm; simp [hk, hi, hi', Field.one_mul, Field.mul_zero]
          · have hk' : k' ≠ k := fun h => hk h.symm; simp [hk, hk', hi, Field.one_mul, Field.mul_zero]
          · have hk' : k' ≠ k := fun h => hk h.symm; simp [hk, hk', hi, Field.one_mul, Field.mul_zero]
        | true =>
          have hnf : ¬ (isRectB k i = false ∧ isSliceB k i = false) := fun h => by
            have := hcov0.mpr h; simp [hcov] at this
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ (k = k' ∧ i = i' ∧ isRectB k i = false ∧ isSliceB k i = false) :=
            fun ⟨_, _, h1, h2⟩ => hnf ⟨h1, h2⟩
          simp only [hnot, ↓reduceIte]
      · simp only [hidx, ↓reduceIte]
        have hne : (finToProd n n idx) ≠ (k, i) := fun h =>
          hidx (by rw [← prodToFin_finToProd n n idx, h])
        by_cases hk : k = (finToProd n n idx).1
        · have hi : i ≠ (finToProd n n idx).2 := fun h => hne (Prod.ext hk.symm h.symm)
          simp [hi, Field.zero_mul]
        · simp [hk, Field.mul_zero, Field.zero_mul]
  have hedge_eval : ∀ (k k' : Fin n),
      finSum n (fun u => (if k = u then (1 : F) else 0) * (if k' = u then 1 else 0)) =
      if k = k' then 1 else 0 := by
    intro k k'
    rw [finSum_congr (g := fun u : Fin n => if u = k then (if k = k' then (1 : F) else 0) else 0)]
    · exact finSum_ite_eq n k _
    · intro u
      by_cases hu : u = k
      · subst hu
        by_cases hk : u = k'
        · subst hk; simp [Field.one_mul]
        · have hk' : k' ≠ u := fun h => hk h.symm; simp [hk, hk', Field.mul_zero]
      · have hu' : k ≠ u := fun h => hu h.symm; simp [hu, hu', Field.zero_mul]
  have hone_mode : ∀ (x y z : Fin ((n + 1) * (n + 1))),
      oneThird x y z =
      match finToMode n n x, finToMode n n y, finToMode n n z with
      | .plus i, .minus k, .old k' i' =>
        (if k = k' ∧ i = i' ∧ isRectB k i = true then 1 else 0) +
        (if k = k' ∧ i = i' ∧ isRectB k i = false ∧ isSliceB k i = false then 1 else 0)
      | .minus j, .old j' k, .plus k' =>
        if j = j' ∧ k = k' ∧ isSliceB j k = true then 1 else 0
      | .corner, .minus k, .plus k' => if k = k' then 1 else 0
      | _, _, _ => 0 := by
    intro x y z
    dsimp only [oneThird, cTile, remFaceC, edgeC]
    simp only [hmode_inj, ↓reduceIte]
    cases finToMode n n x <;> cases finToMode n n y <;> cases finToMode n n z <;>
      simp only [ModeIdx.old.injEq, ModeIdx.plus.injEq, ModeIdx.minus.injEq, reduceCtorEq,
                 ↓reduceIte, ite_self, and_false, false_and,
                 Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add,
                 finSum_const_zero]
    · rename_i i k k' i'
      rw [hrect_eval i k k' i', hrem_eval i k k' i']
    · rename_i j j' k k'
      simp only [and_assoc]
      rw [hslice_eval j j' k k']
    · rename_i k k'
      exact hedge_eval k k'
  have hdisj : ∀ (u v : Fin n), ¬ (isRectB u v = true ∧ isSliceB u v = true) := by
    intro u v ⟨h1, h2⟩
    dsimp only [isRectB, isSliceB] at h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    omega
  have hface_sum : ∀ (u u' v v' : Fin n),
      ((if u = u' ∧ v = v' ∧ isRectB u v = true then (1 : F) else 0) +
       (if u = u' ∧ v = v' ∧ isRectB u v = false ∧ isSliceB u v = false then 1 else 0)) +
      (if u = u' ∧ v = v' ∧ isSliceB u v = true then 1 else 0) =
      if u = u' ∧ v = v' then 1 else 0 := by
    intro u u' v v'
    by_cases hu : u = u' <;> by_cases hv : v = v'
    · subst hu; subst hv
      cases hr : isRectB u v <;> cases hs : isSliceB u v
      · simp [Field.zero_add, Field.add_zero]
      · simp [Field.zero_add, Field.add_zero]
      · simp [Field.add_zero]
      · exact absurd ⟨hr, hs⟩ (hdisj u v)
    · simp [hu, hv, Field.add_zero]
    · simp [hu, hv, Field.add_zero]
    · simp [hu, hv, Field.add_zero]
  have heq : (fun x y z => oneThird x y z + oneThird z x y + oneThird y z x) =
             shTensor (F := F) n n n 0 := by
    funext x y z
    rw [hone_mode x y z, hone_mode z x y, hone_mode y z x]
    unfold shTensor
    cases finToMode n n x <;> cases finToMode n n y <;> cases finToMode n n z <;>
      simp only [shTensorMode, Field.add_zero, Field.zero_add]
    · rename_i i j j' i'
      by_cases hi : i = i' <;> by_cases hj : j = j'
      · subst hi; subst hj
        rw [Field.add_comm]; exact hface_sum i i j j
      · have hj' : j' ≠ j := fun h => hj h.symm; simp [hi, hj, hj', Field.add_zero]
      · have hi' : i' ≠ i := fun h => hi h.symm; simp [hi, hi', hj, Field.add_zero]
      · have hi' : i' ≠ i := fun h => hi h.symm; have hj' : j' ≠ j := fun h => hj h.symm
        simp [hi, hi', hj, hj', Field.add_zero]
    · rename_i i k k' i'
      by_cases hk : k = k' <;> by_cases hi : i = i'
      · subst hk; subst hi; exact hface_sum k k i i
      · have hi' : i' ≠ i := fun h => hi h.symm; simp [hk, hi, hi', Field.add_zero]
      · simp [hk, hi, Field.add_zero]
      · simp [hk, hi, Field.add_zero]
    · rename_i i i'
      exact ite_congr (propext ⟨fun h => h.symm, fun h => h.symm⟩) (fun _ => rfl) (fun _ => rfl)
    · rename_i j j' k k'
      by_cases hj : j = j' <;> by_cases hk : k = k'
      · subst hj; subst hk
        rw [Field.add_comm]; exact hface_sum j j k k
      · have hk' : k' ≠ k := fun h => hk h.symm; simp [hj, hk, hk', Field.add_zero]
      · simp [hj, hk, Field.add_zero]
      · simp [hj, hk, Field.add_zero]
  rw [heq] at htot; exact htot

/-- **Main Theorem 1 (`sh1_cube_strict_separation_all_n`):**
For EVERY `n ≥ 2` and EVERY field `F` (including `GF2`),
`R_bar_F(Sh_1(n, n, n)) < 3 * n^2 + 2 * n + 1`!
This resolves the exact strict-separation question for every cube dimension `n ≥ 2` (`arXiv:2612.09548v1`). -/
theorem sh1_cube_strict_separation_all_n {n : Nat} (hn : 2 ≤ n) :
    ∃ r : Nat, HasBorderRankGen (shTensor (F := F) n n n 1) r ∧ r < 3 * n * n + 2 * n + 1 := by
  by_cases h2 : n = 2
  · subst h2; exact ⟨16, sh1_222_border_rank_le_16, by omega⟩
  · by_cases h3 : n = 3
    · subst h3; exact ⟨32, sh1_333_border_rank_le_32, by omega⟩
    · have hn4 : 4 ≤ n := by omega
      let m := natSqrt n
      let e := m + 1
      let s := if n < 2 * e then 1 else n / 2
      let q1 := (n - s) / e
      let q2 := n / e
      let b := packB n
      refine ⟨(3 * n * n + 3 * n - 3 * b * (m * m - 1)) + 1,
              hasBorderRankGen_sh1_of_sh0 (sh0_cube_schonhage_packing hn4), ?_⟩
      have hpar : 2 ≤ m ∧ m * m ≤ n ∧ e ≤ n ∧ s ≤ n ∧ 1 ≤ q1 ∧ 1 ≤ q2 ∧ 1 ≤ b ∧
                  b ≤ s ∧ b ≤ q1 * q2 ∧ s + q1 * e ≤ n ∧ q2 * e ≤ n := pack_params_valid hn4
      rcases hpar with ⟨hm2, hmsq, he_le, hs_le, hq1, hq2, hb1, hbs, hbq, hsq1e, hq2e⟩
      have hlt_sq : n < (m + 1) * (m + 1) := natSqrt_lt_succ_sq n
      have hsave : n < 3 * b * (m * m - 1) := by
        by_cases hsmall : m = 2
        · have h9 : n < 9 := by rw [hsmall] at hlt_sq; omega
          have h3 : 3 ≤ 3 * b := by omega
          have hmul : 3 * 3 ≤ 3 * b * (m * m - 1) := by
            rw [hsmall]; exact Nat.mul_le_mul h3 (Nat.le_refl 3)
          omega
        · have hm3 : 3 ≤ m := by omega
          have h1 : (m + 1) * (m + 1) ≤ 3 * (m * m - 1) := by
            have h3m : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm3
            have hsq_exp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            have h9 : 9 ≤ m * m := Nat.mul_le_mul hm3 hm3
            omega
          have h2 : 3 * (m * m - 1) ≤ 3 * b * (m * m - 1) :=
            Nat.mul_le_mul_right (m * m - 1) (by omega)
          omega
      have hsub_le : 3 * b * (m * m - 1) ≤ 3 * n * n + 3 * n := by
        have hbn : b ≤ n := Nat.le_trans hbs hs_le
        have hm1 : m * m - 1 ≤ n := by omega
        have h3 : b * (m * m - 1) ≤ n * n := Nat.mul_le_mul hbn hm1
        have h4 : 3 * (b * (m * m - 1)) ≤ 3 * (n * n) := Nat.mul_le_mul_left 3 h3
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h4
        omega
      omega

/-- **Main Theorem 2 (`sh1_cube_asymptotic_halving`):**
For EVERY `n ≥ 1` and EVERY field `F` (including `GF2`),
`∃ r, HasBorderRankGen (shTensor n n n 1) r ∧ 2 * r ≤ 3 * n^2 + 18 * n * natSqrt n + 18 * n + 2`,
establishing exact asymptotic halving `R_bar_F(Sh_1(n, n, n)) ≤ (3/2) n^2 + 9 n √n + 9 n + 1`! -/
theorem sh1_cube_asymptotic_halving {n : Nat} (hn : 1 ≤ n) :
    ∃ r : Nat, HasBorderRankGen (shTensor (F := F) n n n 1) r ∧
      2 * r ≤ 3 * n * n + 18 * n * natSqrt n + 18 * n + 2 := by
  by_cases h1 : n = 1
  · subst h1
    have hsq : natSqrt 1 = 1 := natSqrt_eq_one (by omega) (by omega)
    exact ⟨6, (sh1_11_odd_exact_border_rank 0).1, by rw [hsq]; omega⟩
  · by_cases h2 : n = 2
    · subst h2
      have hsq : natSqrt 2 = 1 := natSqrt_eq_one (by omega) (by omega)
      exact ⟨16, sh1_222_border_rank_le_16, by rw [hsq]; omega⟩
    · by_cases h3 : n = 3
      · subst h3
        have hsq : natSqrt 3 = 1 := natSqrt_eq_one (by omega) (by omega)
        exact ⟨32, sh1_333_border_rank_le_32, by rw [hsq]; omega⟩
      · have hn4 : 4 ≤ n := by omega
        let m := natSqrt n
        let e := m + 1
        let s := if n < 2 * e then 1 else n / 2
        let q1 := (n - s) / e
        let q2 := n / e
        let b := packB n
        refine ⟨(3 * n * n + 3 * n - 3 * b * (m * m - 1)) + 1,
                hasBorderRankGen_sh1_of_sh0 (sh0_cube_schonhage_packing hn4), ?_⟩
        have hpar : 2 ≤ m ∧ m * m ≤ n ∧ e ≤ n ∧ s ≤ n ∧ 1 ≤ q1 ∧ 1 ≤ q2 ∧ 1 ≤ b ∧
                    b ≤ s ∧ b ≤ q1 * q2 ∧ s + q1 * e ≤ n ∧ q2 * e ≤ n := pack_params_valid hn4
        rcases hpar with ⟨hm2, hmsq, he_le, hs_le, hq1, hq2, hb1, hbs, hbq, hsq1e, hq2e⟩
        have hlt_sq : n < (m + 1) * (m + 1) := natSqrt_lt_succ_sq n
        have hsq_exp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        have hn_le_m : n ≤ m * m + 2 * m := by omega
        have hsub_le : 3 * b * (m * m - 1) ≤ 3 * n * n + 3 * n := by
          have hbn : b ≤ n := Nat.le_trans hbs hs_le
          have hm1 : m * m - 1 ≤ n := by omega
          have h3 : 3 * (b * (m * m - 1)) ≤ 3 * (n * n) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul hbn hm1)
          rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h3; omega
        -- Core pure-Nat bound: `3 * n * n ≤ 6 * b * (m * m - 1) + 18 * n * m + 12 * n`!
        have hcore : 3 * n * n ≤ 6 * b * (m * m - 1) + 18 * n * m + 12 * n := by
          by_cases hm4 : m ≤ 4
          · have hnm : n ≤ 6 * m + 4 := by
              have : m * m ≤ 4 * m := Nat.mul_le_mul_right m hm4; omega
            have hmul : 3 * n * n ≤ 3 * n * (6 * m + 4) := Nat.mul_le_mul_left (3 * n) hnm
            have hexp : 3 * n * (6 * m + 4) = 18 * n * m + 12 * n := by
              calc 3 * n * (6 * m + 4)
                  = 3 * n * (6 * m) + 3 * n * 4 := Nat.mul_add _ _ _
                _ = 3 * 6 * n * m + 3 * 4 * n := by
                    congr 1
                    · rw [← Nat.mul_assoc (3 * n), Nat.mul_assoc 3 n 6, Nat.mul_comm n 6, ← Nat.mul_assoc 3 6 n]
                    · rw [Nat.mul_assoc 3 n 4, Nat.mul_comm n 4, ← Nat.mul_assoc 3 4 n]
                _ = 18 * n * m + 12 * n := rfl
            omega
          · have hm5 : 5 ≤ m := by omega
            have h5m : 5 * m ≤ m * m := Nat.mul_le_mul_right m hm5
            have hnot_small : ¬ (n < 2 * e) := by dsimp only [e]; omega
            have hs_eq : s = n / 2 := by dsimp only [s]; simp only [hnot_small, ↓reduceIte]
            have he_pos : 0 < e := by dsimp only [e]; omega
            have hb_def : b = min s (q1 * q2) := rfl
            by_cases hcase : s ≤ q1 * q2
            · -- Case A: `b = s = n / 2`
              have hbe : b = n / 2 := by rw [hb_def, Nat.min_eq_left hcase, hs_eq]
              have h2b : n ≤ 2 * b + 1 := by omega
              have h1 : 3 * n * (m * m - 1) ≤ 3 * (2 * b + 1) * (m * m - 1) :=
                Nat.mul_le_mul_right (m * m - 1) (by omega)
              have h2 : 3 * (2 * b + 1) * (m * m - 1) = 6 * b * (m * m - 1) + 3 * (m * m - 1) := by
                have : 3 * (2 * b + 1) = 6 * b + 3 := by omega
                rw [this, Nat.add_mul]
              have h3 : n ≤ (m * m - 1) + (2 * m + 1) := by omega
              have h4 : 3 * n * n ≤ 3 * n * ((m * m - 1) + (2 * m + 1)) := Nat.mul_le_mul_left (3 * n) h3
              have h5 : 3 * n * ((m * m - 1) + (2 * m + 1)) = 3 * n * (m * m - 1) + 6 * n * m + 3 * n := by
                calc 3 * n * ((m * m - 1) + (2 * m + 1))
                    = 3 * n * (m * m - 1) + 3 * n * (2 * m) + 3 * n * 1 := by
                        rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]
                  _ = 3 * n * (m * m - 1) + 6 * n * m + 3 * n := by
                        rw [Nat.mul_one]; congr 1; congr 1
                        rw [← Nat.mul_assoc (3 * n), Nat.mul_assoc 3 n 2, Nat.mul_comm n 2, ← Nat.mul_assoc 3 2 n]
              have h6 : 3 * (m * m - 1) ≤ 3 * n := by omega
              have h618 : 6 * n * m ≤ 18 * n * m := Nat.mul_le_mul_right m (by omega)
              omega
            · -- Case B: `b = q1 * q2`
              have hbe : b = q1 * q2 := by rw [hb_def, Nat.min_eq_right (by omega)]
              have h2b : 2 * b ≤ n := by omega
              have hq1_up : n ≤ 2 * (q1 + 1) * e := by
                have hdiv : n - s < (q1 + 1) * e := by
                  have hlt := Nat.lt_div_mul_add (a := n - s) he_pos
                  change n - s < q1 * e + e at hlt
                  rw [Nat.succ_mul]; exact hlt
                have h2s : 2 * (n - s) ≥ n := by omega
                have hmul2 : 2 * (n - s) ≤ 2 * ((q1 + 1) * e) := Nat.mul_le_mul_left 2 (Nat.le_of_lt hdiv)
                rw [← Nat.mul_assoc] at hmul2; omega
              have hq2_up : n ≤ (q2 + 1) * e := by
                have hlt := Nat.lt_div_mul_add (a := n) he_pos
                change n < q2 * e + e at hlt
                rw [Nat.succ_mul]; omega
              have hprod : n * n ≤ 2 * (q1 + 1) * e * ((q2 + 1) * e) :=
                Nat.mul_le_mul hq1_up hq2_up
              have hprod_exp : 2 * (q1 + 1) * e * ((q2 + 1) * e) =
                  2 * (q1 * q2) * (e * e) + 2 * (q1 + q2) * (e * e) + 2 * (e * e) := by
                have hA : (q1 + 1) * (q2 + 1) = q1 * q2 + (q1 + q2) + 1 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                have hB : 2 * (q1 + 1) * e * ((q2 + 1) * e) = 2 * ((q1 + 1) * (q2 + 1)) * (e * e) := by
                  calc 2 * (q1 + 1) * e * ((q2 + 1) * e)
                      = 2 * (q1 + 1) * (e * ((q2 + 1) * e)) := Nat.mul_assoc _ e _
                    _ = 2 * (q1 + 1) * ((q2 + 1) * (e * e)) := by
                        rw [← Nat.mul_assoc e (q2 + 1) e, Nat.mul_comm e (q2 + 1), Nat.mul_assoc (q2 + 1) e e]
                    _ = (2 * (q1 + 1) * (q2 + 1)) * (e * e) := (Nat.mul_assoc _ _ _).symm
                    _ = 2 * ((q1 + 1) * (q2 + 1)) * (e * e) := by rw [Nat.mul_assoc 2]
                rw [hB, hA, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one]
              rw [hprod_exp, ← hbe] at hprod
              have h3prod : 3 * n * n ≤ 6 * b * (e * e) + 6 * (q1 + q2) * (e * e) + 6 * (e * e) := by
                have h3' := Nat.mul_le_mul_left 3 hprod
                rw [Nat.mul_add, Nat.mul_add] at h3'
                have ha : 3 * (n * n) = 3 * n * n := (Nat.mul_assoc 3 n n).symm
                have hb' : 3 * (2 * b * (e * e)) = 6 * b * (e * e) := by
                  rw [← Nat.mul_assoc 3 (2 * b), ← Nat.mul_assoc 3 2 b]
                have hc : 3 * (2 * (q1 + q2) * (e * e)) = 6 * (q1 + q2) * (e * e) := by
                  rw [← Nat.mul_assoc 3 (2 * (q1 + q2)), ← Nat.mul_assoc 3 2 (q1 + q2)]
                have hd : 3 * (2 * (e * e)) = 6 * (e * e) := by rw [← Nat.mul_assoc 3 2]
                rw [ha, hb', hc, hd] at h3'; exact h3'
              have hee : e * e = (m * m - 1) + 2 * e := by
                have : e * e = m * m + 2 * m + 1 := hsq_exp
                dsimp only [e]; omega
              have h6bee : 6 * b * (e * e) = 6 * b * (m * m - 1) + 12 * b * e := by
                rw [hee, Nat.mul_add]
                congr 1
                rw [← Nat.mul_assoc (6 * b) 2 e, Nat.mul_assoc 6 b 2, Nat.mul_comm b 2, ← Nat.mul_assoc 6 2 b]
              have h12be : 12 * b * e ≤ 6 * n * e := Nat.mul_le_mul_right e (by omega)
              have h2q : 2 * (q1 + q2) * e ≤ 3 * n + 1 := by
                have h2q1e : 2 * (q1 * e) ≤ n + 1 := by omega
                have h2q2e : 2 * (q2 * e) ≤ 2 * n := by omega
                have hexp : 2 * (q1 + q2) * e = 2 * (q1 * e) + 2 * (q2 * e) := by
                  rw [Nat.mul_add 2 q1 q2, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
                omega
              have h6qe : 6 * (q1 + q2) * (e * e) ≤ 9 * n * e + 3 * e := by
                have h1 : 6 * (q1 + q2) * (e * e) = 3 * (2 * (q1 + q2) * e) * e := by
                  rw [← Nat.mul_assoc (6 * (q1 + q2)) e e, ← Nat.mul_assoc 3 (2 * (q1 + q2)) e, ← Nat.mul_assoc 3 2 (q1 + q2)]
                rw [h1]
                have h2 := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 3 h2q)
                have h3 : 3 * (3 * n + 1) * e = 9 * n * e + 3 * e := by
                  have : 3 * (3 * n + 1) = 9 * n + 3 := by omega
                  rw [this, Nat.add_mul]
                omega
              have htail : 15 * n * e + 3 * e + 6 * (e * e) ≤ 18 * n * m + 12 * n := by
                have hne1 : 15 * n * e = 15 * n * m + 15 * n := by
                  dsimp only [e]; rw [Nat.mul_add, Nat.mul_one]
                have h2ee : 2 * (e * e) ≤ 3 * n := by
                  have : e * e = m * m + 2 * m + 1 := hsq_exp
                  omega
                have h6ee : 6 * (e * e) ≤ 9 * n := by omega
                have h3e : 3 * e ≤ 3 * n := by omega
                have h15 : 15 * n ≤ 3 * n * m := by
                  have := Nat.mul_le_mul_left (3 * n) hm5
                  rw [Nat.mul_comm (3 * n) 5, ← Nat.mul_assoc] at this; omega
                have h153 : 15 * n * m + 3 * n * m = 18 * n * m := by
                  rw [← Nat.add_mul (15 * n) (3 * n) m]; congr 1; omega
                omega
              have h615 : 6 * n * e + 9 * n * e = 15 * n * e := by
                rw [← Nat.add_mul (6 * n) (9 * n) e]; congr 1; omega
              omega
        have h2r : 2 * ((3 * n * n + 3 * n - 3 * b * (m * m - 1)) + 1) =
                   6 * n * n + 6 * n - 6 * b * (m * m - 1) + 2 := by
          have h2a : 2 * (3 * n * n) = 6 * n * n := by
            rw [← Nat.mul_assoc 2 (3 * n) n, ← Nat.mul_assoc 2 3 n]
          have h2b : 2 * (3 * b * (m * m - 1)) = 6 * b * (m * m - 1) := by
            rw [← Nat.mul_assoc 2 (3 * b), ← Nat.mul_assoc 2 3 b]
          omega
        have h633 : 3 * n * n + 3 * n * n = 6 * n * n := by
          rw [← Nat.add_mul (3 * n) (3 * n) n]; congr 1; omega
        change 2 * ((3 * n * n + 3 * n - 3 * b * (m * m - 1)) + 1) ≤ 3 * n * n + 18 * n * m + 18 * n + 2
        omega

/-- **Unit-Step Matrix Multiplication Asymptotic Halving Corollary (`mm_succ_asymptotic_halving`):**
For EVERY `n ≥ 1`, ANY border-rank-`r0` algorithm for `⟨n, n, n⟩` over ANY field `F` extends to
`⟨n + 1, n + 1, n + 1⟩` with border rank `r0 + r1` where `2 * r1 ≤ 3 * n^2 + 18 * n * √n + 18 * n + 2`! -/
theorem mm_succ_asymptotic_halving {n r0 : Nat} (hn : 1 ≤ n)
    (h0 : HasBorderRankGen (mmTensor (F := F) n n n) r0) :
    ∃ r1 : Nat,
      HasBorderRankGen (mmTensor (F := F) (n + 1) (n + 1) (n + 1)) (r0 + r1) ∧
      2 * r1 ≤ 3 * n * n + 18 * n * natSqrt n + 18 * n + 2 := by
  rcases sh1_cube_asymptotic_halving (F := F) hn with ⟨r1, h1, hbd⟩
  exact ⟨r1, mm_succ_border_rank_le h0 h1, hbd⟩

end SchonhagePackingSection

end BoundaryBorderRank
