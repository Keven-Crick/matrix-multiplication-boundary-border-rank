import BoundaryBorderRank.BorderOps

/-!
# Characteristic-Free 1-Mode Concise & Koszul `(3, 1)` / `(5, 2)` Border-Rank Lower Bounds (`KoszulLB`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves three universal characteristic-free algebraic border-rank lower bounds over EVERY field `F`
(including `GF2`) via `fps_border_rank_lb_general`:
1. **`border_rank_ge_of_modeA_inj` / `modeB` / `modeC`**: 1-mode concise flattening bounds.
2. **`koszul31_border_rank_lb`**: Mode-A Koszul `(3, 1)` flattening bound `N ≤ 2 * r` (equivalently
   `r ≥ ⌈N / 2⌉`), valid over EVERY field `F` including `GF2`, proved via unit-coordinate cancellation
   of the 3-row Koszul syzygy `p₂ R₀ - p₁ R₁ + p₀ R₂ = 0` with zero characteristic restrictions.
3. **`koszul52_border_rank_lb`**: Mode-A Koszul `(5, 2)` flattening bound `N ≤ 6 * r` (equivalently
   `r ≥ ⌈N / 6⌉`), valid over EVERY field `F` including `GF2`, proved via exact Koszul-complex
   syzygy cancellation over `FPS F` using a minimum-degree nonzero coordinate `i0 : Fin 5`.
-/

namespace BoundaryBorderRank

section KoszulLB

variable {F : Type} [Field F]

/-! ## Helper: Degree-Induction Cancellation & `FPS` Rearrangement -/

private theorem removeIdx_zero_val {d : Nat} (k : Fin d) :
    (removeIdx ⟨0, Nat.zero_lt_succ d⟩ k).val = k.val + 1 := by
  unfold removeIdx
  have h : ¬ (k.val < 0) := Nat.not_lt_zero k.val
  simp [h]

private theorem removeIdx_last_val {d : Nat} (t : Fin d) :
    (removeIdx ⟨d, Nat.lt_succ_self d⟩ t).val = t.val := by
  unfold removeIdx
  simp [t.isLt]

/-- If `p : FPS F` has `p 0 ≠ 0` and `fpsMul p f d = 0` for all `d`, then `f d = 0` for all `d`. -/
theorem fps_eq_zero_of_mul_unit {p f : FPS F} (hp0 : p 0 ≠ 0)
    (h : ∀ d : Nat, fpsMul p f d = 0) : ∀ d : Nat, f d = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hd := h d
    unfold fpsMul at hd
    rw [finSum_split_idx ⟨0, Nat.zero_lt_succ d⟩] at hd
    have hrest : finSum d (fun k => p (removeIdx ⟨0, Nat.zero_lt_succ d⟩ k).val *
                                    f (d - (removeIdx ⟨0, Nat.zero_lt_succ d⟩ k).val)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero d
      · intro k
        rw [removeIdx_zero_val]
        have hlt : d - (k.val + 1) < d := by have := k.isLt; omega
        rw [ih _ hlt, Field.mul_zero]
    rw [hrest, Field.add_zero] at hd
    dsimp only at hd
    rw [Nat.sub_zero] at hd
    exact Field.mul_left_cancel hp0 (by rw [Field.mul_zero]; exact hd)

/-- Exact scalar-series multiplication by a constant `c : F` inside `FPS F`. -/
theorem fpsMul_const_left (c : F) (f : FPS F) (d : Nat) :
    fpsMul (fpsConst c) f d = c * f d := by
  unfold fpsMul fpsConst
  rw [finSum_split_idx ⟨0, Nat.zero_lt_succ d⟩]
  have hrest : finSum d (fun k =>
      (if (removeIdx ⟨0, Nat.zero_lt_succ d⟩ k).val = 0 then c else 0) *
      f (d - (removeIdx ⟨0, Nat.zero_lt_succ d⟩ k).val)) = 0 := by
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero d
    · intro k
      rw [removeIdx_zero_val]
      simp [Field.zero_mul]
  rw [hrest, Field.add_zero]; simp

theorem fpsMul_const_right (f : FPS F) (c : F) (d : Nat) :
    fpsMul f (fpsConst c) d = f d * c := by
  rw [fpsMul_comm, fpsMul_const_left, Field.mul_comm]

private theorem fpsMul_four_rearrange (a b c v : FPS F) (d : Nat) :
    fpsMul v (fpsMul (fpsMul a b) c) d = fpsMul (fpsMul a v) (fpsMul b c) d := by
  have h1 : fpsMul (fpsMul a b) c = fpsMul a (fpsMul b c) := funext (fpsMul_assoc a b c)
  rw [h1, ← fpsMul_assoc v a (fpsMul b c)]
  have h2 : fpsMul v a = fpsMul a v := funext (fpsMul_comm v a)
  rw [h2]

private theorem fpsMul_four_pull_v (a b c v : FPS F) (d : Nat) :
    fpsMul (fpsMul a (fpsMul b v)) c d = fpsMul (fpsMul (fpsMul a b) c) v d := by
  have h1 : fpsMul a (fpsMul b v) = fpsMul (fpsMul a b) v := funext (fun n => (fpsMul_assoc a b v n).symm)
  rw [h1, fpsMul_assoc (fpsMul a b) v c]
  have h2 : fpsMul v c = fpsMul c v := funext (fpsMul_comm v c)
  rw [h2, ← fpsMul_assoc (fpsMul a b) c v]

/-! ## Section 1: 1-Mode Concise Flattening Lower Bounds -/

/-- **Mode-A Concise Border-Rank Lower Bound (`border_rank_ge_of_modeA_inj`):**
If the Mode-A flattening `v ↦ (y, z) ↦ ∑_x v x * T x y z` is injective, then `dA ≤ r`. -/
theorem border_rank_ge_of_modeA_inj {dA dB dC r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (hinj : ∀ v : Fin dA → F,
      (∀ (y : Fin dB) (z : Fin dC), finSum dA (fun x => v x * T x y z) = 0) →
      ∀ x : Fin dA, v x = 0)
    (hBR : HasBorderRankGen T r) :
    dA ≤ r := by
  have hle : dA ≤ r * 1 := by
    let K : (Fin dA → F) → (Fin (dB * dC) → F) := fun v row =>
      let p := finToProd dB dC row
      finSum dA (fun x => v x * T x p.1 p.2)
    have hK_inj : ∀ v, (∀ row, K v row = 0) → ∀ col, v col = 0 := fun v hv =>
      hinj v (fun y z => by
        have h' := hv (prodToFin dB dC (y, z))
        dsimp only [K] at h'; rw [finToProd_prodToFin] at h'; exact h')
    apply fps_border_rank_lb_general (T := T) (K := K) hK_inj _ hBR
    intro D a b c hlo hhi
    refine ⟨fun k _ x => a k x, fun v hv row => ?_⟩
    let p := finToProd dB dC row
    dsimp only [K]
    have hsum_zero : finSum dA (fun x => fpsMul (v x) (fpsTensorEvalGen r a b c x p.1 p.2) D) = 0 := by
      have h1 : ∀ x : Fin dA,
          fpsMul (v x) (fpsTensorEvalGen r a b c x p.1 p.2) D =
          finSum r (fun k => fpsMul (fpsMul (a k x) (v x)) (fpsMul (b k p.1) (c k p.2)) D) := by
        intro x
        unfold fpsTensorEvalGen
        rw [fpsMul_finSum_right]
        apply finSum_congr; intro k
        exact fpsMul_four_rearrange (a k x) (b k p.1) (c k p.2) (v x) D
      rw [finSum_congr h1, finSum_swap]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero r
      · intro k
        rw [← fpsMul_finSum_left]
        have hcol0 : (fun t => finSum dA (fun x => fpsMul (a k x) (v x) t)) = fpsZero :=
          funext (fun t => hv k ⟨0, Nat.zero_lt_one⟩ t)
        rw [hcol0, fpsZero_mul]
    have hlead : ∀ x : Fin dA,
        fpsMul (v x) (fpsTensorEvalGen r a b c x p.1 p.2) D = v x 0 * T x p.1 p.2 := by
      intro x
      unfold fpsMul
      rw [finSum_split_idx ⟨0, Nat.zero_lt_succ D⟩]
      have hrest : finSum D (fun j =>
          v x (removeIdx ⟨0, Nat.zero_lt_succ D⟩ j).val *
          fpsTensorEvalGen r a b c x p.1 p.2 (D - (removeIdx ⟨0, Nat.zero_lt_succ D⟩ j).val)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero D
        · intro j
          rw [removeIdx_zero_val]
          have hlt : D - (j.val + 1) < D := by have := j.isLt; omega
          rw [hlo x p.1 p.2 _ hlt, Field.mul_zero]
      rw [hrest, Field.add_zero]
      dsimp only; rw [Nat.sub_zero, hhi x p.1 p.2]
    rw [finSum_congr hlead] at hsum_zero
    exact hsum_zero
  omega

theorem border_rank_ge_of_modeB_inj {dA dB dC r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (hinj : ∀ v : Fin dB → F,
      (∀ (x : Fin dA) (z : Fin dC), finSum dB (fun y => v y * T x y z) = 0) →
      ∀ y : Fin dB, v y = 0)
    (hBR : HasBorderRankGen T r) :
    dB ≤ r :=
  border_rank_ge_of_modeA_inj (T := fun y z x => T x y z)
    (fun v hv => hinj v (fun x z => hv z x)) (hasBorderRankGen_cycle_ABC hBR)

theorem border_rank_ge_of_modeC_inj {dA dB dC r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (hinj : ∀ v : Fin dC → F,
      (∀ (x : Fin dA) (y : Fin dB), finSum dC (fun z => v z * T x y z) = 0) →
      ∀ z : Fin dC, v z = 0)
    (hBR : HasBorderRankGen T r) :
    dC ≤ r :=
  border_rank_ge_of_modeA_inj (T := fun z x y => T x y z)
    (fun v hv => hinj v (fun x y => hv x y)) (hasBorderRankGen_cycle_ABC (hasBorderRankGen_cycle_ABC hBR))

/-! ## Section 2: General Mode-A Koszul `(3, 1)` Flattening Lower Bound (`N ≤ 2 * r`, ALL Fields `F`) -/

/-- Projected slice `S_s y z = ∑_x P s x * T x y z`. -/
def projSlice {dA dB dC m : Nat} (P : Fin m → Fin dA → F)
    (T : Fin dA → Fin dB → Fin dC → F) (s : Fin m) (y : Fin dB) (z : Fin dC) : F :=
  finSum dA (fun x => P s x * T x y z)

/-- The `3 dC × 3 dB` Koszul `(3, 1)` flattening matrix applied to `v : Fin 3 → Fin dB → F`:
- Row block `0` (`(0, 1)`): `S_1(v 0) - S_0(v 1)`
- Row block `1` (`(0, 2)`): `S_2(v 0) - S_0(v 2)`
- Row block `2` (`(1, 2)`): `S_2(v 1) - S_1(v 2)`. -/
def koszul31Apply {dB dC : Nat} (S : Fin 3 → Fin dB → Fin dC → F)
    (v : Fin 3 → Fin dB → F) (rb : Fin 3) (z : Fin dC) : F :=
  match rb.val with
  | 0 => finSum dB (fun y => S ⟨1, by omega⟩ y z * v ⟨0, by omega⟩ y) -
         finSum dB (fun y => S ⟨0, by omega⟩ y z * v ⟨1, by omega⟩ y)
  | 1 => finSum dB (fun y => S ⟨2, by omega⟩ y z * v ⟨0, by omega⟩ y) -
         finSum dB (fun y => S ⟨0, by omega⟩ y z * v ⟨2, by omega⟩ y)
  | _ => finSum dB (fun y => S ⟨2, by omega⟩ y z * v ⟨1, by omega⟩ y) -
         finSum dB (fun y => S ⟨1, by omega⟩ y z * v ⟨2, by omega⟩ y)

/-- **Universal Characteristic-Free Mode-A Koszul `(3, 1)` Lower Bound (`koszul31_border_rank_lb`):**
For EVERY field `F` (including `GF2`), ANY tensor `T : Fin dA → Fin dB → Fin dC → F`,
ANY projection `P : Fin 3 → Fin dA → F`, and ANY `N` column indices `colIdx : Fin N → Fin 3 × Fin dB`
on which `koszul31Apply (projSlice P T)` is injective (for vectors supported on `colIdx`):
`HasBorderRankGen T r → N ≤ 2 * r` (equivalently `r ≥ ⌈N / 2⌉`)! -/
theorem koszul31_border_rank_lb {dA dB dC N r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (P : Fin 3 → Fin dA → F)
    (colIdx : Fin N → Fin 3 × Fin dB)
    (hK_inj : ∀ u : Fin N → F,
      let v : Fin 3 → Fin dB → F := fun s y =>
        finSum N (fun j => if colIdx j = (s, y) then u j else 0)
      (∀ (rb : Fin 3) (z : Fin dC), koszul31Apply (projSlice P T) v rb z = 0) →
      ∀ j : Fin N, u j = 0)
    (hBR : HasBorderRankGen T r) :
    N ≤ 2 * r := by
  have hle : N ≤ r * 2 := by
    let S := projSlice P T
    let liftU : (Fin N → F) → (Fin 3 → Fin dB → F) := fun u s y =>
      finSum N (fun j => if colIdx j = (s, y) then u j else 0)
    let K : (Fin N → F) → (Fin (3 * dC) → F) := fun u row =>
      let pr := finToProd 3 dC row
      koszul31Apply S (liftU u) pr.1 pr.2
    have hK_inj' : ∀ u, (∀ row, K u row = 0) → ∀ j, u j = 0 := fun u hu =>
      hK_inj u (fun rb z => by
        have h' := hu (prodToFin 3 dC (rb, z))
        dsimp only [K] at h'; rw [finToProd_prodToFin] at h'; exact h')
    apply fps_border_rank_lb_general (T := T) (K := K) hK_inj' _ hBR
    intro D a b c hlo hhi
    have hterm : ∀ k : Fin r,
        ∃ (Rk : Fin 2 → Fin N → FPS F),
          ∀ (u : Fin N → FPS F),
            (∀ (t : Fin 2) (d : Nat), finSum N (fun j => fpsMul (Rk t j) (u j) d) = 0) →
            let p : Fin 3 → FPS F := fun s d => finSum dA (fun x => P s x * a k x d)
            let Bdot : Fin 3 → FPS F := fun s d =>
              finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) d else 0)
            (∀ d, fpsMul (p ⟨1, by omega⟩) (Bdot ⟨0, by omega⟩) d -
                  fpsMul (p ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩) d = 0) ∧
            (∀ d, fpsMul (p ⟨2, by omega⟩) (Bdot ⟨0, by omega⟩) d -
                  fpsMul (p ⟨0, by omega⟩) (Bdot ⟨2, by omega⟩) d = 0) ∧
            (∀ d, fpsMul (p ⟨2, by omega⟩) (Bdot ⟨1, by omega⟩) d -
                  fpsMul (p ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩) d = 0) := by
      intro k
      let p : Fin 3 → FPS F := fun s d => finSum dA (fun x => P s x * a k x d)
      let rowPair : Fin 3 → Fin 3 → Fin N → FPS F := fun s1 s2 j d =>
        (if (colIdx j).1 = s1 then fpsMul (p s2) (b k (colIdx j).2) d else 0) -
        (if (colIdx j).1 = s2 then fpsMul (p s1) (b k (colIdx j).2) d else 0)
      have hrow_eval : ∀ (s1 s2 : Fin 3) (u : Fin N → FPS F) (d : Nat),
          finSum N (fun j => fpsMul (rowPair s1 s2 j) (u j) d) =
          fpsMul (p s2) (fun n => finSum N (fun j => if (colIdx j).1 = s1 then fpsMul (b k (colIdx j).2) (u j) n else 0)) d -
          fpsMul (p s1) (fun n => finSum N (fun j => if (colIdx j).1 = s2 then fpsMul (b k (colIdx j).2) (u j) n else 0)) d := by
        intro s1 s2 u d
        rw [fpsMul_finSum_right, fpsMul_finSum_right, ← finSum_sub]
        apply finSum_congr; intro j
        have hrj : rowPair s1 s2 j =
            fpsSub (fun n => if (colIdx j).1 = s1 then fpsMul (p s2) (b k (colIdx j).2) n else 0)
                   (fun n => if (colIdx j).1 = s2 then fpsMul (p s1) (b k (colIdx j).2) n else 0) := rfl
        rw [hrj, fpsSub_mul]
        congr 1
        · by_cases h1 : (colIdx j).1 = s1
          · simp only [h1, ↓reduceIte]; exact fpsMul_assoc _ _ _ d
          · simp only [h1, ↓reduceIte]
            have hz1 : (fun _ : Nat => (0 : F)) = fpsZero := rfl
            rw [hz1, fpsZero_mul, fpsMul_zero]
        · by_cases h2 : (colIdx j).1 = s2
          · simp only [h2, ↓reduceIte]; exact fpsMul_assoc _ _ _ d
          · simp only [h2, ↓reduceIte]
            have hz2 : (fun _ : Nat => (0 : F)) = fpsZero := rfl
            rw [hz2, fpsZero_mul, fpsMul_zero]
      by_cases hnz : ∃ d : Nat, ∃ s : Fin 3, p s d ≠ 0
      · obtain ⟨ms, ⟨s0, hs0⟩, hmin⟩ := nat_exists_min (fun d => ∃ s : Fin 3, p s d ≠ 0) hnz
        have hlt0 : ∀ (s : Fin 3) (d : Nat), d < ms → p s d = 0 := fun s d hd =>
          Classical.byContradiction fun h => hmin d hd ⟨s, h⟩
        let p' : Fin 3 → FPS F := fun s => fpsShift ms (p s)
        have hp'0 : p' s0 0 ≠ 0 := by dsimp only [p', fpsShift]; rw [Nat.zero_add]; exact hs0
        have hp_eq : ∀ s : Fin 3, p s = fpsShiftUp ms (p' s) := fun s => by
          funext d; by_cases hd : d < ms
          · rw [fpsShiftUp_lt ms _ hd]; exact hlt0 s d hd
          · rw [fpsShiftUp_ge ms _ (by omega)]; dsimp only [p', fpsShift]
            have h1 : d - ms + ms = d := by omega
            rw [h1]
        have hsyz : ∀ (B0 B1 B2 : FPS F) (d : Nat),
            fpsMul (p' ⟨2, by omega⟩) (fpsSub (fpsMul (p ⟨1, by omega⟩) B0) (fpsMul (p ⟨0, by omega⟩) B1)) d -
            fpsMul (p' ⟨1, by omega⟩) (fpsSub (fpsMul (p ⟨2, by omega⟩) B0) (fpsMul (p ⟨0, by omega⟩) B2)) d +
            fpsMul (p' ⟨0, by omega⟩) (fpsSub (fpsMul (p ⟨2, by omega⟩) B1) (fpsMul (p ⟨1, by omega⟩) B2)) d = 0 := by
          intro B0 B1 B2 d
          rw [fpsMul_sub, fpsMul_sub, fpsMul_sub]
          have hcomm : ∀ (i j : Fin 3) (B : FPS F),
              fpsMul (p' i) (fpsMul (p j) B) d = fpsMul (p' j) (fpsMul (p i) B) d := by
            intro i j B
            rw [hp_eq j, hp_eq i, ← fpsMul_assoc, ← fpsMul_assoc]
            have heq : fpsMul (p' i) (fpsShiftUp ms (p' j)) = fpsMul (p' j) (fpsShiftUp ms (p' i)) := by
              funext n; rw [fpsMul_shiftUp_right, fpsMul_shiftUp_right]
              unfold fpsShiftUp; by_cases hn : n < ms
              · simp [hn]
              · simp only [hn, ↓reduceIte]; exact fpsMul_comm (p' i) (p' j) (n - ms)
            rw [heq]
          rw [hcomm ⟨2, by omega⟩ ⟨1, by omega⟩ B0, hcomm ⟨2, by omega⟩ ⟨0, by omega⟩ B1,
              hcomm ⟨1, by omega⟩ ⟨0, by omega⟩ B2]
          simp only [Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
          let t0 := fpsMul (p' ⟨1, by omega⟩) (fpsMul (p ⟨2, by omega⟩) B0) d
          let t1 := fpsMul (p' ⟨0, by omega⟩) (fpsMul (p ⟨2, by omega⟩) B1) d
          let t2 := fpsMul (p' ⟨0, by omega⟩) (fpsMul (p ⟨1, by omega⟩) B2) d
          change (t0 + -t1) + (-t0 + t2) + (t1 + -t2) = 0
          have hr : (t0 + -t1) + (-t0 + t2) + (t1 + -t2) =
                    (t0 + -t0) + (t1 + -t1) + (t2 + -t2) := by ac_rfl
          rw [hr, Field.add_neg_cancel, Field.add_neg_cancel, Field.add_neg_cancel,
              Field.add_zero, Field.add_zero]
        rcases s0 with ⟨sv, hsv⟩
        match sv with
        | 0 =>
          refine ⟨fun t => if t.val = 0 then rowPair ⟨0, by omega⟩ ⟨1, by omega⟩
                           else rowPair ⟨0, by omega⟩ ⟨2, by omega⟩, fun u hu => ?_⟩
          let Bdot : Fin 3 → FPS F := fun s d =>
            finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) d else 0)
          have h01 : ∀ d, fpsMul (p ⟨1, by omega⟩) (Bdot ⟨0, by omega⟩) d -
                          fpsMul (p ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩) d = 0 := fun d => by
            have h := hu ⟨0, by omega⟩ d; simp only [↓reduceIte] at h; rw [hrow_eval] at h; exact h
          have h02 : ∀ d, fpsMul (p ⟨2, by omega⟩) (Bdot ⟨0, by omega⟩) d -
                          fpsMul (p ⟨0, by omega⟩) (Bdot ⟨2, by omega⟩) d = 0 := fun d => by
            have h := hu ⟨1, by omega⟩ d; simp only [Nat.reduceEqDiff, ↓reduceIte] at h; rw [hrow_eval] at h; exact h
          refine ⟨h01, h02, fps_eq_zero_of_mul_unit hp'0 (fun d => ?_)⟩
          have hs := hsyz (Bdot ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩) d
          have hz01 : fpsSub (fpsMul (p ⟨1, by omega⟩) (Bdot ⟨0, by omega⟩))
                             (fpsMul (p ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩)) = fpsZero := funext h01
          have hz02 : fpsSub (fpsMul (p ⟨2, by omega⟩) (Bdot ⟨0, by omega⟩))
                             (fpsMul (p ⟨0, by omega⟩) (Bdot ⟨2, by omega⟩)) = fpsZero := funext h02
          rw [hz01, hz02, fpsMul_zero, fpsMul_zero, Field.sub_zero, Field.zero_add] at hs
          exact hs
        | 1 =>
          refine ⟨fun t => if t.val = 0 then rowPair ⟨0, by omega⟩ ⟨1, by omega⟩
                           else rowPair ⟨1, by omega⟩ ⟨2, by omega⟩, fun u hu => ?_⟩
          let Bdot : Fin 3 → FPS F := fun s d =>
            finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) d else 0)
          have h01 : ∀ d, fpsMul (p ⟨1, by omega⟩) (Bdot ⟨0, by omega⟩) d -
                          fpsMul (p ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩) d = 0 := fun d => by
            have h := hu ⟨0, by omega⟩ d; simp only [↓reduceIte] at h; rw [hrow_eval] at h; exact h
          have h12 : ∀ d, fpsMul (p ⟨2, by omega⟩) (Bdot ⟨1, by omega⟩) d -
                          fpsMul (p ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩) d = 0 := fun d => by
            have h := hu ⟨1, by omega⟩ d; simp only [Nat.reduceEqDiff, ↓reduceIte] at h; rw [hrow_eval] at h; exact h
          refine ⟨h01, fps_eq_zero_of_mul_unit hp'0 (fun d => ?_), h12⟩
          have hs := hsyz (Bdot ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩) d
          have hz01 : fpsSub (fpsMul (p ⟨1, by omega⟩) (Bdot ⟨0, by omega⟩))
                             (fpsMul (p ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩)) = fpsZero := funext h01
          have hz12 : fpsSub (fpsMul (p ⟨2, by omega⟩) (Bdot ⟨1, by omega⟩))
                             (fpsMul (p ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩)) = fpsZero := funext h12
          rw [hz01, hz12, fpsMul_zero, fpsMul_zero, Field.zero_sub, Field.add_zero] at hs
          exact Field.neg_eq_zero_iff.mp hs
        | 2 =>
          refine ⟨fun t => if t.val = 0 then rowPair ⟨0, by omega⟩ ⟨2, by omega⟩
                           else rowPair ⟨1, by omega⟩ ⟨2, by omega⟩, fun u hu => ?_⟩
          let Bdot : Fin 3 → FPS F := fun s d =>
            finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) d else 0)
          have h02 : ∀ d, fpsMul (p ⟨2, by omega⟩) (Bdot ⟨0, by omega⟩) d -
                          fpsMul (p ⟨0, by omega⟩) (Bdot ⟨2, by omega⟩) d = 0 := fun d => by
            have h := hu ⟨0, by omega⟩ d; simp only [↓reduceIte] at h; rw [hrow_eval] at h; exact h
          have h12 : ∀ d, fpsMul (p ⟨2, by omega⟩) (Bdot ⟨1, by omega⟩) d -
                          fpsMul (p ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩) d = 0 := fun d => by
            have h := hu ⟨1, by omega⟩ d; simp only [Nat.reduceEqDiff, ↓reduceIte] at h; rw [hrow_eval] at h; exact h
          refine ⟨fps_eq_zero_of_mul_unit hp'0 (fun d => ?_), h02, h12⟩
          have hs := hsyz (Bdot ⟨0, by omega⟩) (Bdot ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩) d
          have hz02 : fpsSub (fpsMul (p ⟨2, by omega⟩) (Bdot ⟨0, by omega⟩))
                             (fpsMul (p ⟨0, by omega⟩) (Bdot ⟨2, by omega⟩)) = fpsZero := funext h02
          have hz12 : fpsSub (fpsMul (p ⟨2, by omega⟩) (Bdot ⟨1, by omega⟩))
                             (fpsMul (p ⟨1, by omega⟩) (Bdot ⟨2, by omega⟩)) = fpsZero := funext h12
          rw [hz02, hz12, fpsMul_zero, fpsMul_zero, Field.sub_zero, Field.add_zero] at hs
          exact hs
      · have hp0 : ∀ s : Fin 3, (fun d => finSum dA (fun x => P s x * a k x d)) = fpsZero := fun s =>
          funext fun d => Classical.byContradiction fun h => hnz ⟨d, s, h⟩
        refine ⟨fun _ _ => fpsZero, fun u _ => ?_⟩
        refine ⟨fun d => by dsimp only; rw [hp0 _, hp0 _, fpsZero_mul, fpsZero_mul, Field.sub_self],
                fun d => by dsimp only; rw [hp0 _, hp0 _, fpsZero_mul, fpsZero_mul, Field.sub_self],
                fun d => by dsimp only; rw [hp0 _, hp0 _, fpsZero_mul, fpsZero_mul, Field.sub_self]⟩
    let R : Fin r → Fin 2 → Fin N → FPS F := fun k => Classical.choose (hterm k)
    have hR := fun k => Classical.choose_spec (hterm k)
    refine ⟨R, fun u hu row => ?_⟩
    let pr := finToProd 3 dC row
    let rb := pr.1; let z := pr.2
    have hpair : ∀ (s1 s2 : Fin 3),
        (∀ k d,
          let p : Fin 3 → FPS F := fun s n => finSum dA (fun x => P s x * a k x n)
          let Bdot : Fin 3 → FPS F := fun s n =>
            finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) n else 0)
          fpsMul (p s2) (Bdot s1) d - fpsMul (p s1) (Bdot s2) d = 0) →
        finSum dB (fun y => S s2 y z * liftU (fun j => u j 0) s1 y) -
        finSum dB (fun y => S s1 y z * liftU (fun j => u j 0) s2 y) = 0 := by
      intro s1 s2 hkz
      have hcollapse : ∀ (sa sb : Fin 3),
          finSum dB (fun y => S sb y z * liftU (fun j => u j 0) sa y) =
          finSum N (fun j => if (colIdx j).1 = sa then S sb (colIdx j).2 z * u j 0 else 0) := by
        intro sa sb; dsimp only [liftU]
        have h1 : ∀ y : Fin dB, S sb y z * finSum N (fun j => if colIdx j = (sa, y) then u j 0 else 0) =
            finSum N (fun j => if colIdx j = (sa, y) then S sb y z * u j 0 else 0) := fun y => by
          rw [← finSum_mul_left]; apply finSum_congr; intro j
          by_cases h : colIdx j = (sa, y) <;> simp [h, Field.mul_zero]
        rw [finSum_congr h1, finSum_swap]
        apply finSum_congr; intro j
        by_cases h1' : (colIdx j).1 = sa
        · simp only [h1', ↓reduceIte]
          have h2 : ∀ y : Fin dB, (if colIdx j = (sa, y) then S sb y z * u j 0 else 0) =
              if y = (colIdx j).2 then S sb y z * u j 0 else 0 := fun y =>
            ite_congr (propext ⟨fun h => (congrArg Prod.snd h).symm, fun h => Prod.ext h1' h.symm⟩)
              (fun _ => rfl) (fun _ => rfl)
          rw [finSum_congr h2, finSum_ite_eq]
        · simp only [h1', ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro y; have hp : colIdx j ≠ (sa, y) := fun h => h1' (congrArg Prod.fst h); simp [hp]
      rw [hcollapse s1 s2, hcollapse s2 s1]
      have hEvalS : ∀ (sa sb : Fin 3),
          finSum r (fun k =>
            let p : Fin 3 → FPS F := fun s n => finSum dA (fun x => P s x * a k x n)
            let Bdot : Fin 3 → FPS F := fun s n =>
              finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) n else 0)
            fpsMul (fpsMul (p sb) (Bdot sa)) (c k z) D) =
          finSum N (fun j => if (colIdx j).1 = sa then S sb (colIdx j).2 z * u j 0 else 0) := by
        intro sa sb
        have hstep : ∀ k : Fin r,
            fpsMul (fpsMul (fun n => finSum dA (fun x => P sb x * a k x n))
                           (fun n => finSum N (fun j => if (colIdx j).1 = sa then fpsMul (b k (colIdx j).2) (u j) n else 0)))
                   (c k z) D =
            finSum N (fun j => if (colIdx j).1 = sa then
              finSum dA (fun x => P sb x * fpsMul (fpsMul (fpsMul (a k x) (b k (colIdx j).2)) (c k z)) (u j) D) else 0) := by
          intro k
          have h1 : fpsMul (fun n => finSum dA (fun x => P sb x * a k x n))
                           (fun n => finSum N (fun j => if (colIdx j).1 = sa then fpsMul (b k (colIdx j).2) (u j) n else 0)) =
                    fun n => finSum N (fun j => if (colIdx j).1 = sa then
                      finSum dA (fun x => P sb x * fpsMul (a k x) (fpsMul (b k (colIdx j).2) (u j)) n) else 0) := by
            funext n; rw [fpsMul_finSum_right]; apply finSum_congr; intro j
            by_cases hj : (colIdx j).1 = sa
            · simp only [hj, ↓reduceIte]; rw [fpsMul_finSum_left]; apply finSum_congr; intro x
              unfold fpsMul; rw [← finSum_mul_left]; apply finSum_congr; intro t; rw [Field.mul_assoc]
            · simp only [hj, ↓reduceIte]; have hz : (fun _ : Nat => (0 : F)) = fpsZero := rfl; rw [hz, fpsMul_zero]
          rw [h1, fpsMul_finSum_left]; apply finSum_congr; intro j
          by_cases hj : (colIdx j).1 = sa
          · simp only [hj, ↓reduceIte]; rw [fpsMul_finSum_left]; apply finSum_congr; intro x
            have hsc : fpsMul (fun n => P sb x * fpsMul (a k x) (fpsMul (b k (colIdx j).2) (u j)) n) (c k z) D =
                       P sb x * fpsMul (fpsMul (a k x) (fpsMul (b k (colIdx j).2) (u j))) (c k z) D := by
              unfold fpsMul; rw [← finSum_mul_left]; apply finSum_congr; intro t; rw [Field.mul_assoc]
            rw [hsc, fpsMul_four_pull_v]
          · simp only [hj, ↓reduceIte]; have hz : (fun _ : Nat => (0 : F)) = fpsZero := rfl; rw [hz, fpsZero_mul]
        rw [finSum_congr hstep, finSum_swap]; apply finSum_congr; intro j
        by_cases hj : (colIdx j).1 = sa
        · simp only [hj, ↓reduceIte]; rw [finSum_swap]; unfold S projSlice; rw [← finSum_mul_right]
          apply finSum_congr; intro x; rw [finSum_mul_left, Field.mul_assoc]; congr 1
          rw [← fpsMul_finSum_left]
          change fpsMul (fpsTensorEvalGen r a b c x (colIdx j).2 z) (u j) D = T x (colIdx j).2 z * u j 0
          unfold fpsMul; rw [finSum_split_idx ⟨D, Nat.lt_succ_self D⟩]
          have hrest : finSum D (fun t =>
              fpsTensorEvalGen r a b c x (colIdx j).2 z (removeIdx ⟨D, Nat.lt_succ_self D⟩ t).val *
              u j (D - (removeIdx ⟨D, Nat.lt_succ_self D⟩ t).val)) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero D
            · intro t; rw [removeIdx_last_val, hlo x (colIdx j).2 z t.val t.isLt, Field.zero_mul]
          rw [hrest, Field.add_zero]; dsimp only; rw [Nat.sub_self, hhi x (colIdx j).2 z]
        · simp only [hj, ↓reduceIte]; exact finSum_const_zero r
      rw [← hEvalS s1 s2, ← hEvalS s2 s1, ← finSum_sub]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero r
      · intro k
        rw [← fpsSub_mul]
        have hz : fpsSub (fpsMul (fun n => finSum dA (fun x => P s2 x * a k x n))
                                 (fun n => finSum N (fun j => if (colIdx j).1 = s1 then fpsMul (b k (colIdx j).2) (u j) n else 0)))
                         (fpsMul (fun n => finSum dA (fun x => P s1 x * a k x n))
                                 (fun n => finSum N (fun j => if (colIdx j).1 = s2 then fpsMul (b k (colIdx j).2) (u j) n else 0))) =
                  fpsZero := funext (hkz k)
        rw [hz, fpsZero_mul]
    show koszul31Apply S (liftU (fun j => u j 0)) rb z = 0
    rcases rb with ⟨rv, hrv⟩
    unfold koszul31Apply
    match rv with
    | 0 => exact hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (fun k => (hR k u (hu k)).1)
    | 1 => exact hpair ⟨0, by omega⟩ ⟨2, by omega⟩ (fun k => (hR k u (hu k)).2.1)
    | 2 => exact hpair ⟨1, by omega⟩ ⟨2, by omega⟩ (fun k => (hR k u (hu k)).2.2)
  omega

/-! ## Section 3: General Mode-A Koszul `(5, 2)` Flattening Lower Bound (`N ≤ 6 * r`, ALL Fields `F`) -/

/-- The `10` ordered triples `(i < j < k)` in `Fin 5`, indexed by `Fin 10`. -/
def triple5 : Fin 10 → Fin 5 × Fin 5 × Fin 5
  | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩)
  | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
  | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨4, by omega⟩)
  | ⟨3, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | ⟨4, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)
  | ⟨5, _⟩ => (⟨0, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  | ⟨6, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩)
  | ⟨7, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩)
  | ⟨8, _⟩ => (⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)
  | ⟨9, _⟩ => (⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩)

/-- Index in `Fin 10` of an ordered pair `(a < b)` in `Fin 5`. -/
def pair5Idx (a b : Fin 5) : Fin 10 :=
  match a.val, b.val with
  | 0, 1 => ⟨0, by omega⟩ | 0, 2 => ⟨1, by omega⟩ | 0, 3 => ⟨2, by omega⟩ | 0, 4 => ⟨3, by omega⟩
  | 1, 2 => ⟨4, by omega⟩ | 1, 3 => ⟨5, by omega⟩ | 1, 4 => ⟨6, by omega⟩
  | 2, 3 => ⟨7, by omega⟩ | 2, 4 => ⟨8, by omega⟩
  | _, _ => ⟨9, by omega⟩

/-- Index in `Fin 10` of an ordered triple `(a < b < c)` in `Fin 5`. -/
def triple5Idx (a b c : Fin 5) : Fin 10 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => ⟨0, by omega⟩ | 0, 1, 3 => ⟨1, by omega⟩ | 0, 1, 4 => ⟨2, by omega⟩
  | 0, 2, 3 => ⟨3, by omega⟩ | 0, 2, 4 => ⟨4, by omega⟩ | 0, 3, 4 => ⟨5, by omega⟩
  | 1, 2, 3 => ⟨6, by omega⟩ | 1, 2, 4 => ⟨7, by omega⟩ | 1, 3, 4 => ⟨8, by omega⟩
  | _, _, _ => ⟨9, by omega⟩

/-- Koszul `(5, 2)` flattening on triple `(a < b < c)`:
`(p ∧ v)_{a,b,c} = S_a(v_{b,c}) - S_b(v_{a,c}) + S_c(v_{a,b})`. -/
def koszul52Apply {dB dC : Nat} (S : Fin 5 → Fin dB → Fin dC → F)
    (v : Fin 10 → Fin dB → F) (rb : Fin 10) (z : Fin dC) : F :=
  let x0 := (triple5 rb).1
  let x1 := (triple5 rb).2.1
  let x2 := (triple5 rb).2.2
  finSum dB (fun y => S x0 y z * v (pair5Idx x1 x2) y) -
  finSum dB (fun y => S x1 y z * v (pair5Idx x0 x2) y) +
  finSum dB (fun y => S x2 y z * v (pair5Idx x0 x1) y)

/-- The `6` triple-indices in `Fin 10` containing a chosen coordinate `i0 : Fin 5`. -/
private def triplesWith (i0 : Fin 5) (t : Fin 6) : Fin 10 :=
  match i0.val, t.val with
  | 0, 0 => ⟨0, by omega⟩ | 0, 1 => ⟨1, by omega⟩ | 0, 2 => ⟨2, by omega⟩
  | 0, 3 => ⟨3, by omega⟩ | 0, 4 => ⟨4, by omega⟩ | 0, _ => ⟨5, by omega⟩
  | 1, 0 => ⟨0, by omega⟩ | 1, 1 => ⟨1, by omega⟩ | 1, 2 => ⟨2, by omega⟩
  | 1, 3 => ⟨6, by omega⟩ | 1, 4 => ⟨7, by omega⟩ | 1, _ => ⟨8, by omega⟩
  | 2, 0 => ⟨0, by omega⟩ | 2, 1 => ⟨3, by omega⟩ | 2, 2 => ⟨4, by omega⟩
  | 2, 3 => ⟨6, by omega⟩ | 2, 4 => ⟨7, by omega⟩ | 2, _ => ⟨9, by omega⟩
  | 3, 0 => ⟨1, by omega⟩ | 3, 1 => ⟨3, by omega⟩ | 3, 2 => ⟨5, by omega⟩
  | 3, 3 => ⟨6, by omega⟩ | 3, 4 => ⟨8, by omega⟩ | 3, _ => ⟨9, by omega⟩
  | _, 0 => ⟨2, by omega⟩ | _, 1 => ⟨4, by omega⟩ | _, 2 => ⟨5, by omega⟩
  | _, 3 => ⟨7, by omega⟩ | _, 4 => ⟨8, by omega⟩ | _, _ => ⟨9, by omega⟩

/-- Exact 4-term Koszul syzygy on any 4 indices `i0, i1, i2, i3` in `Fin 5`:
`p' i0 * R(i1,i2,i3) - p' i1 * R(i0,i2,i3) + p' i2 * R(i0,i1,i3) - p' i3 * R(i0,i1,i2) = 0`. -/
private theorem koszul52_syzygy4 (ms : Nat) (p' : Fin 5 → FPS F) (B : Fin 10 → FPS F)
    (i0 i1 i2 i3 : Fin 5) (d : Nat) :
    let p : Fin 5 → FPS F := fun s => fpsShiftUp ms (p' s)
    let R : Fin 5 → Fin 5 → Fin 5 → FPS F := fun a b c =>
      fpsAdd (fpsSub (fpsMul (p a) (B (pair5Idx b c))) (fpsMul (p b) (B (pair5Idx a c))))
             (fpsMul (p c) (B (pair5Idx a b)))
    fpsMul (p' i0) (R i1 i2 i3) d - fpsMul (p' i1) (R i0 i2 i3) d +
    fpsMul (p' i2) (R i0 i1 i3) d - fpsMul (p' i3) (R i0 i1 i2) d = 0 := by
  intro p R
  have hcomm : ∀ (a b : Fin 5) (g : FPS F),
      fpsMul (p' a) (fpsMul (p b) g) d = fpsMul (p' b) (fpsMul (p a) g) d := by
    intro a b g; dsimp only [p]
    rw [← fpsMul_assoc, ← fpsMul_assoc]
    have heq : fpsMul (p' a) (fpsShiftUp ms (p' b)) = fpsMul (p' b) (fpsShiftUp ms (p' a)) := by
      funext n; rw [fpsMul_shiftUp_right, fpsMul_shiftUp_right]
      unfold fpsShiftUp; by_cases hn : n < ms
      · simp [hn]
      · simp only [hn, ↓reduceIte]; exact fpsMul_comm (p' a) (p' b) (n - ms)
    rw [heq]
  dsimp only [R]
  rw [fpsMul_add, fpsMul_sub, fpsMul_add, fpsMul_sub, fpsMul_add, fpsMul_sub, fpsMul_add, fpsMul_sub]
  rw [hcomm i1 i0 (B (pair5Idx i2 i3)),
      hcomm i2 i0 (B (pair5Idx i1 i3)),
      hcomm i3 i0 (B (pair5Idx i1 i2)),
      hcomm i2 i1 (B (pair5Idx i0 i3)),
      hcomm i3 i1 (B (pair5Idx i0 i2)),
      hcomm i3 i2 (B (pair5Idx i0 i1))]
  let x0 := fpsMul (p' i0) (fpsMul (p i1) (B (pair5Idx i2 i3))) d
  let x1 := fpsMul (p' i0) (fpsMul (p i2) (B (pair5Idx i1 i3))) d
  let x2 := fpsMul (p' i0) (fpsMul (p i3) (B (pair5Idx i1 i2))) d
  let x3 := fpsMul (p' i1) (fpsMul (p i2) (B (pair5Idx i0 i3))) d
  let x4 := fpsMul (p' i1) (fpsMul (p i3) (B (pair5Idx i0 i2))) d
  let x5 := fpsMul (p' i2) (fpsMul (p i3) (B (pair5Idx i0 i1))) d
  change (x0 - x1 + x2) - (x0 - x3 + x4) + (x1 - x3 + x5) - (x2 - x4 + x5) = 0
  simp only [Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg]
  have hr : ((x0 + -x1) + x2) + ((-x0 + x3) + -x4) + ((x1 + -x3) + x5) + ((-x2 + x4) + -x5) =
            (x0 + -x0) + (x1 + -x1) + (x2 + -x2) + (x3 + -x3) + (x4 + -x4) + (x5 + -x5) := by ac_rfl
  rw [hr, Field.add_neg_cancel, Field.add_neg_cancel, Field.add_neg_cancel,
      Field.add_neg_cancel, Field.add_neg_cancel, Field.add_neg_cancel]
  simp [Field.add_zero]

/-- Standalone fast deduction: if `R : Fin 10 → FPS F` satisfies the `5` 4-term Koszul syzygies
and vanishes on the `6` triples `triplesWith i0 t`, then `R rb = fpsZero` for ALL `rb : Fin 10`! -/
private theorem koszul52_all_zero_of_triplesWith (p' : Fin 5 → FPS F) (R : Fin 10 → FPS F)
    (i0 : Fin 5) (hp'0 : p' i0 0 ≠ 0)
    (hR0 : ∀ t : Fin 6, R (triplesWith i0 t) = fpsZero)
    (hsz0123 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (R ⟨6,by omega⟩) d - fpsMul (p' ⟨1,by omega⟩) (R ⟨3,by omega⟩) d +
                    fpsMul (p' ⟨2,by omega⟩) (R ⟨1,by omega⟩) d - fpsMul (p' ⟨3,by omega⟩) (R ⟨0,by omega⟩) d = 0)
    (hsz0124 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (R ⟨7,by omega⟩) d - fpsMul (p' ⟨1,by omega⟩) (R ⟨4,by omega⟩) d +
                    fpsMul (p' ⟨2,by omega⟩) (R ⟨2,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (R ⟨0,by omega⟩) d = 0)
    (hsz0134 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (R ⟨8,by omega⟩) d - fpsMul (p' ⟨1,by omega⟩) (R ⟨5,by omega⟩) d +
                    fpsMul (p' ⟨3,by omega⟩) (R ⟨2,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (R ⟨1,by omega⟩) d = 0)
    (hsz0234 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (R ⟨9,by omega⟩) d - fpsMul (p' ⟨2,by omega⟩) (R ⟨5,by omega⟩) d +
                    fpsMul (p' ⟨3,by omega⟩) (R ⟨4,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (R ⟨3,by omega⟩) d = 0)
    (hsz1234 : ∀ d, fpsMul (p' ⟨1,by omega⟩) (R ⟨9,by omega⟩) d - fpsMul (p' ⟨2,by omega⟩) (R ⟨8,by omega⟩) d +
                    fpsMul (p' ⟨3,by omega⟩) (R ⟨7,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (R ⟨6,by omega⟩) d = 0)
    (rb : Fin 10) : ∀ d : Nat, R rb d = 0 := by
  have hpos0 : ∀ {q0 q1 q2 q3 f0 f1 f2 f3 : FPS F}, q0 0 ≠ 0 →
      (∀ d, fpsMul q0 f0 d - fpsMul q1 f1 d + fpsMul q2 f2 d - fpsMul q3 f3 d = 0) →
      f1 = fpsZero → f2 = fpsZero → f3 = fpsZero → ∀ d, f0 d = 0 := by
    intro q0 q1 q2 q3 f0 f1 f2 f3 hq hsz z1 z2 z3
    exact fps_eq_zero_of_mul_unit hq fun d => by
      have h := hsz d; rw [z1, z2, z3, fpsMul_zero, fpsMul_zero, fpsMul_zero] at h
      simp only [Field.sub_zero, Field.add_zero] at h; exact h
  have hpos1 : ∀ {q0 q1 q2 q3 f0 f1 f2 f3 : FPS F}, q1 0 ≠ 0 →
      (∀ d, fpsMul q0 f0 d - fpsMul q1 f1 d + fpsMul q2 f2 d - fpsMul q3 f3 d = 0) →
      f0 = fpsZero → f2 = fpsZero → f3 = fpsZero → ∀ d, f1 d = 0 := by
    intro q0 q1 q2 q3 f0 f1 f2 f3 hq hsz z0 z2 z3
    exact fps_eq_zero_of_mul_unit hq fun d => by
      have h := hsz d; rw [z0, z2, z3, fpsMul_zero, fpsMul_zero, fpsMul_zero] at h
      simp only [Field.zero_sub, Field.add_zero, Field.sub_zero] at h; exact Field.neg_eq_zero_iff.mp h
  have hpos2 : ∀ {q0 q1 q2 q3 f0 f1 f2 f3 : FPS F}, q2 0 ≠ 0 →
      (∀ d, fpsMul q0 f0 d - fpsMul q1 f1 d + fpsMul q2 f2 d - fpsMul q3 f3 d = 0) →
      f0 = fpsZero → f1 = fpsZero → f3 = fpsZero → ∀ d, f2 d = 0 := by
    intro q0 q1 q2 q3 f0 f1 f2 f3 hq hsz z0 z1 z3
    exact fps_eq_zero_of_mul_unit hq fun d => by
      have h := hsz d; rw [z0, z1, z3, fpsMul_zero, fpsMul_zero, fpsMul_zero] at h
      simp only [Field.sub_zero, Field.zero_add] at h; exact h
  have hpos3 : ∀ {q0 q1 q2 q3 f0 f1 f2 f3 : FPS F}, q3 0 ≠ 0 →
      (∀ d, fpsMul q0 f0 d - fpsMul q1 f1 d + fpsMul q2 f2 d - fpsMul q3 f3 d = 0) →
      f0 = fpsZero → f1 = fpsZero → f2 = fpsZero → ∀ d, f3 d = 0 := by
    intro q0 q1 q2 q3 f0 f1 f2 f3 hq hsz z0 z1 z2
    exact fps_eq_zero_of_mul_unit hq fun d => by
      have h := hsz d; rw [z0, z1, z2, fpsMul_zero, fpsMul_zero, fpsMul_zero] at h
      simp only [Field.sub_zero, Field.add_zero, Field.zero_sub] at h; exact Field.neg_eq_zero_iff.mp h
  have hR : ∀ (t : Fin 6) (r0 : Fin 10), triplesWith i0 t = r0 → R r0 = fpsZero := fun t r0 h => h ▸ hR0 t
  rcases i0 with ⟨iv, hiv⟩; rcases rb with ⟨rv, hrv⟩
  match iv, rv with
  | 0, 0 => exact fun d => congrFun (hR 0 ⟨0, hrv⟩ rfl) d
  | 0, 1 => exact fun d => congrFun (hR 1 ⟨1, hrv⟩ rfl) d
  | 0, 2 => exact fun d => congrFun (hR 2 ⟨2, hrv⟩ rfl) d
  | 0, 3 => exact fun d => congrFun (hR 3 ⟨3, hrv⟩ rfl) d
  | 0, 4 => exact fun d => congrFun (hR 4 ⟨4, hrv⟩ rfl) d
  | 0, 5 => exact fun d => congrFun (hR 5 ⟨5, hrv⟩ rfl) d
  | 0, 6 => exact hpos0 hp'0 hsz0123 (hR 3 ⟨3, by omega⟩ rfl) (hR 1 ⟨1, by omega⟩ rfl) (hR 0 ⟨0, by omega⟩ rfl)
  | 0, 7 => exact hpos0 hp'0 hsz0124 (hR 4 ⟨4, by omega⟩ rfl) (hR 2 ⟨2, by omega⟩ rfl) (hR 0 ⟨0, by omega⟩ rfl)
  | 0, 8 => exact hpos0 hp'0 hsz0134 (hR 5 ⟨5, by omega⟩ rfl) (hR 2 ⟨2, by omega⟩ rfl) (hR 1 ⟨1, by omega⟩ rfl)
  | 0, 9 => exact hpos0 hp'0 hsz0234 (hR 5 ⟨5, by omega⟩ rfl) (hR 4 ⟨4, by omega⟩ rfl) (hR 3 ⟨3, by omega⟩ rfl)
  | 1, 0 => exact fun d => congrFun (hR 0 ⟨0, hrv⟩ rfl) d
  | 1, 1 => exact fun d => congrFun (hR 1 ⟨1, hrv⟩ rfl) d
  | 1, 2 => exact fun d => congrFun (hR 2 ⟨2, hrv⟩ rfl) d
  | 1, 6 => exact fun d => congrFun (hR 3 ⟨6, hrv⟩ rfl) d
  | 1, 7 => exact fun d => congrFun (hR 4 ⟨7, hrv⟩ rfl) d
  | 1, 8 => exact fun d => congrFun (hR 5 ⟨8, hrv⟩ rfl) d
  | 1, 3 => exact hpos1 hp'0 hsz0123 (hR 3 ⟨6, by omega⟩ rfl) (hR 1 ⟨1, by omega⟩ rfl) (hR 0 ⟨0, by omega⟩ rfl)
  | 1, 4 => exact hpos1 hp'0 hsz0124 (hR 4 ⟨7, by omega⟩ rfl) (hR 2 ⟨2, by omega⟩ rfl) (hR 0 ⟨0, by omega⟩ rfl)
  | 1, 5 => exact hpos1 hp'0 hsz0134 (hR 5 ⟨8, by omega⟩ rfl) (hR 2 ⟨2, by omega⟩ rfl) (hR 1 ⟨1, by omega⟩ rfl)
  | 1, 9 => exact hpos0 hp'0 hsz1234 (hR 5 ⟨8, by omega⟩ rfl) (hR 4 ⟨7, by omega⟩ rfl) (hR 3 ⟨6, by omega⟩ rfl)
  | 2, 0 => exact fun d => congrFun (hR 0 ⟨0, hrv⟩ rfl) d
  | 2, 3 => exact fun d => congrFun (hR 1 ⟨3, hrv⟩ rfl) d
  | 2, 4 => exact fun d => congrFun (hR 2 ⟨4, hrv⟩ rfl) d
  | 2, 6 => exact fun d => congrFun (hR 3 ⟨6, hrv⟩ rfl) d
  | 2, 7 => exact fun d => congrFun (hR 4 ⟨7, hrv⟩ rfl) d
  | 2, 9 => exact fun d => congrFun (hR 5 ⟨9, hrv⟩ rfl) d
  | 2, 1 => exact hpos2 hp'0 hsz0123 (hR 3 ⟨6, by omega⟩ rfl) (hR 1 ⟨3, by omega⟩ rfl) (hR 0 ⟨0, by omega⟩ rfl)
  | 2, 2 => exact hpos2 hp'0 hsz0124 (hR 4 ⟨7, by omega⟩ rfl) (hR 2 ⟨4, by omega⟩ rfl) (hR 0 ⟨0, by omega⟩ rfl)
  | 2, 5 => exact hpos1 hp'0 hsz0234 (hR 5 ⟨9, by omega⟩ rfl) (hR 2 ⟨4, by omega⟩ rfl) (hR 1 ⟨3, by omega⟩ rfl)
  | 2, 8 => exact hpos1 hp'0 hsz1234 (hR 5 ⟨9, by omega⟩ rfl) (hR 4 ⟨7, by omega⟩ rfl) (hR 3 ⟨6, by omega⟩ rfl)
  | 3, 1 => exact fun d => congrFun (hR 0 ⟨1, hrv⟩ rfl) d
  | 3, 3 => exact fun d => congrFun (hR 1 ⟨3, hrv⟩ rfl) d
  | 3, 5 => exact fun d => congrFun (hR 2 ⟨5, hrv⟩ rfl) d
  | 3, 6 => exact fun d => congrFun (hR 3 ⟨6, hrv⟩ rfl) d
  | 3, 8 => exact fun d => congrFun (hR 4 ⟨8, hrv⟩ rfl) d
  | 3, 9 => exact fun d => congrFun (hR 5 ⟨9, hrv⟩ rfl) d
  | 3, 0 => exact hpos3 hp'0 hsz0123 (hR 3 ⟨6, by omega⟩ rfl) (hR 1 ⟨3, by omega⟩ rfl) (hR 0 ⟨1, by omega⟩ rfl)
  | 3, 2 => exact hpos2 hp'0 hsz0134 (hR 4 ⟨8, by omega⟩ rfl) (hR 2 ⟨5, by omega⟩ rfl) (hR 0 ⟨1, by omega⟩ rfl)
  | 3, 4 => exact hpos2 hp'0 hsz0234 (hR 5 ⟨9, by omega⟩ rfl) (hR 2 ⟨5, by omega⟩ rfl) (hR 1 ⟨3, by omega⟩ rfl)
  | 3, 7 => exact hpos2 hp'0 hsz1234 (hR 5 ⟨9, by omega⟩ rfl) (hR 4 ⟨8, by omega⟩ rfl) (hR 3 ⟨6, by omega⟩ rfl)
  | 4, 2 => exact fun d => congrFun (hR 0 ⟨2, hrv⟩ rfl) d
  | 4, 4 => exact fun d => congrFun (hR 1 ⟨4, hrv⟩ rfl) d
  | 4, 5 => exact fun d => congrFun (hR 2 ⟨5, hrv⟩ rfl) d
  | 4, 7 => exact fun d => congrFun (hR 3 ⟨7, hrv⟩ rfl) d
  | 4, 8 => exact fun d => congrFun (hR 4 ⟨8, hrv⟩ rfl) d
  | 4, 9 => exact fun d => congrFun (hR 5 ⟨9, hrv⟩ rfl) d
  | 4, 0 => exact hpos3 hp'0 hsz0124 (hR 3 ⟨7, by omega⟩ rfl) (hR 1 ⟨4, by omega⟩ rfl) (hR 0 ⟨2, by omega⟩ rfl)
  | 4, 1 => exact hpos3 hp'0 hsz0134 (hR 4 ⟨8, by omega⟩ rfl) (hR 2 ⟨5, by omega⟩ rfl) (hR 0 ⟨2, by omega⟩ rfl)
  | 4, 3 => exact hpos3 hp'0 hsz0234 (hR 5 ⟨9, by omega⟩ rfl) (hR 2 ⟨5, by omega⟩ rfl) (hR 1 ⟨4, by omega⟩ rfl)
  | 4, 6 => exact hpos3 hp'0 hsz1234 (hR 5 ⟨9, by omega⟩ rfl) (hR 4 ⟨8, by omega⟩ rfl) (hR 3 ⟨7, by omega⟩ rfl)

/-- **Universal Characteristic-Free Mode-A Koszul `(5, 2)` Lower Bound (`koszul52_border_rank_lb`):**
For EVERY field `F` (including `GF2`), ANY tensor `T : Fin dA → Fin dB → Fin dC → F`,
ANY projection `P : Fin 5 → Fin dA → F`, and ANY `N` column indices `colIdx : Fin N → Fin 10 × Fin dB`
on which `koszul52Apply (projSlice P T)` is injective:
`HasBorderRankGen T r → N ≤ 6 * r` (equivalently `r ≥ ⌈N / 6⌉`)! -/
theorem koszul52_border_rank_lb {dA dB dC N r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (P : Fin 5 → Fin dA → F)
    (colIdx : Fin N → Fin 10 × Fin dB)
    (hK_inj : ∀ u : Fin N → F,
      let v : Fin 10 → Fin dB → F := fun s y =>
        finSum N (fun j => if colIdx j = (s, y) then u j else 0)
      (∀ (rb : Fin 10) (z : Fin dC), koszul52Apply (projSlice P T) v rb z = 0) →
      ∀ j : Fin N, u j = 0)
    (hBR : HasBorderRankGen T r) :
    N ≤ 6 * r := by
  have hle : N ≤ r * 6 := by
    let S := projSlice P T
    let liftU : (Fin N → F) → (Fin 10 → Fin dB → F) := fun u s y =>
      finSum N (fun j => if colIdx j = (s, y) then u j else 0)
    let K : (Fin N → F) → (Fin (10 * dC) → F) := fun u row =>
      let pr := finToProd 10 dC row
      koszul52Apply S (liftU u) pr.1 pr.2
    have hK_inj' : ∀ u, (∀ row, K u row = 0) → ∀ j, u j = 0 := fun u hu =>
      hK_inj u (fun rb z => by
        have h' := hu (prodToFin 10 dC (rb, z))
        dsimp only [K] at h'; rw [finToProd_prodToFin] at h'; exact h')
    apply fps_border_rank_lb_general (T := T) (K := K) hK_inj' _ hBR
    intro D a b c hlo hhi
    have hterm : ∀ k : Fin r,
        ∃ (Rk : Fin 6 → Fin N → FPS F),
          ∀ (u : Fin N → FPS F),
            (∀ (t : Fin 6) (d : Nat), finSum N (fun j => fpsMul (Rk t j) (u j) d) = 0) →
            let p : Fin 5 → FPS F := fun s d => finSum dA (fun x => P s x * a k x d)
            let Bdot : Fin 10 → FPS F := fun s d =>
              finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) d else 0)
            ∀ (rb : Fin 10) (d : Nat),
              fpsMul (p (triple5 rb).1) (Bdot (pair5Idx (triple5 rb).2.1 (triple5 rb).2.2)) d -
              fpsMul (p (triple5 rb).2.1) (Bdot (pair5Idx (triple5 rb).1 (triple5 rb).2.2)) d +
              fpsMul (p (triple5 rb).2.2) (Bdot (pair5Idx (triple5 rb).1 (triple5 rb).2.1)) d = 0 := by
      intro k
      let p : Fin 5 → FPS F := fun s d => finSum dA (fun x => P s x * a k x d)
      let rowTriple : Fin 10 → Fin N → FPS F := fun rb j d =>
        let x0 := (triple5 rb).1; let x1 := (triple5 rb).2.1; let x2 := (triple5 rb).2.2
        (if (colIdx j).1 = pair5Idx x1 x2 then fpsMul (p x0) (b k (colIdx j).2) d else 0) -
        (if (colIdx j).1 = pair5Idx x0 x2 then fpsMul (p x1) (b k (colIdx j).2) d else 0) +
        (if (colIdx j).1 = pair5Idx x0 x1 then fpsMul (p x2) (b k (colIdx j).2) d else 0)
      have hrow_eval : ∀ (rb : Fin 10) (u : Fin N → FPS F) (d : Nat),
          finSum N (fun j => fpsMul (rowTriple rb j) (u j) d) =
          let Bdot : Fin 10 → FPS F := fun s n =>
            finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) n else 0)
          fpsMul (p (triple5 rb).1) (Bdot (pair5Idx (triple5 rb).2.1 (triple5 rb).2.2)) d -
          fpsMul (p (triple5 rb).2.1) (Bdot (pair5Idx (triple5 rb).1 (triple5 rb).2.2)) d +
          fpsMul (p (triple5 rb).2.2) (Bdot (pair5Idx (triple5 rb).1 (triple5 rb).2.1)) d := by
        intro rb u d
        dsimp only
        rw [fpsMul_finSum_right, fpsMul_finSum_right, fpsMul_finSum_right, ← finSum_sub, ← finSum_add]
        apply finSum_congr; intro j
        let x0 := (triple5 rb).1; let x1 := (triple5 rb).2.1; let x2 := (triple5 rb).2.2
        have hterm1 : ∀ (sa : Fin 5) (sb : Fin 10),
            fpsMul (fun n => if (colIdx j).1 = sb then fpsMul (p sa) (b k (colIdx j).2) n else 0) (u j) d =
            fpsMul (p sa) (fun n => if (colIdx j).1 = sb then fpsMul (b k (colIdx j).2) (u j) n else 0) d := by
          intro sa sb
          by_cases h1 : (colIdx j).1 = sb
          · simp only [h1, ↓reduceIte]; exact fpsMul_assoc (p sa) (b k (colIdx j).2) (u j) d
          · simp only [h1, ↓reduceIte]
            have hz : (fun _ : Nat => (0 : F)) = fpsZero := rfl
            rw [hz, fpsZero_mul, fpsMul_zero]
        have hrj : rowTriple rb j =
            fpsAdd (fpsSub (fun n => if (colIdx j).1 = pair5Idx x1 x2 then fpsMul (p x0) (b k (colIdx j).2) n else 0)
                           (fun n => if (colIdx j).1 = pair5Idx x0 x2 then fpsMul (p x1) (b k (colIdx j).2) n else 0))
                   (fun n => if (colIdx j).1 = pair5Idx x0 x1 then fpsMul (p x2) (b k (colIdx j).2) n else 0) := rfl
        rw [hrj, fpsAdd_mul, fpsSub_mul, hterm1 x0 (pair5Idx x1 x2),
            hterm1 x1 (pair5Idx x0 x2), hterm1 x2 (pair5Idx x0 x1)]
      by_cases hnz : ∃ d : Nat, ∃ s : Fin 5, p s d ≠ 0
      · obtain ⟨ms, ⟨i0, hi0⟩, hmin⟩ := nat_exists_min (fun d => ∃ s : Fin 5, p s d ≠ 0) hnz
        have hlt0 : ∀ (s : Fin 5) (d : Nat), d < ms → p s d = 0 := fun s d hd =>
          Classical.byContradiction fun h => hmin d hd ⟨s, h⟩
        let p' : Fin 5 → FPS F := fun s => fpsShift ms (p s)
        have hp'0 : p' i0 0 ≠ 0 := by dsimp only [p', fpsShift]; rw [Nat.zero_add]; exact hi0
        have hp_eq : ∀ s : Fin 5, p s = fpsShiftUp ms (p' s) := fun s => by
          funext d; by_cases hd : d < ms
          · rw [fpsShiftUp_lt ms _ hd]; exact hlt0 s d hd
          · rw [fpsShiftUp_ge ms _ (by omega)]; dsimp only [p', fpsShift]
            have h1 : d - ms + ms = d := by omega
            rw [h1]
        refine ⟨fun t => rowTriple (triplesWith i0 t), fun u hu rb => ?_⟩
        let Bdot : Fin 10 → FPS F := fun s n =>
          finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) n else 0)
        let Rval : Fin 10 → FPS F := fun ridx d =>
          fpsMul (p (triple5 ridx).1) (Bdot (pair5Idx (triple5 ridx).2.1 (triple5 ridx).2.2)) d -
          fpsMul (p (triple5 ridx).2.1) (Bdot (pair5Idx (triple5 ridx).1 (triple5 ridx).2.2)) d +
          fpsMul (p (triple5 ridx).2.2) (Bdot (pair5Idx (triple5 ridx).1 (triple5 ridx).2.1)) d
        have hR0 : ∀ t : Fin 6, Rval (triplesWith i0 t) = fpsZero := fun t => funext fun d => by
          have h := hu t d; rw [hrow_eval] at h; exact h
        have hR_as_shift : ∀ (ridx : Fin 10) (u0 u1 u2 : Fin 5), triple5 ridx = (u0, u1, u2) →
            Rval ridx =
            fpsAdd (fpsSub (fpsMul (fpsShiftUp ms (p' u0)) (Bdot (pair5Idx u1 u2)))
                           (fpsMul (fpsShiftUp ms (p' u1)) (Bdot (pair5Idx u0 u2))))
                   (fpsMul (fpsShiftUp ms (p' u2)) (Bdot (pair5Idx u0 u1))) := by
          intro ridx u0 u1 u2 htr; funext d; dsimp only [Rval]
          rw [htr, ← hp_eq u0, ← hp_eq u1, ← hp_eq u2]; rfl
        have hsz0123 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (Rval ⟨6,by omega⟩) d - fpsMul (p' ⟨1,by omega⟩) (Rval ⟨3,by omega⟩) d +
                            fpsMul (p' ⟨2,by omega⟩) (Rval ⟨1,by omega⟩) d - fpsMul (p' ⟨3,by omega⟩) (Rval ⟨0,by omega⟩) d = 0 := fun d => by
          rw [hR_as_shift ⟨6,by omega⟩ _ _ _ rfl, hR_as_shift ⟨3,by omega⟩ _ _ _ rfl,
              hR_as_shift ⟨1,by omega⟩ _ _ _ rfl, hR_as_shift ⟨0,by omega⟩ _ _ _ rfl]
          exact koszul52_syzygy4 ms p' Bdot ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩ d
        have hsz0124 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (Rval ⟨7,by omega⟩) d - fpsMul (p' ⟨1,by omega⟩) (Rval ⟨4,by omega⟩) d +
                            fpsMul (p' ⟨2,by omega⟩) (Rval ⟨2,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (Rval ⟨0,by omega⟩) d = 0 := fun d => by
          rw [hR_as_shift ⟨7,by omega⟩ _ _ _ rfl, hR_as_shift ⟨4,by omega⟩ _ _ _ rfl,
              hR_as_shift ⟨2,by omega⟩ _ _ _ rfl, hR_as_shift ⟨0,by omega⟩ _ _ _ rfl]
          exact koszul52_syzygy4 ms p' Bdot ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨4,by omega⟩ d
        have hsz0134 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (Rval ⟨8,by omega⟩) d - fpsMul (p' ⟨1,by omega⟩) (Rval ⟨5,by omega⟩) d +
                            fpsMul (p' ⟨3,by omega⟩) (Rval ⟨2,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (Rval ⟨1,by omega⟩) d = 0 := fun d => by
          rw [hR_as_shift ⟨8,by omega⟩ _ _ _ rfl, hR_as_shift ⟨5,by omega⟩ _ _ _ rfl,
              hR_as_shift ⟨2,by omega⟩ _ _ _ rfl, hR_as_shift ⟨1,by omega⟩ _ _ _ rfl]
          exact koszul52_syzygy4 ms p' Bdot ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨3,by omega⟩ ⟨4,by omega⟩ d
        have hsz0234 : ∀ d, fpsMul (p' ⟨0,by omega⟩) (Rval ⟨9,by omega⟩) d - fpsMul (p' ⟨2,by omega⟩) (Rval ⟨5,by omega⟩) d +
                            fpsMul (p' ⟨3,by omega⟩) (Rval ⟨4,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (Rval ⟨3,by omega⟩) d = 0 := fun d => by
          rw [hR_as_shift ⟨9,by omega⟩ _ _ _ rfl, hR_as_shift ⟨5,by omega⟩ _ _ _ rfl,
              hR_as_shift ⟨4,by omega⟩ _ _ _ rfl, hR_as_shift ⟨3,by omega⟩ _ _ _ rfl]
          exact koszul52_syzygy4 ms p' Bdot ⟨0,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩ ⟨4,by omega⟩ d
        have hsz1234 : ∀ d, fpsMul (p' ⟨1,by omega⟩) (Rval ⟨9,by omega⟩) d - fpsMul (p' ⟨2,by omega⟩) (Rval ⟨8,by omega⟩) d +
                            fpsMul (p' ⟨3,by omega⟩) (Rval ⟨7,by omega⟩) d - fpsMul (p' ⟨4,by omega⟩) (Rval ⟨6,by omega⟩) d = 0 := fun d => by
          rw [hR_as_shift ⟨9,by omega⟩ _ _ _ rfl, hR_as_shift ⟨8,by omega⟩ _ _ _ rfl,
              hR_as_shift ⟨7,by omega⟩ _ _ _ rfl, hR_as_shift ⟨6,by omega⟩ _ _ _ rfl]
          exact koszul52_syzygy4 ms p' Bdot ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩ ⟨4,by omega⟩ d
        exact koszul52_all_zero_of_triplesWith p' Rval i0 hp'0 hR0 hsz0123 hsz0124 hsz0134 hsz0234 hsz1234 rb
      · have hp0 : ∀ s : Fin 5, (fun d => finSum dA (fun x => P s x * a k x d)) = fpsZero := fun s =>
          funext fun d => Classical.byContradiction fun h => hnz ⟨d, s, h⟩
        refine ⟨fun _ _ => fpsZero, fun u _ rb d => ?_⟩
        dsimp only; rw [hp0 _, hp0 _, hp0 _, fpsZero_mul, fpsZero_mul, fpsZero_mul, Field.sub_self, Field.add_zero]
    let R : Fin r → Fin 6 → Fin N → FPS F := fun k => Classical.choose (hterm k)
    have hR := fun k => Classical.choose_spec (hterm k)
    refine ⟨R, fun u hu row => ?_⟩
    let pr := finToProd 10 dC row
    let rb := pr.1; let z := pr.2
    let x0 := (triple5 rb).1; let x1 := (triple5 rb).2.1; let x2 := (triple5 rb).2.2
    have hcollapse : ∀ (sa : Fin 10) (sb : Fin 5),
        finSum dB (fun y => S sb y z * liftU (fun j => u j 0) sa y) =
        finSum N (fun j => if (colIdx j).1 = sa then S sb (colIdx j).2 z * u j 0 else 0) := by
      intro sa sb; dsimp only [liftU]
      have h1 : ∀ y : Fin dB, S sb y z * finSum N (fun j => if colIdx j = (sa, y) then u j 0 else 0) =
          finSum N (fun j => if colIdx j = (sa, y) then S sb y z * u j 0 else 0) := fun y => by
        rw [← finSum_mul_left]; apply finSum_congr; intro j
        by_cases h : colIdx j = (sa, y) <;> simp [h, Field.mul_zero]
      rw [finSum_congr h1, finSum_swap]
      apply finSum_congr; intro j
      by_cases h1' : (colIdx j).1 = sa
      · simp only [h1', ↓reduceIte]
        have h2 : ∀ y : Fin dB, (if colIdx j = (sa, y) then S sb y z * u j 0 else 0) =
            if y = (colIdx j).2 then S sb y z * u j 0 else 0 := fun y =>
          ite_congr (propext ⟨fun h => (congrArg Prod.snd h).symm, fun h => Prod.ext h1' h.symm⟩)
            (fun _ => rfl) (fun _ => rfl)
        rw [finSum_congr h2, finSum_ite_eq]
      · simp only [h1', ↓reduceIte]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro y; have hp : colIdx j ≠ (sa, y) := fun h => h1' (congrArg Prod.fst h); simp [hp]
    have hEvalS : ∀ (sa : Fin 10) (sb : Fin 5),
        finSum r (fun k =>
          let p : Fin 5 → FPS F := fun s n => finSum dA (fun x => P s x * a k x n)
          let Bdot : Fin 10 → FPS F := fun s n =>
            finSum N (fun j => if (colIdx j).1 = s then fpsMul (b k (colIdx j).2) (u j) n else 0)
          fpsMul (fpsMul (p sb) (Bdot sa)) (c k z) D) =
        finSum N (fun j => if (colIdx j).1 = sa then S sb (colIdx j).2 z * u j 0 else 0) := by
      intro sa sb
      have hstep : ∀ k : Fin r,
          fpsMul (fpsMul (fun n => finSum dA (fun x => P sb x * a k x n))
                         (fun n => finSum N (fun j => if (colIdx j).1 = sa then fpsMul (b k (colIdx j).2) (u j) n else 0)))
                 (c k z) D =
          finSum N (fun j => if (colIdx j).1 = sa then
            finSum dA (fun x => P sb x * fpsMul (fpsMul (fpsMul (a k x) (b k (colIdx j).2)) (c k z)) (u j) D) else 0) := by
        intro k
        have h1 : fpsMul (fun n => finSum dA (fun x => P sb x * a k x n))
                         (fun n => finSum N (fun j => if (colIdx j).1 = sa then fpsMul (b k (colIdx j).2) (u j) n else 0)) =
                  fun n => finSum N (fun j => if (colIdx j).1 = sa then
                    finSum dA (fun x => P sb x * fpsMul (a k x) (fpsMul (b k (colIdx j).2) (u j)) n) else 0) := by
          funext n; rw [fpsMul_finSum_right]; apply finSum_congr; intro j
          by_cases hj : (colIdx j).1 = sa
          · simp only [hj, ↓reduceIte]; rw [fpsMul_finSum_left]; apply finSum_congr; intro x
            unfold fpsMul; rw [← finSum_mul_left]; apply finSum_congr; intro t; rw [Field.mul_assoc]
          · simp only [hj, ↓reduceIte]; have hz : (fun _ : Nat => (0 : F)) = fpsZero := rfl; rw [hz, fpsMul_zero]
        rw [h1, fpsMul_finSum_left]; apply finSum_congr; intro j
        by_cases hj : (colIdx j).1 = sa
        · simp only [hj, ↓reduceIte]; rw [fpsMul_finSum_left]; apply finSum_congr; intro x
          have hsc : fpsMul (fun n => P sb x * fpsMul (a k x) (fpsMul (b k (colIdx j).2) (u j)) n) (c k z) D =
                     P sb x * fpsMul (fpsMul (a k x) (fpsMul (b k (colIdx j).2) (u j))) (c k z) D := by
            unfold fpsMul; rw [← finSum_mul_left]; apply finSum_congr; intro t; rw [Field.mul_assoc]
          rw [hsc, fpsMul_four_pull_v]
        · simp only [hj, ↓reduceIte]; have hz : (fun _ : Nat => (0 : F)) = fpsZero := rfl; rw [hz, fpsZero_mul]
      rw [finSum_congr hstep, finSum_swap]; apply finSum_congr; intro j
      by_cases hj : (colIdx j).1 = sa
      · simp only [hj, ↓reduceIte]; rw [finSum_swap]; unfold S projSlice; rw [← finSum_mul_right]
        apply finSum_congr; intro x; rw [finSum_mul_left, Field.mul_assoc]; congr 1
        rw [← fpsMul_finSum_left]
        change fpsMul (fpsTensorEvalGen r a b c x (colIdx j).2 z) (u j) D = T x (colIdx j).2 z * u j 0
        unfold fpsMul; rw [finSum_split_idx ⟨D, Nat.lt_succ_self D⟩]
        have hrest : finSum D (fun t =>
            fpsTensorEvalGen r a b c x (colIdx j).2 z (removeIdx ⟨D, Nat.lt_succ_self D⟩ t).val *
            u j (D - (removeIdx ⟨D, Nat.lt_succ_self D⟩ t).val)) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero D
          · intro t; rw [removeIdx_last_val, hlo x (colIdx j).2 z t.val t.isLt, Field.zero_mul]
        rw [hrest, Field.add_zero]; dsimp only; rw [Nat.sub_self, hhi x (colIdx j).2 z]
      · simp only [hj, ↓reduceIte]; exact finSum_const_zero r
    dsimp only [K, koszul52Apply]
    rw [hcollapse (pair5Idx x1 x2) x0, hcollapse (pair5Idx x0 x2) x1, hcollapse (pair5Idx x0 x1) x2,
        ← hEvalS (pair5Idx x1 x2) x0, ← hEvalS (pair5Idx x0 x2) x1, ← hEvalS (pair5Idx x0 x1) x2,
        ← finSum_sub, ← finSum_add]
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero r
    · intro k
      rw [← fpsSub_mul, ← fpsAdd_mul]
      have hz : fpsAdd (fpsSub (fpsMul (fun n => finSum dA (fun x => P x0 x * a k x n))
                                       (fun n => finSum N (fun j => if (colIdx j).1 = pair5Idx x1 x2 then fpsMul (b k (colIdx j).2) (u j) n else 0)))
                               (fpsMul (fun n => finSum dA (fun x => P x1 x * a k x n))
                                       (fun n => finSum N (fun j => if (colIdx j).1 = pair5Idx x0 x2 then fpsMul (b k (colIdx j).2) (u j) n else 0))))
                       (fpsMul (fun n => finSum dA (fun x => P x2 x * a k x n))
                               (fun n => finSum N (fun j => if (colIdx j).1 = pair5Idx x0 x1 then fpsMul (b k (colIdx j).2) (u j) n else 0))) =
                fpsZero := funext (hR k u (hu k) rb)
      rw [hz, fpsZero_mul]
  omega

end KoszulLB

end BoundaryBorderRank
