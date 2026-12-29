import BoundaryBorderRank.ShellDef

/-!
# Exact Characteristic-Free Border Rank for `Sh_0(1, 1, c)` and `Sh_1(1, 1, 2k+1)` (`ExactThinFamily`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Resolves the exact border rank of the infinite thin-shell families `Sh_0(1, 1, c)` (`∀ c ≥ 1`)
and `Sh_1(1, 1, 2k+1)` (`∀ k ≥ 0`), plus the sharp 1-unit bracket for `Sh_1(1, 1, 2k)` (`∀ k ≥ 1`),
over EVERY field `F` (including `GF2`) with zero characteristic restrictions:
- `sh0_11c_border_rank_lb`: `5 * c + 5 ≤ 2 * r` via the 11-line Koszul `(3, 1)` proof on `P = [A00 + α, A+0, A-0]`.
- `sh1_11c_border_rank_lb`: `5 * c + 6 ≤ 2 * r` via the same projection + `y[β] = 0`.
- `sh0_111_border_rank_le_5`: exact `{-1, 0, 1}` degree-4 `Z[t]` 5-term degeneration for `Sh_0(1, 1, 1)`.
- `tPair_border_rank_le_5`: exact `{-1, 0, 1}` degree-1 `Z[t]` 5-term degeneration for the `+2` slice block `T_pair`.
- `sh0_11c_exact_border_rank`: `R_bar_F(Sh_0(1, 1, c)) = ⌈(5c + 5) / 2⌉ = (5 * c + 6) / 2` for ALL `c ≥ 1`.
- `sh1_11_odd_exact_border_rank`: `R_bar_F(Sh_1(1, 1, 2k + 1)) = 5k + 6` for ALL `k ≥ 0`.
- `sh1_11_even_bracket`: `5k + 3 ≤ R_bar_F(Sh_1(1, 1, 2k)) ≤ 5k + 4` for ALL `k ≥ 1`.
-/

namespace BoundaryBorderRank

section ExactThinFamily

variable {F : Type} [Field F]

private theorem fin1_eq (i j : Fin 1) : i = j :=
  Fin.ext (by have := i.isLt; have := j.isLt; omega)

/-! ## Section 1: Characteristic-Free Koszul `(3, 1)` Lower Bounds for `Sh_λ(1, 1, c)` -/

/-- Explicit 0/1 Mode-A projection `P = [A00 + α, A+0, A-0]` on `Fin ((1 + 1) * (1 + 1))`. -/
def projThin11 : Fin 3 → Fin ((1 + 1) * (1 + 1)) → F := fun s x =>
  match s.val, finToMode 1 1 x with
  | 0, .old _ _ => 1
  | 0, .corner  => 1
  | 1, .plus _  => 1
  | 2, .minus _ => 1
  | _, _        => 0

private theorem projSlice_thin11_eval (c : Nat) (lam : F) (s : Fin 3)
    (my : ModeIdx 1 c) (mz : ModeIdx c 1) :
    projSlice (projThin11 (F := F)) (shTensor 1 1 c lam) s (modeToFin 1 c my) (modeToFin c 1 mz) =
    match s.val, my, mz with
    | 0, .plus _,   .minus _   => 1
    | 0, .minus k,  .plus k'   => if k = k' then 1 else 0
    | 0, .corner,   .corner    => lam
    | 1, .minus k,  .old k' _  => if k = k' then 1 else 0
    | 1, .corner,   .minus _   => 1
    | 2, .old _ k,  .plus k'   => if k = k' then 1 else 0
    | 2, .plus _,   .corner    => 1
    | _, _,         _          => 0 := by
  unfold projSlice
  have h4 : ∀ (g : Fin ((1 + 1) * (1 + 1)) → F),
      finSum ((1 + 1) * (1 + 1)) g =
      g (modeToFin 1 1 (.old ⟨0, by omega⟩ ⟨0, by omega⟩)) +
      g (modeToFin 1 1 (.plus ⟨0, by omega⟩)) +
      g (modeToFin 1 1 (.minus ⟨0, by omega⟩)) +
      g (modeToFin 1 1 .corner) := fun g => by
    change ((0 + g ⟨0, by omega⟩) + g ⟨1, by omega⟩) + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ = _
    rw [Field.zero_add]; rfl
  rw [h4]
  simp only [projThin11, shTensor_modeToFin, finToMode_modeToFin]
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    cases my with
    | old _ _ => cases mz <;> simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]
    | plus j =>
      cases mz with
      | minus i' =>
        rw [fin1_eq i' ⟨0, by omega⟩, fin1_eq j ⟨0, by omega⟩]
        simp only [shTensorMode, and_self, ↓reduceIte, Field.one_mul, Field.zero_mul, Field.add_zero]
      | old _ _ | plus _ | corner =>
        simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]
    | minus k =>
      cases mz <;> simp only [shTensorMode, Field.one_mul, Field.mul_zero, Field.zero_mul, Field.add_zero, Field.zero_add]
    | corner =>
      cases mz <;> simp only [shTensorMode, Field.one_mul, Field.mul_zero, Field.zero_mul, Field.add_zero, Field.zero_add]
  | 1 =>
    cases my with
    | old _ _ | plus _ =>
      cases mz <;> simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]
    | minus k =>
      cases mz with
      | old k' i' =>
        rw [fin1_eq i' ⟨0, by omega⟩]
        simp only [shTensorMode, and_true, Field.one_mul, Field.zero_mul, Field.add_zero, Field.zero_add]
      | plus _ | minus _ | corner =>
        simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]
    | corner =>
      cases mz with
      | minus i' =>
        rw [fin1_eq i' ⟨0, by omega⟩]
        simp only [shTensorMode, ↓reduceIte, Field.one_mul, Field.zero_mul, Field.add_zero, Field.zero_add]
      | old _ _ | plus _ | corner =>
        simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]
  | 2 =>
    cases my with
    | old j' k =>
      cases mz with
      | plus k' =>
        rw [fin1_eq j' ⟨0, by omega⟩]
        simp only [shTensorMode, true_and, Field.one_mul, Field.zero_mul, Field.add_zero, Field.zero_add]
      | old _ _ | minus _ | corner =>
        simp only [shTensorMode, Field.mul_zero, Field.add_zero]
    | plus j' =>
      cases mz with
      | corner =>
        rw [fin1_eq j' ⟨0, by omega⟩]
        simp only [shTensorMode, ↓reduceIte, Field.one_mul, Field.zero_mul, Field.add_zero, Field.zero_add]
      | old _ _ | plus _ | minus _ =>
        simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]
    | minus _ | corner =>
      cases mz <;> simp only [shTensorMode, Field.mul_zero, Field.zero_mul, Field.add_zero]

/-- Reindex a `finSum ((1 + 1) * (c + 1))` over `ModeIdx 1 c` into its 4 blocks. -/
private theorem finSum_mode1c (c : Nat) (g : Fin ((1 + 1) * (c + 1)) → F) :
    finSum ((1 + 1) * (c + 1)) g =
    finSum c (fun k => g (modeToFin 1 c (.old ⟨0, by omega⟩ k))) +
    g (modeToFin 1 c (.plus ⟨0, by omega⟩)) +
    finSum c (fun k => g (modeToFin 1 c (.minus k))) +
    g (modeToFin 1 c .corner) := by
  have heq : (1 + 1) * (c + 1) = c + 1 + c + 1 := by omega
  have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f : Nat → F),
      finSum n1 (fun i => f i.val) = finSum n2 (fun i => f i.val) := by
    intro n1 n2 h f; subst h; rfl
  let gNat : Nat → F := fun n => if hn : n < (1 + 1) * (c + 1) then g ⟨n, hn⟩ else 0
  have hg_at : ∀ (n : Nat) (hn : n < (1 + 1) * (c + 1)), gNat n = g ⟨n, hn⟩ := fun n hn => by
    dsimp only [gNat]; simp only [hn, ↓reduceDIte]
  have h1 : finSum ((1 + 1) * (c + 1)) g = finSum ((1 + 1) * (c + 1)) (fun i => gNat i.val) :=
    finSum_congr fun i => (hg_at i.val i.isLt).symm
  rw [h1, hcast _ _ heq gNat]
  rw [finSum_succ, finSum_add_split (c + 1) c, finSum_succ]
  congr 1
  · congr 1
    · congr 1
      · apply finSum_congr; intro k; simp only [Fin.val_castSucc]
        have hlt : k.val < (1 + 1) * (c + 1) := by have := k.isLt; omega
        rw [hg_at k.val hlt]; congr 1; exact Fin.ext (by dsimp [modeToFin]; omega)
      · simp only [Fin.val_castSucc]
        have hlt : c < (1 + 1) * (c + 1) := by omega
        rw [hg_at c hlt]; congr 1; exact Fin.ext (by dsimp [modeToFin]; omega)
    · apply finSum_congr; intro k; simp only [Fin.val_castSucc]
      have hlt : c + 1 + k.val < (1 + 1) * (c + 1) := by have := k.isLt; omega
      rw [hg_at (c + 1 + k.val) hlt]; congr 1; exact Fin.ext (by dsimp [modeToFin]; omega)
  · have hlt : c + 1 + c < (1 + 1) * (c + 1) := by omega
    rw [hg_at (c + 1 + c) hlt]; congr 1; exact Fin.ext (by dsimp [modeToFin]; omega)

/-- The 11-line characteristic-free kernel deduction for `K_{3, 1}(P · Sh_λ(1, 1, c))`:
forces `5c + 5` coordinates to `0` for any `λ`, and `5c + 6` when `λ = 1`! -/
private theorem koszul31_sh11c_kernel (c : Nat) (lam : F)
    (v : Fin 3 → Fin ((1 + 1) * (c + 1)) → F)
    (hv : ∀ (rb : Fin 3) (z : Fin ((c + 1) * (1 + 1))),
      koszul31Apply (projSlice (projThin11 (F := F)) (shTensor 1 1 c lam)) v rb z = 0) :
    (∀ k : Fin c, v ⟨0, by omega⟩ (modeToFin 1 c (.minus k)) = 0) ∧
    (∀ k : Fin c, v ⟨1, by omega⟩ (modeToFin 1 c (.minus k)) = 0) ∧
    (∀ k : Fin c, v ⟨2, by omega⟩ (modeToFin 1 c (.minus k)) = 0) ∧
    (∀ k : Fin c, v ⟨0, by omega⟩ (modeToFin 1 c (.old ⟨0, by omega⟩ k)) = 0) ∧
    (∀ k : Fin c, v ⟨1, by omega⟩ (modeToFin 1 c (.old ⟨0, by omega⟩ k)) = 0) ∧
    v ⟨1, by omega⟩ (modeToFin 1 c (.plus ⟨0, by omega⟩)) = 0 ∧
    v ⟨0, by omega⟩ (modeToFin 1 c .corner) = 0 ∧
    v ⟨2, by omega⟩ (modeToFin 1 c (.plus ⟨0, by omega⟩)) = 0 ∧
    v ⟨2, by omega⟩ (modeToFin 1 c .corner) = 0 ∧
    v ⟨0, by omega⟩ (modeToFin 1 c (.plus ⟨0, by omega⟩)) = 0 ∧
    (lam = 1 → v ⟨1, by omega⟩ (modeToFin 1 c .corner) = 0) := by
  let S := projSlice (projThin11 (F := F)) (shTensor 1 1 c lam)
  have hite_mul : ∀ {n : Nat} (k : Fin n) (f : Fin n → F),
      finSum n (fun j => (if j = k then (1 : F) else 0) * f j) = f k := by
    intro n k f
    rw [finSum_congr (g := fun j => if j = k then f j else 0)]
    · exact finSum_ite_eq n k f
    · intro j
      by_cases h : j = k
      · simp only [h, ↓reduceIte, Field.one_mul]
      · simp only [h, ↓reduceIte, Field.zero_mul]
  have hS0_old : ∀ (k : Fin c) (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨0, by omega⟩ y (modeToFin c 1 (.old k ⟨0, by omega⟩)) * w y) = 0 := by
    intro k w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero]
  have hS0_plus : ∀ (k : Fin c) (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨0, by omega⟩ y (modeToFin c 1 (.plus k)) * w y) =
      w (modeToFin 1 c (.minus k)) := by
    intro k w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero, Field.zero_add]
    exact hite_mul k (fun j => w (modeToFin 1 c (.minus j)))
  have hS0_minus : ∀ (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨0, by omega⟩ y (modeToFin c 1 (.minus ⟨0, by omega⟩)) * w y) =
      w (modeToFin 1 c (.plus ⟨0, by omega⟩)) := by
    intro w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.one_mul, Field.zero_mul, finSum_const_zero, Field.add_zero, Field.zero_add]
  have hS0_corner : ∀ (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨0, by omega⟩ y (modeToFin c 1 .corner) * w y) =
      lam * w (modeToFin 1 c .corner) := by
    intro w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero, Field.zero_add]
  have hS1_old : ∀ (k : Fin c) (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨1, by omega⟩ y (modeToFin c 1 (.old k ⟨0, by omega⟩)) * w y) =
      w (modeToFin 1 c (.minus k)) := by
    intro k w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero, Field.zero_add]
    exact hite_mul k (fun j => w (modeToFin 1 c (.minus j)))
  have hS1_plus : ∀ (k : Fin c) (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨1, by omega⟩ y (modeToFin c 1 (.plus k)) * w y) = 0 := by
    intro k w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero]
  have hS1_minus : ∀ (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨1, by omega⟩ y (modeToFin c 1 (.minus ⟨0, by omega⟩)) * w y) =
      w (modeToFin 1 c .corner) := by
    intro w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.one_mul, Field.zero_mul, finSum_const_zero, Field.add_zero, Field.zero_add]
  have hS1_corner : ∀ (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨1, by omega⟩ y (modeToFin c 1 .corner) * w y) = 0 := by
    intro w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero]
  have hS2_old : ∀ (k : Fin c) (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨2, by omega⟩ y (modeToFin c 1 (.old k ⟨0, by omega⟩)) * w y) = 0 := by
    intro k w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero]
  have hS2_plus : ∀ (k : Fin c) (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨2, by omega⟩ y (modeToFin c 1 (.plus k)) * w y) =
      w (modeToFin 1 c (.old ⟨0, by omega⟩ k)) := by
    intro k w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero]
    exact hite_mul k (fun j => w (modeToFin 1 c (.old ⟨0, by omega⟩ j)))
  have hS2_minus : ∀ (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨2, by omega⟩ y (modeToFin c 1 (.minus ⟨0, by omega⟩)) * w y) = 0 := by
    intro w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.zero_mul, finSum_const_zero, Field.add_zero]
  have hS2_corner : ∀ (w : Fin ((1 + 1) * (c + 1)) → F),
      finSum ((1 + 1) * (c + 1)) (fun y => S ⟨2, by omega⟩ y (modeToFin c 1 .corner) * w y) =
      w (modeToFin 1 c (.plus ⟨0, by omega⟩)) := by
    intro w; rw [finSum_mode1c]
    simp only [S, projSlice_thin11_eval, Field.one_mul, Field.zero_mul, finSum_const_zero, Field.add_zero, Field.zero_add]
  have hrb0 : ∀ z, finSum ((1 + 1) * (c + 1)) (fun y => S ⟨1, by omega⟩ y z * v ⟨0, by omega⟩ y) -
                   finSum ((1 + 1) * (c + 1)) (fun y => S ⟨0, by omega⟩ y z * v ⟨1, by omega⟩ y) = 0 := fun z => by
    have h := hv ⟨0, by omega⟩ z; unfold koszul31Apply at h; exact h
  have hrb1 : ∀ z, finSum ((1 + 1) * (c + 1)) (fun y => S ⟨2, by omega⟩ y z * v ⟨0, by omega⟩ y) -
                   finSum ((1 + 1) * (c + 1)) (fun y => S ⟨0, by omega⟩ y z * v ⟨2, by omega⟩ y) = 0 := fun z => by
    have h := hv ⟨1, by omega⟩ z; unfold koszul31Apply at h; exact h
  have hrb2 : ∀ z, finSum ((1 + 1) * (c + 1)) (fun y => S ⟨2, by omega⟩ y z * v ⟨1, by omega⟩ y) -
                   finSum ((1 + 1) * (c + 1)) (fun y => S ⟨1, by omega⟩ y z * v ⟨2, by omega⟩ y) = 0 := fun z => by
    have h := hv ⟨2, by omega⟩ z; unfold koszul31Apply at h; exact h
  have h1 : ∀ k : Fin c, v ⟨0, by omega⟩ (modeToFin 1 c (.minus k)) = 0 := fun k => by
    have h := hrb0 (modeToFin c 1 (.old k ⟨0, by omega⟩))
    rw [hS1_old, hS0_old, Field.sub_zero] at h; exact h
  have h2 : ∀ k : Fin c, v ⟨1, by omega⟩ (modeToFin 1 c (.minus k)) = 0 := fun k => by
    have h := hrb0 (modeToFin c 1 (.plus k))
    rw [hS1_plus, hS0_plus, Field.zero_sub] at h; exact Field.neg_eq_zero_iff.mp h
  have h3 : ∀ k : Fin c, v ⟨2, by omega⟩ (modeToFin 1 c (.minus k)) = 0 := fun k => by
    have h := hrb2 (modeToFin c 1 (.old k ⟨0, by omega⟩))
    rw [hS2_old, hS1_old, Field.zero_sub] at h; exact Field.neg_eq_zero_iff.mp h
  have h4 : ∀ k : Fin c, v ⟨0, by omega⟩ (modeToFin 1 c (.old ⟨0, by omega⟩ k)) = 0 := fun k => by
    have h := hrb1 (modeToFin c 1 (.plus k))
    rw [hS2_plus, hS0_plus, h3 k, Field.sub_zero] at h; exact h
  have h5 : ∀ k : Fin c, v ⟨1, by omega⟩ (modeToFin 1 c (.old ⟨0, by omega⟩ k)) = 0 := fun k => by
    have h := hrb2 (modeToFin c 1 (.plus k))
    rw [hS2_plus, hS1_plus, Field.sub_zero] at h; exact h
  have h6 : v ⟨1, by omega⟩ (modeToFin 1 c (.plus ⟨0, by omega⟩)) = 0 := by
    have h := hrb2 (modeToFin c 1 .corner)
    rw [hS2_corner, hS1_corner, Field.sub_zero] at h; exact h
  have h7 : v ⟨0, by omega⟩ (modeToFin 1 c .corner) = 0 := by
    have h := hrb0 (modeToFin c 1 (.minus ⟨0, by omega⟩))
    rw [hS1_minus, hS0_minus, h6, Field.sub_zero] at h; exact h
  have h8 : v ⟨2, by omega⟩ (modeToFin 1 c (.plus ⟨0, by omega⟩)) = 0 := by
    have h := hrb1 (modeToFin c 1 (.minus ⟨0, by omega⟩))
    rw [hS2_minus, hS0_minus, Field.zero_sub] at h; exact Field.neg_eq_zero_iff.mp h
  have h9 : v ⟨2, by omega⟩ (modeToFin 1 c .corner) = 0 := by
    have h := hrb2 (modeToFin c 1 (.minus ⟨0, by omega⟩))
    rw [hS2_minus, hS1_minus, Field.zero_sub] at h; exact Field.neg_eq_zero_iff.mp h
  have h10 : v ⟨0, by omega⟩ (modeToFin 1 c (.plus ⟨0, by omega⟩)) = 0 := by
    have h := hrb1 (modeToFin c 1 .corner)
    rw [hS2_corner, hS0_corner, h9, Field.mul_zero, Field.sub_zero] at h; exact h
  have h11 : lam = 1 → v ⟨1, by omega⟩ (modeToFin 1 c .corner) = 0 := fun hlam => by
    have h := hrb0 (modeToFin c 1 .corner)
    rw [hS1_corner, hS0_corner, hlam, Field.one_mul, Field.zero_sub] at h
    exact Field.neg_eq_zero_iff.mp h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Explicit enumeration of the `5 * c + 5` forced-zero columns of `K_{3, 1}(P · Sh_0(1, 1, c))`. -/
def colIdxSh0 (c : Nat) (j : Fin (5 * c + 5)) : Fin 3 × Fin ((1 + 1) * (c + 1)) :=
  if h1 : j.val < c then
    (⟨0, by omega⟩, modeToFin 1 c (.old ⟨0, by omega⟩ ⟨j.val, h1⟩))
  else if h2 : j.val < 2 * c then
    (⟨0, by omega⟩, modeToFin 1 c (.minus ⟨j.val - c, by omega⟩))
  else if h3 : j.val < 3 * c then
    (⟨1, by omega⟩, modeToFin 1 c (.old ⟨0, by omega⟩ ⟨j.val - 2 * c, by omega⟩))
  else if h4 : j.val < 4 * c then
    (⟨1, by omega⟩, modeToFin 1 c (.minus ⟨j.val - 3 * c, by omega⟩))
  else if h5 : j.val < 5 * c then
    (⟨2, by omega⟩, modeToFin 1 c (.minus ⟨j.val - 4 * c, by omega⟩))
  else if j.val = 5 * c then
    (⟨0, by omega⟩, modeToFin 1 c (.plus ⟨0, by omega⟩))
  else if j.val = 5 * c + 1 then
    (⟨0, by omega⟩, modeToFin 1 c .corner)
  else if j.val = 5 * c + 2 then
    (⟨1, by omega⟩, modeToFin 1 c (.plus ⟨0, by omega⟩))
  else if j.val = 5 * c + 3 then
    (⟨2, by omega⟩, modeToFin 1 c (.plus ⟨0, by omega⟩))
  else
    (⟨2, by omega⟩, modeToFin 1 c .corner)

/-- Left inverse of `colIdxSh0` (proves injectivity in `O(10)` branches!). -/
private def colIdxSh0Inv (c : Nat) (p : Fin 3 × Fin ((1 + 1) * (c + 1))) : Nat :=
  match p.1.val, finToMode 1 c p.2 with
  | 0, .old _ k => k.val
  | 0, .minus k => c + k.val
  | 1, .old _ k => 2 * c + k.val
  | 1, .minus k => 3 * c + k.val
  | 2, .minus k => 4 * c + k.val
  | 0, .plus _  => 5 * c
  | 0, .corner  => 5 * c + 1
  | 1, .plus _  => 5 * c + 2
  | 2, .plus _  => 5 * c + 3
  | 2, .corner  => 5 * c + 4
  | _, _        => 5 * c + 5

private theorem colIdxSh0Inv_left (c : Nat) (j : Fin (5 * c + 5)) :
    colIdxSh0Inv c (colIdxSh0 c j) = j.val := by
  have hj := j.isLt
  unfold colIdxSh0
  repeat' split
  all_goals
    unfold colIdxSh0Inv
    simp only [finToMode_modeToFin]
    try omega

private theorem colIdxSh0_inj (c : Nat) (j1 j2 : Fin (5 * c + 5))
    (h : colIdxSh0 c j1 = colIdxSh0 c j2) : j1 = j2 := by
  have h1 := congrArg (colIdxSh0Inv c) h
  rw [colIdxSh0Inv_left, colIdxSh0Inv_left] at h1
  exact Fin.ext h1

/-- Explicit enumeration of the `5 * c + 6` forced-zero columns of `K_{3, 1}(P · Sh_1(1, 1, c))`. -/
def colIdxSh1 (c : Nat) (j : Fin (5 * c + 6)) : Fin 3 × Fin ((1 + 1) * (c + 1)) :=
  if hj : j.val < 5 * c + 5 then colIdxSh0 c ⟨j.val, hj⟩
  else (⟨1, by omega⟩, modeToFin 1 c .corner)

private theorem colIdxSh1_inj (c : Nat) (j1 j2 : Fin (5 * c + 6))
    (h : colIdxSh1 c j1 = colIdxSh1 c j2) : j1 = j2 := by
  have hinv : ∀ j : Fin (5 * c + 6), colIdxSh0Inv c (colIdxSh1 c j) = j.val := fun j => by
    unfold colIdxSh1
    by_cases hj : j.val < 5 * c + 5
    · simp only [hj, ↓reduceDIte]; exact colIdxSh0Inv_left c ⟨j.val, hj⟩
    · simp only [hj, ↓reduceDIte]; unfold colIdxSh0Inv
      simp only [finToMode_modeToFin]
      have := j.isLt; omega
  have h1 := congrArg (colIdxSh0Inv c) h
  rw [hinv, hinv] at h1
  exact Fin.ext h1

/-- **Characteristic-Free Border-Rank Lower Bound for `Sh_0(1, 1, c)` (`sh0_11c_border_rank_lb`):**
For ALL `c : Nat`, EVERY field `F` (including `GF2`), and every `r : Nat`:
`HasBorderRankGen (shTensor (F := F) 1 1 c 0) r → 5 * c + 5 ≤ 2 * r` (equivalently `r ≥ (5 * c + 6) / 2`)! -/
theorem sh0_11c_border_rank_lb (c r : Nat)
    (hBR : HasBorderRankGen (shTensor (F := F) 1 1 c 0) r) :
    5 * c + 5 ≤ 2 * r := by
  apply koszul31_border_rank_lb (projThin11 (F := F)) (colIdxSh0 c) _ hBR
  intro u v hv j
  have hker := koszul31_sh11c_kernel c (0 : F) v hv
  have hv_eq : v (colIdxSh0 c j).1 (colIdxSh0 c j).2 = u j := by
    dsimp only [v]
    rw [finSum_congr (fun i => ite_congr (propext ⟨fun h => colIdxSh0_inj c i j h, fun h => h ▸ rfl⟩)
          (fun _ => rfl) (fun _ => rfl))]
    exact finSum_ite_eq (5 * c + 5) j u
  rw [← hv_eq]
  unfold colIdxSh0
  repeat' split
  · exact hker.2.2.2.1 _
  · exact hker.1 _
  · exact hker.2.2.2.2.1 _
  · exact hker.2.1 _
  · exact hker.2.2.1 _
  · exact hker.2.2.2.2.2.2.2.2.2.1
  · exact hker.2.2.2.2.2.2.1
  · exact hker.2.2.2.2.2.1
  · exact hker.2.2.2.2.2.2.2.1
  · exact hker.2.2.2.2.2.2.2.2.1

/-- **Characteristic-Free Border-Rank Lower Bound for `Sh_1(1, 1, c)` (`sh1_11c_border_rank_lb`):**
For ALL `c : Nat`, EVERY field `F` (including `GF2`), and every `r : Nat`:
`HasBorderRankGen (shTensor (F := F) 1 1 c 1) r → 5 * c + 6 ≤ 2 * r` (equivalently `r ≥ (5 * c + 7) / 2`)! -/
theorem sh1_11c_border_rank_lb (c r : Nat)
    (hBR : HasBorderRankGen (shTensor (F := F) 1 1 c 1) r) :
    5 * c + 6 ≤ 2 * r := by
  apply koszul31_border_rank_lb (projThin11 (F := F)) (colIdxSh1 c) _ hBR
  intro u v hv j
  have hker := koszul31_sh11c_kernel c (1 : F) v hv
  have hv_eq : v (colIdxSh1 c j).1 (colIdxSh1 c j).2 = u j := by
    dsimp only [v]
    rw [finSum_congr (fun i => ite_congr (propext ⟨fun h => colIdxSh1_inj c i j h, fun h => h ▸ rfl⟩)
          (fun _ => rfl) (fun _ => rfl))]
    exact finSum_ite_eq (5 * c + 6) j u
  rw [← hv_eq]
  unfold colIdxSh1
  by_cases hj : j.val < 5 * c + 5
  · simp only [hj, ↓reduceDIte]; unfold colIdxSh0
    repeat' split
    · exact hker.2.2.2.1 _
    · exact hker.1 _
    · exact hker.2.2.2.2.1 _
    · exact hker.2.1 _
    · exact hker.2.2.1 _
    · exact hker.2.2.2.2.2.2.2.2.2.1
    · exact hker.2.2.2.2.2.2.1
    · exact hker.2.2.2.2.2.1
    · exact hker.2.2.2.2.2.2.2.1
    · exact hker.2.2.2.2.2.2.2.2.1
  · simp only [hj, ↓reduceDIte]
    exact hker.2.2.2.2.2.2.2.2.2.2 rfl

/-! ## Section 2: Exact `{-1, 0, 1}` Degree-4 `Z[t]` 5-Term Degeneration for `Sh_0(1, 1, 1)` (ALL Fields `F`!) -/

/-- Fast exact degree-4 integer polynomial convolution (provably equal to `intFpsMul` for `d ≤ 4`). -/
private def intMul4 (p q : Nat → Int) : Nat → Int
  | 0 => p 0 * q 0
  | 1 => p 0 * q 1 + p 1 * q 0
  | 2 => p 0 * q 2 + p 1 * q 1 + p 2 * q 0
  | 3 => p 0 * q 3 + p 1 * q 2 + p 2 * q 1 + p 3 * q 0
  | _ => p 0 * q 4 + p 1 * q 3 + p 2 * q 2 + p 3 * q 1 + p 4 * q 0

private theorem intFpsMul_eq_intMul4 (p q : Nat → Int) (d : Nat) (hd : d ≤ 4) :
    intFpsMul p q d = intMul4 p q d := by
  match d with
  | 0 =>
    change 0 + p 0 * q 0 = p 0 * q 0; rw [Int.zero_add]
  | 1 =>
    change (0 + p 0 * q 1) + p 1 * q 0 = p 0 * q 1 + p 1 * q 0; rw [Int.zero_add]
  | 2 =>
    change ((0 + p 0 * q 2) + p 1 * q 1) + p 2 * q 0 = p 0 * q 2 + p 1 * q 1 + p 2 * q 0; rw [Int.zero_add]
  | 3 =>
    change (((0 + p 0 * q 3) + p 1 * q 2) + p 2 * q 1) + p 3 * q 0 =
           p 0 * q 3 + p 1 * q 2 + p 2 * q 1 + p 3 * q 0; rw [Int.zero_add]
  | 4 =>
    change ((((0 + p 0 * q 4) + p 1 * q 3) + p 2 * q 2) + p 3 * q 1) + p 4 * q 0 =
           p 0 * q 4 + p 1 * q 3 + p 2 * q 2 + p 3 * q 1 + p 4 * q 0; rw [Int.zero_add]

private def sh111A4 : Fin 5 → Fin 4 → Nat → Int := fun r x d =>
  match r.val, x.val, d with
  | 0, 0, 3 | 0, 0, 4 => 1
  | 0, 2, 0 | 0, 3, 2 => -1
  | 1, 0, 3 | 1, 0, 4 => -1
  | 1, 2, 0 | 1, 2, 1 | 1, 3, 2 | 1, 3, 3 => 1
  | 2, 1, 0 | 2, 1, 1 | 2, 2, 0 | 2, 3, 2 => 1
  | 3, 1, 0 | 3, 1, 1 | 3, 2, 0 | 3, 2, 1 | 3, 3, 2 | 3, 3, 3 => -1
  | 4, 2, 0 => -1
  | _, _, _ => 0

private def sh111B4 : Fin 5 → Fin 4 → Nat → Int := fun r y d =>
  match r.val, y.val, d with
  | 0, 0, 2 | 0, 1, 0 | 0, 1, 1 | 0, 2, 0 => 1
  | 1, 0, 2 | 1, 1, 0 | 1, 2, 0 => 1
  | 2, 0, 2 | 2, 2, 0 | 2, 3, 3 | 2, 3, 4 => 1
  | 3, 0, 2 | 3, 2, 0 | 3, 3, 3 => 1
  | 4, 2, 0 => 1
  | _, _, _ => 0

private def sh111C4 : Fin 5 → Fin 4 → Nat → Int := fun r z d =>
  match r.val, z.val, d with
  | 0, 1, 1 | 0, 2, 0 => 1
  | 0, 3, 3 | 0, 3, 4 => -1
  | 1, 1, 1 | 1, 2, 0 => 1
  | 1, 3, 3 => -1
  | 2, 0, 3 | 2, 0, 4 | 2, 2, 0 => 1
  | 3, 0, 3 | 3, 2, 0 => 1
  | 4, 1, 2 => 1
  | _, _, _ => 0

private def sh111TargetZ (x y z : Fin 4) : Int :=
  match x.val, y.val, z.val with
  | 0, 1, 2 | 2, 0, 1 | 1, 2, 0 | 1, 3, 2 | 2, 1, 3 | 3, 2, 1 => 1
  | _, _, _ => 0

private def sh111EvalFast (x y z : Fin 4) (d : Nat) : Int :=
  intMul4 (intMul4 (sh111A4 ⟨0, by omega⟩ x) (sh111B4 ⟨0, by omega⟩ y)) (sh111C4 ⟨0, by omega⟩ z) d +
  intMul4 (intMul4 (sh111A4 ⟨1, by omega⟩ x) (sh111B4 ⟨1, by omega⟩ y)) (sh111C4 ⟨1, by omega⟩ z) d +
  intMul4 (intMul4 (sh111A4 ⟨2, by omega⟩ x) (sh111B4 ⟨2, by omega⟩ y)) (sh111C4 ⟨2, by omega⟩ z) d +
  intMul4 (intMul4 (sh111A4 ⟨3, by omega⟩ x) (sh111B4 ⟨3, by omega⟩ y)) (sh111C4 ⟨3, by omega⟩ z) d +
  intMul4 (intMul4 (sh111A4 ⟨4, by omega⟩ x) (sh111B4 ⟨4, by omega⟩ y)) (sh111C4 ⟨4, by omega⟩ z) d

private theorem sh111_eval_eq_fast (x y z : Fin 4) (d : Nat) (hd : d ≤ 4) :
    intTensorEval 5 sh111A4 sh111B4 sh111C4 x y z d = sh111EvalFast x y z d := by
  have hterm : ∀ k : Fin 5,
      intFpsMul (intFpsMul (sh111A4 k x) (sh111B4 k y)) (sh111C4 k z) d =
      intMul4 (intMul4 (sh111A4 k x) (sh111B4 k y)) (sh111C4 k z) d := by
    intro k
    match d with
    | 0 =>
      rw [intFpsMul_eq_intMul4 _ _ 0 (by omega)]; simp only [intMul4]
      rw [intFpsMul_eq_intMul4 _ _ 0 (by omega)]; rfl
    | 1 =>
      rw [intFpsMul_eq_intMul4 _ _ 1 (by omega)]; simp only [intMul4]
      rw [intFpsMul_eq_intMul4 _ _ 0 (by omega), intFpsMul_eq_intMul4 _ _ 1 (by omega)]; rfl
    | 2 =>
      rw [intFpsMul_eq_intMul4 _ _ 2 (by omega)]; simp only [intMul4]
      rw [intFpsMul_eq_intMul4 _ _ 0 (by omega), intFpsMul_eq_intMul4 _ _ 1 (by omega),
          intFpsMul_eq_intMul4 _ _ 2 (by omega)]; rfl
    | 3 =>
      rw [intFpsMul_eq_intMul4 _ _ 3 (by omega)]; simp only [intMul4]
      rw [intFpsMul_eq_intMul4 _ _ 0 (by omega), intFpsMul_eq_intMul4 _ _ 1 (by omega),
          intFpsMul_eq_intMul4 _ _ 2 (by omega), intFpsMul_eq_intMul4 _ _ 3 (by omega)]; rfl
    | 4 =>
      rw [intFpsMul_eq_intMul4 _ _ 4 (by omega)]; simp only [intMul4]
      rw [intFpsMul_eq_intMul4 _ _ 0 (by omega), intFpsMul_eq_intMul4 _ _ 1 (by omega),
          intFpsMul_eq_intMul4 _ _ 2 (by omega), intFpsMul_eq_intMul4 _ _ 3 (by omega),
          intFpsMul_eq_intMul4 _ _ 4 (by omega)]; rfl
  unfold intTensorEval sh111EvalFast
  change ((((0 + intFpsMul (intFpsMul (sh111A4 ⟨0, by omega⟩ x) (sh111B4 ⟨0, by omega⟩ y)) (sh111C4 ⟨0, by omega⟩ z) d) +
            intFpsMul (intFpsMul (sh111A4 ⟨1, by omega⟩ x) (sh111B4 ⟨1, by omega⟩ y)) (sh111C4 ⟨1, by omega⟩ z) d) +
            intFpsMul (intFpsMul (sh111A4 ⟨2, by omega⟩ x) (sh111B4 ⟨2, by omega⟩ y)) (sh111C4 ⟨2, by omega⟩ z) d) +
            intFpsMul (intFpsMul (sh111A4 ⟨3, by omega⟩ x) (sh111B4 ⟨3, by omega⟩ y)) (sh111C4 ⟨3, by omega⟩ z) d) +
            intFpsMul (intFpsMul (sh111A4 ⟨4, by omega⟩ x) (sh111B4 ⟨4, by omega⟩ y)) (sh111C4 ⟨4, by omega⟩ z) d = _
  rw [Int.zero_add, hterm ⟨0, by omega⟩, hterm ⟨1, by omega⟩, hterm ⟨2, by omega⟩,
      hterm ⟨3, by omega⟩, hterm ⟨4, by omega⟩]

private theorem sh111_fast_check_all :
    (List.range 4).all (fun x =>
      (List.range 4).all (fun y =>
        (List.range 4).all (fun z =>
          if hx : x < 4 then if hy : y < 4 then if hz : z < 4 then
            (sh111EvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 0 == 0) &&
            (sh111EvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 1 == 0) &&
            (sh111EvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 2 == 0) &&
            (sh111EvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 3 == 0) &&
            (sh111EvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 4 == sh111TargetZ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
          else true else true else true))) = true := rfl

private theorem list_all_range {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) {k : Nat} (hk : k < n) : p k = true := by
  have hmem : k ∈ List.range n := List.mem_range.mpr hk
  exact List.all_eq_true.mp h k hmem

/-- **Exact 5-Term Characteristic-Free Border Decomposition of `Sh_0(1, 1, 1)` (`sh0_111_border_rank_le_5`):**
Valid over EVERY field `F` (including `GF2`) via the exact `{-1, 0, 1}` degree-4 `Z[t]` lift! -/
theorem sh0_111_border_rank_le_5 :
    HasBorderRankGen (shTensor (F := F) 1 1 1 0) 5 := by
  have hall : ∀ (x y z : Fin 4),
      sh111EvalFast x y z 0 = 0 ∧ sh111EvalFast x y z 1 = 0 ∧
      sh111EvalFast x y z 2 = 0 ∧ sh111EvalFast x y z 3 = 0 ∧
      sh111EvalFast x y z 4 = sh111TargetZ x y z := by
    intro x y z
    have h1 := list_all_range sh111_fast_check_all x.isLt
    have h2 := list_all_range h1 y.isLt
    have h3 := list_all_range h2 z.isLt
    simp only [x.isLt, y.isLt, z.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h3
    exact ⟨h3.1.1.1.1, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩
  have hlo : ∀ (x y z : Fin 4), ∀ d < 4, intTensorEval 5 sh111A4 sh111B4 sh111C4 x y z d = 0 := by
    intro x y z d hd
    rw [sh111_eval_eq_fast x y z d (by omega)]
    have ha := hall x y z
    match d with
    | 0 => exact ha.1
    | 1 => exact ha.2.1
    | 2 => exact ha.2.2.1
    | 3 => exact ha.2.2.2.1
  have hhi : ∀ (x y z : Fin 4), intTensorEval 5 sh111A4 sh111B4 sh111C4 x y z 4 = sh111TargetZ x y z := by
    intro x y z
    rw [sh111_eval_eq_fast x y z 4 (by omega)]
    exact (hall x y z).2.2.2.2
  have h := hasBorderRankGen_of_intPoly (F := F) (TZ := sh111TargetZ) sh111A4 sh111B4 sh111C4 hlo hhi
  have heq : (fun x y z : Fin 4 => Field.ofInt (F := F) (sh111TargetZ x y z)) =
             shTensor (F := F) 1 1 1 0 := by
    funext x y z
    have h0 : finToMode 1 1 ⟨0, by omega⟩ = .old ⟨0, by omega⟩ ⟨0, by omega⟩ := rfl
    have h1 : finToMode 1 1 ⟨1, by omega⟩ = .plus ⟨0, by omega⟩ := rfl
    have h2 : finToMode 1 1 ⟨2, by omega⟩ = .minus ⟨0, by omega⟩ := rfl
    have h3 : finToMode 1 1 ⟨3, by omega⟩ = .corner := rfl
    rcases x with ⟨xv, hxv⟩; rcases y with ⟨yv, hyv⟩; rcases z with ⟨zv, hzv⟩
    unfold shTensor
    match xv, yv, zv with
    | 0, 1, 2 => rw [h0, h1, h2]; simp only [sh111TargetZ, shTensorMode, and_self, ↓reduceIte, Field.ofInt_one]
    | 2, 0, 1 => rw [h2, h0, h1]; simp only [sh111TargetZ, shTensorMode, and_self, ↓reduceIte, Field.ofInt_one]
    | 1, 2, 0 => rw [h1, h2, h0]; simp only [sh111TargetZ, shTensorMode, and_self, ↓reduceIte, Field.ofInt_one]
    | 1, 3, 2 => rw [h1, h3, h2]; simp only [sh111TargetZ, shTensorMode, ↓reduceIte, Field.ofInt_one]
    | 2, 1, 3 => rw [h2, h1, h3]; simp only [sh111TargetZ, shTensorMode, ↓reduceIte, Field.ofInt_one]
    | 3, 2, 1 => rw [h3, h2, h1]; simp only [sh111TargetZ, shTensorMode, ↓reduceIte, Field.ofInt_one]
    | 0,0,0 | 0,0,1 | 0,0,2 | 0,0,3 | 0,1,0 | 0,1,1 | 0,1,3
    | 0,2,0 | 0,2,1 | 0,2,2 | 0,2,3 | 0,3,0 | 0,3,1 | 0,3,2 | 0,3,3
    | 1,0,0 | 1,0,1 | 1,0,2 | 1,0,3 | 1,1,0 | 1,1,1 | 1,1,2 | 1,1,3
    | 1,2,1 | 1,2,2 | 1,2,3 | 1,3,0 | 1,3,1 | 1,3,3
    | 2,0,0 | 2,0,2 | 2,0,3 | 2,1,0 | 2,1,1 | 2,1,2
    | 2,2,0 | 2,2,1 | 2,2,2 | 2,2,3 | 2,3,0 | 2,3,1 | 2,3,2 | 2,3,3
    | 3,0,0 | 3,0,1 | 3,0,2 | 3,0,3 | 3,1,0 | 3,1,1 | 3,1,2 | 3,1,3
    | 3,2,0 | 3,2,2 | 3,2,3 | 3,3,0 | 3,3,1 | 3,3,2 | 3,3,3 =>
      rfl
  rw [heq] at h; exact h

/-! ## Section 3: Exact `{-1, 0, 1}` Degree-1 `Z[t]` 5-Term Inductive Block `T_pair` (`c → c + 2`) -/

/-- The 6-monomial two-slice block `T_pair(c; k0, k1)` on `Fin 4 × Fin (2*(c+1)) × Fin (2*(c+1))`
for two distinct indices `k0 ≠ k1 : Fin c`. -/
def tPairTensor (c : Nat) (k0 k1 : Fin c) :
    Fin ((1 + 1) * (1 + 1)) → Fin ((1 + 1) * (c + 1)) → Fin ((c + 1) * (1 + 1)) → F :=
  fun x y z =>
    match finToMode 1 1 x, finToMode 1 c y, finToMode c 1 z with
    | .minus _, .old _ k, .plus k'  => if (k = k0 ∧ k' = k0) ∨ (k = k1 ∧ k' = k1) then 1 else 0
    | .plus _,  .minus k, .old k' _ => if (k = k0 ∧ k' = k0) ∨ (k = k1 ∧ k' = k1) then 1 else 0
    | .corner,  .minus k, .plus k'  => if (k = k0 ∧ k' = k0) ∨ (k = k1 ∧ k' = k1) then 1 else 0
    | _, _, _ => 0

/-- Canonical finite `4 × 5 × 5` `Z[t]` representation of `T_pair`:
- Mode A (`Fin 4`): `0 = other`, `1 = A+`, `2 = A-`, `3 = α`
- Mode B (`Fin 5`): `0 = B_{0,k0}`, `1 = B_{0,k1}`, `2 = B-_{k0}`, `3 = B-_{k1}`, `4 = other`
- Mode C (`Fin 5`): `0 = C_{k0,0}`, `1 = C_{k1,0}`, `2 = C+_{k0}`, `3 = C+_{k1}`, `4 = other`. -/
private def tPairCanonA : Fin 5 → Fin 4 → Nat → Int := fun r x d =>
  match r.val, x.val, d with
  | 0, 2, 0 | 0, 3, 1 => 1
  | 1, 2, 0 => 1
  | 2, 1, 0 | 2, 3, 1 => 1
  | 3, 1, 0 => 1
  | 4, 1, 0 | 4, 2, 0 | 4, 3, 1 => -1
  | _, _, _ => 0

private def tPairCanonB : Fin 5 → Fin 5 → Nat → Int := fun r y d =>
  match r.val, y.val, d with
  | 0, 2, 0 | 0, 0, 1 => 1 | 0, 3, 0 => -1
  | 1, 2, 0 | 1, 1, 1 => 1 | 1, 3, 0 => -1
  | 2, 2, 0 => 1
  | 3, 3, 0 => -1
  | 4, 2, 0 => 1 | 4, 3, 0 => -1
  | _, _, _ => 0

private def tPairCanonC : Fin 5 → Fin 5 → Nat → Int := fun r z d =>
  match r.val, z.val, d with
  | 0, 2, 0 => 1
  | 1, 3, 0 => 1
  | 2, 2, 0 | 2, 3, 0 | 2, 0, 1 => 1
  | 3, 2, 0 | 3, 3, 0 => 1 | 3, 1, 1 => -1
  | 4, 2, 0 | 4, 3, 0 => 1
  | _, _, _ => 0

private def tPairCanonZ (x : Fin 4) (y z : Fin 5) : Int :=
  match x.val, y.val, z.val with
  | 2, 0, 2 | 2, 1, 3 | 1, 2, 0 | 1, 3, 1 | 3, 2, 2 | 3, 3, 3 => 1
  | _, _, _ => 0

private def tPairEvalFast (x : Fin 4) (y z : Fin 5) (d : Nat) : Int :=
  intMul4 (intMul4 (tPairCanonA ⟨0, by omega⟩ x) (tPairCanonB ⟨0, by omega⟩ y)) (tPairCanonC ⟨0, by omega⟩ z) d +
  intMul4 (intMul4 (tPairCanonA ⟨1, by omega⟩ x) (tPairCanonB ⟨1, by omega⟩ y)) (tPairCanonC ⟨1, by omega⟩ z) d +
  intMul4 (intMul4 (tPairCanonA ⟨2, by omega⟩ x) (tPairCanonB ⟨2, by omega⟩ y)) (tPairCanonC ⟨2, by omega⟩ z) d +
  intMul4 (intMul4 (tPairCanonA ⟨3, by omega⟩ x) (tPairCanonB ⟨3, by omega⟩ y)) (tPairCanonC ⟨3, by omega⟩ z) d +
  intMul4 (intMul4 (tPairCanonA ⟨4, by omega⟩ x) (tPairCanonB ⟨4, by omega⟩ y)) (tPairCanonC ⟨4, by omega⟩ z) d

private theorem tPair_fast_check_all :
    (List.range 4).all (fun x =>
      (List.range 5).all (fun y =>
        (List.range 5).all (fun z =>
          if hx : x < 4 then if hy : y < 5 then if hz : z < 5 then
            (tPairEvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 0 == 0) &&
            (tPairEvalFast ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ 1 == tPairCanonZ ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
          else true else true else true))) = true := rfl

private theorem tPair_eval_eq_fast (x : Fin 4) (y z : Fin 5) (d : Nat) (hd : d ≤ 1) :
    intTensorEval 5 tPairCanonA tPairCanonB tPairCanonC x y z d = tPairEvalFast x y z d := by
  have hterm : ∀ k : Fin 5,
      intFpsMul (intFpsMul (tPairCanonA k x) (tPairCanonB k y)) (tPairCanonC k z) d =
      intMul4 (intMul4 (tPairCanonA k x) (tPairCanonB k y)) (tPairCanonC k z) d := by
    intro k
    match d with
    | 0 => rw [intFpsMul_eq_intMul4 _ _ 0 (by omega)]; simp only [intMul4]; rw [intFpsMul_eq_intMul4 _ _ 0 (by omega)]; rfl
    | 1 => rw [intFpsMul_eq_intMul4 _ _ 1 (by omega)]; simp only [intMul4]
           rw [intFpsMul_eq_intMul4 _ _ 0 (by omega), intFpsMul_eq_intMul4 _ _ 1 (by omega)]; rfl
  unfold intTensorEval tPairEvalFast
  change ((((0 + intFpsMul (intFpsMul (tPairCanonA ⟨0, by omega⟩ x) (tPairCanonB ⟨0, by omega⟩ y)) (tPairCanonC ⟨0, by omega⟩ z) d) +
            intFpsMul (intFpsMul (tPairCanonA ⟨1, by omega⟩ x) (tPairCanonB ⟨1, by omega⟩ y)) (tPairCanonC ⟨1, by omega⟩ z) d) +
            intFpsMul (intFpsMul (tPairCanonA ⟨2, by omega⟩ x) (tPairCanonB ⟨2, by omega⟩ y)) (tPairCanonC ⟨2, by omega⟩ z) d) +
            intFpsMul (intFpsMul (tPairCanonA ⟨3, by omega⟩ x) (tPairCanonB ⟨3, by omega⟩ y)) (tPairCanonC ⟨3, by omega⟩ z) d) +
            intFpsMul (intFpsMul (tPairCanonA ⟨4, by omega⟩ x) (tPairCanonB ⟨4, by omega⟩ y)) (tPairCanonC ⟨4, by omega⟩ z) d = _
  rw [Int.zero_add, hterm ⟨0, by omega⟩, hterm ⟨1, by omega⟩, hterm ⟨2, by omega⟩,
      hterm ⟨3, by omega⟩, hterm ⟨4, by omega⟩]

/-- **Universal 5-Term `{-1, 0, 1}` Degree-1 `Z[t]` Degeneration for `T_pair(c; k0, k1)` (`tPair_border_rank_le_5`):**
Valid for EVERY `c`, EVERY pair `k0 ≠ k1 : Fin c`, and EVERY field `F` (including `GF2`)! -/
theorem tPair_border_rank_le_5 (c : Nat) (k0 k1 : Fin c) (hne : k0 ≠ k1) :
    HasBorderRankGen (tPairTensor (F := F) c k0 k1) 5 := by
  have hall : ∀ (x : Fin 4) (y z : Fin 5),
      tPairEvalFast x y z 0 = 0 ∧ tPairEvalFast x y z 1 = tPairCanonZ x y z := by
    intro x y z
    have h1 := list_all_range tPair_fast_check_all x.isLt
    have h2 := list_all_range h1 y.isLt
    have h3 := list_all_range h2 z.isLt
    simp only [x.isLt, y.isLt, z.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h3
    exact h3
  have hcanon : HasBorderRankGen (fun x y z => Field.ofInt (F := F) (tPairCanonZ x y z)) 5 :=
    hasBorderRankGen_of_intPoly (D := 1) tPairCanonA tPairCanonB tPairCanonC
      (fun x y z d hd => by
        have hd0 : d = 0 := by omega
        subst hd0; rw [tPair_eval_eq_fast x y z 0 (by omega)]; exact (hall x y z).1)
      (fun x y z => by rw [tPair_eval_eq_fast x y z 1 (by omega)]; exact (hall x y z).2)
  let eA : Fin ((1 + 1) * (1 + 1)) → Fin 4 := fun x =>
    match finToMode 1 1 x with
    | .plus _ => ⟨1, by omega⟩ | .minus _ => ⟨2, by omega⟩ | .corner => ⟨3, by omega⟩ | .old _ _ => ⟨0, by omega⟩
  let eB : Fin ((1 + 1) * (c + 1)) → Fin 5 := fun y =>
    match finToMode 1 c y with
    | .old _ k => if k = k0 then ⟨0, by omega⟩ else if k = k1 then ⟨1, by omega⟩ else ⟨4, by omega⟩
    | .minus k => if k = k0 then ⟨2, by omega⟩ else if k = k1 then ⟨3, by omega⟩ else ⟨4, by omega⟩
    | _ => ⟨4, by omega⟩
  let eC : Fin ((c + 1) * (1 + 1)) → Fin 5 := fun z =>
    match finToMode c 1 z with
    | .old k _ => if k = k0 then ⟨0, by omega⟩ else if k = k1 then ⟨1, by omega⟩ else ⟨4, by omega⟩
    | .plus k  => if k = k0 then ⟨2, by omega⟩ else if k = k1 then ⟨3, by omega⟩ else ⟨4, by omega⟩
    | _ => ⟨4, by omega⟩
  have hre := hasBorderRankGen_reindex eA eB eC hcanon
  have heq : (fun x y z => Field.ofInt (F := F) (tPairCanonZ (eA x) (eB y) (eC z))) =
             tPairTensor (F := F) c k0 k1 := by
    have hne' : k1 ≠ k0 := fun h => hne h.symm
    have h3 : ∀ k : Fin c, (k = k0 ∧ k ≠ k1) ∨ (k ≠ k0 ∧ k = k1) ∨ (k ≠ k0 ∧ k ≠ k1) := fun k =>
      if h0 : k = k0 then Or.inl ⟨h0, fun h1 => hne (h0.symm.trans h1)⟩
      else if h1 : k = k1 then Or.inr (Or.inl ⟨h0, h1⟩)
      else Or.inr (Or.inr ⟨h0, h1⟩)
    funext x y z
    dsimp only [eA, eB, eC]; unfold tPairTensor
    cases finToMode 1 1 x with
    | old _ _ =>
      cases finToMode 1 c y <;> cases finToMode c 1 z <;> rfl
    | plus _ =>
      cases finToMode 1 c y with
      | old _ k =>
        cases finToMode c 1 z with
        | old k' _ | plus k' =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (simp only [h1, h2, hne', ↓reduceIte]; rfl)
      | minus k =>
        cases finToMode c 1 z with
        | old k' _ =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne, hne', and_self, and_false, false_and, or_false, false_or, ↓reduceIte];
             first | rfl | exact Field.ofInt_one)
        | plus k' =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (simp only [h1, h2, hne', ↓reduceIte]; rfl)
      | plus _ | corner =>
        cases finToMode c 1 z with
        | old k' _ | plus k' =>
          rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;> (simp only [h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner => rfl
    | minus _ =>
      cases finToMode 1 c y with
      | old _ k =>
        cases finToMode c 1 z with
        | plus k' =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne, hne', and_self, and_false, false_and, or_false, false_or, ↓reduceIte];
             first | rfl | exact Field.ofInt_one)
        | old k' _ =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (simp only [h1, h2, hne', ↓reduceIte]; rfl)
      | minus k =>
        cases finToMode c 1 z with
        | old k' _ | plus k' =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (simp only [h1, h2, hne', ↓reduceIte]; rfl)
      | plus _ | corner =>
        cases finToMode c 1 z with
        | old k' _ | plus k' =>
          rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;> (simp only [h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner => rfl
    | corner =>
      cases finToMode 1 c y with
      | minus k =>
        cases finToMode c 1 z with
        | plus k' =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne, hne', and_self, and_false, false_and, or_false, false_or, ↓reduceIte];
             first | rfl | exact Field.ofInt_one)
        | old k' _ =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (simp only [h1, h2, hne', ↓reduceIte]; rfl)
      | old _ k =>
        cases finToMode c 1 z with
        | old k' _ | plus k' =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;>
            (simp only [h1, h2, h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner =>
          rcases h3 k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (simp only [h1, h2, hne', ↓reduceIte]; rfl)
      | plus _ | corner =>
        cases finToMode c 1 z with
        | old k' _ | plus k' =>
          rcases h3 k' with ⟨h3', h4⟩ | ⟨h3', h4⟩ | ⟨h3', h4⟩ <;> (simp only [h3', h4, hne', ↓reduceIte]; rfl)
        | minus _ | corner => rfl
  rw [heq] at hre; exact hre

/-! ## Section 4: Base `c = 2` (`≤ 8`) and Inductive Step `c → c + 2` (`+ 5`) -/

/-- Exact 8-term degree-1 border decomposition of `Sh_0(1, 1, 2)` = `T_pair(2; 0, 1)` (`5`) + `3` singletons! -/
theorem sh0_112_border_rank_le_8 :
    HasBorderRankGen (shTensor (F := F) 1 1 2 0) 8 := by
  have htp := tPair_border_rank_le_5 (F := F) 2 ⟨0, by omega⟩ ⟨1, by omega⟩
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  let s1 := hasBorderRankGen_single (F := F)
    (fun x : Fin ((1 + 1) * (1 + 1)) => match finToMode 1 1 x with | .old _ _ => 1 | _ => 0)
    (fun y : Fin ((1 + 1) * (2 + 1)) => match finToMode 1 2 y with | .plus _ => 1 | _ => 0)
    (fun z : Fin ((2 + 1) * (1 + 1)) => match finToMode 2 1 z with | .minus _ => 1 | _ => 0)
  let s2 := hasBorderRankGen_single (F := F)
    (fun x : Fin ((1 + 1) * (1 + 1)) => match finToMode 1 1 x with | .plus _ => 1 | _ => 0)
    (fun y : Fin ((1 + 1) * (2 + 1)) => match finToMode 1 2 y with | .corner => 1 | _ => 0)
    (fun z : Fin ((2 + 1) * (1 + 1)) => match finToMode 2 1 z with | .minus _ => 1 | _ => 0)
  let s3 := hasBorderRankGen_single (F := F)
    (fun x : Fin ((1 + 1) * (1 + 1)) => match finToMode 1 1 x with | .minus _ => 1 | _ => 0)
    (fun y : Fin ((1 + 1) * (2 + 1)) => match finToMode 1 2 y with | .plus _ => 1 | _ => 0)
    (fun z : Fin ((2 + 1) * (1 + 1)) => match finToMode 2 1 z with | .corner => 1 | _ => 0)
  have hsum := hasBorderRankGen_add (hasBorderRankGen_add (hasBorderRankGen_add htp s1) s2) s3
  have heq : (fun x y z =>
      tPairTensor (F := F) 2 ⟨0, by omega⟩ ⟨1, by omega⟩ x y z +
      (match finToMode 1 1 x with | .old _ _ => 1 | _ => 0) *
      (match finToMode 1 2 y with | .plus _ => 1 | _ => 0) *
      (match finToMode 2 1 z with | .minus _ => 1 | _ => 0) +
      (match finToMode 1 1 x with | .plus _ => 1 | _ => 0) *
      (match finToMode 1 2 y with | .corner => 1 | _ => 0) *
      (match finToMode 2 1 z with | .minus _ => 1 | _ => 0) +
      (match finToMode 1 1 x with | .minus _ => 1 | _ => 0) *
      (match finToMode 1 2 y with | .plus _ => 1 | _ => 0) *
      (match finToMode 2 1 z with | .corner => 1 | _ => 0)) =
      shTensor (F := F) 1 1 2 0 := by
    funext x y z
    unfold tPairTensor shTensor
    cases finToMode 1 1 x <;> cases finToMode 1 2 y <;> cases finToMode 2 1 z
    all_goals
      simp only [shTensorMode, Field.one_mul, Field.zero_mul, Field.mul_zero, Field.add_zero, Field.zero_add]
    all_goals first
      | rfl
      | (rename_i i j j' i'; simp only [fin1_eq i i', fin1_eq j j', and_self, ↓reduceIte])
      | (rename_i i i'; simp only [fin1_eq i i', ↓reduceIte])
      | (rename_i i k k' i'; rw [fin1_eq i i']; rcases k with ⟨kv, hkv⟩; rcases k' with ⟨kv', hkv'⟩;
         match kv, kv' with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp)
      | (rename_i j j' k k'; rw [fin1_eq j j']; rcases k with ⟨kv, hkv⟩; rcases k' with ⟨kv', hkv'⟩;
         match kv, kv' with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp)
      | (rename_i k k'; rcases k with ⟨kv, hkv⟩; rcases k' with ⟨kv', hkv'⟩;
         match kv, kv' with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp)
  rw [heq] at hsum; exact hsum

/-- Named zero-padding combinator (avoids Lean 4 auxiliary `_match` duplication). -/
private def zeroPadTensorBC {dA dB dC dB' dC' : Nat}
    (invB : Fin dB' → Option (Fin dB)) (invC : Fin dC' → Option (Fin dC))
    (T : Fin dA → Fin dB → Fin dC → F) (x : Fin dA) (y' : Fin dB') (z' : Fin dC') : F :=
  match invB y', invC z' with
  | some y, some z => T x y z
  | _, _ => 0

/-- Universal `Option`-based zero-padding preserves `HasBorderRankGen` with zero case explosion! -/
private theorem hasBorderRankGen_zeroPadBC {dA dB dC dB' dC' r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (invB : Fin dB' → Option (Fin dB)) (invC : Fin dC' → Option (Fin dC))
    (h : HasBorderRankGen T r) :
    HasBorderRankGen (zeroPadTensorBC invB invC T) r := by
  obtain ⟨D, a0, b0, c0, hlo0, hhi0⟩ := h
  let bE : Fin r → Fin dB' → FPS F := fun k y' => match invB y' with | some y => b0 k y | none => fpsZero
  let cE : Fin r → Fin dC' → FPS F := fun k z' => match invC z' with | some z => c0 k z | none => fpsZero
  have h0r : ∀ f : FPS F, fpsMul f fpsZero = fpsZero := fun f => funext (fpsMul_zero f)
  have heval : ∀ x y' z' d,
      fpsTensorEvalGen r a0 bE cE x y' z' d =
      match invB y', invC z' with
      | some y, some z => fpsTensorEvalGen r a0 b0 c0 x y z d
      | _, _ => 0 := by
    intro x y' z' d; unfold fpsTensorEvalGen; dsimp only [bE, cE]
    cases invB y' <;> cases invC z'
    · rw [finSum_congr (g := fun _ => (0 : F))]; · exact finSum_const_zero r
      · intro k; rw [h0r]; rfl
    · rw [finSum_congr (g := fun _ => (0 : F))]; · exact finSum_const_zero r
      · intro k; rw [h0r]; exact fpsZero_mul (F := F) _ d
    · rw [finSum_congr (g := fun _ => (0 : F))]; · exact finSum_const_zero r
      · intro k; exact fpsMul_zero _ d
    · rfl
  refine ⟨D, a0, bE, cE, fun x y' z' d hd => ?_, fun x y' z' => ?_⟩
  · rw [heval]; generalize invB y' = ob; generalize invC z' = oc
    cases ob <;> cases oc <;> first | rfl | exact hlo0 _ _ _ d hd
  · unfold zeroPadTensorBC; rw [heval]; generalize invB y' = ob; generalize invC z' = oc
    cases ob <;> cases oc <;> first | rfl | exact hhi0 _ _ _

/-- Inductive `+2` slice step: `R_bar_F(Sh_0(1, 1, c + 2)) ≤ R_bar_F(Sh_0(1, 1, c)) + 5` over EVERY field `F`! -/
theorem sh0_11c_add2_step (c r : Nat)
    (h : HasBorderRankGen (shTensor (F := F) 1 1 c 0) r) :
    HasBorderRankGen (shTensor (F := F) 1 1 (c + 2) 0) (r + 5) := by
  let invB : Fin ((1 + 1) * (c + 2 + 1)) → Option (Fin ((1 + 1) * (c + 1))) := fun y =>
    match finToMode 1 (c + 2) y with
    | .old i k => if hk : k.val < c then some (modeToFin 1 c (.old i ⟨k.val, hk⟩)) else none
    | .plus i  => some (modeToFin 1 c (.plus i))
    | .minus k => if hk : k.val < c then some (modeToFin 1 c (.minus ⟨k.val, hk⟩)) else none
    | .corner  => some (modeToFin 1 c .corner)
  let invC : Fin ((c + 2 + 1) * (1 + 1)) → Option (Fin ((c + 1) * (1 + 1))) := fun z =>
    match finToMode (c + 2) 1 z with
    | .old k i => if hk : k.val < c then some (modeToFin c 1 (.old ⟨k.val, hk⟩ i)) else none
    | .plus k  => if hk : k.val < c then some (modeToFin c 1 (.plus ⟨k.val, hk⟩)) else none
    | .minus i => some (modeToFin c 1 (.minus i))
    | .corner  => some (modeToFin c 1 .corner)
  let Tpad := zeroPadTensorBC invB invC (shTensor (F := F) 1 1 c 0)
  have hemb : HasBorderRankGen Tpad r := hasBorderRankGen_zeroPadBC invB invC h
  have htp := tPair_border_rank_le_5 (F := F) (c + 2) ⟨c, by omega⟩ ⟨c + 1, by omega⟩
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
  have hsum := hasBorderRankGen_add hemb htp
  have hmerge : ∀ (j k : Fin (c + 2)),
      (if hj : j.val < c then if hk : k.val < c then
        if (⟨j.val, hj⟩ : Fin c) = ⟨k.val, hk⟩ then (1 : F) else 0 else 0 else 0) +
      (if (j = ⟨c, by omega⟩ ∧ k = ⟨c, by omega⟩) ∨ (j = ⟨c + 1, by omega⟩ ∧ k = ⟨c + 1, by omega⟩) then 1 else 0) =
      if j = k then 1 else 0 := by
    intro j k
    by_cases hj : j.val < c <;> by_cases hk : k.val < c
    · simp only [hj, hk, ↓reduceDIte]
      have hnot : ¬ ((j = ⟨c, by omega⟩ ∧ k = ⟨c, by omega⟩) ∨ (j = ⟨c + 1, by omega⟩ ∧ k = ⟨c + 1, by omega⟩)) := by
        intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (have := congrArg Fin.val h1; dsimp at this; omega)
      simp only [hnot, ↓reduceIte, Field.add_zero]
      exact ite_congr (propext ⟨fun h => Fin.ext (by have := congrArg Fin.val h; exact this),
                                fun h => Fin.ext (by have := congrArg Fin.val h; exact this)⟩)
        (fun _ => rfl) (fun _ => rfl)
    · simp only [hj, hk, ↓reduceDIte, Field.zero_add]
      have hne1 : j ≠ k := fun h => hk (h ▸ hj)
      have hnot : ¬ ((j = ⟨c, by omega⟩ ∧ k = ⟨c, by omega⟩) ∨ (j = ⟨c + 1, by omega⟩ ∧ k = ⟨c + 1, by omega⟩)) := by
        intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne1 (h1.trans h2.symm)
      simp only [hne1, hnot, ↓reduceIte]
    · simp only [hj, ↓reduceDIte, Field.zero_add]
      have hne1 : j ≠ k := fun h => hj (h.symm ▸ hk)
      have hnot : ¬ ((j = ⟨c, by omega⟩ ∧ k = ⟨c, by omega⟩) ∨ (j = ⟨c + 1, by omega⟩ ∧ k = ⟨c + 1, by omega⟩)) := by
        intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne1 (h1.trans h2.symm)
      simp only [hne1, hnot, ↓reduceIte]
    · simp only [hj, ↓reduceDIte, Field.zero_add]
      have hjlt := j.isLt; have hklt := k.isLt
      have hiff : ((j = ⟨c, by omega⟩ ∧ k = ⟨c, by omega⟩) ∨ (j = ⟨c + 1, by omega⟩ ∧ k = ⟨c + 1, by omega⟩)) ↔ j = k := by
        constructor
        · intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm
        · intro h; subst h
          by_cases hjc : j.val = c
          · exact Or.inl ⟨Fin.ext hjc, Fin.ext hjc⟩
          · exact Or.inr ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  have heq : (fun x y z =>
      Tpad x y z +
      tPairTensor (F := F) (c + 2) ⟨c, by omega⟩ ⟨c + 1, by omega⟩ x y z) =
      shTensor (F := F) 1 1 (c + 2) 0 := by
    funext x y z
    dsimp only [Tpad, zeroPadTensorBC, invB, invC]
    unfold tPairTensor shTensor
    generalize finToMode 1 1 x = mx
    generalize finToMode 1 (c + 2) y = my
    generalize finToMode (c + 2) 1 z = mz
    cases mx with
    | old ix jx =>
      cases my with
      | old iy ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | plus iy =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
      | minus ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | corner =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
    | plus ix =>
      cases my with
      | old iy ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | plus iy =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
      | minus ky =>
        cases mz with
        | old kz iz =>
          rw [fin1_eq ix iz]
          have h1 := hmerge ky kz
          by_cases hk : ky.val < c <;> by_cases hk' : kz.val < c <;>
            simp only [hk, hk', ↓reduceDIte, finToMode_modeToFin, shTensorMode, and_true] at h1 ⊢ <;> exact h1
        | plus kz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | corner =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
    | minus jx =>
      cases my with
      | old iy ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz =>
          rw [fin1_eq jx iy]
          have h1 := hmerge ky kz
          by_cases hk : ky.val < c <;> by_cases hk' : kz.val < c <;>
            simp only [hk, hk', ↓reduceDIte, finToMode_modeToFin, shTensorMode, true_and] at h1 ⊢ <;> exact h1
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | plus iy =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
      | minus ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | corner =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
    | corner =>
      cases my with
      | old iy ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | plus iy =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
      | minus ky =>
        cases mz with
        | old kz iz => by_cases h1 : ky.val < c <;> by_cases h2 : kz.val < c <;> simp only [h1, h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz =>
          have h1 := hmerge ky kz
          by_cases hk : ky.val < c <;> by_cases hk' : kz.val < c <;>
            simp only [hk, hk', ↓reduceDIte, finToMode_modeToFin, shTensorMode] at h1 ⊢ <;> exact h1
        | minus iz => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => by_cases h1 : ky.val < c <;> simp only [h1, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
      | corner =>
        cases mz with
        | old kz iz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | plus kz => by_cases h2 : kz.val < c <;> simp only [h2, ↓reduceDIte, finToMode_modeToFin, shTensorMode, Field.add_zero]
        | minus iz => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
        | corner => simp only [finToMode_modeToFin, shTensorMode, Field.add_zero]
  exact Eq.mp (congrArg (fun T => HasBorderRankGen T (r + 5)) heq) hsum

/-! ## Section 5: Main Theorems — Exact Border Rank of `Sh_0(1, 1, c)` and `Sh_1(1, 1, 2k+1)` (ALL Fields `F`!) -/

/-- Upper bound `HasBorderRankGen (shTensor 1 1 c 0) ((5 * c + 6) / 2)` for ALL `c ≥ 1` and EVERY field `F`! -/
theorem sh0_11c_border_rank_le (c : Nat) (hc : 1 ≤ c) :
    HasBorderRankGen (shTensor (F := F) 1 1 c 0) ((5 * c + 6) / 2) := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    match c with
    | 0 => omega
    | 1 => exact sh0_111_border_rank_le_5
    | 2 => exact sh0_112_border_rank_le_8
    | c' + 3 =>
      have hprev := ih (c' + 1) (by omega) (by omega)
      have hstep := sh0_11c_add2_step (c' + 1) ((5 * (c' + 1) + 6) / 2) hprev
      have harith : (5 * (c' + 1) + 6) / 2 + 5 = (5 * (c' + 3) + 6) / 2 := by omega
      rw [harith] at hstep
      exact hstep

/-- **Main Theorem 1A (`sh0_11c_exact_border_rank`):**
For ALL `c ≥ 1` and EVERY field `F` (including `GF2`), the exact algebraic border rank of
`Sh_0(1, 1, c)` is `⌈(5c + 5) / 2⌉ = (5 * c + 6) / 2` (strictly below the exact rank `3c + 3`)! -/
theorem sh0_11c_exact_border_rank (c : Nat) (hc : 1 ≤ c) :
    HasBorderRankGen (shTensor (F := F) 1 1 c 0) ((5 * c + 6) / 2) ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) 1 1 c 0) r → (5 * c + 6) / 2 ≤ r) := by
  refine ⟨sh0_11c_border_rank_le c hc, fun r hr => ?_⟩
  have hlb := sh0_11c_border_rank_lb c r hr
  omega

/-- **Main Theorem 1B (`sh1_11_odd_exact_border_rank`):**
For ALL `k : Nat` (`c = 2 * k + 1`) and EVERY field `F` (including `GF2`), the exact algebraic
border rank of `Sh_1(1, 1, 2 * k + 1)` is `5 * k + 6` (vs exact rank `6 * k + 6` for `k ≥ 1`, `6` for `k = 0`)! -/
theorem sh1_11_odd_exact_border_rank (k : Nat) :
    HasBorderRankGen (shTensor (F := F) 1 1 (2 * k + 1) 1) (5 * k + 6) ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) 1 1 (2 * k + 1) 1) r → 5 * k + 6 ≤ r) := by
  constructor
  · have h0 := sh0_11c_border_rank_le (F := F) (2 * k + 1) (by omega)
    have h1 := hasBorderRankGen_sh1_of_sh0 h0
    have harith : (5 * (2 * k + 1) + 6) / 2 + 1 = 5 * k + 6 := by omega
    rw [harith] at h1; exact h1
  · intro r hr
    have hlb := sh1_11c_border_rank_lb (2 * k + 1) r hr
    omega

/-- **Main Theorem 1C (`sh1_11_even_bracket`):**
For ALL `k ≥ 1` (`c = 2 * k`) and EVERY field `F` (including `GF2`), the algebraic border rank
of `Sh_1(1, 1, 2 * k)` satisfies the sharp 1-unit bracket `5 * k + 3 ≤ R_bar_F(Sh_1(1, 1, 2 * k)) ≤ 5 * k + 4`! -/
theorem sh1_11_even_bracket (k : Nat) (hk : 1 ≤ k) :
    HasBorderRankGen (shTensor (F := F) 1 1 (2 * k) 1) (5 * k + 4) ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) 1 1 (2 * k) 1) r → 5 * k + 3 ≤ r) := by
  constructor
  · have h0 := sh0_11c_border_rank_le (F := F) (2 * k) (by omega)
    have h1 := hasBorderRankGen_sh1_of_sh0 h0
    have harith : (5 * (2 * k) + 6) / 2 + 1 = 5 * k + 4 := by omega
    rw [harith] at h1; exact h1
  · intro r hr
    have hlb := sh1_11c_border_rank_lb (2 * k) r hr
    omega

/-- Cyclic-permutation corollaries for `Sh_0(1, c, 1)` and `Sh_0(c, 1, 1)` over EVERY field `F`. -/
theorem sh0_1c1_exact_border_rank (c : Nat) (hc : 1 ≤ c) :
    HasBorderRankGen (shTensor (F := F) 1 c 1 0) ((5 * c + 6) / 2) ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) 1 c 1 0) r → (5 * c + 6) / 2 ≤ r) := by
  have h := sh0_11c_exact_border_rank (F := F) c hc
  exact ⟨hasBorderRankGen_sh_cycle h.1,
         fun r hr => h.2 r (hasBorderRankGen_sh_cycle (hasBorderRankGen_sh_cycle hr))⟩

theorem sh0_c11_exact_border_rank (c : Nat) (hc : 1 ≤ c) :
    HasBorderRankGen (shTensor (F := F) c 1 1 0) ((5 * c + 6) / 2) ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) c 1 1 0) r → (5 * c + 6) / 2 ≤ r) := by
  have h := sh0_11c_exact_border_rank (F := F) c hc
  exact ⟨hasBorderRankGen_sh_cycle (hasBorderRankGen_sh_cycle h.1),
         fun r hr => h.2 r (hasBorderRankGen_sh_cycle hr)⟩

end ExactThinFamily

end BoundaryBorderRank
