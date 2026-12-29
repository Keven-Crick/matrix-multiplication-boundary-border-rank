import BoundaryBorderRank.ShellDef

/-!
# Small-Shape Characteristic-Free Witnesses & `Z`-Unimodular Koszul `(5, 2)` Lower Bounds (`Witnesses`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves exact characteristic-free upper and lower bounds for the `n = 2` boundary shells
`Sh_0(2, 2, 2)` and `Sh_1(2, 2, 2)` over EVERY field `F` (including `GF2`):
1. **`sh0_222_border_rank_le_15`**: exact denominator-free degree-1 `Z[t]` 15-term witness
   (entries in `{-2, -1, 0, 1, 2}`), proving `R_bar_F(Sh_0(2, 2, 2)) ≤ 15 < 18` over EVERY field `F`.
2. **`sh1_222_border_rank_le_16`**: immediate corner addition proving
   `R_bar_F(Sh_1(2, 2, 2)) ≤ 16 < 17` over EVERY field `F` (resolving strict separation at `n = 2`).
3. **`koszul52_lb_of_ut_cert`**: universal `Z`-unimodular triangular-elimination certificate verifier
   lifting sparse integer row-combinations over `K_{5, 2}` to `N ≤ 6 * r` over EVERY field `F`
   (zero division, unit `±1` diagonal).
4. **`sh0_222_border_rank_ge_12`** (`N = 67` pivots) and **`sh1_222_border_rank_ge_12`** (`N = 68` pivots):
   proving `12 ≤ R_bar_F(Sh_0(2, 2, 2)) ≤ 15` and `12 ≤ R_bar_F(Sh_1(2, 2, 2)) ≤ 16 < 17` over EVERY field `F`!
-/

namespace BoundaryBorderRank

section Witnesses

variable {F : Type} [Field F]

/-! ## Fast Balanced Range Checker (O(log n) Recursion Depth for Pure Kernel `rfl`) -/

/-- Structurally recursive balanced binary checker for `∀ k ∈ [lo, lo + len), p k = true`
(reduces purely definitionally by `rfl` with depth `≤ fuel`; `fuel = 8` covers `len ≤ 128`). -/
private def allRangeFuel : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, 0, _ => true
  | 0, _, _ + 1, _ => false
  | _ + 1, _, 0, _ => true
  | _ + 1, lo, 1, p => p lo
  | fuel + 1, lo, n + 2, p =>
    let half := (n + 2) / 2
    allRangeFuel fuel lo half p && allRangeFuel fuel (lo + half) (n + 2 - half) p

private def allRange (lo len : Nat) (p : Nat → Bool) : Bool :=
  allRangeFuel 8 lo len p

private theorem allRangeFuel_spec {fuel lo len : Nat} {p : Nat → Bool}
    (h : allRangeFuel fuel lo len p = true) {k : Nat} (hlo : lo ≤ k) (hhi : k < lo + len) :
    p k = true := by
  induction fuel generalizing lo len with
  | zero =>
    match len with
    | 0 => omega
    | _ + 1 => exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    match len with
    | 0 => omega
    | 1 =>
      have hk : k = lo := by omega
      subst hk; exact h
    | n + 2 =>
      dsimp only [allRangeFuel] at h
      simp only [Bool.and_eq_true] at h
      let half := (n + 2) / 2
      by_cases hleft : k < lo + half
      · exact ih h.1 hlo hleft
      · exact ih h.2 (by omega) (by omega)

private theorem allRange_spec {lo len : Nat} {p : Nat → Bool}
    (h : allRange lo len p = true) {k : Nat} (hlo : lo ≤ k) (hhi : k < lo + len) :
    p k = true :=
  allRangeFuel_spec h hlo hhi

private theorem finSumInt_eq_range_foldl (n : Nat) (f : Nat → Int) :
    finSumInt n (fun r => f r.val) = (List.range n).foldl (fun acc r => acc + f r) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSumInt
    rw [List.range_succ, List.foldl_append]
    dsimp only [List.foldl]
    have h1 : finSumInt n (fun i : Fin n => f i.castSucc.val) = finSumInt n (fun i : Fin n => f i.val) := rfl
    rw [h1, ih]

private theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finSumInt; rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem intFpsMul_0 (p q : Nat → Int) : intFpsMul p q 0 = p 0 * q 0 := by
  change 0 + p 0 * q 0 = p 0 * q 0; rw [Int.zero_add]

private theorem intFpsMul_1 (p q : Nat → Int) : intFpsMul p q 1 = p 0 * q 1 + p 1 * q 0 := by
  change (0 + p 0 * q 1) + p 1 * q 0 = p 0 * q 1 + p 1 * q 0; rw [Int.zero_add]

/-! ## Section 1: Exact Denominator-Free Degree-1 `Z[t]` 15-Term Witness for `Sh_0(2, 2, 2)` -/

private def sh222A0 (r i : Nat) : Int :=
  match r, i with
  | 1, 5 | 7, 4 | 8, 7 | 13, 5 => -1
  | 0, 4 | 0, 6 | 1, 4 | 1, 6 | 2, 6 | 3, 4 | 3, 5 | 4, 4 => 1
  | 5, 6 | 6, 6 | 6, 7 | 7, 7 | 8, 5 | 9, 7 | 10, 5 | 11, 7 => 1
  | 12, 5 | 13, 7 | 14, 5 => 1
  | _, _ => 0

private def sh222A1 (r i : Nat) : Int :=
  match r, i with
  | 0, 1 | 1, 1 | 1, 3 | 3, 1 | 3, 2 | 4, 1 | 8, 0 | 8, 2 => -1
  | 9, 1 | 10, 2 | 12, 2 => -1
  | 0, 0 | 0, 8 | 1, 0 | 1, 2 | 2, 8 | 3, 0 | 3, 3 | 3, 8 => 1
  | 4, 0 | 8, 1 | 8, 3 | 9, 0 | 10, 3 | 11, 0 => 1
  | _, _ => 0

private def sh222B0 (r i : Nat) : Int :=
  match r, i with
  | 3, 6 | 4, 6 => -1
  | 0, 6 | 1, 6 | 2, 6 | 3, 7 | 4, 7 | 5, 4 | 5, 6 | 6, 4 => 1
  | 7, 7 | 8, 5 | 8, 7 | 9, 5 | 9, 7 | 10, 5 | 11, 4 | 11, 5 => 1
  | 12, 4 | 12, 5 | 13, 4 | 14, 4 => 1
  | _, _ => 0

private def sh222B1 (r i : Nat) : Int :=
  match r, i with
  | 7, 8 | 11, 1 => -2
  | 0, 2 | 1, 1 | 1, 2 | 2, 2 | 3, 0 | 3, 8 | 4, 0 | 4, 8 => -1
  | 11, 3 => -1
  | 0, 0 | 1, 0 | 2, 0 | 3, 1 | 3, 2 | 3, 3 | 4, 2 | 4, 3 => 1
  | 6, 2 | 7, 3 | 8, 3 | 10, 8 => 1
  | 4, 1 | 7, 1 | 11, 8 => 2
  | _, _ => 0

private def sh222C0 (r i : Nat) : Int :=
  match r, i with
  | 1, 5 | 2, 6 | 4, 5 | 5, 4 | 8, 5 | 9, 5 | 9, 6 | 12, 7 => -1
  | 13, 4 | 13, 6 | 14, 4 | 14, 6 => -1
  | 0, 5 | 0, 6 | 2, 4 | 3, 5 | 4, 6 | 6, 4 | 7, 6 | 10, 5 => 1
  | 10, 7 | 11, 6 | 14, 7 => 1
  | _, _ => 0

private def sh222C1 (r i : Nat) : Int :=
  match r, i with
  | 0, 8 | 1, 1 | 1, 3 | 2, 0 | 2, 2 | 4, 3 | 4, 8 | 7, 8 => -1
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 3, 3 | 4, 2 | 5, 8 | 9, 8 => 1
  | _, _ => 0

private def sh222A (r : Fin 15) (x : Fin 9) : Nat → Int
  | 0 => sh222A0 r.val x.val
  | 1 => sh222A1 r.val x.val
  | _ => 0

private def sh222B (r : Fin 15) (y : Fin 9) : Nat → Int
  | 0 => sh222B0 r.val y.val
  | 1 => sh222B1 r.val y.val
  | _ => 0

private def sh222C (r : Fin 15) (z : Fin 9) : Nat → Int
  | 0 => sh222C0 r.val z.val
  | 1 => sh222C1 r.val z.val
  | _ => 0

private def sh222TargetZ (x y z : Nat) : Int :=
  match x, y, z with
  | 0, 4, 6 | 1, 5, 6 | 2, 4, 7 | 3, 5, 7
  | 6, 0, 4 | 6, 1, 5 | 7, 2, 4 | 7, 3, 5
  | 4, 6, 0 | 5, 6, 1 | 4, 7, 2 | 5, 7, 3
  | 4, 8, 6 | 5, 8, 7
  | 6, 4, 8 | 7, 5, 8
  | 8, 6, 4 | 8, 7, 5 => 1
  | _, _, _ => 0

private def sh222Target1Z (x y z : Nat) : Int :=
  if x = 8 ∧ y = 8 ∧ z = 8 then 1 else sh222TargetZ x y z

private def shTensorModeZ {a b c : Nat} (lamZ : Int) :
    ModeIdx a b → ModeIdx b c → ModeIdx c a → Int
  | .old i j,  .plus j',  .minus i' => if i = i' ∧ j = j' then 1 else 0
  | .minus j,  .old j' k, .plus k'  => if j = j' ∧ k = k' then 1 else 0
  | .plus i,   .minus k,  .old k' i' => if k = k' ∧ i = i' then 1 else 0
  | .plus i,   .corner,   .minus i' => if i = i' then 1 else 0
  | .minus j,  .plus j',  .corner   => if j = j' then 1 else 0
  | .corner,   .minus k,  .plus k'  => if k = k' then 1 else 0
  | .corner,   .corner,   .corner   => lamZ
  | _,         _,         _         => 0

private theorem ofInt_shTensorModeZ {a b c : Nat} (lamZ : Int)
    (mx : ModeIdx a b) (my : ModeIdx b c) (mz : ModeIdx c a) :
    Field.ofInt (F := F) (shTensorModeZ lamZ mx my mz) = shTensorMode (Field.ofInt lamZ) mx my mz := by
  have hite : ∀ (P : Prop) [Decidable P],
      Field.ofInt (F := F) (if P then 1 else 0) = if P then 1 else 0 := fun P _ => by
    by_cases h : P <;> simp [h, Field.ofInt_one, Field.ofInt_zero]
  cases mx <;> cases my <;> cases mz <;> dsimp only [shTensorModeZ, shTensorMode]
  all_goals first
    | rfl
    | exact Field.ofInt_zero
    | exact hite _

private theorem sh222TargetZ_eq_modeZ :
    allRange 0 9 (fun x => allRange 0 9 (fun y => allRange 0 9 (fun z =>
      if hx : x < 9 then if hy : y < 9 then if hz : z < 9 then
        sh222TargetZ x y z == shTensorModeZ 0 (finToMode 2 2 ⟨x, hx⟩) (finToMode 2 2 ⟨y, hy⟩) (finToMode 2 2 ⟨z, hz⟩)
      else true else true else true))) = true := rfl

private theorem sh222Target1Z_eq_modeZ :
    allRange 0 9 (fun x => allRange 0 9 (fun y => allRange 0 9 (fun z =>
      if hx : x < 9 then if hy : y < 9 then if hz : z < 9 then
        sh222Target1Z x y z == shTensorModeZ 1 (finToMode 2 2 ⟨x, hx⟩) (finToMode 2 2 ⟨y, hy⟩) (finToMode 2 2 ⟨z, hz⟩)
      else true else true else true))) = true := rfl

private theorem sh222TargetZ_eq_shTensor (x y z : Fin 9) :
    Field.ofInt (F := F) (sh222TargetZ x.val y.val z.val) = shTensor (F := F) 2 2 2 0 x y z := by
  have h1 := allRange_spec sh222TargetZ_eq_modeZ (Nat.zero_le x.val) x.isLt
  have h2 := allRange_spec h1 (Nat.zero_le y.val) y.isLt
  have h3 := allRange_spec h2 (Nat.zero_le z.val) z.isLt
  simp only [x.isLt, y.isLt, z.isLt, ↓reduceDIte, beq_iff_eq] at h3
  rw [h3, ofInt_shTensorModeZ]; rfl

private theorem sh222Target1Z_eq_shTensor (x y z : Fin 9) :
    Field.ofInt (F := F) (sh222Target1Z x.val y.val z.val) = shTensor (F := F) 2 2 2 1 x y z := by
  have h1 := allRange_spec sh222Target1Z_eq_modeZ (Nat.zero_le x.val) x.isLt
  have h2 := allRange_spec h1 (Nat.zero_le y.val) y.isLt
  have h3 := allRange_spec h2 (Nat.zero_le z.val) z.isLt
  simp only [x.isLt, y.isLt, z.isLt, ↓reduceDIte, beq_iff_eq] at h3
  rw [h3, ofInt_shTensorModeZ, Field.ofInt_one]; rfl

private def sh222Eval0 (x y z : Nat) : Int :=
  (List.range 15).foldl (fun acc r => acc + sh222A0 r x * sh222B0 r y * sh222C0 r z) 0

private def sh222Eval1 (x y z : Nat) : Int :=
  (List.range 15).foldl (fun acc r =>
    acc + (sh222A0 r x * sh222B0 r y * sh222C1 r z +
           (sh222A0 r x * sh222B1 r y + sh222A1 r x * sh222B0 r y) * sh222C0 r z)) 0

private theorem sh222_check_0 :
    allRange 0 9 (fun x => allRange 0 9 (fun y => allRange 0 9 (fun z => sh222Eval0 x y z == 0))) = true := rfl

private theorem sh222_check_1 :
    allRange 0 9 (fun x => allRange 0 9 (fun y => allRange 0 9 (fun z => sh222Eval1 x y z == sh222TargetZ x y z))) = true := rfl

/-- **Exact 15-Term Degree-1 `Z[t]` Witness for `Sh_0(2, 2, 2)` (`sh0_222_border_rank_le_15`):**
Valid over EVERY field `F` (including `GF2`) with entries in `{-2, -1, 0, 1, 2}`! -/
theorem sh0_222_border_rank_le_15 :
    HasBorderRankGen (shTensor (F := F) 2 2 2 0) 15 := by
  have h := hasBorderRankGen_of_intPoly (F := F) (D := 1)
    (TZ := fun x y z : Fin 9 => sh222TargetZ x.val y.val z.val) sh222A sh222B sh222C
    (fun x y z d hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      unfold intTensorEval
      have hterm : ∀ r : Fin 15,
          intFpsMul (intFpsMul (sh222A r x) (sh222B r y)) (sh222C r z) 0 =
          sh222A0 r.val x.val * sh222B0 r.val y.val * sh222C0 r.val z.val := fun r => by
        rw [intFpsMul_0, intFpsMul_0]; rfl
      rw [finSumInt_congr hterm,
          finSumInt_eq_range_foldl 15 (fun r => sh222A0 r x.val * sh222B0 r y.val * sh222C0 r z.val)]
      have h1 := allRange_spec sh222_check_0 (Nat.zero_le x.val) x.isLt
      have h2 := allRange_spec h1 (Nat.zero_le y.val) y.isLt
      have h3 := allRange_spec h2 (Nat.zero_le z.val) z.isLt
      exact beq_iff_eq.mp h3)
    (fun x y z => by
      unfold intTensorEval
      have hterm : ∀ r : Fin 15,
          intFpsMul (intFpsMul (sh222A r x) (sh222B r y)) (sh222C r z) 1 =
          sh222A0 r.val x.val * sh222B0 r.val y.val * sh222C1 r.val z.val +
          (sh222A0 r.val x.val * sh222B1 r.val y.val + sh222A1 r.val x.val * sh222B0 r.val y.val) * sh222C0 r.val z.val := fun r => by
        rw [intFpsMul_1, intFpsMul_0, intFpsMul_1]; rfl
      rw [finSumInt_congr hterm,
          finSumInt_eq_range_foldl 15 (fun r =>
            sh222A0 r x.val * sh222B0 r y.val * sh222C1 r z.val +
            (sh222A0 r x.val * sh222B1 r y.val + sh222A1 r x.val * sh222B0 r y.val) * sh222C0 r z.val)]
      have h1 := allRange_spec sh222_check_1 (Nat.zero_le x.val) x.isLt
      have h2 := allRange_spec h1 (Nat.zero_le y.val) y.isLt
      have h3 := allRange_spec h2 (Nat.zero_le z.val) z.isLt
      exact beq_iff_eq.mp h3)
  have heq : (fun x y z : Fin 9 => Field.ofInt (F := F) (sh222TargetZ x.val y.val z.val)) =
             shTensor (F := F) 2 2 2 0 :=
    funext fun x => funext fun y => funext fun z => sh222TargetZ_eq_shTensor x y z
  rw [heq] at h; exact h

/-- **Exact 16-Term Strict Separation for `Sh_1(2, 2, 2)` (`sh1_222_border_rank_le_16`):**
Proves `R_bar_F(Sh_1(2, 2, 2)) ≤ 16 < 17` over EVERY field `F` (including `GF2`)! -/
theorem sh1_222_border_rank_le_16 :
    HasBorderRankGen (shTensor (F := F) 2 2 2 1) 16 :=
  hasBorderRankGen_sh1_of_sh0 sh0_222_border_rank_le_15

/-! ## Section 2: Universal `Z`-Unimodular Koszul `(5, 2)` Triangular-Certificate Verifier -/

/-- Pure `Nat`-indexed Koszul `(5, 2)` entry (identical to `koszul52Apply`, zero `Fin` overhead). -/
private def koszul52EntryNat (S : Nat → Nat → Nat → Int) (rb z pb y : Nat) : Int :=
  match rb with
  | 0 => (if pb = 4 then S 0 y z else 0) - (if pb = 1 then S 1 y z else 0) + (if pb = 0 then S 2 y z else 0)
  | 1 => (if pb = 5 then S 0 y z else 0) - (if pb = 2 then S 1 y z else 0) + (if pb = 0 then S 3 y z else 0)
  | 2 => (if pb = 6 then S 0 y z else 0) - (if pb = 3 then S 1 y z else 0) + (if pb = 0 then S 4 y z else 0)
  | 3 => (if pb = 7 then S 0 y z else 0) - (if pb = 2 then S 2 y z else 0) + (if pb = 1 then S 3 y z else 0)
  | 4 => (if pb = 8 then S 0 y z else 0) - (if pb = 3 then S 2 y z else 0) + (if pb = 1 then S 4 y z else 0)
  | 5 => (if pb = 9 then S 0 y z else 0) - (if pb = 3 then S 3 y z else 0) + (if pb = 2 then S 4 y z else 0)
  | 6 => (if pb = 7 then S 1 y z else 0) - (if pb = 5 then S 2 y z else 0) + (if pb = 4 then S 3 y z else 0)
  | 7 => (if pb = 8 then S 1 y z else 0) - (if pb = 6 then S 2 y z else 0) + (if pb = 4 then S 4 y z else 0)
  | 8 => (if pb = 9 then S 1 y z else 0) - (if pb = 6 then S 3 y z else 0) + (if pb = 5 then S 4 y z else 0)
  | _ => (if pb = 9 then S 2 y z else 0) - (if pb = 8 then S 3 y z else 0) + (if pb = 7 then S 4 y z else 0)

private def utEntryNat (S : Nat → Nat → Nat → Int) (cols : Nat → Nat × Nat)
    (L : List (Nat × Nat × Int)) (j : Nat) : Int :=
  let (pb, y) := cols j
  L.foldl (fun acc entry => acc + entry.2.2 * koszul52EntryNat S entry.1 entry.2.1 pb y) 0

private theorem koszul52EntryNat_eq (S : Nat → Nat → Nat → Int)
    (rb pb : Fin 10) (z y : Nat) :
    koszul52EntryNat S rb.val z pb.val y =
    (if pb = pair5Idx (triple5 rb).2.1 (triple5 rb).2.2 then S (triple5 rb).1.val y z else 0) -
    (if pb = pair5Idx (triple5 rb).1 (triple5 rb).2.2 then S (triple5 rb).2.1.val y z else 0) +
    (if pb = pair5Idx (triple5 rb).1 (triple5 rb).2.1 then S (triple5 rb).2.2.val y z else 0) := by
  rcases rb with ⟨rv, hrv⟩
  match rv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    dsimp only [koszul52EntryNat, triple5, pair5Idx]
    simp only [Fin.ext_iff]

private theorem foldl_add_shift {α : Type} (L : List α) (f : α → Int) (init : Int) :
    L.foldl (fun acc a => acc + f a) init = init + L.foldl (fun acc a => acc + f a) 0 := by
  induction L generalizing init with
  | nil => dsimp [List.foldl]; omega
  | cons a t ih =>
    dsimp only [List.foldl]
    rw [ih (init + f a), ih (0 + f a)]
    omega

/-- **Universal `Z`-Unimodular Koszul `(5, 2)` Certificate Theorem (`koszul52_lb_of_ut_cert`):**
Given any integer tensor `TZ`, integer 5-slice projection `PZ`, precomputed slice table `SZ = PZ · TZ`,
`N` column indices `colsNat` (bounded inside `10 × dB`), and sparse integer row combinations `LrowsNat`
(bounded inside `10 × dC`) whose product with `K_{5, 2}[:, cols]` is upper-triangular with `±1` diagonal,
proves `N ≤ 6 * r` over EVERY field `F` (including `GF2`)! -/
theorem koszul52_lb_of_ut_cert {dA dB dC N r : Nat}
    {TZ : Fin dA → Fin dB → Fin dC → Int}
    (PZ : Fin 5 → Fin dA → Int)
    (SZ : Nat → Nat → Nat → Int)
    (hSZ : ∀ (s : Fin 5) (y : Fin dB) (z : Fin dC), SZ s.val y.val z.val = finSumInt dA (fun x => PZ s x * TZ x y z))
    (colsNat : Nat → Nat × Nat)
    (hCols : ∀ j : Fin N, (colsNat j.val).1 < 10 ∧ (colsNat j.val).2 < dB)
    (LrowsNat : Nat → List (Nat × Nat × Int))
    (hLrows : ∀ i : Fin N, ∀ e ∈ LrowsNat i.val, e.1 < 10 ∧ e.2.1 < dC)
    (hZero : ∀ i j : Fin N, j.val < i.val → utEntryNat SZ colsNat (LrowsNat i.val) j.val = 0)
    (hDiag : ∀ i : Fin N, utEntryNat SZ colsNat (LrowsNat i.val) i.val = 1 ∨
                          utEntryNat SZ colsNat (LrowsNat i.val) i.val = -1)
    (hBR : HasBorderRankGen (fun x y z => Field.ofInt (F := F) (TZ x y z)) r) :
    N ≤ 6 * r := by
  let PF : Fin 5 → Fin dA → F := fun s x => Field.ofInt (PZ s x)
  let TF : Fin dA → Fin dB → Fin dC → F := fun x y z => Field.ofInt (TZ x y z)
  let cols : Fin N → Fin 10 × Fin dB := fun j =>
    (⟨(colsNat j.val).1, (hCols j).1⟩, ⟨(colsNat j.val).2, (hCols j).2⟩)
  have hS_eq : ∀ (s : Fin 5) (y : Fin dB) (z : Fin dC),
      projSlice PF TF s y z = Field.ofInt (F := F) (SZ s.val y.val z.val) := by
    intro s y z; unfold projSlice; dsimp only [PF, TF]
    rw [hSZ s y z, finSum_ofInt]
    apply finSum_congr; intro x; exact (Field.ofInt_mul _ _).symm
  apply koszul52_border_rank_lb PF cols _ hBR
  intro u v hv
  have hrow_eq : ∀ (rb : Fin 10) (z : Fin dC),
      finSum N (fun j => Field.ofInt (F := F) (koszul52EntryNat SZ rb.val z.val (colsNat j.val).1 (colsNat j.val).2) * u j) = 0 := by
    intro rb z
    have h0 := hv rb z
    have hcol : ∀ (sa : Fin 10) (sb : Fin 5),
        finSum dB (fun y => projSlice PF TF sb y z * v sa y) =
        finSum N (fun j => (if (cols j).1 = sa then Field.ofInt (F := F) (SZ sb.val (cols j).2.val z.val) else 0) * u j) := by
      intro sa sb
      dsimp only [v]
      have h1 : ∀ y : Fin dB, projSlice PF TF sb y z * finSum N (fun j => if cols j = (sa, y) then u j else 0) =
          finSum N (fun j => if cols j = (sa, y) then projSlice PF TF sb y z * u j else 0) := fun y => by
        rw [← finSum_mul_left]; apply finSum_congr; intro j
        by_cases hc : cols j = (sa, y) <;> simp [hc, Field.mul_zero]
      rw [finSum_congr h1, finSum_swap]
      apply finSum_congr; intro j
      by_cases h1' : (cols j).1 = sa
      · simp only [h1', ↓reduceIte]
        have h2 : ∀ y : Fin dB, (if cols j = (sa, y) then projSlice PF TF sb y z * u j else 0) =
            if y = (cols j).2 then projSlice PF TF sb y z * u j else 0 := fun y =>
          ite_congr (propext ⟨fun h => (congrArg Prod.snd h).symm, fun h => Prod.ext h1' h.symm⟩)
            (fun _ => rfl) (fun _ => rfl)
        rw [finSum_congr h2, finSum_ite_eq, hS_eq]
      · simp only [h1', ↓reduceIte, Field.zero_mul]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero dB
        · intro y; have hp : cols j ≠ (sa, y) := fun h => h1' (congrArg Prod.fst h); simp [hp]
    dsimp only [koszul52Apply] at h0
    rw [hcol _ _, hcol _ _, hcol _ _, ← finSum_sub, ← finSum_add] at h0
    have hmatch : ∀ j : Fin N,
        ((if (cols j).1 = pair5Idx (triple5 rb).2.1 (triple5 rb).2.2 then Field.ofInt (F := F) (SZ (triple5 rb).1.val (cols j).2.val z.val) else 0) * u j -
         (if (cols j).1 = pair5Idx (triple5 rb).1 (triple5 rb).2.2 then Field.ofInt (F := F) (SZ (triple5 rb).2.1.val (cols j).2.val z.val) else 0) * u j +
         (if (cols j).1 = pair5Idx (triple5 rb).1 (triple5 rb).2.1 then Field.ofInt (F := F) (SZ (triple5 rb).2.2.val (cols j).2.val z.val) else 0) * u j) =
        Field.ofInt (F := F) (koszul52EntryNat SZ rb.val z.val (colsNat j.val).1 (colsNat j.val).2) * u j := by
      intro j
      have hnat := koszul52EntryNat_eq SZ rb (cols j).1 z.val (cols j).2.val
      dsimp only [cols] at hnat ⊢
      rw [hnat, Field.ofInt_add, Field.ofInt_sub, Field.right_distrib, Field.sub_mul]
      have hite : ∀ (P : Prop) [Decidable P] (a : Int),
          Field.ofInt (F := F) (if P then a else 0) = if P then Field.ofInt a else 0 := fun P _ a => by
        by_cases h : P <;> simp [h, Field.ofInt_zero]
      rw [hite, hite, hite]
    rw [finSum_congr hmatch] at h0; exact h0
  have hcomb : ∀ (L : List (Nat × Nat × Int)), (∀ e ∈ L, e.1 < 10 ∧ e.2.1 < dC) →
      finSum N (fun j => Field.ofInt (F := F) (utEntryNat SZ colsNat L j.val) * u j) = 0 := by
    intro L; induction L with
    | nil =>
      intro _; unfold utEntryNat; dsimp only [List.foldl]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero N
      · intro j; rw [Field.ofInt_zero, Field.zero_mul]
    | cons hd tl ih =>
      intro hmem
      have hhd := hmem hd List.mem_cons_self
      have htl : ∀ e ∈ tl, e.1 < 10 ∧ e.2.1 < dC := fun e he => hmem e (List.mem_cons_of_mem hd he)
      unfold utEntryNat at ih ⊢
      dsimp only [List.foldl]
      have hstep : ∀ j : Fin N,
          Field.ofInt (F := F) (tl.foldl (fun acc entry => acc + entry.2.2 * koszul52EntryNat SZ entry.1 entry.2.1 (colsNat j.val).1 (colsNat j.val).2)
            (0 + hd.2.2 * koszul52EntryNat SZ hd.1 hd.2.1 (colsNat j.val).1 (colsNat j.val).2)) * u j =
          Field.ofInt hd.2.2 * (Field.ofInt (koszul52EntryNat SZ hd.1 hd.2.1 (colsNat j.val).1 (colsNat j.val).2) * u j) +
          Field.ofInt (tl.foldl (fun acc entry => acc + entry.2.2 * koszul52EntryNat SZ entry.1 entry.2.1 (colsNat j.val).1 (colsNat j.val).2) 0) * u j := by
        intro j
        rw [foldl_add_shift, Int.zero_add, Field.ofInt_add, Field.ofInt_mul, Field.right_distrib, Field.mul_assoc]
      rw [finSum_congr hstep, finSum_add, finSum_mul_left,
          hrow_eq ⟨hd.1, hhd.1⟩ ⟨hd.2.1, hhd.2⟩, Field.mul_zero, Field.zero_add]
      exact ih htl
  have hback : ∀ (k : Nat) (j : Fin N), N - 1 - j.val ≤ k → u j = 0 := by
    intro k; induction k with
    | zero =>
      intro j hjk
      have hlast : ∀ j' : Fin N, j' ≠ j → j'.val < j.val := fun j' hne => by
        have h1 := j.isLt; have h2 := j'.isLt
        have h3 : j'.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
      have hc := hcomb (LrowsNat j.val) (hLrows j)
      rw [finSum_congr (g := fun j' => if j' = j then Field.ofInt (F := F) (utEntryNat SZ colsNat (LrowsNat j.val) j.val) * u j else 0)] at hc
      · rw [finSum_ite_eq] at hc
        rcases hDiag j with hd1 | hdm1
        · rw [hd1, Field.ofInt_one, Field.one_mul] at hc; exact hc
        · rw [hdm1, Field.ofInt_neg, Field.ofInt_one, Field.neg_mul, Field.one_mul] at hc
          exact Field.neg_eq_zero_iff.mp hc
      · intro j'
        by_cases he : j' = j
        · subst he; simp only [↓reduceIte]
        · simp only [he, ↓reduceIte]
          rw [hZero j j' (hlast j' he), Field.ofInt_zero, Field.zero_mul]
    | succ k ih =>
      intro j hjk
      have hc := hcomb (LrowsNat j.val) (hLrows j)
      rw [finSum_congr (g := fun j' => if j' = j then Field.ofInt (F := F) (utEntryNat SZ colsNat (LrowsNat j.val) j.val) * u j else 0)] at hc
      · rw [finSum_ite_eq] at hc
        rcases hDiag j with hd1 | hdm1
        · rw [hd1, Field.ofInt_one, Field.one_mul] at hc; exact hc
        · rw [hdm1, Field.ofInt_neg, Field.ofInt_one, Field.neg_mul, Field.one_mul] at hc
          exact Field.neg_eq_zero_iff.mp hc
      · intro j'
        by_cases he : j' = j
        · subst he; simp only [↓reduceIte]
        · simp only [he, ↓reduceIte]
          by_cases hlt : j'.val < j.val
          · rw [hZero j j' hlt, Field.ofInt_zero, Field.zero_mul]
          · have hgt : j.val < j'.val := by
              have hne : j'.val ≠ j.val := fun h => he (Fin.ext h)
              omega
            have hj'0 : u j' = 0 := ih j' (by have := j.isLt; have := j'.isLt; omega)
            rw [hj'0, Field.mul_zero]
  intro j; exact hback (N - 1) j (by omega)

/-! ## Section 3: Exact `Z`-Unimodular Koszul `(5, 2)` Certificates for `Sh_0(2, 2, 2)` (`67`) & `Sh_1(2, 2, 2)` (`68`) -/

private def sh222_P0 (s x : Nat) : Int :=
  match s, x with
  | 0, 0 | 0, 7 | 1, 5 | 1, 7 | 1, 8 | 2, 3 | 2, 5 | 2, 6 | 3, 1 | 3, 2 => 1
  | 3, 3 | 3, 4 | 3, 6 | 4, 1 | 4, 2 | 4, 6 | 4, 7 => 1
  | _, _ => 0

private def sh222_S0 (s y z : Nat) : Int :=
  match s with
  | 0 => match y, z with
    | 2, 4 | 3, 5 | 4, 6 | 5, 8 => 1
    | _, _ => 0
  | 1 => match y, z with
    | 2, 4 | 3, 5 | 5, 8 | 6, 1 | 6, 4 | 7, 3 | 7, 5 | 8, 7 => 1
    | _, _ => 0
  | 2 => match y, z with
    | 0, 4 | 1, 5 | 4, 8 | 5, 7 | 6, 1 | 7, 3 | 8, 7 => 1
    | _, _ => 0
  | 3 => match y, z with
    | 0, 4 | 1, 5 | 4, 7 | 4, 8 | 5, 6 | 5, 7 | 6, 0 | 7, 2 => 1
    | 8, 6 => 1
    | _, _ => 0
  | 4 => match y, z with
    | 0, 4 | 1, 5 | 2, 4 | 3, 5 | 4, 7 | 4, 8 | 5, 6 | 5, 8 => 1
    | _, _ => 0
  | _ => 0

private def sh222_cols0 (idx : Nat) : Nat × Nat :=
  match idx / 8, idx % 8 with
  | 0, 0 => (4, 4)
  | 0, 1 => (0, 6)
  | 0, 2 => (2, 6)
  | 0, 3 => (0, 7)
  | 0, 4 => (2, 7)
  | 0, 5 => (3, 6)
  | 0, 6 => (3, 7)
  | 0, 7 => (1, 6)
  | 1, 0 => (1, 7)
  | 1, 1 => (4, 6)
  | 1, 2 => (4, 7)
  | 1, 3 => (4, 5)
  | 1, 4 => (6, 6)
  | 1, 5 => (9, 6)
  | 1, 6 => (6, 7)
  | 1, 7 => (9, 7)
  | 2, 0 => (8, 6)
  | 2, 1 => (8, 7)
  | 2, 2 => (4, 8)
  | 2, 3 => (0, 5)
  | 2, 4 => (0, 4)
  | 2, 5 => (1, 5)
  | 2, 6 => (5, 6)
  | 2, 7 => (5, 7)
  | 3, 0 => (5, 4)
  | 3, 1 => (6, 4)
  | 3, 2 => (3, 8)
  | 3, 3 => (1, 0)
  | 3, 4 => (1, 1)
  | 3, 5 => (1, 4)
  | 3, 6 => (2, 4)
  | 3, 7 => (5, 5)
  | 4, 0 => (7, 5)
  | 4, 1 => (0, 8)
  | 4, 2 => (0, 0)
  | 4, 3 => (0, 1)
  | 4, 4 => (1, 8)
  | 4, 5 => (2, 5)
  | 4, 6 => (6, 5)
  | 4, 7 => (6, 8)
  | 5, 0 => (9, 5)
  | 5, 1 => (5, 8)
  | 5, 2 => (3, 5)
  | 5, 3 => (8, 4)
  | 5, 4 => (2, 8)
  | 5, 5 => (7, 4)
  | 5, 6 => (9, 4)
  | 5, 7 => (8, 8)
  | 6, 0 => (3, 4)
  | 6, 1 => (8, 5)
  | 6, 2 => (9, 8)
  | 6, 3 => (2, 0)
  | 6, 4 => (2, 1)
  | 6, 5 => (4, 0)
  | 6, 6 => (4, 1)
  | 6, 7 => (7, 0)
  | 7, 0 => (7, 1)
  | 7, 1 => (5, 0)
  | 7, 2 => (5, 1)
  | 7, 3 => (1, 2)
  | 7, 4 => (1, 3)
  | 7, 5 => (0, 2)
  | 7, 6 => (0, 3)
  | 7, 7 => (4, 2)
  | 8, 0 => (7, 6)
  | 8, 1 => (4, 3)
  | 8, 2 => (7, 7)
  | _, _ => (0, 0)

private def sh222_Lrows0 (idx : Nat) : List (Nat × Nat × Int) :=
  match idx / 8, idx % 8 with
  | 0, 0 => [(0, 6, 1)]
  | 0, 1 => [(1, 0, 1)]
  | 0, 2 => [(1, 1, 1)]
  | 0, 3 => [(1, 2, 1)]
  | 0, 4 => [(1, 3, 1)]
  | 0, 5 => [(2, 1, 1)]
  | 0, 6 => [(2, 3, 1)]
  | 0, 7 => [(3, 0, 1)]
  | 1, 0 => [(3, 2, 1)]
  | 1, 1 => [(6, 0, 1)]
  | 1, 2 => [(6, 2, 1)]
  | 1, 3 => [(7, 6, 1)]
  | 1, 4 => [(8, 0, 1)]
  | 1, 5 => [(8, 1, 1)]
  | 1, 6 => [(8, 2, 1)]
  | 1, 7 => [(8, 3, 1)]
  | 2, 0 => [(9, 0, 1)]
  | 2, 1 => [(9, 2, 1)]
  | 2, 2 => [(6, 6, 1), (7, 6, -1)]
  | 2, 3 => [(2, 6, 1)]
  | 2, 4 => [(2, 7, 1)]
  | 2, 5 => [(4, 6, 1)]
  | 2, 6 => [(6, 1, 1)]
  | 2, 7 => [(6, 3, 1)]
  | 3, 0 => [(0, 6, -1), (6, 8, 1)]
  | 3, 1 => [(0, 6, -1), (7, 6, -1), (7, 8, 1)]
  | 3, 2 => [(0, 8, 1), (2, 7, -1), (4, 6, 1), (7, 6, -1)]
  | 3, 3 => [(3, 4, 1)]
  | 3, 4 => [(3, 5, 1)]
  | 3, 5 => [(3, 8, 1)]
  | 3, 6 => [(5, 7, 1)]
  | 3, 7 => [(8, 6, 1)]
  | 4, 0 => [(9, 6, 1)]
  | 4, 1 => [(1, 6, 1), (2, 6, -1), (6, 8, 1), (7, 6, 1), (7, 8, -1), (9, 6, -1)]
  | 4, 2 => [(0, 4, 1), (3, 0, 1)]
  | 4, 3 => [(0, 5, 1), (3, 2, 1)]
  | 4, 4 => [(3, 6, 1), (4, 6, -1)]
  | 4, 5 => [(5, 7, -1), (5, 8, 1)]
  | 4, 6 => [(0, 6, -1), (7, 7, 1)]
  | 4, 7 => [(0, 6, 1), (6, 8, 1), (7, 6, 1), (7, 7, -1), (7, 8, -1), (8, 7, 1), (9, 6, -1)]
  | 5, 0 => [(0, 6, -1), (6, 8, 1), (7, 6, 1), (7, 7, 1), (7, 8, -1), (8, 6, -1), (8, 8, 1), (9, 6, -1)]
  | 5, 1 => [(6, 7, 1), (7, 6, -1), (7, 7, -1), (8, 6, 1)]
  | 5, 2 => [(3, 8, -1), (4, 6, -1), (4, 8, 1), (5, 7, -1), (9, 6, 1)]
  | 5, 3 => [(0, 6, -1), (0, 8, 1), (2, 7, -1), (3, 8, -2), (4, 6, -1), (4, 8, 2), (5, 6, 1), (5, 7, -1), (5, 8, -1), (6, 8, 1), (7, 7, 1), (7, 8, -1), (8, 6, -1), (8, 8, 1), (9, 6, 1)]
  | 5, 4 => [(0, 6, 2), (0, 8, -2), (1, 7, 1), (2, 6, -1), (2, 7, 1), (3, 8, 2), (4, 8, -2), (5, 6, -1), (5, 7, 1), (5, 8, 1), (6, 8, -1), (7, 6, 2), (7, 7, -1), (8, 6, 1), (8, 8, -1), (9, 6, -1)]
  | 5, 5 => [(0, 6, 1), (0, 8, -1), (2, 7, 1), (3, 8, 2), (4, 6, 1), (4, 8, -2), (5, 6, -1), (5, 7, 1), (5, 8, 1), (6, 8, -1), (7, 7, -1), (7, 8, 1), (8, 6, 1), (8, 8, -1), (9, 6, -2), (9, 8, 1)]
  | 5, 6 => [(0, 6, 1), (0, 7, 1), (1, 6, -1), (3, 6, 1), (4, 6, -1), (6, 8, -1), (9, 6, 2), (9, 8, -1)]
  | 5, 7 => [(0, 7, -1), (1, 6, 1), (3, 6, -1), (4, 6, 1), (7, 6, -1), (7, 7, -1), (7, 8, 1), (8, 6, 1), (8, 8, -1), (9, 7, 1)]
  | 6, 0 => [(0, 7, 4), (0, 8, 2), (1, 6, -4), (2, 7, -2), (3, 6, 4), (3, 8, -3), (4, 6, -4), (4, 7, 1), (4, 8, 2), (5, 6, 1), (5, 7, -2), (5, 8, -1), (7, 6, 2), (7, 7, 4), (7, 8, -4), (8, 6, -4), (8, 8, 4), (9, 6, 4), (9, 7, -3), (9, 8, -1)]
  | 6, 1 => [(0, 7, 3), (0, 8, 1), (1, 6, -3), (1, 7, -1), (2, 6, 1), (3, 6, 3), (3, 7, 1), (4, 6, -3), (4, 7, -1), (5, 6, 1), (6, 8, -1), (7, 7, 2), (7, 8, -1), (8, 6, -2), (8, 8, 2), (9, 6, 2), (9, 7, -2), (9, 8, -1)]
  | 6, 2 => [(0, 6, 1), (0, 7, 3), (1, 6, -3), (1, 7, -3), (2, 6, 2), (2, 7, 2), (2, 8, 1), (3, 6, 3), (3, 7, 3), (3, 8, 3), (4, 6, -3), (4, 7, -3), (4, 8, -3), (5, 6, 1), (5, 7, 1), (5, 8, 2), (6, 8, -2), (7, 6, -1), (7, 8, 1), (8, 7, 1), (9, 7, -2), (9, 8, -1)]
  | 6, 3 => [(5, 4, 1)]
  | 6, 4 => [(5, 5, 1)]
  | 6, 5 => [(6, 4, 1)]
  | 6, 6 => [(6, 5, 1)]
  | 6, 7 => [(9, 4, 1)]
  | 7, 0 => [(9, 5, 1)]
  | 7, 1 => [(8, 1, -1), (8, 4, 1)]
  | 7, 2 => [(8, 3, -1), (8, 5, 1)]
  | 7, 3 => [(0, 4, -1), (1, 1, -1), (1, 4, 1), (3, 0, -1)]
  | 7, 4 => [(0, 5, -1), (1, 3, -1), (1, 5, 1), (3, 2, -1)]
  | 7, 5 => [(1, 1, 1), (1, 4, -1), (2, 1, -1), (2, 4, 1)]
  | 7, 6 => [(1, 3, 1), (1, 5, -1), (2, 3, -1), (2, 5, 1)]
  | 7, 7 => [(0, 4, 1), (1, 1, 1), (1, 4, -1), (3, 0, 1), (3, 4, -1), (4, 4, 1), (5, 4, -1)]
  | 8, 0 => [(0, 4, -1), (1, 1, -1), (1, 4, 1), (3, 0, -1), (3, 4, 1), (4, 4, -1), (5, 4, 1), (6, 4, -1), (7, 4, 1), (8, 1, 1), (8, 4, -1), (9, 0, 1)]
  | 8, 1 => [(0, 5, 1), (1, 3, 1), (1, 5, -1), (3, 2, 1), (3, 5, -1), (4, 5, 1), (5, 5, -1)]
  | 8, 2 => [(0, 5, -1), (1, 3, -1), (1, 5, 1), (3, 2, -1), (3, 5, 1), (4, 5, -1), (5, 5, 1), (6, 5, -1), (7, 5, 1), (8, 3, 1), (8, 5, -1), (9, 2, 1)]
  | _, _ => []

private theorem sh222_S0_check :
    allRange 0 5 (fun s => allRange 0 9 (fun y => allRange 0 9 (fun z =>
      sh222_S0 s y z == (List.range 9).foldl (fun acc x => acc + sh222_P0 s x * sh222TargetZ x y z) 0))) = true := rfl

private theorem sh222_bounds0_check :
    allRange 0 67 (fun i =>
      ((sh222_cols0 i).1 < 10) && ((sh222_cols0 i).2 < 9) &&
      (sh222_Lrows0 i).all (fun e => (e.1 < 10) && (e.2.1 < 9))) = true := rfl

private theorem sh222_ut0_chunk_0 :
    allRange 0 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_8 :
    allRange 8 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_16 :
    allRange 16 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_24 :
    allRange 24 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_32 :
    allRange 32 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_40 :
    allRange 40 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_48 :
    allRange 48 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_56 :
    allRange 56 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_chunk_64 :
    allRange 64 3 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut0_all (i j : Nat) (hi : i < 67) (hj : j ≤ i) :
    let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
    (j < i → v = 0) ∧ (j = i → v = 1 ∨ v = -1) := by
  have hrow : allRange 0 (i + 1) (fun j =>
      let v := utEntryNat sh222_S0 sh222_cols0 (sh222_Lrows0 i) j
      if j < i then v == 0 else (v == 1) || (v == -1)) = true := by
    if hc0 : i < 8 then exact allRange_spec sh222_ut0_chunk_0 (by omega) (by omega) else
    if hc1 : i < 16 then exact allRange_spec sh222_ut0_chunk_8 (by omega) (by omega) else
    if hc2 : i < 24 then exact allRange_spec sh222_ut0_chunk_16 (by omega) (by omega) else
    if hc3 : i < 32 then exact allRange_spec sh222_ut0_chunk_24 (by omega) (by omega) else
    if hc4 : i < 40 then exact allRange_spec sh222_ut0_chunk_32 (by omega) (by omega) else
    if hc5 : i < 48 then exact allRange_spec sh222_ut0_chunk_40 (by omega) (by omega) else
    if hc6 : i < 56 then exact allRange_spec sh222_ut0_chunk_48 (by omega) (by omega) else
    if hc7 : i < 64 then exact allRange_spec sh222_ut0_chunk_56 (by omega) (by omega) else
    exact allRange_spec sh222_ut0_chunk_64 (by omega) (by omega)
  have hcell := allRange_spec hrow (Nat.zero_le j) (by omega)
  dsimp only at hcell ⊢
  constructor
  · intro hlt; simp only [hlt, ↓reduceIte, beq_iff_eq] at hcell; exact hcell
  · intro heq; subst heq; have hnot : ¬ (j < j) := Nat.lt_irrefl j
    simp only [hnot, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hcell; exact hcell

/-- **All-Fields Border-Rank Lower Bound for `Sh_0(2, 2, 2)` (`sh0_222_border_rank_ge_12`):**
Proves `67 ≤ 6 * r` (hence `12 ≤ r`) over EVERY field `F` including `GF2`! -/
theorem sh0_222_border_rank_ge_12 (r : Nat)
    (hBR : HasBorderRankGen (shTensor (F := F) 2 2 2 0) r) :
    12 ≤ r := by
  have hBR' : HasBorderRankGen (fun x y z : Fin 9 => Field.ofInt (F := F) (sh222TargetZ x.val y.val z.val)) r := by
    have heq : (fun x y z : Fin 9 => Field.ofInt (F := F) (sh222TargetZ x.val y.val z.val)) =
               shTensor (F := F) 2 2 2 0 :=
      funext fun x => funext fun y => funext fun z => sh222TargetZ_eq_shTensor x y z
    rw [heq]; exact hBR
  have h67 : 67 ≤ 6 * r := koszul52_lb_of_ut_cert (N := 67)
    (fun s x => sh222_P0 s.val x.val) sh222_S0
    (fun s y z => by
      rw [finSumInt_eq_range_foldl 9 (fun x => sh222_P0 s.val x * sh222TargetZ x y.val z.val)]
      have h1 := allRange_spec sh222_S0_check (Nat.zero_le s.val) s.isLt
      have h2 := allRange_spec h1 (Nat.zero_le y.val) y.isLt
      have h3 := allRange_spec h2 (Nat.zero_le z.val) z.isLt
      exact beq_iff_eq.mp h3)
    sh222_cols0
    (fun j => by
      have hb := allRange_spec sh222_bounds0_check (Nat.zero_le j.val) j.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨hb.1.1, hb.1.2⟩)
    sh222_Lrows0
    (fun i e he => by
      have hb := allRange_spec sh222_bounds0_check (Nat.zero_le i.val) i.isLt
      simp only [Bool.and_eq_true] at hb
      have he' := List.all_eq_true.mp hb.2 e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
      exact he')
    (fun i j hlt => (sh222_ut0_all i.val j.val i.isLt (Nat.le_of_lt hlt)).1 hlt)
    (fun i => (sh222_ut0_all i.val i.val i.isLt (Nat.le_refl _)).2 rfl)
    hBR'
  omega

private def sh222_P1 (s x : Nat) : Int :=
  match s, x with
  | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 0, 7 | 1, 0 | 1, 4 | 2, 1 | 2, 2 | 2, 5 => 1
  | 2, 6 | 3, 0 | 3, 2 | 3, 4 | 3, 7 | 3, 8 | 4, 0 | 4, 3 | 4, 6 => 1
  | _, _ => 0

private def sh222_S1 (s y z : Nat) : Int :=
  match s with
  | 0 => match y, z with
    | 2, 4 | 3, 5 | 4, 6 | 4, 7 | 5, 7 | 5, 8 | 6, 0 | 7, 2 => 1
    | 8, 6 => 1
    | _, _ => 0
  | 1 => match y, z with
    | 4, 6 | 6, 0 | 7, 2 | 8, 6 => 1
    | _, _ => 0
  | 2 => match y, z with
    | 0, 4 | 1, 5 | 4, 7 | 4, 8 | 5, 6 | 6, 1 | 7, 3 | 8, 7 => 1
    | _, _ => 0
  | 3 => match y, z with
    | 2, 4 | 3, 5 | 4, 6 | 4, 7 | 5, 8 | 6, 0 | 6, 4 | 7, 2 => 1
    | 7, 5 | 8, 6 | 8, 8 => 1
    | _, _ => 0
  | 4 => match y, z with
    | 0, 4 | 1, 5 | 4, 6 | 4, 8 | 5, 7 => 1
    | _, _ => 0
  | _ => 0

private def sh222_cols1 (idx : Nat) : Nat × Nat :=
  match idx / 8, idx % 8 with
  | 0, 0 => (0, 6)
  | 0, 1 => (0, 7)
  | 0, 2 => (2, 6)
  | 0, 3 => (2, 7)
  | 0, 4 => (8, 6)
  | 0, 5 => (3, 6)
  | 0, 6 => (8, 7)
  | 0, 7 => (3, 7)
  | 1, 0 => (5, 6)
  | 1, 1 => (5, 7)
  | 1, 2 => (6, 6)
  | 1, 3 => (6, 7)
  | 1, 4 => (9, 6)
  | 1, 5 => (9, 7)
  | 1, 6 => (1, 6)
  | 1, 7 => (1, 7)
  | 2, 0 => (0, 0)
  | 2, 1 => (0, 1)
  | 2, 2 => (0, 4)
  | 2, 3 => (4, 6)
  | 2, 4 => (4, 7)
  | 2, 5 => (4, 0)
  | 2, 6 => (4, 1)
  | 2, 7 => (4, 4)
  | 3, 0 => (5, 5)
  | 3, 1 => (0, 2)
  | 3, 2 => (0, 3)
  | 3, 3 => (4, 2)
  | 3, 4 => (4, 3)
  | 3, 5 => (4, 5)
  | 3, 6 => (5, 0)
  | 3, 7 => (7, 6)
  | 4, 0 => (5, 1)
  | 4, 1 => (7, 7)
  | 4, 2 => (0, 8)
  | 4, 3 => (0, 5)
  | 4, 4 => (6, 4)
  | 4, 5 => (5, 4)
  | 4, 6 => (4, 8)
  | 4, 7 => (1, 4)
  | 5, 0 => (6, 8)
  | 5, 1 => (6, 5)
  | 5, 2 => (5, 8)
  | 5, 3 => (3, 4)
  | 5, 4 => (2, 4)
  | 5, 5 => (8, 4)
  | 5, 6 => (9, 4)
  | 5, 7 => (2, 8)
  | 6, 0 => (7, 4)
  | 6, 1 => (7, 5)
  | 6, 2 => (1, 8)
  | 6, 3 => (7, 8)
  | 6, 4 => (2, 5)
  | 6, 5 => (1, 0)
  | 6, 6 => (1, 1)
  | 6, 7 => (2, 0)
  | 7, 0 => (2, 1)
  | 7, 1 => (7, 0)
  | 7, 2 => (7, 1)
  | 7, 3 => (1, 5)
  | 7, 4 => (3, 5)
  | 7, 5 => (3, 8)
  | 7, 6 => (8, 5)
  | 7, 7 => (8, 8)
  | 8, 0 => (9, 8)
  | 8, 1 => (9, 5)
  | 8, 2 => (1, 2)
  | 8, 3 => (1, 3)
  | _, _ => (0, 0)

private def sh222_Lrows1 (idx : Nat) : List (Nat × Nat × Int) :=
  match idx / 8, idx % 8 with
  | 0, 0 => [(0, 1, 1)]
  | 0, 1 => [(0, 3, 1)]
  | 0, 2 => [(3, 1, 1)]
  | 0, 3 => [(3, 3, 1)]
  | 0, 4 => [(4, 0, 1)]
  | 0, 5 => [(4, 1, 1)]
  | 0, 6 => [(4, 2, 1)]
  | 0, 7 => [(4, 3, 1)]
  | 1, 0 => [(6, 1, 1)]
  | 1, 1 => [(6, 3, 1)]
  | 1, 2 => [(7, 1, 1)]
  | 1, 3 => [(7, 3, 1)]
  | 1, 4 => [(9, 1, 1)]
  | 1, 5 => [(9, 3, 1)]
  | 1, 6 => [(0, 0, 1)]
  | 1, 7 => [(0, 2, 1)]
  | 2, 0 => [(0, 4, 1)]
  | 2, 1 => [(0, 5, 1)]
  | 2, 2 => [(0, 8, 1)]
  | 2, 3 => [(6, 0, 1)]
  | 2, 4 => [(6, 2, 1)]
  | 2, 5 => [(7, 4, 1)]
  | 2, 6 => [(7, 5, 1)]
  | 2, 7 => [(7, 8, 1)]
  | 3, 0 => [(8, 7, 1)]
  | 3, 1 => [(0, 1, -1), (1, 4, 1)]
  | 3, 2 => [(0, 3, -1), (1, 5, 1)]
  | 3, 3 => [(0, 4, -1), (2, 4, 1)]
  | 3, 4 => [(0, 5, -1), (2, 5, 1)]
  | 3, 5 => [(0, 8, -1), (2, 8, 1)]
  | 3, 6 => [(7, 1, -1), (8, 4, 1)]
  | 3, 7 => [(0, 4, -1), (2, 4, 1), (6, 0, -1), (6, 4, 1), (7, 1, -1), (8, 4, 1)]
  | 4, 0 => [(7, 3, -1), (8, 5, 1)]
  | 4, 1 => [(0, 5, -1), (2, 5, 1), (6, 2, -1), (6, 5, 1), (7, 3, -1), (8, 5, 1)]
  | 4, 2 => [(0, 7, 1), (0, 8, -1), (7, 8, -1)]
  | 4, 3 => [(0, 7, -1), (0, 8, 1), (1, 8, 1), (7, 8, 1), (8, 7, -1)]
  | 4, 4 => [(0, 7, 1), (0, 8, -1), (1, 8, -1), (2, 7, 1), (7, 8, -1), (8, 7, 1)]
  | 4, 5 => [(0, 7, -1), (0, 8, 1), (1, 7, 1), (1, 8, 1), (2, 7, -1), (2, 8, -1), (7, 8, 1), (8, 7, -2)]
  | 4, 6 => [(0, 7, -1), (1, 7, 1), (1, 8, 1), (2, 7, -1), (6, 8, 1), (7, 8, 1), (8, 7, -2)]
  | 4, 7 => [(0, 6, 1), (0, 7, 1), (1, 7, -1), (1, 8, -1), (6, 8, -1), (7, 8, -2), (8, 7, 2)]
  | 5, 0 => [(0, 7, 1), (0, 8, -2), (1, 8, -1), (2, 7, 1), (2, 8, 1), (7, 7, 1), (7, 8, -1), (8, 7, 1)]
  | 5, 1 => [(0, 8, 1), (1, 7, -1), (7, 7, -1), (8, 7, 1), (8, 8, 1)]
  | 5, 2 => [(0, 7, -2), (0, 8, -1), (1, 7, 4), (1, 8, 2), (2, 7, -2), (2, 8, -1), (6, 7, 1), (7, 7, 3), (7, 8, 1), (8, 7, -6), (8, 8, -3)]
  | 5, 3 => [(0, 8, -1), (2, 6, 1), (7, 7, 1)]
  | 5, 4 => [(0, 7, -1), (1, 6, 1), (1, 7, 1), (2, 8, -1), (6, 7, 1), (7, 7, 1), (8, 7, -1), (8, 8, -1)]
  | 5, 5 => [(0, 7, -1), (0, 8, -1), (1, 7, 2), (1, 8, 1), (2, 7, -1), (7, 6, 1), (7, 7, 2), (8, 7, -3), (8, 8, -2)]
  | 5, 6 => [(0, 7, 1), (0, 8, 1), (1, 7, -2), (1, 8, -1), (2, 7, 1), (7, 7, -2), (7, 8, -1), (8, 6, 1), (8, 7, 3), (8, 8, 1)]
  | 5, 7 => [(0, 7, -2), (1, 6, 1), (1, 7, 3), (1, 8, 1), (2, 6, -1), (2, 7, -1), (2, 8, -1), (5, 6, 1), (6, 7, 1), (7, 7, 2), (7, 8, 1), (8, 6, -1), (8, 7, -4), (8, 8, -2)]
  | 6, 0 => [(0, 7, -1), (0, 8, -1), (1, 7, 2), (1, 8, 1), (2, 7, -1), (7, 6, 1), (7, 7, 2), (8, 7, -3), (8, 8, -2), (9, 6, 1)]
  | 6, 1 => [(0, 7, -2), (0, 8, -2), (1, 7, 4), (1, 8, 2), (2, 7, -2), (7, 6, 1), (7, 7, 4), (7, 8, 1), (8, 6, -1), (8, 7, -6), (8, 8, -3), (9, 7, 1)]
  | 6, 2 => [(0, 6, 1), (0, 7, 2), (0, 8, 1), (1, 7, -3), (1, 8, -2), (2, 7, 1), (4, 6, 1), (6, 8, -1), (7, 6, -1), (7, 7, -2), (7, 8, -2), (8, 7, 5), (8, 8, 2)]
  | 6, 3 => [(0, 7, 2), (0, 8, 2), (1, 7, -4), (1, 8, -2), (2, 7, 2), (6, 6, 1), (6, 8, -1), (7, 6, -1), (7, 7, -3), (7, 8, -2), (8, 7, 7), (8, 8, 3), (9, 6, -1)]
  | 6, 4 => [(0, 6, 1), (0, 8, -1), (1, 7, 1), (2, 7, -1), (3, 6, 1), (6, 6, -1), (7, 7, 1), (8, 7, -2), (8, 8, -1)]
  | 6, 5 => [(4, 4, 1)]
  | 6, 6 => [(4, 5, 1)]
  | 6, 7 => [(4, 1, -1), (5, 4, 1)]
  | 7, 0 => [(4, 3, -1), (5, 5, 1)]
  | 7, 1 => [(4, 0, 1), (9, 4, 1)]
  | 7, 2 => [(4, 2, 1), (9, 5, 1)]
  | 7, 3 => [(0, 7, 1), (0, 8, 2), (1, 7, -2), (1, 8, -1), (2, 6, -1), (2, 7, 1), (4, 7, 1), (7, 6, -1), (7, 7, -3), (8, 7, 3), (8, 8, 2)]
  | 7, 4 => [(0, 6, 1), (0, 7, 2), (0, 8, 1), (1, 7, -3), (1, 8, -2), (2, 7, 1), (3, 8, 1), (4, 6, 1), (4, 7, -1), (5, 6, 1), (6, 8, -1), (7, 6, -1), (7, 7, -2), (7, 8, -2), (8, 7, 5), (8, 8, 2), (9, 7, -1)]
  | 7, 5 => [(0, 6, 1), (0, 7, 1), (0, 8, 1), (1, 7, -1), (1, 8, -1), (2, 6, -1), (3, 8, 1), (4, 7, -1), (4, 8, 1), (5, 6, 1), (6, 8, -1), (7, 7, -1), (7, 8, -2), (8, 7, 2), (9, 7, -1)]
  | 7, 6 => [(4, 6, -1), (4, 8, 1), (5, 6, -1), (5, 8, 1), (7, 6, 1), (7, 8, -1), (8, 6, 1), (8, 8, -1)]
  | 7, 7 => [(0, 6, 1), (0, 7, 5), (0, 8, 3), (1, 6, -1), (1, 7, -8), (1, 8, -4), (2, 7, 3), (2, 8, 1), (3, 7, 1), (3, 8, 1), (4, 6, -1), (4, 7, -1), (4, 8, 1), (5, 8, 1), (6, 7, -1), (6, 8, -1), (7, 6, -1), (7, 7, -7), (7, 8, -4), (8, 6, 2), (8, 7, 12), (8, 8, 5), (9, 6, -1), (9, 7, -2)]
  | 8, 0 => [(0, 6, -1), (0, 7, -5), (0, 8, -3), (1, 6, 1), (1, 7, 8), (1, 8, 4), (2, 7, -3), (2, 8, -1), (3, 7, -1), (3, 8, -1), (4, 7, 1), (5, 6, -1), (6, 7, 1), (6, 8, 1), (7, 6, 1), (7, 7, 7), (7, 8, 4), (8, 6, -2), (8, 7, -12), (8, 8, -5), (9, 7, 2), (9, 8, 1)]
  | 8, 1 => [(0, 6, 1), (0, 7, 3), (0, 8, 1), (1, 6, -1), (1, 7, -4), (1, 8, -2), (2, 7, 1), (2, 8, 1), (3, 6, 1), (3, 7, 1), (4, 8, -1), (5, 7, 1), (6, 6, -1), (6, 7, -1), (7, 6, -1), (7, 7, -4), (7, 8, -1), (8, 6, 1), (8, 7, 5), (8, 8, 3), (9, 7, -1), (9, 8, -1)]
  | 8, 2 => [(0, 0, 1), (0, 4, 1), (2, 4, -1), (3, 4, 1), (4, 1, -1), (5, 4, 1), (6, 4, -1), (7, 1, 1), (8, 4, -1)]
  | 8, 3 => [(0, 2, 1), (0, 5, 1), (2, 5, -1), (3, 5, 1), (4, 3, -1), (5, 5, 1), (6, 5, -1), (7, 3, 1), (8, 5, -1)]
  | _, _ => []

private theorem sh222_S1_check :
    allRange 0 5 (fun s => allRange 0 9 (fun y => allRange 0 9 (fun z =>
      sh222_S1 s y z == (List.range 9).foldl (fun acc x => acc + sh222_P1 s x * sh222Target1Z x y z) 0))) = true := rfl

private theorem sh222_bounds1_check :
    allRange 0 68 (fun i =>
      ((sh222_cols1 i).1 < 10) && ((sh222_cols1 i).2 < 9) &&
      (sh222_Lrows1 i).all (fun e => (e.1 < 10) && (e.2.1 < 9))) = true := rfl

private theorem sh222_ut1_chunk_0 :
    allRange 0 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_8 :
    allRange 8 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_16 :
    allRange 16 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_24 :
    allRange 24 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_32 :
    allRange 32 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_40 :
    allRange 40 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_48 :
    allRange 48 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_56 :
    allRange 56 8 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_chunk_64 :
    allRange 64 4 (fun i =>
      allRange 0 (i + 1) (fun j =>
        let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
        if j < i then v == 0 else (v == 1) || (v == -1))) = true := rfl

private theorem sh222_ut1_all (i j : Nat) (hi : i < 68) (hj : j ≤ i) :
    let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
    (j < i → v = 0) ∧ (j = i → v = 1 ∨ v = -1) := by
  have hrow : allRange 0 (i + 1) (fun j =>
      let v := utEntryNat sh222_S1 sh222_cols1 (sh222_Lrows1 i) j
      if j < i then v == 0 else (v == 1) || (v == -1)) = true := by
    if hc0 : i < 8 then exact allRange_spec sh222_ut1_chunk_0 (by omega) (by omega) else
    if hc1 : i < 16 then exact allRange_spec sh222_ut1_chunk_8 (by omega) (by omega) else
    if hc2 : i < 24 then exact allRange_spec sh222_ut1_chunk_16 (by omega) (by omega) else
    if hc3 : i < 32 then exact allRange_spec sh222_ut1_chunk_24 (by omega) (by omega) else
    if hc4 : i < 40 then exact allRange_spec sh222_ut1_chunk_32 (by omega) (by omega) else
    if hc5 : i < 48 then exact allRange_spec sh222_ut1_chunk_40 (by omega) (by omega) else
    if hc6 : i < 56 then exact allRange_spec sh222_ut1_chunk_48 (by omega) (by omega) else
    if hc7 : i < 64 then exact allRange_spec sh222_ut1_chunk_56 (by omega) (by omega) else
    exact allRange_spec sh222_ut1_chunk_64 (by omega) (by omega)
  have hcell := allRange_spec hrow (Nat.zero_le j) (by omega)
  dsimp only at hcell ⊢
  constructor
  · intro hlt; simp only [hlt, ↓reduceIte, beq_iff_eq] at hcell; exact hcell
  · intro heq; subst heq; have hnot : ¬ (j < j) := Nat.lt_irrefl j
    simp only [hnot, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hcell; exact hcell

/-- **All-Fields Border-Rank Lower Bound for `Sh_1(2, 2, 2)` (`sh1_222_border_rank_ge_12`):**
Proves `68 ≤ 6 * r` (hence `12 ≤ r`) over EVERY field `F` including `GF2`! -/
theorem sh1_222_border_rank_ge_12 (r : Nat)
    (hBR : HasBorderRankGen (shTensor (F := F) 2 2 2 1) r) :
    12 ≤ r := by
  have hBR' : HasBorderRankGen (fun x y z : Fin 9 => Field.ofInt (F := F) (sh222Target1Z x.val y.val z.val)) r := by
    have heq : (fun x y z : Fin 9 => Field.ofInt (F := F) (sh222Target1Z x.val y.val z.val)) =
               shTensor (F := F) 2 2 2 1 :=
      funext fun x => funext fun y => funext fun z => sh222Target1Z_eq_shTensor x y z
    rw [heq]; exact hBR
  have h68 : 68 ≤ 6 * r := koszul52_lb_of_ut_cert (N := 68)
    (fun s x => sh222_P1 s.val x.val) sh222_S1
    (fun s y z => by
      rw [finSumInt_eq_range_foldl 9 (fun x => sh222_P1 s.val x * sh222Target1Z x y.val z.val)]
      have h1 := allRange_spec sh222_S1_check (Nat.zero_le s.val) s.isLt
      have h2 := allRange_spec h1 (Nat.zero_le y.val) y.isLt
      have h3 := allRange_spec h2 (Nat.zero_le z.val) z.isLt
      exact beq_iff_eq.mp h3)
    sh222_cols1
    (fun j => by
      have hb := allRange_spec sh222_bounds1_check (Nat.zero_le j.val) j.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨hb.1.1, hb.1.2⟩)
    sh222_Lrows1
    (fun i e he => by
      have hb := allRange_spec sh222_bounds1_check (Nat.zero_le i.val) i.isLt
      simp only [Bool.and_eq_true] at hb
      have he' := List.all_eq_true.mp hb.2 e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
      exact he')
    (fun i j hlt => (sh222_ut1_all i.val j.val i.isLt (Nat.le_of_lt hlt)).1 hlt)
    (fun i => (sh222_ut1_all i.val i.val i.isLt (Nat.le_refl _)).2 rfl)
    hBR'
  omega

/-- **Complete Characteristic-Free Bracket for `Sh_0(2, 2, 2)` (`12 ≤ R_bar_F ≤ 15 < 18`).** -/
theorem sh0_222_bracket :
    HasBorderRankGen (shTensor (F := F) 2 2 2 0) 15 ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) 2 2 2 0) r → 12 ≤ r) :=
  ⟨sh0_222_border_rank_le_15, sh0_222_border_rank_ge_12⟩

/-- **Complete Characteristic-Free Strict Separation for `Sh_1(2, 2, 2)` (`12 ≤ R_bar_F ≤ 16 < 17`).** -/
theorem sh1_222_strict_separation :
    HasBorderRankGen (shTensor (F := F) 2 2 2 1) 16 ∧
    (∀ r : Nat, HasBorderRankGen (shTensor (F := F) 2 2 2 1) r → 12 ≤ r) :=
  ⟨sh1_222_border_rank_le_16, sh1_222_border_rank_ge_12⟩

end Witnesses

end BoundaryBorderRank
