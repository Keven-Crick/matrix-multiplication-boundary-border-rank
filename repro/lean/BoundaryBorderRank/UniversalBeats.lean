import BoundaryBorderRank.ExactThinFamily

/-!
# Universal Beat Over `arXiv:2612.09548v1` & Degree-1 `T^C(a, b; 2)` Packing (`UniversalBeats`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Proves two universal characteristic-free upper-bound families valid over EVERY field `F` (including `GF2`):
1. **`sh0_universal_beat_all_abc`**:
   For ALL `a ≥ 1, b ≥ 1, c ≥ 1` and EVERY field `F`, pairing `m = min(a, min(b, c))` disjoint
   diagonal `Sh_0(1, 1, 1)` blocks (`5` terms each via `sh0_111_border_rank_le_5`) gives
   `HasBorderRankGen (shTensor a b c 0) (a * b + b * c + c * a + a + b + c - min a (min b c))`
   (`= a * b + b * c + c * a + max (a + b) (max (b + c) (c + a))`), strictly beating the monomial
   count `a * b + b * c + c * a + a + b + c` (and `arXiv:2612.09548v1`'s upper bound `h`) for every
   triple `(a, b, c) ≥ (1, 1, 1)`.
2. **`tc2Block_border_rank_le` & `sh0_4q_degree1_bound`**:
   Universal exact `{-1, 0, 1}` degree-1 `Z[t]` degeneration of the two-slice cross block
   `T^C(a', b'; 2)` inside `Sh_0(a, b, c)` in `a' + b' + max a' b' + 2` terms, yielding the exact
   6-quadrant cyclic degree-1 partition `HasBorderRankGen (shTensor (4*q) (4*q) (4*q) 0) (36 * q * q + 12 * q)`
   (`= (9/4) n^2 + 3n` for `n = 4q`, pure degree `1`) over EVERY field `F` including `GF2`.
-/

namespace BoundaryBorderRank

section UniversalBeats

variable {F : Type} [Field F]

/-! ## Section 1: Universal Diagonal `Sh_0(1, 1, 1)` Embedding & Beat for ALL `a, b, c ≥ 1` -/

/-- The 6-monomial diagonal `Sh_0(1, 1, 1)` block inside `Sh_0(a, b, c)` at index `(r, r, r)`. -/
def diagSh111 (a b c : Nat) (ra : Fin a) (rb : Fin b) (rc : Fin c) :
    Fin ((a + 1) * (b + 1)) → Fin ((b + 1) * (c + 1)) → Fin ((c + 1) * (a + 1)) → F :=
  fun x y z =>
    match finToMode a b x, finToMode b c y, finToMode c a z with
    | .old i j,  .plus j',  .minus i' => if i = ra ∧ j = rb ∧ j' = rb ∧ i' = ra then 1 else 0
    | .minus j,  .old j' k, .plus k'  => if j = rb ∧ j' = rb ∧ k = rc ∧ k' = rc then 1 else 0
    | .plus i,   .minus k,  .old k' i' => if i = ra ∧ k = rc ∧ k' = rc ∧ i' = ra then 1 else 0
    | .plus i,   .corner,   .minus i' => if i = ra ∧ i' = ra then 1 else 0
    | .minus j,  .plus j',  .corner   => if j = rb ∧ j' = rb then 1 else 0
    | .corner,   .minus k,  .plus k'  => if k = rc ∧ k' = rc then 1 else 0
    | _, _, _ => 0

theorem diagSh111_border_rank_le_5 (a b c : Nat) (ra : Fin a) (rb : Fin b) (rc : Fin c) :
    HasBorderRankGen (diagSh111 (F := F) a b c ra rb rc) 5 := by
  let fA : Fin ((1 + 1) * (1 + 1)) → Fin ((a + 1) * (b + 1)) := fun x =>
    match finToMode 1 1 x with
    | .old _ _ => modeToFin a b (.old ra rb)
    | .plus _  => modeToFin a b (.plus ra)
    | .minus _ => modeToFin a b (.minus rb)
    | .corner  => modeToFin a b .corner
  let fB : Fin ((1 + 1) * (1 + 1)) → Fin ((b + 1) * (c + 1)) := fun y =>
    match finToMode 1 1 y with
    | .old _ _ => modeToFin b c (.old rb rc)
    | .plus _  => modeToFin b c (.plus rb)
    | .minus _ => modeToFin b c (.minus rc)
    | .corner  => modeToFin b c .corner
  let fC : Fin ((1 + 1) * (1 + 1)) → Fin ((c + 1) * (a + 1)) := fun z =>
    match finToMode 1 1 z with
    | .old _ _ => modeToFin c a (.old rc ra)
    | .plus _  => modeToFin c a (.plus rc)
    | .minus _ => modeToFin c a (.minus ra)
    | .corner  => modeToFin c a .corner
  have hemb := hasBorderRankGen_embed fA fB fC (sh0_111_border_rank_le_5 (F := F))
  have h4 : ∀ (g : Fin 4 → F),
      finSum 4 g = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ := fun g => by
    change ((0 + g ⟨0, by omega⟩) + g ⟨1, by omega⟩) + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ = _
    rw [Field.zero_add]
  have heq : (fun x' y' z' =>
      finSum ((1 + 1) * (1 + 1)) (fun x => finSum ((1 + 1) * (1 + 1)) (fun y => finSum ((1 + 1) * (1 + 1)) (fun z =>
        if x' = fA x ∧ y' = fB y ∧ z' = fC z then shTensor (F := F) 1 1 1 0 x y z else 0)))) =
      diagSh111 (F := F) a b c ra rb rc := by
    funext x' y' z'
    -- Rewrite equality with `modeToFin` via `finToMode`!
    have hmode_iff : ∀ {p q : Nat} (u : Fin ((p + 1) * (q + 1))) (m : ModeIdx p q),
        u = modeToFin p q m ↔ finToMode p q u = m := fun u m =>
      ⟨fun h => by rw [h, finToMode_modeToFin], fun h => by rw [← h, modeToFin_finToMode]⟩
    change finSum 4 (fun x => finSum 4 (fun y => finSum 4 (fun z =>
      if x' = fA x ∧ y' = fB y ∧ z' = fC z then shTensor (F := F) 1 1 1 0 x y z else 0))) = _
    rw [h4]; simp only [h4]
    -- Reduce `shTensor 1 1 1 0` on all `64` concrete triples of `Fin 4` (only 6 are nonzero!)
    have hsh_eval : ∀ (xv yv zv : Nat) (hx : xv < 4) (hy : yv < 4) (hz : zv < 4),
        shTensor (F := F) 1 1 1 0 ⟨xv, hx⟩ ⟨yv, hy⟩ ⟨zv, hz⟩ =
        match xv, yv, zv with
        | 0, 1, 2 | 2, 0, 1 | 1, 2, 0 | 1, 3, 2 | 2, 1, 3 | 3, 2, 1 => 1
        | _, _, _ => 0 := by
      intro xv yv zv hx hy hz
      match xv, yv, zv with
      | 0,0,0 | 0,0,1 | 0,0,2 | 0,0,3 | 0,1,0 | 0,1,1 | 0,1,2 | 0,1,3
      | 0,2,0 | 0,2,1 | 0,2,2 | 0,2,3 | 0,3,0 | 0,3,1 | 0,3,2 | 0,3,3
      | 1,0,0 | 1,0,1 | 1,0,2 | 1,0,3 | 1,1,0 | 1,1,1 | 1,1,2 | 1,1,3
      | 1,2,0 | 1,2,1 | 1,2,2 | 1,2,3 | 1,3,0 | 1,3,1 | 1,3,2 | 1,3,3
      | 2,0,0 | 2,0,1 | 2,0,2 | 2,0,3 | 2,1,0 | 2,1,1 | 2,1,2 | 2,1,3
      | 2,2,0 | 2,2,1 | 2,2,2 | 2,2,3 | 2,3,0 | 2,3,1 | 2,3,2 | 2,3,3
      | 3,0,0 | 3,0,1 | 3,0,2 | 3,0,3 | 3,1,0 | 3,1,1 | 3,1,2 | 3,1,3
      | 3,2,0 | 3,2,1 | 3,2,2 | 3,2,3 | 3,3,0 | 3,3,1 | 3,3,2 | 3,3,3 =>
        simp [shTensor, finToMode, shTensorMode]
    simp only [hsh_eval, ite_self, Field.add_zero, Field.zero_add]
    have hfA0 : fA ⟨0, by omega⟩ = modeToFin a b (.old ra rb) := rfl
    have hfA1 : fA ⟨1, by omega⟩ = modeToFin a b (.plus ra) := rfl
    have hfA2 : fA ⟨2, by omega⟩ = modeToFin a b (.minus rb) := rfl
    have hfA3 : fA ⟨3, by omega⟩ = modeToFin a b .corner := rfl
    have hfB0 : fB ⟨0, by omega⟩ = modeToFin b c (.old rb rc) := rfl
    have hfB1 : fB ⟨1, by omega⟩ = modeToFin b c (.plus rb) := rfl
    have hfB2 : fB ⟨2, by omega⟩ = modeToFin b c (.minus rc) := rfl
    have hfB3 : fB ⟨3, by omega⟩ = modeToFin b c .corner := rfl
    have hfC0 : fC ⟨0, by omega⟩ = modeToFin c a (.old rc ra) := rfl
    have hfC1 : fC ⟨1, by omega⟩ = modeToFin c a (.plus rc) := rfl
    have hfC2 : fC ⟨2, by omega⟩ = modeToFin c a (.minus ra) := rfl
    have hfC3 : fC ⟨3, by omega⟩ = modeToFin c a .corner := rfl
    rw [hfA0, hfA1, hfA2, hfA3, hfB0, hfB1, hfB2, hfB3, hfC0, hfC1, hfC2, hfC3]
    simp only [hmode_iff]
    unfold diagSh111
    cases finToMode a b x' <;> cases finToMode b c y' <;> cases finToMode c a z'
    all_goals
      simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, Field.add_zero, Field.zero_add]
    all_goals
      simp only [ModeIdx.old.injEq, ModeIdx.plus.injEq, ModeIdx.minus.injEq, true_and, and_true, and_assoc]
  rw [heq] at hemb; exact hemb

/-- Helper: masked sum of rank-1 tensors over `Fin n` has border rank equal to the mask count. -/
private theorem hasBorderRankGen_masked_single_sum {dA dB dC : Nat}
    (n : Nat) (P : Fin n → Prop) [DecidablePred P]
    (u : Fin n → Fin dA → F) (v : Fin n → Fin dB → F) (w : Fin n → Fin dC → F) :
    HasBorderRankGen
      (fun x y z => finSum n (fun i => if P i then u i x * v i y * w i z else 0))
      (finSumNat n (fun i => if P i then 1 else 0)) := by
  apply hasBorderRankGen_finSum n (fun i x y z => if P i then u i x * v i y * w i z else 0)
    (fun i => if P i then 1 else 0)
  intro i
  by_cases h : P i
  · simp only [h, ↓reduceIte]; exact hasBorderRankGen_single (u i) (v i) (w i)
  · simp only [h, ↓reduceIte]; exact hasBorderRankGen_zero

private theorem finSumNat_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    finSumNat (n + 1) f = finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

private theorem finSumNat_add (n : Nat) (f g : Fin n → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSumNat_succ, finSumNat_succ, finSumNat_succ,
        ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem finSumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSumNat n f = finSumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSumNat_succ, finSumNat_succ, ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSumNat_cast {n1 n2 : Nat} (he : n1 = n2) (g : Nat → Nat) :
    finSumNat n1 (fun k => g k.val) = finSumNat n2 (fun k => g k.val) := by
  subst he; rfl

private theorem finSumNat_prod (p q : Nat) (f : Fin p → Fin q → Nat) :
    finSumNat (p * q) (fun idx => f (finToProd p q idx).1 (finToProd p q idx).2) =
    finSumNat p (fun i => finSumNat q (fun j => f i j)) := by
  induction p with
  | zero =>
    have h0 : 0 * q = 0 := Nat.zero_mul q
    let gN : Nat → Nat := fun k =>
      if hk : k < 0 * q then f (finToProd 0 q ⟨k, hk⟩).1 (finToProd 0 q ⟨k, hk⟩).2 else 0
    have h1 : finSumNat (0 * q) (fun idx => f (finToProd 0 q idx).1 (finToProd 0 q idx).2) =
              finSumNat (0 * q) (fun idx => gN idx.val) :=
      finSumNat_congr fun idx => by dsimp only [gN]; simp only [idx.isLt, ↓reduceDIte]
    rw [h1, finSumNat_cast h0 gN]; rfl
  | succ p ih =>
    have hsplit : ∀ (m n : Nat) (h : Fin (m + n) → Nat),
        finSumNat (m + n) h =
        finSumNat m (fun i => h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
        finSumNat n (fun j => h ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
      intro m n; induction n with
      | zero => intro h; simp [finSumNat]
      | succ n ihn =>
        intro h
        have hstep : finSumNat (m + (n + 1)) h =
            finSumNat (m + n) (fun k => h k.castSucc) + h ⟨m + n, Nat.lt_succ_self (m + n)⟩ := rfl
        rw [hstep, ihn (fun k => h k.castSucc), finSumNat_succ]
        have hc1 : finSumNat m (fun i : Fin m => h (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩ : Fin (m + n)).castSucc) =
                   finSumNat m (fun i : Fin m => h ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m (n + 1))⟩) :=
          finSumNat_congr (fun _ => rfl)
        have hc2 : finSumNat n (fun j : Fin n => h (⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩ : Fin (m + n)).castSucc) =
                   finSumNat n (fun j : Fin n => h ⟨m + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt m⟩) :=
          finSumNat_congr (fun _ => rfl)
        rw [hc1, hc2, Nat.add_assoc]
    have hm : (p + 1) * q = p * q + q := Nat.succ_mul p q
    let gNat : Nat → Nat := fun k =>
      if hk : k < (p + 1) * q then f (finToProd (p + 1) q ⟨k, hk⟩).1 (finToProd (p + 1) q ⟨k, hk⟩).2 else 0
    have h1 : finSumNat ((p + 1) * q) (fun idx => f (finToProd (p + 1) q idx).1 (finToProd (p + 1) q idx).2) =
              finSumNat ((p + 1) * q) (fun idx => gNat idx.val) :=
      finSumNat_congr fun idx => by dsimp only [gNat]; simp only [idx.isLt, ↓reduceDIte]
    rw [h1, finSumNat_cast hm gNat, hsplit (p * q) q, finSumNat_succ]
    congr 1
    · rw [← ih (fun i j => f i.castSucc j)]
      apply finSumNat_congr; intro idx
      dsimp only [gNat]
      have hlt : idx.val < (p + 1) * q := by have := idx.isLt; omega
      simp only [hlt, ↓reduceDIte]
      have heq1 : (finToProd (p + 1) q ⟨idx.val, hlt⟩).1 = (finToProd p q idx).1.castSucc := by
        unfold finToProd; apply Fin.ext; rfl
      have heq2 : (finToProd (p + 1) q ⟨idx.val, hlt⟩).2 = (finToProd p q idx).2 := by
        unfold finToProd; apply Fin.ext; rfl
      rw [heq1, heq2]
    · apply finSumNat_congr; intro j
      dsimp only [gNat]
      have hlt : p * q + j.val < (p + 1) * q := by have := j.isLt; omega
      have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      simp only [hlt, ↓reduceDIte]
      have heq1 : (finToProd (p + 1) q ⟨p * q + j.val, hlt⟩).1 = ⟨p, Nat.lt_succ_self p⟩ := by
        unfold finToProd; apply Fin.ext; dsimp
        rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have heq2 : (finToProd (p + 1) q ⟨p * q + j.val, hlt⟩).2 = j := by
        unfold finToProd; apply Fin.ext; dsimp
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      rw [heq1, heq2]

/-- Count of off-diagonal entries `(i, j) ∈ Fin p × Fin q` with `¬ (i = j ∧ i < m)` is `p * q - m`. -/
private theorem count_off_diag (p q m : Nat) (hmp : m ≤ p) (hmq : m ≤ q) :
    finSumNat (p * q) (fun idx =>
      let pr := finToProd p q idx
      if ¬ (pr.1.val = pr.2.val ∧ pr.1.val < m) then 1 else 0) = p * q - m := by
  rw [finSumNat_prod p q (fun i j => if ¬ (i.val = j.val ∧ i.val < m) then 1 else 0)]
  have hrow : ∀ i : Fin p,
      finSumNat q (fun j => if ¬ (i.val = j.val ∧ i.val < m) then 1 else 0) =
      if i.val < m then q - 1 else q := by
    intro i
    by_cases hi : i.val < m
    · simp only [hi, and_true, ↓reduceIte]
      have h1 : finSumNat q (fun j => if ¬ (i.val = j.val) then 1 else 0) +
                finSumNat q (fun j => if i.val = j.val then 1 else 0) = q := by
        rw [← finSumNat_add]
        have hconst : finSumNat q (fun j => (if ¬ (i.val = j.val) then 1 else 0) + (if i.val = j.val then 1 else 0)) =
                      finSumNat q (fun _ => 1) :=
          finSumNat_congr fun j => by by_cases h : i.val = j.val <;> simp [h]
        rw [hconst, finSumNat_const, Nat.mul_one]
      have hhit : ∀ (n : Nat) (v : Nat), v < n → finSumNat n (fun j => if v = j.val then 1 else 0) = 1 := by
        intro n; induction n with
        | zero => intro _ hv; omega
        | succ n ih =>
          intro v hv; rw [finSumNat_succ]; simp only [Fin.val_castSucc]
          by_cases hvn : v = n
          · subst hvn
            have hz : finSumNat v (fun j : Fin v => if v = j.val then 1 else 0) = 0 := by
              rw [finSumNat_congr (g := fun _ => 0) (fun j => by have := j.isLt; simp [Nat.ne_of_gt this])]
              rw [finSumNat_const, Nat.mul_zero]
            simp [hz]
          · have hvlt : v < n := by omega
            rw [ih v hvlt]; simp [hvn]
      have h2 := hhit q i.val (by omega)
      omega
    · simp only [hi, and_false, not_false_eq_true, ↓reduceIte]
      rw [finSumNat_const, Nat.mul_one]
  rw [finSumNat_congr hrow]
  have hsum : ∀ (k : Nat), m ≤ k → finSumNat k (fun i : Fin k => if i.val < m then q - 1 else q) = k * q - m := by
    intro k; induction k with
    | zero => intro hm0; have hm_eq : m = 0 := by omega
              subst hm_eq; simp [finSumNat]
    | succ k ih =>
      intro hmk; rw [finSumNat_succ]; simp only [Fin.val_castSucc]
      by_cases hmk' : m = k + 1
      · subst hmk'
        have h1 : finSumNat k (fun i : Fin k => if i.val < k + 1 then q - 1 else q) = k * (q - 1) := by
          rw [finSumNat_congr (g := fun _ => q - 1) (fun i => by have := i.isLt; simp [Nat.lt_succ_of_lt this])]
          exact finSumNat_const k (q - 1)
        have hlt : k < k + 1 := Nat.lt_succ_self k
        simp only [hlt, ↓reduceIte, h1]
        have hq_eq : q = (q - 1) + 1 := by omega
        have hmul1 : (k + 1) * q = (k + 1) * (q - 1) + (k + 1) := by
          calc (k + 1) * q = (k + 1) * ((q - 1) + 1) := congrArg ((k + 1) * ·) hq_eq
            _ = (k + 1) * (q - 1) + (k + 1) * 1 := Nat.mul_add (k + 1) (q - 1) 1
            _ = (k + 1) * (q - 1) + (k + 1) := by rw [Nat.mul_one]
        have hmul2 : (k + 1) * (q - 1) = k * (q - 1) + (q - 1) := Nat.succ_mul k (q - 1)
        omega
      · have hmle : m ≤ k := by omega
        have hnot : ¬ (k < m) := by omega
        simp only [hnot, ↓reduceIte, ih hmle]
        have hmul : (k + 1) * q = k * q + q := Nat.succ_mul k q
        have hge : m ≤ k * q := by
          cases m with
          | zero => omega
          | succ m' =>
            have hq1 : 1 ≤ q := by omega
            have := Nat.mul_le_mul_left k hq1
            omega
        omega
  exact hsum p hmp

/-- Helper: count of `Fin n` entries with `m ≤ i.val` is `n - m`. -/
private theorem count_tail (n m : Nat) (hmn : m ≤ n) :
    finSumNat n (fun i => if m ≤ i.val then 1 else 0) = n - m := by
  induction n with
  | zero => have hm0 : m = 0 := by omega
            subst hm0; simp [finSumNat]
  | succ n ih =>
    rw [finSumNat_succ]; simp only [Fin.val_castSucc]
    by_cases h : m = n + 1
    · subst h
      have hz : finSumNat n (fun i : Fin n => if n + 1 ≤ i.val then 1 else 0) = 0 := by
        rw [finSumNat_congr (g := fun _ => 0) (fun i => by
          have h0 : ¬ (n + 1 ≤ i.val) := by have := i.isLt; omega
          simp only [h0, ↓reduceIte])]
        rw [finSumNat_const, Nat.mul_zero]
      have h0 : ¬ (n + 1 ≤ n) := by omega
      simp only [hz, h0, ↓reduceIte]; omega
    · have hmle : m ≤ n := by omega
      rw [ih hmle]; simp only [hmle, ↓reduceIte]; omega

/-- **Main Theorem 2A (`sh0_universal_beat_all_abc`):**
For ALL `a ≥ 1, b ≥ 1, c ≥ 1` and EVERY field `F` (including `GF2`),
`R_bar_F(Sh_0(a, b, c)) ≤ a * b + b * c + c * a + a + b + c - min a (min b c)`
(`= a * b + b * c + c * a + max (a + b) (max (b + c) (c + a))`), strictly beating the monomial
count `a * b + b * c + c * a + a + b + c` (and `arXiv:2612.09548v1`'s upper bound `h`) for every
triple `(a, b, c) ≥ (1, 1, 1)` without characteristic or algebraic-closure assumptions! -/
theorem sh0_universal_beat_all_abc (a b c : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    HasBorderRankGen (shTensor (F := F) a b c 0)
      (a * b + b * c + c * a + a + b + c - min a (min b c)) := by
  let m := min a (min b c)
  have hma : m ≤ a := Nat.min_le_left a (min b c)
  have hmb : m ≤ b := Nat.le_trans (Nat.min_le_right a (min b c)) (Nat.min_le_left b c)
  have hmc : m ≤ c := Nat.le_trans (Nat.min_le_right a (min b c)) (Nat.min_le_right b c)
  -- 1. Sum of `m` diagonal `Sh_0(1, 1, 1)` blocks (`5 * m` terms)
  let Tdiag : Fin ((a + 1) * (b + 1)) → Fin ((b + 1) * (c + 1)) → Fin ((c + 1) * (a + 1)) → F :=
    fun x y z => finSum m (fun r => diagSh111 (F := F) a b c
      ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩
      ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ x y z)
  have hdiag : HasBorderRankGen Tdiag (5 * m) := by
    have h := hasBorderRankGen_finSum m
      (fun r => diagSh111 (F := F) a b c ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩
        ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩)
      (fun _ => 5) (fun r => diagSh111_border_rank_le_5 a b c _ _ _)
    have hcomm : finSumNat m (fun _ => 5) = 5 * m := by rw [finSumNat_const, Nat.mul_comm]
    rw [hcomm] at h; exact h
  -- 2. Off-diagonal Face A (`a * b - m` terms)
  let TFA := fun x y z => finSum (a * b) (fun idx =>
    let pr := finToProd a b idx
    if ¬ (pr.1.val = pr.2.val ∧ pr.1.val < m) then
      (if finToMode a b x = .old pr.1 pr.2 then (1 : F) else 0) *
      (if finToMode b c y = .plus pr.2 then 1 else 0) *
      (if finToMode c a z = .minus pr.1 then 1 else 0) else 0)
  have hFA : HasBorderRankGen TFA (a * b - m) := by
    have h := hasBorderRankGen_masked_single_sum (F := F) (a * b)
      (fun idx => ¬ ((finToProd a b idx).1.val = (finToProd a b idx).2.val ∧ (finToProd a b idx).1.val < m))
      (fun idx x => if finToMode a b x = .old (finToProd a b idx).1 (finToProd a b idx).2 then 1 else 0)
      (fun idx y => if finToMode b c y = .plus (finToProd a b idx).2 then 1 else 0)
      (fun idx z => if finToMode c a z = .minus (finToProd a b idx).1 then 1 else 0)
    rw [count_off_diag a b m hma hmb] at h; exact h
  -- 3. Off-diagonal Face B (`b * c - m` terms)
  let TFB := fun x y z => finSum (b * c) (fun idx =>
    let pr := finToProd b c idx
    if ¬ (pr.1.val = pr.2.val ∧ pr.1.val < m) then
      (if finToMode a b x = .minus pr.1 then (1 : F) else 0) *
      (if finToMode b c y = .old pr.1 pr.2 then 1 else 0) *
      (if finToMode c a z = .plus pr.2 then 1 else 0) else 0)
  have hFB : HasBorderRankGen TFB (b * c - m) := by
    have h := hasBorderRankGen_masked_single_sum (F := F) (b * c)
      (fun idx => ¬ ((finToProd b c idx).1.val = (finToProd b c idx).2.val ∧ (finToProd b c idx).1.val < m))
      (fun idx x => if finToMode a b x = .minus (finToProd b c idx).1 then 1 else 0)
      (fun idx y => if finToMode b c y = .old (finToProd b c idx).1 (finToProd b c idx).2 then 1 else 0)
      (fun idx z => if finToMode c a z = .plus (finToProd b c idx).2 then 1 else 0)
    rw [count_off_diag b c m hmb hmc] at h; exact h
  -- 4. Off-diagonal Face C (`c * a - m` terms)
  let TFC := fun x y z => finSum (c * a) (fun idx =>
    let pr := finToProd c a idx
    if ¬ (pr.1.val = pr.2.val ∧ pr.1.val < m) then
      (if finToMode a b x = .plus pr.2 then (1 : F) else 0) *
      (if finToMode b c y = .minus pr.1 then 1 else 0) *
      (if finToMode c a z = .old pr.1 pr.2 then 1 else 0) else 0)
  have hFC : HasBorderRankGen TFC (c * a - m) := by
    have h := hasBorderRankGen_masked_single_sum (F := F) (c * a)
      (fun idx => ¬ ((finToProd c a idx).1.val = (finToProd c a idx).2.val ∧ (finToProd c a idx).1.val < m))
      (fun idx x => if finToMode a b x = .plus (finToProd c a idx).2 then 1 else 0)
      (fun idx y => if finToMode b c y = .minus (finToProd c a idx).1 then 1 else 0)
      (fun idx z => if finToMode c a z = .old (finToProd c a idx).1 (finToProd c a idx).2 then 1 else 0)
    rw [count_off_diag c a m hmc hma] at h; exact h
  -- 5. Remaining Edge A (`a - m`), Edge B (`b - m`), Edge C (`c - m`)
  let TEA := fun x y z => finSum a (fun i =>
    if m ≤ i.val then
      (if finToMode a b x = .plus i then (1 : F) else 0) *
      (if finToMode b c y = .corner then 1 else 0) *
      (if finToMode c a z = .minus i then 1 else 0) else 0)
  have hEA : HasBorderRankGen TEA (a - m) := by
    have h := hasBorderRankGen_masked_single_sum (F := F) a (fun i => m ≤ i.val)
      (fun i x => if finToMode a b x = .plus i then 1 else 0)
      (fun _ y => if finToMode b c y = .corner then 1 else 0)
      (fun i z => if finToMode c a z = .minus i then 1 else 0)
    rw [count_tail a m hma] at h; exact h
  let TEB := fun x y z => finSum b (fun j =>
    if m ≤ j.val then
      (if finToMode a b x = .minus j then (1 : F) else 0) *
      (if finToMode b c y = .plus j then 1 else 0) *
      (if finToMode c a z = .corner then 1 else 0) else 0)
  have hEB : HasBorderRankGen TEB (b - m) := by
    have h := hasBorderRankGen_masked_single_sum (F := F) b (fun j => m ≤ j.val)
      (fun j x => if finToMode a b x = .minus j then 1 else 0)
      (fun j y => if finToMode b c y = .plus j then 1 else 0)
      (fun _ z => if finToMode c a z = .corner then 1 else 0)
    rw [count_tail b m hmb] at h; exact h
  let TEC := fun x y z => finSum c (fun k =>
    if m ≤ k.val then
      (if finToMode a b x = .corner then (1 : F) else 0) *
      (if finToMode b c y = .minus k then 1 else 0) *
      (if finToMode c a z = .plus k then 1 else 0) else 0)
  have hEC : HasBorderRankGen TEC (c - m) := by
    have h := hasBorderRankGen_masked_single_sum (F := F) c (fun k => m ≤ k.val)
      (fun _ x => if finToMode a b x = .corner then 1 else 0)
      (fun k y => if finToMode b c y = .minus k then 1 else 0)
      (fun k z => if finToMode c a z = .plus k then 1 else 0)
    rw [count_tail c m hmc] at h; exact h
  have htot := hasBorderRankGen_add (hasBorderRankGen_add (hasBorderRankGen_add
    (hasBorderRankGen_add (hasBorderRankGen_add (hasBorderRankGen_add hdiag hFA) hFB) hFC) hEA) hEB) hEC
  have harith : 5 * m + (a * b - m) + (b * c - m) + (c * a - m) + (a - m) + (b - m) + (c - m) =
                a * b + b * c + c * a + a + b + c - m := by
    have hab : m ≤ a * b := Nat.le_trans hma (Nat.le_mul_of_pos_right a hb)
    have hbc : m ≤ b * c := Nat.le_trans hmb (Nat.le_mul_of_pos_right b hc)
    have hca : m ≤ c * a := Nat.le_trans hmc (Nat.le_mul_of_pos_right c ha)
    omega
  rw [harith] at htot
  -- Helper for evaluating `finSum (p * q)` on a single `(i0, j0)` indicator
  have hgrid : ∀ {p q : Nat} (i0 : Fin p) (j0 : Fin q) (val : F),
      finSum (p * q) (fun idx =>
        if (finToProd p q idx).1 = i0 ∧ (finToProd p q idx).2 = j0 then val else 0) = val := by
    intro p q i0 j0 val
    let idx0 := prodToFin p q (i0, j0)
    rw [finSum_congr (g := fun idx => if idx = idx0 then val else 0)]
    · exact finSum_ite_eq (p * q) idx0 (fun _ => val)
    · intro idx
      exact ite_congr (propext ⟨
        fun ⟨h1, h2⟩ => by
          have hp : finToProd p q idx = (i0, j0) := Prod.ext h1 h2
          have := congrArg (prodToFin p q) hp
          rw [prodToFin_finToProd] at this; exact this,
        fun h => by rw [h]; dsimp only [idx0]; rw [finToProd_prodToFin]; exact ⟨rfl, rfl⟩⟩)
        (fun _ => rfl) (fun _ => rfl)
  have hdiag_hit : ∀ {n : Nat} (u : Fin n) (hm : m ≤ n),
      finSum m (fun r : Fin m => if u = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ then (1 : F) else 0) =
      if u.val < m then 1 else 0 := by
    intro n u hm
    by_cases hu : u.val < m
    · simp only [hu, ↓reduceIte]
      let r0 : Fin m := ⟨u.val, hu⟩
      rw [finSum_congr (g := fun r : Fin m => if r = r0 then (1 : F) else 0)]
      · exact finSum_ite_eq m r0 (fun _ => (1 : F))
      · intro r
        exact ite_congr (propext ⟨
          fun h => Fin.ext (by have := congrArg Fin.val h; exact this.symm),
          fun h => Fin.ext (by have := congrArg Fin.val h; exact this.symm)⟩) (fun _ => rfl) (fun _ => rfl)
    · simp only [hu, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero m
      · intro r
        have hne : u ≠ ⟨r.val, Nat.lt_of_lt_of_le r.isLt hm⟩ := fun h => hu (by rw [h]; exact r.isLt)
        simp [hne]
  have heq : (fun x y z =>
      Tdiag x y z + TFA x y z + TFB x y z + TFC x y z + TEA x y z + TEB x y z + TEC x y z) =
      shTensor (F := F) a b c 0 := by
    funext x y z
    dsimp only [Tdiag, TFA, TFB, TFC, TEA, TEB, TEC]
    unfold shTensor diagSh111
    cases finToMode a b x <;> cases finToMode b c y <;> cases finToMode c a z
    all_goals
      simp only [shTensorMode, reduceCtorEq, ↓reduceIte, Field.zero_mul, Field.mul_zero,
                 Field.one_mul, Field.mul_one, ite_self, finSum_const_zero, Field.add_zero]
    · -- Face A: `.old i j, .plus j', .minus i'`
      rename_i i j j' i'
      by_cases hcond : i = i' ∧ j = j'
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hFA_eval : finSum (a * b) (fun idx =>
            if ¬ ((finToProd a b idx).1.val = (finToProd a b idx).2.val ∧ (finToProd a b idx).1.val < m) then
              (if (ModeIdx.old i j : ModeIdx a b) = ModeIdx.old (finToProd a b idx).1 (finToProd a b idx).2 then (1 : F) else 0) *
              (if (ModeIdx.plus j : ModeIdx b c) = ModeIdx.plus (finToProd a b idx).2 then 1 else 0) *
              (if (ModeIdx.minus i : ModeIdx c a) = ModeIdx.minus (finToProd a b idx).1 then 1 else 0)
            else 0) = if ¬ (i.val = j.val ∧ i.val < m) then 1 else 0 := by
          rw [finSum_congr (g := fun idx =>
                if (finToProd a b idx).1 = i ∧ (finToProd a b idx).2 = j
                then (if ¬ (i.val = j.val ∧ i.val < m) then (1 : F) else 0) else 0)]
          · exact hgrid i j (if ¬ (i.val = j.val ∧ i.val < m) then (1 : F) else 0)
          · intro idx
            by_cases h1 : (finToProd a b idx).1 = i ∧ (finToProd a b idx).2 = j
            · rcases h1 with ⟨h1, h2⟩; rw [h1, h2]; simp [Field.one_mul]
            · have hne : (ModeIdx.old i j : ModeIdx a b) ≠ ModeIdx.old (finToProd a b idx).1 (finToProd a b idx).2 := fun he =>
                h1 (by cases he; exact ⟨rfl, rfl⟩)
              simp [h1, hne, Field.zero_mul]
        rw [hFA_eval]
        by_cases hij : i.val = j.val ∧ i.val < m
        · have hnot : ¬ ¬ (i.val = j.val ∧ i.val < m) := fun hn => hn hij
          simp only [hnot, ↓reduceIte, Field.add_zero]
          rcases hij with ⟨hije, him⟩
          rw [finSum_congr (g := fun r : Fin m => if i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ then (1 : F) else 0)]
          · rw [hdiag_hit i hma]; simp only [him, ↓reduceIte]
          · intro r
            exact ite_congr (propext ⟨
              fun h => h.1,
              fun h => ⟨h, Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
                           Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), h⟩⟩) (fun _ => rfl) (fun _ => rfl)
        · simp only [hij, not_false_eq_true, ↓reduceIte]
          have hd0 : finSum m (fun r : Fin m =>
              if i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
                 j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩
              then (1 : F) else 0) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero m
            · intro r
              have hnot : ¬ (i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
                             j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩) := by
                intro ⟨h1, h2, _, _⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
                exact hij ⟨by omega, by rw [hv1]; exact r.isLt⟩
              simp only [hnot, ↓reduceIte]
          rw [hd0, Field.zero_add]
      · simp only [hcond, ↓reduceIte]
        have hd0 : finSum m (fun r : Fin m =>
            if i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
               j' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ i' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩
            then (1 : F) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero m
          · intro r
            have hnot : ¬ (i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
                           j' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ i' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩) :=
              fun ⟨h1, h2, h3, h4⟩ => hcond ⟨h1.trans h4.symm, h2.trans h3.symm⟩
            simp [hnot]
        have hf0 : finSum (a * b) (fun idx =>
            if ¬ ((finToProd a b idx).1.val = (finToProd a b idx).2.val ∧ (finToProd a b idx).1.val < m) then
              (if (ModeIdx.old i j : ModeIdx a b) = ModeIdx.old (finToProd a b idx).1 (finToProd a b idx).2 then (1 : F) else 0) *
              (if (ModeIdx.plus j' : ModeIdx b c) = ModeIdx.plus (finToProd a b idx).2 then 1 else 0) *
              (if (ModeIdx.minus i' : ModeIdx c a) = ModeIdx.minus (finToProd a b idx).1 then 1 else 0)
            else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (a * b)
          · intro idx
            by_cases h1 : (ModeIdx.old i j : ModeIdx a b) = ModeIdx.old (finToProd a b idx).1 (finToProd a b idx).2
            · cases h1
              by_cases h2 : j' = (finToProd a b idx).2
              · have h3 : i' ≠ (finToProd a b idx).1 := fun h => hcond ⟨h.symm, h2.symm⟩
                simp [h3, Field.mul_zero]
              · simp [h2, Field.mul_zero, Field.zero_mul]
            · simp [h1, Field.zero_mul]
        rw [hd0, hf0, Field.add_zero]
    · -- Face C: `.plus i, .minus k, .old k' i'`
      rename_i i k k' i'
      by_cases hcond : k = k' ∧ i = i'
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hFC_eval : finSum (c * a) (fun idx =>
            if ¬ ((finToProd c a idx).1.val = (finToProd c a idx).2.val ∧ (finToProd c a idx).1.val < m) then
              (if (ModeIdx.plus i : ModeIdx a b) = ModeIdx.plus (finToProd c a idx).2 then (1 : F) else 0) *
              (if (ModeIdx.minus k : ModeIdx b c) = ModeIdx.minus (finToProd c a idx).1 then 1 else 0) *
              (if (ModeIdx.old k i : ModeIdx c a) = ModeIdx.old (finToProd c a idx).1 (finToProd c a idx).2 then 1 else 0)
            else 0) = if ¬ (k.val = i.val ∧ k.val < m) then 1 else 0 := by
          rw [finSum_congr (g := fun idx =>
                if (finToProd c a idx).1 = k ∧ (finToProd c a idx).2 = i
                then (if ¬ (k.val = i.val ∧ k.val < m) then (1 : F) else 0) else 0)]
          · exact hgrid k i (if ¬ (k.val = i.val ∧ k.val < m) then (1 : F) else 0)
          · intro idx
            by_cases h1 : (finToProd c a idx).1 = k ∧ (finToProd c a idx).2 = i
            · rcases h1 with ⟨h1, h2⟩; rw [h1, h2]; simp [Field.one_mul]
            · have hne : (ModeIdx.old k i : ModeIdx c a) ≠ ModeIdx.old (finToProd c a idx).1 (finToProd c a idx).2 := fun he =>
                h1 (by cases he; exact ⟨rfl, rfl⟩)
              simp [h1, hne, Field.mul_zero]
        rw [hFC_eval]
        by_cases hki : k.val = i.val ∧ k.val < m
        · have hnot : ¬ ¬ (k.val = i.val ∧ k.val < m) := fun hn => hn hki
          simp only [hnot, ↓reduceIte, Field.add_zero]
          rcases hki with ⟨hkie, hkm⟩
          rw [finSum_congr (g := fun r : Fin m => if k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ then (1 : F) else 0)]
          · rw [hdiag_hit k hmc]; simp only [hkm, ↓reduceIte]
          · intro r
            exact ite_congr (propext ⟨
              fun h => h.2.1,
              fun h => ⟨Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), h, h,
                        Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩⟩) (fun _ => rfl) (fun _ => rfl)
        · simp only [hki, not_false_eq_true, ↓reduceIte]
          have hd0 : finSum m (fun r : Fin m =>
              if i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧
                 k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩
              then (1 : F) else 0) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero m
            · intro r
              have hnot : ¬ (i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧
                             k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩) := by
                intro ⟨h1, h2, _, _⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
                exact hki ⟨by omega, by rw [hv2]; exact r.isLt⟩
              simp only [hnot, ↓reduceIte]
          rw [hd0, Field.zero_add]
      · simp only [hcond, ↓reduceIte]
        have hd0 : finSum m (fun r : Fin m =>
            if i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧
               k' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ i' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩
            then (1 : F) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero m
          · intro r
            have hnot : ¬ (i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧
                           k' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ i' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩) :=
              fun ⟨h1, h2, h3, h4⟩ => hcond ⟨h2.trans h3.symm, h1.trans h4.symm⟩
            simp only [hnot, ↓reduceIte]
        have hf0 : finSum (c * a) (fun idx =>
            if ¬ ((finToProd c a idx).1.val = (finToProd c a idx).2.val ∧ (finToProd c a idx).1.val < m) then
              (if (ModeIdx.plus i : ModeIdx a b) = ModeIdx.plus (finToProd c a idx).2 then (1 : F) else 0) *
              (if (ModeIdx.minus k : ModeIdx b c) = ModeIdx.minus (finToProd c a idx).1 then 1 else 0) *
              (if (ModeIdx.old k' i' : ModeIdx c a) = ModeIdx.old (finToProd c a idx).1 (finToProd c a idx).2 then 1 else 0)
            else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (c * a)
          · intro idx
            by_cases h1 : (ModeIdx.old k' i' : ModeIdx c a) = ModeIdx.old (finToProd c a idx).1 (finToProd c a idx).2
            · cases h1
              by_cases h2 : i = (finToProd c a idx).2
              · have h3 : k ≠ (finToProd c a idx).1 := fun h => hcond ⟨h, h2⟩
                simp [h3, Field.mul_zero, Field.zero_mul]
              · simp [h2, Field.zero_mul]
            · simp [h1, Field.mul_zero]
        rw [hd0, hf0, Field.add_zero]
    · -- Edge A: `.plus i, .corner, .minus i'`
      rename_i i i'
      by_cases hcond : i = i'
      · subst hcond
        simp only [and_self, ↓reduceIte]
        rw [hdiag_hit i hma]
        have hEA_eval : finSum a (fun u =>
            if m ≤ u.val then (if (ModeIdx.plus i : ModeIdx a b) = ModeIdx.plus u then (1 : F) else 0) *
              (if (ModeIdx.minus i : ModeIdx c a) = ModeIdx.minus u then 1 else 0) else 0) =
            if m ≤ i.val then 1 else 0 := by
          rw [finSum_congr (g := fun u : Fin a => if u = i then (if m ≤ u.val then (1 : F) else 0) else 0)]
          · exact finSum_ite_eq a i (fun u => if m ≤ u.val then (1 : F) else 0)
          · intro u
            by_cases hu : u = i
            · subst hu; simp [Field.one_mul]
            · have hne : i ≠ u := fun h => hu h.symm; simp [hu, hne, Field.zero_mul]
        rw [hEA_eval]
        by_cases him : i.val < m
        · have hnot : ¬ (m ≤ i.val) := by omega
          simp [him, hnot, Field.add_zero]
        · have hge : m ≤ i.val := by omega
          simp [him, hge, Field.zero_add]
      · simp only [hcond, ↓reduceIte]
        have hd0 : finSum m (fun r : Fin m =>
            if i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ i' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩
            then (1 : F) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero m
          · intro r
            have hnot : ¬ (i = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩ ∧ i' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hma⟩) :=
              fun ⟨h1, h2⟩ => hcond (h1.trans h2.symm)
            simp only [hnot, ↓reduceIte]
        have he0 : finSum a (fun u =>
            if m ≤ u.val then (if (ModeIdx.plus i : ModeIdx a b) = ModeIdx.plus u then (1 : F) else 0) *
              (if (ModeIdx.minus i' : ModeIdx c a) = ModeIdx.minus u then 1 else 0) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero a
          · intro u
            by_cases hu : i = u
            · subst hu
              have hcond' : i' ≠ i := fun h => hcond h.symm
              simp [hcond', Field.mul_zero]
            · simp [hu, Field.zero_mul]
        rw [hd0, he0, Field.add_zero]
    · -- Face B: `.minus j, .old j' k, .plus k'`
      rename_i j j' k k'
      by_cases hcond : j = j' ∧ k = k'
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hFB_eval : finSum (b * c) (fun idx =>
            if ¬ ((finToProd b c idx).1.val = (finToProd b c idx).2.val ∧ (finToProd b c idx).1.val < m) then
              (if (ModeIdx.minus j : ModeIdx a b) = ModeIdx.minus (finToProd b c idx).1 then (1 : F) else 0) *
              (if (ModeIdx.old j k : ModeIdx b c) = ModeIdx.old (finToProd b c idx).1 (finToProd b c idx).2 then 1 else 0) *
              (if (ModeIdx.plus k : ModeIdx c a) = ModeIdx.plus (finToProd b c idx).2 then 1 else 0)
            else 0) = if ¬ (j.val = k.val ∧ j.val < m) then 1 else 0 := by
          rw [finSum_congr (g := fun idx =>
                if (finToProd b c idx).1 = j ∧ (finToProd b c idx).2 = k
                then (if ¬ (j.val = k.val ∧ j.val < m) then (1 : F) else 0) else 0)]
          · exact hgrid j k (if ¬ (j.val = k.val ∧ j.val < m) then (1 : F) else 0)
          · intro idx
            by_cases h1 : (finToProd b c idx).1 = j ∧ (finToProd b c idx).2 = k
            · rcases h1 with ⟨h1, h2⟩; rw [h1, h2]; simp [Field.one_mul]
            · have hne : (ModeIdx.old j k : ModeIdx b c) ≠ ModeIdx.old (finToProd b c idx).1 (finToProd b c idx).2 := fun he =>
                h1 (by cases he; exact ⟨rfl, rfl⟩)
              simp [h1, hne, Field.mul_zero, Field.zero_mul]
        rw [hFB_eval]
        by_cases hjk : j.val = k.val ∧ j.val < m
        · have hnot : ¬ ¬ (j.val = k.val ∧ j.val < m) := fun hn => hn hjk
          simp only [hnot, ↓reduceIte, Field.add_zero]
          rcases hjk with ⟨hjke, hjm⟩
          rw [finSum_congr (g := fun r : Fin m => if j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ then (1 : F) else 0)]
          · rw [hdiag_hit j hmb]; simp only [hjm, ↓reduceIte]
          · intro r
            exact ite_congr (propext ⟨
              fun h => h.1,
              fun h => ⟨h, h, Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩⟩) (fun _ => rfl) (fun _ => rfl)
        · simp only [hjk, not_false_eq_true, ↓reduceIte]
          have hd0 : finSum m (fun r : Fin m =>
              if j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
                 k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩
              then (1 : F) else 0) = 0 := by
            rw [finSum_congr (g := fun _ => (0 : F))]
            · exact finSum_const_zero m
            · intro r
              have hnot : ¬ (j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
                             k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩) := by
                intro ⟨h1, _, h3⟩
                have hv1 := congrArg Fin.val h1; have hv3 := congrArg Fin.val h3; dsimp at hv1 hv3
                exact hjk ⟨by omega, by rw [hv1]; exact r.isLt⟩
              simp only [hnot, ↓reduceIte]
          rw [hd0, Field.zero_add]
      · simp only [hcond, ↓reduceIte]
        have hd0 : finSum m (fun r : Fin m =>
            if j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ j' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
               k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ k' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩
            then (1 : F) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero m
          · intro r
            have hnot : ¬ (j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ j' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧
                           k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ k' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩) :=
              fun ⟨h1, h2, h3, h4⟩ => hcond ⟨h1.trans h2.symm, h3.trans h4.symm⟩
            simp only [hnot, ↓reduceIte]
        have hf0 : finSum (b * c) (fun idx =>
            if ¬ ((finToProd b c idx).1.val = (finToProd b c idx).2.val ∧ (finToProd b c idx).1.val < m) then
              (if (ModeIdx.minus j : ModeIdx a b) = ModeIdx.minus (finToProd b c idx).1 then (1 : F) else 0) *
              (if (ModeIdx.old j' k : ModeIdx b c) = ModeIdx.old (finToProd b c idx).1 (finToProd b c idx).2 then 1 else 0) *
              (if (ModeIdx.plus k' : ModeIdx c a) = ModeIdx.plus (finToProd b c idx).2 then 1 else 0)
            else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (b * c)
          · intro idx
            by_cases h1 : (ModeIdx.old j' k : ModeIdx b c) = ModeIdx.old (finToProd b c idx).1 (finToProd b c idx).2
            · cases h1
              by_cases h2 : j = (finToProd b c idx).1
              · have h3 : k' ≠ (finToProd b c idx).2 := fun h => hcond ⟨h2, h.symm⟩
                simp [h3, Field.mul_zero]
              · simp [h2, Field.zero_mul]
            · simp [h1, Field.mul_zero, Field.zero_mul]
        rw [hd0, hf0, Field.add_zero]
    · -- Edge B: `.minus j, .plus j', .corner`
      rename_i j j'
      by_cases hcond : j = j'
      · subst hcond
        simp only [and_self, ↓reduceIte]
        rw [hdiag_hit j hmb]
        have hEB_eval : finSum b (fun u =>
            if m ≤ u.val then (if (ModeIdx.minus j : ModeIdx a b) = ModeIdx.minus u then (1 : F) else 0) *
              (if (ModeIdx.plus j : ModeIdx b c) = ModeIdx.plus u then 1 else 0) else 0) =
            if m ≤ j.val then 1 else 0 := by
          rw [finSum_congr (g := fun u : Fin b => if u = j then (if m ≤ u.val then (1 : F) else 0) else 0)]
          · exact finSum_ite_eq b j (fun u => if m ≤ u.val then (1 : F) else 0)
          · intro u
            by_cases hu : u = j
            · subst hu; simp [Field.one_mul]
            · have hne : j ≠ u := fun h => hu h.symm; simp [hu, hne, Field.zero_mul]
        rw [hEB_eval]
        by_cases hjm : j.val < m
        · have hnot : ¬ (m ≤ j.val) := by omega
          simp [hjm, hnot, Field.add_zero]
        · have hge : m ≤ j.val := by omega
          simp [hjm, hge, Field.zero_add]
      · simp only [hcond, ↓reduceIte]
        have hd0 : finSum m (fun r : Fin m =>
            if j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ j' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩
            then (1 : F) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero m
          · intro r
            have hnot : ¬ (j = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩ ∧ j' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmb⟩) :=
              fun ⟨h1, h2⟩ => hcond (h1.trans h2.symm)
            simp only [hnot, ↓reduceIte]
        have he0 : finSum b (fun u =>
            if m ≤ u.val then (if (ModeIdx.minus j : ModeIdx a b) = ModeIdx.minus u then (1 : F) else 0) *
              (if (ModeIdx.plus j' : ModeIdx b c) = ModeIdx.plus u then 1 else 0) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero b
          · intro u
            by_cases hu : j = u
            · subst hu
              have hcond' : j' ≠ j := fun h => hcond h.symm
              simp [hcond', Field.mul_zero]
            · simp [hu, Field.zero_mul]
        rw [hd0, he0, Field.add_zero]
    · -- Edge C: `.corner, .minus k, .plus k'`
      rename_i k k'
      by_cases hcond : k = k'
      · subst hcond
        simp only [and_self, ↓reduceIte]
        rw [hdiag_hit k hmc]
        have hEC_eval : finSum c (fun u =>
            if m ≤ u.val then (if (ModeIdx.minus k : ModeIdx b c) = ModeIdx.minus u then (1 : F) else 0) *
              (if (ModeIdx.plus k : ModeIdx c a) = ModeIdx.plus u then 1 else 0) else 0) =
            if m ≤ k.val then 1 else 0 := by
          rw [finSum_congr (g := fun u : Fin c => if u = k then (if m ≤ u.val then (1 : F) else 0) else 0)]
          · exact finSum_ite_eq c k (fun u => if m ≤ u.val then (1 : F) else 0)
          · intro u
            by_cases hu : u = k
            · subst hu; simp [Field.one_mul]
            · have hne : k ≠ u := fun h => hu h.symm; simp [hu, hne, Field.zero_mul]
        rw [hEC_eval]
        by_cases hkm : k.val < m
        · have hnot : ¬ (m ≤ k.val) := by omega
          simp [hkm, hnot, Field.add_zero]
        · have hge : m ≤ k.val := by omega
          simp [hkm, hge, Field.zero_add]
      · simp only [hcond, ↓reduceIte]
        have hd0 : finSum m (fun r : Fin m =>
            if k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ k' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩
            then (1 : F) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero m
          · intro r
            have hnot : ¬ (k = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩ ∧ k' = ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmc⟩) :=
              fun ⟨h1, h2⟩ => hcond (h1.trans h2.symm)
            simp only [hnot, ↓reduceIte]
        have he0 : finSum c (fun u =>
            if m ≤ u.val then (if (ModeIdx.minus k : ModeIdx b c) = ModeIdx.minus u then (1 : F) else 0) *
              (if (ModeIdx.plus k' : ModeIdx c a) = ModeIdx.plus u then 1 else 0) else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero c
          · intro u
            by_cases hu : k = u
            · subst hu
              have hcond' : k' ≠ k := fun h => hcond h.symm
              simp [hcond', Field.mul_zero]
            · simp [hu, Field.zero_mul]
        rw [hd0, he0, Field.add_zero]
  rw [heq] at htot; exact htot

/-! ## Section 2: Universal Degree-1 `{-1, 0, 1}` Block `T^C(a', b'; 2)` (`a' + b' + max a' b' + 2`) -/

/-- General two-slice cross block `T^C(a', b'; 2)` embedded into `Sh_0(a, b, c)` via injective
index maps `fA : Fin a' → Fin a`, `fB : Fin b' → Fin b`, and two distinct `k0 ≠ k1 : Fin c`. -/
def tc2Block (a b c a' b' : Nat) (fA : Fin a' → Fin a) (fB : Fin b' → Fin b) (k0 k1 : Fin c) :
    Fin ((a + 1) * (b + 1)) → Fin ((b + 1) * (c + 1)) → Fin ((c + 1) * (a + 1)) → F :=
  fun x y z =>
    match finToMode a b x, finToMode b c y, finToMode c a z with
    | .minus j, .old j' k, .plus k' =>
      if (∃ u : Fin b', fB u = j) ∧ j = j' ∧ ((k = k0 ∧ k' = k0) ∨ (k = k1 ∧ k' = k1)) then 1 else 0
    | .plus i, .minus k, .old k' i' =>
      if (∃ u : Fin a', fA u = i) ∧ i = i' ∧ ((k = k0 ∧ k' = k0) ∨ (k = k1 ∧ k' = k1)) then 1 else 0
    | .corner, .minus k, .plus k' =>
      if (k = k0 ∧ k' = k0) ∨ (k = k1 ∧ k' = k1) then 1 else 0
    | _, _, _ => 0

/-- Helper: sum of `Fin n` indicator over an injective map `f : Fin n → Fin M`. -/
private theorem finSum_inj_indicator {n M : Nat} (f : Fin n → Fin M)
    (hf : ∀ u v, f u = f v → u = v) (j : Fin M) (val : F) :
    finSum n (fun u => if j = f u then val else 0) =
    if (∃ u : Fin n, f u = j) then val else 0 := by
  by_cases h : ∃ u : Fin n, f u = j
  · rcases h with ⟨u0, hu0⟩
    simp only [show ∃ u : Fin n, f u = j from ⟨u0, hu0⟩, ↓reduceIte]
    rw [finSum_congr (fun u => ite_congr (propext ⟨
      fun heq => hf u u0 (heq.symm.trans hu0.symm),
      fun heq => by subst heq; exact hu0.symm⟩) (fun _ => rfl) (fun _ => rfl))]
    exact finSum_ite_eq n u0 (fun _ => val)
  · simp only [h, ↓reduceIte]
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero n
    · intro u
      have hne : j ≠ f u := fun he => h ⟨u, he.symm⟩
      simp [hne]

/-- **Main Theorem 2B (`tc2Block_border_rank_le`):**
For ALL `a, b, c, a', b'`, ANY injective `fA : Fin a' → Fin a`, `fB : Fin b' → Fin b`, ANY `k0 ≠ k1 : Fin c`,
and EVERY field `F` (including `GF2`), `tc2Block` admits an exact `{-1, 0, 1}` degree-1 `Z[t]`
degeneration of border rank `a' + b' + max a' b' + 2`! -/
theorem tc2Block_border_rank_le (a b c a' b' : Nat)
    (fA : Fin a' → Fin a) (fB : Fin b' → Fin b)
    (hfA : ∀ u v, fA u = fA v → u = v) (hfB : ∀ u v, fB u = fB v → u = v)
    (k0 k1 : Fin c) (hne : k0 ≠ k1) :
    HasBorderRankGen (tc2Block (F := F) a b c a' b' fA fB k0 k1) (a' + b' + max a' b' + 2) := by
  let m := max a' b'
  let R := a' + b' + m + 2
  -- Partition `Fin R` into:
  --   [0, b'): Type 1 (`j : Fin b'`)
  --   [b', b' + a'): Type 2 (`i : Fin a'`)
  --   [b' + a', b' + a' + m): Type 3 (`s : Fin m`)
  --   b' + a' + m: Cancel 1
  --   b' + a' + m + 1: Cancel 2
  let aF : Fin R → Fin ((a + 1) * (b + 1)) → FPS F := fun idx x d =>
    if h1 : idx.val < b' then
      match finToMode a b x, d with
      | .minus j, 0 => if j = fB ⟨idx.val, h1⟩ then 1 else 0
      | _, _ => 0
    else if h2 : idx.val < b' + a' then
      match finToMode a b x, d with
      | .plus i, 0 => if i = fA ⟨idx.val - b', by omega⟩ then 1 else 0
      | _, _ => 0
    else if h3 : idx.val < b' + a' + m then
      let sv := idx.val - (b' + a')
      match finToMode a b x, d with
      | .minus j, 0 => if hs : sv < b' then (if j = fB ⟨sv, hs⟩ then 1 else 0) else 0
      | .plus i,  0 => if hs : sv < a' then (if i = fA ⟨sv, hs⟩ then 1 else 0) else 0
      | _, _ => 0
    else if idx.val = b' + a' + m then
      match finToMode a b x, d with
      | .minus j, 0 => if (∃ u : Fin b', fB u = j) then -1 else 0
      | .corner,  1 => -1
      | _, _ => 0
    else
      match finToMode a b x, d with
      | .plus i, 0 => if (∃ u : Fin a', fA u = i) then -1 else 0
      | .corner, 1 => 1
      | _, _ => 0
  let bF : Fin R → Fin ((b + 1) * (c + 1)) → FPS F := fun idx y d =>
    if h1 : idx.val < b' then
      match finToMode b c y, d with
      | .minus k,  0 => if k = k0 then 1 else 0
      | .old j k,  1 => if j = fB ⟨idx.val, h1⟩ ∧ k = k0 then -1 else 0
      | _, _ => 0
    else if h2 : idx.val < b' + a' then
      let iv := idx.val - b'
      match finToMode b c y, d with
      | .minus k, 0 => if k = k1 then 1 else 0
      | .old j k, 1 => if hi : iv < b' then (if j = fB ⟨iv, hi⟩ ∧ k = k1 then -1 else 0) else 0
      | _, _ => 0
    else if h3 : idx.val < b' + a' + m then
      let sv := idx.val - (b' + a')
      match finToMode b c y, d with
      | .minus k, 0 => if k = k0 then 1 else 0
      | .old j k, 1 => if hs : sv < b' then (if j = fB ⟨sv, hs⟩ ∧ k = k1 then 1 else 0) else 0
      | _, _ => 0
    else if idx.val = b' + a' + m then
      match finToMode b c y, d with
      | .minus k, 0 => if k = k0 then 1 else 0
      | _, _ => 0
    else
      match finToMode b c y, d with
      | .minus k, 0 => (if k = k0 then 1 else 0) + (if k = k1 then 1 else 0)
      | _, _ => 0
  let cF : Fin R → Fin ((c + 1) * (a + 1)) → FPS F := fun idx z d =>
    if h1 : idx.val < b' then
      match finToMode c a z, d with
      | .plus k,  0 => if k = k0 then -1 else 0
      | .old k i, 1 => if hj : idx.val < a' then (if k = k0 ∧ i = fA ⟨idx.val, hj⟩ then -1 else 0) else 0
      | _, _ => 0
    else if h2 : idx.val < b' + a' then
      let iv := idx.val - b'
      match finToMode c a z, d with
      | .plus k,  0 => if k = k1 then 1 else 0
      | .old k i, 1 => if k = k1 ∧ i = fA ⟨iv, by omega⟩ then 1 else 0
      | _, _ => 0
    else if h3 : idx.val < b' + a' + m then
      let sv := idx.val - (b' + a')
      match finToMode c a z, d with
      | .plus k,  0 => if k = k1 then 1 else 0
      | .old k i, 1 => if hs : sv < a' then (if k = k0 ∧ i = fA ⟨sv, hs⟩ then 1 else 0) else 0
      | _, _ => 0
    else if idx.val = b' + a' + m then
      match finToMode c a z, d with
      | .plus k, 0 => (if k = k1 then 1 else 0) + (if k = k0 then -1 else 0)
      | _, _ => 0
    else
      match finToMode c a z, d with
      | .plus k, 0 => if k = k1 then 1 else 0
      | _, _ => 0
  -- Helper: split `finSum R` into the 5 disjoint ranges!
  have hsplit5 : ∀ (g : Fin R → F),
      finSum R g =
      finSum b' (fun u => g ⟨u.val, by have := u.isLt; omega⟩) +
      finSum a' (fun u => g ⟨b' + u.val, by have := u.isLt; omega⟩) +
      finSum m  (fun s => g ⟨b' + a' + s.val, by have := s.isLt; omega⟩) +
      g ⟨b' + a' + m, by omega⟩ +
      g ⟨b' + a' + m + 1, by omega⟩ := by
    intro g
    have hR_eq : R = (b' + a' + m) + 1 + 1 := by dsimp only [R]; omega
    have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (fn : Nat → F),
        finSum n1 (fun i => fn i.val) = finSum n2 (fun i => fn i.val) := by
      intro n1 n2 he fn; subst he; rfl
    let gN : Nat → F := fun k => if hk : k < R then g ⟨k, hk⟩ else 0
    have hg_at : ∀ (k : Nat) (hk : k < R), gN k = g ⟨k, hk⟩ := fun k hk => by
      dsimp only [gN]; simp only [hk, ↓reduceDIte]
    have h1 : finSum R g = finSum R (fun i => gN i.val) :=
      finSum_congr fun i => (hg_at i.val i.isLt).symm
    rw [h1, hcast _ _ hR_eq gN, finSum_succ, finSum_succ, finSum_add_split (b' + a') m, finSum_add_split b' a']
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · apply finSum_congr; intro u; simp only [Fin.val_castSucc]
            exact hg_at u.val (by have := u.isLt; omega)
          · apply finSum_congr; intro u; simp only [Fin.val_castSucc]
            exact hg_at (b' + u.val) (by have := u.isLt; omega)
        · apply finSum_congr; intro s; simp only [Fin.val_castSucc]
          exact hg_at (b' + a' + s.val) (by have := s.isLt; omega)
      · simp only [Fin.val_castSucc]
        exact hg_at (b' + a' + m) (by omega)
    · exact hg_at (b' + a' + m + 1) (by omega)
  -- Helper: prefix sum over `Fin M` masked to `u.val < K` equals `finSum K` when `K ≤ M`!
  have hprefix : ∀ (K M : Nat) (hKM : K ≤ M) (g : Fin K → F),
      finSum M (fun s => if hs : s.val < K then g ⟨s.val, hs⟩ else 0) = finSum K g := by
    intro K M hKM g
    have hMeq : M = K + (M - K) := by omega
    have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (fn : Nat → F),
        finSum n1 (fun i => fn i.val) = finSum n2 (fun i => fn i.val) := by
      intro n1 n2 he fn; subst he; rfl
    let gN : Nat → F := fun n => if hn : n < K then g ⟨n, hn⟩ else 0
    have h1 : finSum M (fun s => if hs : s.val < K then g ⟨s.val, hs⟩ else 0) =
              finSum M (fun s => gN s.val) := rfl
    rw [h1, hcast _ _ hMeq gN, finSum_add_split K (M - K)]
    have htail : finSum (M - K) (fun j => gN (K + j.val)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero (M - K)
      · intro j; dsimp only [gN]; have hnot : ¬ (K + j.val < K) := by omega
        simp only [hnot, ↓reduceDIte]
    rw [htail, Field.add_zero]
    apply finSum_congr; intro u; dsimp only [gN]; simp only [u.isLt, ↓reduceDIte]
  have hma' : a' ≤ m := Nat.le_max_left a' b'
  have hmb' : b' ≤ m := Nat.le_max_right a' b'
  have hmin_eq : ∀ (g : Nat → F),
      finSum b' (fun u => if hu : u.val < a' then g u.val else 0) =
      finSum a' (fun u => if hu : u.val < b' then g u.val else 0) := by
    intro g
    by_cases hab : a' ≤ b'
    · rw [hprefix a' b' hab (fun u => g u.val)]
      apply finSum_congr; intro u; have hlt : u.val < b' := Nat.lt_of_lt_of_le u.isLt hab; simp [hlt]
    · have hba : b' ≤ a' := by omega
      rw [hprefix b' a' hba (fun u => g u.val)]
      apply finSum_congr; intro u; have hlt : u.val < a' := Nat.lt_of_lt_of_le u.isLt hba; simp [hlt]
  -- Helper: split a sum over `Fin m` of `if s < b' ∧ s < a'`
  have hmin_m : ∀ (g : Nat → F),
      finSum m (fun s => if hs1 : s.val < b' then (if hs2 : s.val < a' then g s.val else 0) else 0) =
      finSum b' (fun u => if hu : u.val < a' then g u.val else 0) := by
    intro g
    rw [hprefix b' m hmb' (fun u => if hu : u.val < a' then g u.val else 0)]
  refine ⟨1, aF, bF, cF, ?_, ?_⟩
  · -- Degree `0` vanishes identically!
    intro x y z d hd
    have hd0 : d = 0 := by omega
    subst hd0
    unfold fpsTensorEvalGen
    rw [hsplit5]
    simp only [fpsMul3_at_0]
    -- Simplify the 5 index guards cleanly!
    have hg1 : ∀ u : Fin b', u.val < b' := fun u => u.isLt
    have hg2a : ∀ u : Fin a', ¬ (b' + u.val < b') := fun u => by omega
    have hg2b : ∀ u : Fin a', b' + u.val < b' + a' := fun u => by have := u.isLt; omega
    have hg3a : ∀ s : Fin m, ¬ (b' + a' + s.val < b') := fun s => by omega
    have hg3b : ∀ s : Fin m, ¬ (b' + a' + s.val < b' + a') := fun s => by omega
    have hg3c : ∀ s : Fin m, b' + a' + s.val < b' + a' + m := fun s => by have := s.isLt; omega
    have hg4a : ¬ (b' + a' + m < b') := by omega
    have hg4b : ¬ (b' + a' + m < b' + a') := by omega
    have hg4c : ¬ (b' + a' + m < b' + a' + m) := by omega
    have hg5a : ¬ (b' + a' + m + 1 < b') := by omega
    have hg5b : ¬ (b' + a' + m + 1 < b' + a') := by omega
    have hg5c : ¬ (b' + a' + m + 1 < b' + a' + m) := by omega
    have hg5d : b' + a' + m + 1 ≠ b' + a' + m := by omega
    dsimp only [aF, bF, cF]
    simp only [hg1, hg2a, hg2b, hg3a, hg3b, hg3c, hg4a, hg4b, hg4c, hg5a, hg5b, hg5c, hg5d,
               ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
    cases finToMode a b x <;> cases finToMode b c y <;> cases finToMode c a z
    all_goals
      simp only [Field.zero_mul, Field.mul_zero, finSum_const_zero, Field.add_zero, Field.zero_add]
    · -- `.plus i, .minus k, .plus k'`
      rename_i i k k'
      have hp3 : finSum m (fun s =>
          (if hs : s.val < a' then (if i = fA ⟨s.val, hs⟩ then (1 : F) else 0) else 0) *
          (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0)) =
          finSum a' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0)) := by
        rw [finSum_congr (g := fun s : Fin m => if hs : s.val < a' then
              (if i = fA ⟨s.val, hs⟩ then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)]
        · exact hprefix a' m hma' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0))
        · intro s; by_cases hs : s.val < a' <;> simp only [hs, ↓reduceDIte, Field.zero_mul]
      have hT2 : finSum a' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k1 then 1 else 0) * (if k' = k1 then 1 else 0)) =
                 if (∃ u : Fin a', fA u = i) then (if k = k1 then 1 else 0) * (if k' = k1 then 1 else 0) else 0 := by
        rw [finSum_congr (g := fun u : Fin a' => if i = fA u then (if k = k1 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)]
        · exact finSum_inj_indicator fA hfA i _
        · intro u; by_cases hi : i = fA u <;> simp only [hi, ↓reduceIte, Field.one_mul, Field.zero_mul]
      have hT3' : finSum a' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0)) =
                  if (∃ u : Fin a', fA u = i) then (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0) else 0 := by
        rw [finSum_congr (g := fun u : Fin a' => if i = fA u then (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)]
        · exact finSum_inj_indicator fA hfA i _
        · intro u; by_cases hi : i = fA u <;> simp only [hi, ↓reduceIte, Field.one_mul, Field.zero_mul]
      rw [hp3, hT2, hT3']
      have hne' : k1 ≠ k0 := fun h => hne h.symm
      by_cases hi : ∃ u : Fin a', fA u = i <;> by_cases hk0 : k = k0 <;> by_cases hk1 : k = k1 <;>
        by_cases hk'1 : k' = k1
      all_goals
        first
        | exact absurd (hk0.symm.trans hk1) hne
        | simp [hi, hk0, hk1, hk'1, hne, hne', Field.mul_one,
                Field.mul_zero, Field.add_zero, Field.zero_add,
                Field.add_neg_cancel]
    · -- `.minus j, .minus k, .plus k'`
      rename_i j k k'
      have hp3 : finSum m (fun s =>
          (if hs : s.val < b' then (if j = fB ⟨s.val, hs⟩ then (1 : F) else 0) else 0) *
          (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0)) =
          finSum b' (fun u => (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0)) := by
        rw [finSum_congr (g := fun s : Fin m => if hs : s.val < b' then
              (if j = fB ⟨s.val, hs⟩ then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)]
        · exact hprefix b' m hmb' (fun u => (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0))
        · intro s; by_cases hs : s.val < b' <;> simp only [hs, ↓reduceDIte, Field.zero_mul]
      have hT1 : finSum b' (fun u => (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 then -1 else 0)) =
                 if (∃ u : Fin b', fB u = j) then (if k = k0 then 1 else 0) * (if k' = k0 then -1 else 0) else 0 := by
        rw [finSum_congr (g := fun u : Fin b' => if j = fB u then (if k = k0 then 1 else 0) * (if k' = k0 then -1 else 0) else 0)]
        · exact finSum_inj_indicator fB hfB j _
        · intro u; by_cases hj : j = fB u <;> simp only [hj, ↓reduceIte, Field.one_mul, Field.zero_mul]
      have hT3' : finSum b' (fun u => (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0)) =
                  if (∃ u : Fin b', fB u = j) then (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0) else 0 := by
        rw [finSum_congr (g := fun u : Fin b' => if j = fB u then (if k = k0 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)]
        · exact finSum_inj_indicator fB hfB j _
        · intro u; by_cases hj : j = fB u <;> simp only [hj, ↓reduceIte, Field.one_mul, Field.zero_mul]
      rw [hp3, hT1, hT3']
      have hne' : k1 ≠ k0 := fun h => hne h.symm
      by_cases hj : ∃ u : Fin b', fB u = j <;> by_cases hk0 : k = k0 <;>
        by_cases hk'0 : k' = k0 <;> by_cases hk'1 : k' = k1
      all_goals
        first
        | exact absurd (hk'0.symm.trans hk'1) hne
        | simp [hj, hk0, hk'0, hk'1, hne, hne', Field.mul_one,
                Field.mul_neg, Field.neg_neg, Field.mul_zero, Field.neg_zero,
                Field.add_zero, Field.zero_add, Field.add_neg_cancel, Field.neg_add_cancel]
  · -- Degree `1` equals `tc2Block`!
    intro x y z
    unfold fpsTensorEvalGen tc2Block
    rw [hsplit5]
    simp only [fpsMul3_at_1]
    have hg1 : ∀ u : Fin b', u.val < b' := fun u => u.isLt
    have hg2a : ∀ u : Fin a', ¬ (b' + u.val < b') := fun u => by omega
    have hg2b : ∀ u : Fin a', b' + u.val < b' + a' := fun u => by have := u.isLt; omega
    have hg3a : ∀ s : Fin m, ¬ (b' + a' + s.val < b') := fun s => by omega
    have hg3b : ∀ s : Fin m, ¬ (b' + a' + s.val < b' + a') := fun s => by omega
    have hg3c : ∀ s : Fin m, b' + a' + s.val < b' + a' + m := fun s => by have := s.isLt; omega
    have hg4a : ¬ (b' + a' + m < b') := by omega
    have hg4b : ¬ (b' + a' + m < b' + a') := by omega
    have hg4c : ¬ (b' + a' + m < b' + a' + m) := by omega
    have hg5a : ¬ (b' + a' + m + 1 < b') := by omega
    have hg5b : ¬ (b' + a' + m + 1 < b' + a') := by omega
    have hg5c : ¬ (b' + a' + m + 1 < b' + a' + m) := by omega
    have hg5d : b' + a' + m + 1 ≠ b' + a' + m := by omega
    dsimp only [aF, bF, cF]
    simp only [hg1, hg2a, hg2b, hg3a, hg3b, hg3c, hg4a, hg4b, hg4c, hg5a, hg5b, hg5c, hg5d,
               ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left]
    cases finToMode a b x <;> cases finToMode b c y <;> cases finToMode c a z
    all_goals
      simp only [Field.zero_mul, Field.mul_zero, finSum_const_zero, Field.add_zero, Field.zero_add]
    · -- `.plus i, .old j k, .plus k'` -> CROSS TERM MUST CANCEL TO ZERO!
      rename_i i j k k'
      have hT2 : finSum a' (fun u =>
          (if i = fA u then (1 : F) else 0) *
          (if hu : u.val < b' then (if j = fB ⟨u.val, hu⟩ ∧ k = k1 then -1 else 0) else 0) *
          (if k' = k1 then 1 else 0)) =
          finSum a' (fun u => if hu : u.val < b' then
            -((if i = fA u then (1 : F) else 0) * (if j = fB ⟨u.val, hu⟩ ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0)) else 0) := by
        apply finSum_congr; intro u
        by_cases hu : u.val < b'
        · simp only [hu, ↓reduceDIte]
          by_cases h1 : i = fA u <;> by_cases h2 : j = fB ⟨u.val, hu⟩ ∧ k = k1 <;> by_cases h3 : k' = k1 <;>
            simp [h1, h2, h3, Field.one_mul, Field.neg_mul, Field.mul_neg, Field.zero_mul, Field.mul_zero, Field.neg_zero]
        · simp [hu, Field.mul_zero, Field.zero_mul]
      have hT3 : finSum m (fun s =>
          (if hs1 : s.val < a' then (if i = fA ⟨s.val, hs1⟩ then (1 : F) else 0) else 0) *
          (if hs2 : s.val < b' then (if j = fB ⟨s.val, hs2⟩ ∧ k = k1 then 1 else 0) else 0) *
          (if k' = k1 then 1 else 0)) =
          finSum a' (fun u => if hu : u.val < b' then
            (if i = fA u then (1 : F) else 0) * (if j = fB ⟨u.val, hu⟩ ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0) else 0) := by
        rw [finSum_congr (g := fun s : Fin m => if hs1 : s.val < a' then
              if hs2 : s.val < b' then
                (if i = fA ⟨s.val, hs1⟩ then (1 : F) else 0) * (if j = fB ⟨s.val, hs2⟩ ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0)
              else 0 else 0)]
        · exact hprefix a' m hma' (fun u => if hu : u.val < b' then
            (if i = fA u then (1 : F) else 0) * (if j = fB ⟨u.val, hu⟩ ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)
        · intro s; by_cases hs1 : s.val < a'
          · simp only [hs1, ↓reduceDIte]
            by_cases hs2 : s.val < b' <;> simp only [hs2, ↓reduceDIte, Field.mul_zero, Field.zero_mul]
          · simp only [hs1, ↓reduceDIte, Field.zero_mul]
      rw [hT2, hT3, ← finSum_add]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero a'
      · intro u; by_cases hu : u.val < b' <;> simp [hu, Field.neg_add_cancel, Field.add_zero]
    · -- `.plus i, .minus k, .old k' i'` -> TARGET FACE C!
      rename_i i k k' i'
      have hp3 : finSum m (fun s =>
          (if hs1 : s.val < a' then (if i = fA ⟨s.val, hs1⟩ then (1 : F) else 0) else 0) *
          (if k = k0 then 1 else 0) *
          (if hs2 : s.val < a' then (if k' = k0 ∧ i' = fA ⟨s.val, hs2⟩ then 1 else 0) else 0)) =
          finSum a' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i' = fA u then 1 else 0)) := by
        rw [finSum_congr (g := fun s : Fin m => if hs : s.val < a' then
              (if i = fA ⟨s.val, hs⟩ then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i' = fA ⟨s.val, hs⟩ then 1 else 0) else 0)]
        · exact hprefix a' m hma' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i' = fA u then 1 else 0))
        · intro s; by_cases hs : s.val < a' <;> simp only [hs, ↓reduceDIte, Field.zero_mul]
      rw [hp3]
      have h1 : finSum a' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k1 then 1 else 0) * (if k' = k1 ∧ i' = fA u then 1 else 0)) =
                if (∃ u : Fin a', fA u = i) ∧ i = i' ∧ k = k1 ∧ k' = k1 then 1 else 0 := by
        rw [finSum_congr (g := fun u : Fin a' => if i = fA u then (if i = i' ∧ k = k1 ∧ k' = k1 then (1 : F) else 0) else 0)]
        · rw [finSum_inj_indicator fA hfA i]
          by_cases hex : ∃ u : Fin a', fA u = i <;> by_cases hii' : i = i' <;> by_cases hk : k = k1 <;> by_cases hk' : k' = k1 <;>
            simp [hex, hii', hk, hk']
        · intro u
          by_cases hu : i = fA u
          · subst hu
            by_cases hk : k = k1 <;> by_cases hk' : k' = k1 <;> by_cases hi' : fA u = i'
            · subst hi'; simp [hk, hk', Field.one_mul]
            · have hi'' : i' ≠ fA u := fun h => hi' h.symm; simp [hk, hk', hi', hi'', Field.mul_zero]
            · simp [hk, hk', hi', Field.mul_zero]
            · simp [hk, hk', hi', Field.mul_zero]
            · simp [hk, hk', hi', Field.zero_mul, Field.mul_zero]
            · simp [hk, hk', hi', Field.zero_mul, Field.mul_zero]
            · simp [hk, hk', Field.mul_zero]
            · simp [hk, hk', Field.mul_zero]
          · simp only [hu, ↓reduceIte, Field.zero_mul]
      have h2 : finSum a' (fun u => (if i = fA u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i' = fA u then 1 else 0)) =
                if (∃ u : Fin a', fA u = i) ∧ i = i' ∧ k = k0 ∧ k' = k0 then 1 else 0 := by
        rw [finSum_congr (g := fun u : Fin a' => if i = fA u then (if i = i' ∧ k = k0 ∧ k' = k0 then (1 : F) else 0) else 0)]
        · rw [finSum_inj_indicator fA hfA i]
          by_cases hex : ∃ u : Fin a', fA u = i <;> by_cases hii' : i = i' <;> by_cases hk : k = k0 <;> by_cases hk' : k' = k0 <;>
            simp [hex, hii', hk, hk']
        · intro u
          by_cases hu : i = fA u
          · subst hu
            by_cases hk : k = k0 <;> by_cases hk' : k' = k0 <;> by_cases hi' : fA u = i'
            · subst hi'; simp [hk, hk', Field.one_mul]
            · have hi'' : i' ≠ fA u := fun h => hi' h.symm; simp [hk, hk', hi', hi'', Field.mul_zero]
            · simp [hk, hk', hi', Field.mul_zero]
            · simp [hk, hk', hi', Field.mul_zero]
            · simp [hk, hk', hi', Field.zero_mul, Field.mul_zero]
            · simp [hk, hk', hi', Field.zero_mul, Field.mul_zero]
            · simp [hk, hk', Field.mul_zero]
            · simp [hk, hk', Field.mul_zero]
          · simp only [hu, ↓reduceIte, Field.zero_mul]
      rw [h1, h2]
      have hne' : k1 ≠ k0 := fun h => hne h.symm
      by_cases hex : ∃ u : Fin a', fA u = i <;> by_cases hii' : i = i' <;>
        by_cases hk0 : k = k0 <;> by_cases hk1 : k = k1 <;> by_cases hk'0 : k' = k0 <;> by_cases hk'1 : k' = k1
      all_goals
        first
        | exact absurd (hk0.symm.trans hk1) hne
        | exact absurd (hk'0.symm.trans hk'1) hne
        | simp [hex, hii', hk0, hk1, hk'0, hk'1, hne, hne', Field.add_zero, Field.zero_add]
    · -- `.minus j, .old j' k, .plus k'` -> TARGET FACE B!
      rename_i j j' k k'
      have hp3 : finSum m (fun s =>
          (if hs1 : s.val < b' then (if j = fB ⟨s.val, hs1⟩ then (1 : F) else 0) else 0) *
          (if hs2 : s.val < b' then (if j' = fB ⟨s.val, hs2⟩ ∧ k = k1 then 1 else 0) else 0) *
          (if k' = k1 then 1 else 0)) =
          finSum b' (fun u => (if j = fB u then (1 : F) else 0) * (if j' = fB u ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0)) := by
        rw [finSum_congr (g := fun s : Fin m => if hs : s.val < b' then
              (if j = fB ⟨s.val, hs⟩ then (1 : F) else 0) * (if j' = fB ⟨s.val, hs⟩ ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0) else 0)]
        · exact hprefix b' m hmb' (fun u => (if j = fB u then (1 : F) else 0) * (if j' = fB u ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0))
        · intro s; by_cases hs : s.val < b' <;> simp only [hs, ↓reduceDIte, Field.zero_mul]
      rw [hp3]
      have h1 : finSum b' (fun u => (if j = fB u then (1 : F) else 0) * (if j' = fB u ∧ k = k0 then -1 else 0) * (if k' = k0 then -1 else 0)) =
                if (∃ u : Fin b', fB u = j) ∧ j = j' ∧ k = k0 ∧ k' = k0 then 1 else 0 := by
        rw [finSum_congr (g := fun u : Fin b' => if j = fB u then (if j = j' ∧ k = k0 ∧ k' = k0 then (1 : F) else 0) else 0)]
        · rw [finSum_inj_indicator fB hfB j]
          by_cases hex : ∃ u : Fin b', fB u = j <;> by_cases hjj' : j = j' <;> by_cases hk : k = k0 <;> by_cases hk' : k' = k0 <;>
            simp [hex, hjj', hk, hk']
        · intro u
          by_cases hu : j = fB u
          · subst hu
            by_cases hj' : fB u = j' <;> by_cases hk : k = k0 <;> by_cases hk' : k' = k0
            · subst hj'; simp [hk, hk', Field.one_mul, Field.neg_mul, Field.mul_neg, Field.neg_neg]
            · subst hj'; simp [hk, hk', Field.mul_zero]
            · subst hj'; simp [hk, hk', Field.mul_zero, Field.zero_mul]
            · subst hj'; simp [hk, hk', Field.mul_zero]
            · have hj'' : j' ≠ fB u := fun h => hj' h.symm; simp [hj', hj'', hk, hk', Field.mul_zero, Field.zero_mul]
            · have hj'' : j' ≠ fB u := fun h => hj' h.symm; simp [hj', hj'', hk, hk', Field.mul_zero]
            · simp [hj', hk, hk', Field.mul_zero, Field.zero_mul]
            · simp [hj', hk, hk', Field.mul_zero]
          · simp only [hu, ↓reduceIte, Field.zero_mul]
      have h2 : finSum b' (fun u => (if j = fB u then (1 : F) else 0) * (if j' = fB u ∧ k = k1 then 1 else 0) * (if k' = k1 then 1 else 0)) =
                if (∃ u : Fin b', fB u = j) ∧ j = j' ∧ k = k1 ∧ k' = k1 then 1 else 0 := by
        rw [finSum_congr (g := fun u : Fin b' => if j = fB u then (if j = j' ∧ k = k1 ∧ k' = k1 then (1 : F) else 0) else 0)]
        · rw [finSum_inj_indicator fB hfB j]
          by_cases hex : ∃ u : Fin b', fB u = j <;> by_cases hjj' : j = j' <;> by_cases hk : k = k1 <;> by_cases hk' : k' = k1 <;>
            simp [hex, hjj', hk, hk']
        · intro u
          by_cases hu : j = fB u
          · subst hu
            by_cases hj' : fB u = j' <;> by_cases hk : k = k1 <;> by_cases hk' : k' = k1
            · subst hj'; simp [hk, hk', Field.one_mul]
            · subst hj'; simp [hk, hk', Field.mul_zero]
            · subst hj'; simp [hk, hk', Field.mul_zero, Field.zero_mul]
            · subst hj'; simp [hk, hk', Field.mul_zero]
            · have hj'' : j' ≠ fB u := fun h => hj' h.symm; simp [hj', hj'', hk, hk', Field.mul_zero, Field.zero_mul]
            · have hj'' : j' ≠ fB u := fun h => hj' h.symm; simp [hj', hj'', hk, hk', Field.mul_zero]
            · simp [hj', hk, hk', Field.mul_zero, Field.zero_mul]
            · simp [hj', hk, hk', Field.mul_zero]
          · simp only [hu, ↓reduceIte, Field.zero_mul]
      rw [h1, h2]
      have hne' : k1 ≠ k0 := fun h => hne h.symm
      by_cases hex : ∃ u : Fin b', fB u = j <;> by_cases hjj' : j = j' <;>
        by_cases hk0 : k = k0 <;> by_cases hk1 : k = k1 <;> by_cases hk'0 : k' = k0 <;> by_cases hk'1 : k' = k1
      all_goals
        first
        | exact absurd (hk0.symm.trans hk1) hne
        | exact absurd (hk'0.symm.trans hk'1) hne
        | simp [hex, hjj', hk0, hk1, hk'0, hk'1, hne, hne', Field.add_zero, Field.zero_add]
    · -- `.minus j, .minus k, .old k' i` -> CROSS TERM MUST CANCEL TO ZERO!
      rename_i j k k' i
      have hT1 : finSum b' (fun u =>
          (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) *
          (if hu : u.val < a' then (if k' = k0 ∧ i = fA ⟨u.val, hu⟩ then -1 else 0) else 0)) =
          finSum b' (fun u => if hu : u.val < a' then
            -((if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i = fA ⟨u.val, hu⟩ then 1 else 0)) else 0) := by
        apply finSum_congr; intro u
        by_cases hu : u.val < a'
        · simp only [hu, ↓reduceDIte]
          by_cases h1 : j = fB u <;> by_cases h2 : k = k0 <;> by_cases h3 : k' = k0 ∧ i = fA ⟨u.val, hu⟩ <;>
            simp [h1, h2, h3, Field.one_mul, Field.mul_neg, Field.zero_mul, Field.mul_zero, Field.neg_zero]
        · simp [hu, Field.mul_zero]
      have hT3 : finSum m (fun s =>
          (if hs1 : s.val < b' then (if j = fB ⟨s.val, hs1⟩ then (1 : F) else 0) else 0) *
          (if k = k0 then 1 else 0) *
          (if hs2 : s.val < a' then (if k' = k0 ∧ i = fA ⟨s.val, hs2⟩ then 1 else 0) else 0)) =
          finSum b' (fun u => if hu : u.val < a' then
            (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i = fA ⟨u.val, hu⟩ then 1 else 0) else 0) := by
        rw [finSum_congr (g := fun s : Fin m => if hs1 : s.val < b' then
              if hs2 : s.val < a' then
                (if j = fB ⟨s.val, hs1⟩ then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i = fA ⟨s.val, hs2⟩ then 1 else 0)
              else 0 else 0)]
        · exact hprefix b' m hmb' (fun u => if hu : u.val < a' then
            (if j = fB u then (1 : F) else 0) * (if k = k0 then 1 else 0) * (if k' = k0 ∧ i = fA ⟨u.val, hu⟩ then 1 else 0) else 0)
        · intro s; by_cases hs1 : s.val < b'
          · simp only [hs1, ↓reduceDIte]
            by_cases hs2 : s.val < a' <;> simp only [hs2, ↓reduceDIte, Field.mul_zero]
          · simp only [hs1, ↓reduceDIte, Field.zero_mul]
      rw [hT1, hT3, ← finSum_add]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero b'
      · intro u; by_cases hu : u.val < a' <;> simp [hu, Field.neg_add_cancel, Field.add_zero]
    · -- `.corner, .minus k, .plus k'` -> TARGET EDGE C!
      rename_i k k'
      have hne' : k1 ≠ k0 := fun h => hne h.symm
      by_cases hk0 : k = k0 <;> by_cases hk1 : k = k1 <;> by_cases hk'0 : k' = k0 <;> by_cases hk'1 : k' = k1
      all_goals
        first
        | exact absurd (hk0.symm.trans hk1) hne
        | exact absurd (hk'0.symm.trans hk'1) hne
        | simp [hk0, hk1, hk'0, hk'1, hne, hne', Field.mul_one,
                Field.mul_neg, Field.neg_neg, Field.mul_zero,
                Field.neg_zero, Field.add_zero, Field.zero_add, Field.neg_add_cancel]

/-! ## Section 3: Exact 6-Quadrant Degree-1 Partition of `Sh_0(4q, 4q, 4q)` (`(9/4) n^2 + 3n`) -/

/-- Low-half injection `Fin (2*q) → Fin (4*q)` (`u ↦ u`). -/
private def loHalf (q : Nat) (u : Fin (2 * q)) : Fin (4 * q) := ⟨u.val, by have := u.isLt; omega⟩

/-- High-half injection `Fin (2*q) → Fin (4*q)` (`u ↦ 2*q + u`). -/
private def hiHalf (q : Nat) (u : Fin (2 * q)) : Fin (4 * q) := ⟨2 * q + u.val, by have := u.isLt; omega⟩

private theorem loHalf_inj (q : Nat) (u v : Fin (2 * q)) (h : loHalf q u = loHalf q v) : u = v :=
  Fin.ext (by have := congrArg Fin.val h; exact this)

private theorem hiHalf_inj (q : Nat) (u v : Fin (2 * q)) (h : hiHalf q u = hiHalf q v) : u = v :=
  Fin.ext (by have := congrArg Fin.val h; dsimp [hiHalf] at this; omega)

/-- Sum of `q` disjoint `tc2Block` copies over pairs `(2t, 2t + 1)` in `loHalf q` (`cost = q * (6q + 2)`). -/
private def tc2HalfSum (q : Nat) (fA fB : Fin (2 * q) → Fin (4 * q)) (isHi : Bool) :
    Fin ((4 * q + 1) * (4 * q + 1)) → Fin ((4 * q + 1) * (4 * q + 1)) → Fin ((4 * q + 1) * (4 * q + 1)) → F :=
  fun x y z =>
    finSum q (fun t =>
      let k0 : Fin (4 * q) := if isHi then ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩ else ⟨2 * t.val, by have := t.isLt; omega⟩
      let k1 : Fin (4 * q) := if isHi then ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩ else ⟨2 * t.val + 1, by have := t.isLt; omega⟩
      tc2Block (F := F) (4 * q) (4 * q) (4 * q) (2 * q) (2 * q) fA fB k0 k1 x y z)

private theorem tc2HalfSum_border_rank_le (q : Nat) (fA fB : Fin (2 * q) → Fin (4 * q))
    (hfA : ∀ u v, fA u = fA v → u = v) (hfB : ∀ u v, fB u = fB v → u = v) (isHi : Bool) :
    HasBorderRankGen (tc2HalfSum (F := F) q fA fB isHi) (q * (6 * q + 2)) := by
  have h := hasBorderRankGen_finSum q
    (fun t : Fin q =>
      let k0 : Fin (4 * q) := if isHi then ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩ else ⟨2 * t.val, by have := t.isLt; omega⟩
      let k1 : Fin (4 * q) := if isHi then ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩ else ⟨2 * t.val + 1, by have := t.isLt; omega⟩
      tc2Block (F := F) (4 * q) (4 * q) (4 * q) (2 * q) (2 * q) fA fB k0 k1)
    (fun _ => 2 * q + 2 * q + max (2 * q) (2 * q) + 2)
    (fun t => tc2Block_border_rank_le (4 * q) (4 * q) (4 * q) (2 * q) (2 * q) fA fB hfA hfB _ _
      (by cases isHi <;> (intro heq; have := congrArg Fin.val heq; dsimp at this; omega)))
  rw [finSumNat_const] at h
  have harith : q * (2 * q + 2 * q + max (2 * q) (2 * q) + 2) = q * (6 * q + 2) := by
    have : max (2 * q) (2 * q) = 2 * q := Nat.max_self (2 * q)
    rw [this]; congr 1; omega
  rw [harith] at h; exact h

/-- **Main Theorem 2C (`sh0_4q_degree1_bound`):**
For EVERY `q : Nat` (`n = 4 * q`) and EVERY field `F` (including `GF2`), `Sh_0(4q, 4q, 4q)` admits
an exact 6-block cyclic degree-1 `{-1, 0, 1}` border decomposition of rank `36 * q * q + 12 * q`
(`= (9/4) n^2 + 3n`, beating `3n^2 + 3n` by `(3/4) n^2` in pure degree `1`)! -/
theorem sh0_4q_degree1_bound (q : Nat) :
    HasBorderRankGen (shTensor (F := F) (4 * q) (4 * q) (4 * q) 0) (36 * q * q + 12 * q) := by
  let bCLo := tc2HalfSum (F := F) q (hiHalf q) (loHalf q) false
  let bCHi := tc2HalfSum (F := F) q (loHalf q) (hiHalf q) true
  let bALo := fun x y z => tc2HalfSum (F := F) q (hiHalf q) (loHalf q) false y z x
  let bAHi := fun x y z => tc2HalfSum (F := F) q (loHalf q) (hiHalf q) true  y z x
  let bBLo := fun x y z => tc2HalfSum (F := F) q (hiHalf q) (loHalf q) false z x y
  let bBHi := fun x y z => tc2HalfSum (F := F) q (loHalf q) (hiHalf q) true  z x y
  have hCLo : HasBorderRankGen bCLo (q * (6 * q + 2)) :=
    tc2HalfSum_border_rank_le q (hiHalf q) (loHalf q) (hiHalf_inj q) (loHalf_inj q) false
  have hCHi : HasBorderRankGen bCHi (q * (6 * q + 2)) :=
    tc2HalfSum_border_rank_le q (loHalf q) (hiHalf q) (loHalf_inj q) (hiHalf_inj q) true
  have hALo : HasBorderRankGen bALo (q * (6 * q + 2)) :=
    hasBorderRankGen_cycle_ABC (hasBorderRankGen_cycle_ABC hCLo)
  have hAHi : HasBorderRankGen bAHi (q * (6 * q + 2)) :=
    hasBorderRankGen_cycle_ABC (hasBorderRankGen_cycle_ABC hCHi)
  have hBLo : HasBorderRankGen bBLo (q * (6 * q + 2)) :=
    hasBorderRankGen_cycle_ABC hCLo
  have hBHi : HasBorderRankGen bBHi (q * (6 * q + 2)) :=
    hasBorderRankGen_cycle_ABC hCHi
  have hsum := hasBorderRankGen_add (hasBorderRankGen_add (hasBorderRankGen_add
    (hasBorderRankGen_add (hasBorderRankGen_add hCLo hCHi) hALo) hAHi) hBLo) hBHi
  have harith : q * (6 * q + 2) + q * (6 * q + 2) + q * (6 * q + 2) +
                q * (6 * q + 2) + q * (6 * q + 2) + q * (6 * q + 2) = 36 * q * q + 12 * q := by
    have h1 : q * (6 * q + 2) = 6 * (q * q) + 2 * q := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm q 6, Nat.mul_assoc, Nat.mul_comm q 2]
    have h2 : 36 * q * q = 36 * (q * q) := Nat.mul_assoc 36 q q
    omega
  rw [harith] at hsum
  -- Helper lemmas for low/high half membership & pair coverage!
  have hlo_iff : ∀ u : Fin (4 * q), (∃ v : Fin (2 * q), loHalf q v = u) ↔ u.val < 2 * q := fun u =>
    ⟨fun ⟨v, hv⟩ => by rw [← hv]; exact v.isLt, fun hu => ⟨⟨u.val, hu⟩, Fin.ext rfl⟩⟩
  have hhi_iff : ∀ u : Fin (4 * q), (∃ v : Fin (2 * q), hiHalf q v = u) ↔ 2 * q ≤ u.val := fun u =>
    ⟨fun ⟨v, hv⟩ => by rw [← hv]; dsimp [hiHalf]; omega,
     fun hu => ⟨⟨u.val - 2 * q, by have := u.isLt; omega⟩, Fin.ext (by dsimp [hiHalf]; omega)⟩⟩
  have hpair_lo : ∀ (k k' : Fin (4 * q)),
      finSum q (fun t : Fin q =>
        if (k = ⟨2 * t.val, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * t.val, by have := t.isLt; omega⟩) ∨
           (k = ⟨2 * t.val + 1, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * t.val + 1, by have := t.isLt; omega⟩)
        then (1 : F) else 0) = if k = k' ∧ k.val < 2 * q then 1 else 0 := by
    intro k k'
    by_cases hc : k = k' ∧ k.val < 2 * q
    · rcases hc with ⟨rfl, hk⟩
      simp only [and_self, hk, ↓reduceIte]
      let t0 : Fin q := ⟨k.val / 2, by omega⟩
      rw [finSum_congr (g := fun t : Fin q => if t = t0 then (1 : F) else 0)]
      · exact finSum_ite_eq q t0 (fun _ => (1 : F))
      · intro t
        exact ite_congr (propext ⟨
          fun h => by
            rcases h with h1 | h1
            · have hv := congrArg Fin.val h1; dsimp at hv; apply Fin.ext; dsimp [t0]; omega
            · have hv := congrArg Fin.val h1; dsimp at hv; apply Fin.ext; dsimp [t0]; omega,
          fun h => by
            rw [h]; dsimp [t0]
            by_cases hp : k.val % 2 = 0
            · left; exact Fin.ext (by dsimp; omega)
            · right; exact Fin.ext (by dsimp; omega)⟩) (fun _ => rfl) (fun _ => rfl)
    · simp only [hc, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero q
      · intro t
        have hnot : ¬ ((k = ⟨2 * t.val, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * t.val, by have := t.isLt; omega⟩) ∨
                       (k = ⟨2 * t.val + 1, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * t.val + 1, by have := t.isLt; omega⟩)) := by
          intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc ⟨h1.trans h2.symm, by rw [h1]; dsimp; have := t.isLt; omega⟩
          · exact hc ⟨h1.trans h2.symm, by rw [h1]; dsimp; have := t.isLt; omega⟩
        simp [hnot]
  have hpair_hi : ∀ (k k' : Fin (4 * q)),
      finSum q (fun t : Fin q =>
        if (k = ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩) ∨
           (k = ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩)
        then (1 : F) else 0) = if k = k' ∧ 2 * q ≤ k.val then 1 else 0 := by
    intro k k'
    by_cases hc : k = k' ∧ 2 * q ≤ k.val
    · rcases hc with ⟨rfl, hk⟩
      simp only [and_self, hk, ↓reduceIte]
      let t0 : Fin q := ⟨(k.val - 2 * q) / 2, by have := k.isLt; omega⟩
      rw [finSum_congr (g := fun t : Fin q => if t = t0 then (1 : F) else 0)]
      · exact finSum_ite_eq q t0 (fun _ => (1 : F))
      · intro t
        exact ite_congr (propext ⟨
          fun h => by
            rcases h with h1 | h1
            · have hv := congrArg Fin.val h1; dsimp at hv; apply Fin.ext; dsimp [t0]; omega
            · have hv := congrArg Fin.val h1; dsimp at hv; apply Fin.ext; dsimp [t0]; omega,
          fun h => by
            rw [h]; dsimp [t0]
            by_cases hp : (k.val - 2 * q) % 2 = 0
            · left; exact Fin.ext (by dsimp; omega)
            · right; exact Fin.ext (by dsimp; omega)⟩) (fun _ => rfl) (fun _ => rfl)
    · simp only [hc, ↓reduceIte]
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero q
      · intro t
        have hnot : ¬ ((k = ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩) ∨
                       (k = ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩ ∧ k' = ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩)) := by
          intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hc ⟨h1.trans h2.symm, by rw [h1]; dsimp; omega⟩
          · exact hc ⟨h1.trans h2.symm, by rw [h1]; dsimp; omega⟩
        simp [hnot]
  have hfactor_lo : ∀ (P : Prop) [Decidable P] (u v : Fin (4 * q)),
      finSum q (fun t : Fin q =>
        if P ∧ ((u = ⟨2 * t.val, by have := t.isLt; omega⟩ ∧ v = ⟨2 * t.val, by have := t.isLt; omega⟩) ∨
                (u = ⟨2 * t.val + 1, by have := t.isLt; omega⟩ ∧ v = ⟨2 * t.val + 1, by have := t.isLt; omega⟩))
        then (1 : F) else 0) =
      if P then (if u = v ∧ u.val < 2 * q then 1 else 0) else 0 := by
    intro P _ u v
    by_cases hP : P
    · simp only [hP, true_and, ↓reduceIte]; exact hpair_lo u v
    · simp only [hP, false_and, ↓reduceIte, finSum_const_zero]
  have hfactor_hi : ∀ (P : Prop) [Decidable P] (u v : Fin (4 * q)),
      finSum q (fun t : Fin q =>
        if P ∧ ((u = ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩ ∧ v = ⟨2 * q + 2 * t.val, by have := t.isLt; omega⟩) ∨
                (u = ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩ ∧ v = ⟨2 * q + 2 * t.val + 1, by have := t.isLt; omega⟩))
        then (1 : F) else 0) =
      if P then (if u = v ∧ 2 * q ≤ u.val then 1 else 0) else 0 := by
    intro P _ u v
    by_cases hP : P
    · simp only [hP, true_and, ↓reduceIte]; exact hpair_hi u v
    · simp only [hP, false_and, ↓reduceIte, finSum_const_zero]
  have heq : (fun x y z => bCLo x y z + bCHi x y z + bALo x y z + bAHi x y z + bBLo x y z + bBHi x y z) =
             shTensor (F := F) (4 * q) (4 * q) (4 * q) 0 := by
    funext x y z
    dsimp only [bCLo, bCHi, bALo, bAHi, bBLo, bBHi, tc2HalfSum]
    unfold tc2Block shTensor
    cases finToMode (4 * q) (4 * q) x <;> cases finToMode (4 * q) (4 * q) y <;> cases finToMode (4 * q) (4 * q) z
    all_goals
      simp only [shTensorMode, Bool.false_eq_true, ↓reduceIte, finSum_const_zero, Field.add_zero, Field.zero_add,
                 hlo_iff, hhi_iff]
    · -- Face A: `.old i j, .plus j', .minus i'` (covered by `bALo, bAHi, bBLo, bBHi`!)
      rename_i i j j' i'
      simp only [← and_assoc]
      rw [hfactor_lo (2 * q ≤ j'.val ∧ j' = j) i' i,
          hfactor_hi (j'.val < 2 * q ∧ j' = j) i' i,
          hfactor_lo (i'.val < 2 * q ∧ i' = i) j j',
          hfactor_hi (2 * q ≤ i'.val ∧ i' = i) j j']
      by_cases hi : i = i' <;> by_cases hj : j = j'
      · subst hi; subst hj
        by_cases hih : i.val < 2 * q <;> by_cases hjh : j.val < 2 * q <;>
          simp [hih, hjh, show 2 * q ≤ i.val ↔ ¬ (i.val < 2 * q) by omega,
                show 2 * q ≤ j.val ↔ ¬ (j.val < 2 * q) by omega, Field.add_zero, Field.zero_add]
      · have hj' : j' ≠ j := fun h => hj h.symm; simp [hi, hj, hj', Field.add_zero]
      · have hi' : i' ≠ i := fun h => hi h.symm; simp [hi, hi', hj, Field.add_zero]
      · have hi' : i' ≠ i := fun h => hi h.symm; have hj' : j' ≠ j := fun h => hj h.symm
        simp [hi, hi', hj, hj', Field.add_zero]
    · -- Face C: `.plus i, .minus k, .old k' i'` (covered by `bCLo, bCHi, bALo, bAHi`!)
      rename_i i k k' i'
      simp only [← and_assoc]
      rw [hfactor_lo (2 * q ≤ i.val ∧ i = i') k k',
          hfactor_hi (i.val < 2 * q ∧ i = i') k k',
          hfactor_lo (k.val < 2 * q ∧ k = k') i' i,
          hfactor_hi (2 * q ≤ k.val ∧ k = k') i' i]
      by_cases hk : k = k' <;> by_cases hi : i = i'
      · subst hk; subst hi
        by_cases hkh : k.val < 2 * q <;> by_cases hih : i.val < 2 * q <;>
          simp [hkh, hih, show 2 * q ≤ k.val ↔ ¬ (k.val < 2 * q) by omega,
                show 2 * q ≤ i.val ↔ ¬ (i.val < 2 * q) by omega, Field.add_zero, Field.zero_add]
      · have hi' : i' ≠ i := fun h => hi h.symm; simp [hk, hi, hi', Field.add_zero]
      · simp [hk, hi, Field.add_zero]
      · simp [hk, hi, Field.add_zero]
    · -- Edge A: `.plus i, .corner, .minus i'` (covered by `bALo, bAHi`!)
      rename_i i i'
      rw [hpair_lo i' i, hpair_hi i' i]
      by_cases hi : i = i'
      · subst hi
        by_cases hih : i.val < 2 * q <;>
          simp [hih, show 2 * q ≤ i.val ↔ ¬ (i.val < 2 * q) by omega, Field.add_zero, Field.zero_add]
      · have hi' : i' ≠ i := fun h => hi h.symm; simp [hi, hi', Field.add_zero]
    · -- Face B: `.minus j, .old j' k, .plus k'` (covered by `bCLo, bCHi, bBLo, bBHi`!)
      rename_i j j' k k'
      simp only [← and_assoc]
      rw [hfactor_lo (j.val < 2 * q ∧ j = j') k k',
          hfactor_hi (2 * q ≤ j.val ∧ j = j') k k',
          hfactor_lo (2 * q ≤ k'.val ∧ k' = k) j j',
          hfactor_hi (k'.val < 2 * q ∧ k' = k) j j']
      by_cases hj : j = j' <;> by_cases hk : k = k'
      · subst hj; subst hk
        by_cases hjh : j.val < 2 * q <;> by_cases hkh : k.val < 2 * q <;>
          simp [hjh, hkh, show 2 * q ≤ j.val ↔ ¬ (j.val < 2 * q) by omega,
                show 2 * q ≤ k.val ↔ ¬ (k.val < 2 * q) by omega, Field.add_zero, Field.zero_add]
      · have hk' : k' ≠ k := fun h => hk h.symm; simp [hj, hk, hk', Field.add_zero]
      · simp [hj, hk, Field.add_zero]
      · have hk' : k' ≠ k := fun h => hk h.symm; simp [hj, hk, hk', Field.add_zero]
    · -- Edge B: `.minus j, .plus j', .corner` (covered by `bBLo, bBHi`!)
      rename_i j j'
      rw [hpair_lo j j', hpair_hi j j']
      by_cases hj : j = j'
      · subst hj
        by_cases hjh : j.val < 2 * q <;>
          simp [hjh, show 2 * q ≤ j.val ↔ ¬ (j.val < 2 * q) by omega, Field.add_zero, Field.zero_add]
      · simp [hj, Field.add_zero]
    · -- Edge C: `.corner, .minus k, .plus k'` (covered by `bCLo, bCHi`!)
      rename_i k k'
      rw [hpair_lo k k', hpair_hi k k']
      by_cases hk : k = k'
      · subst hk
        by_cases hkh : k.val < 2 * q <;>
          simp [hkh, show 2 * q ≤ k.val ↔ ¬ (k.val < 2 * q) by omega, Field.add_zero, Field.zero_add]
      · simp [hk, Field.add_zero]
  rw [heq] at hsum; exact hsum

end UniversalBeats

end BoundaryBorderRank
