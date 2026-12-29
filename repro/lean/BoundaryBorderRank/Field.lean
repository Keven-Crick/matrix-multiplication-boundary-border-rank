/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.37.0 foundation: commutative fields, finite sums,
triangular pair bijection `Pair n ≃ Fin (choose2 n)`, and concrete
non-vacuity witnesses `GF2` (`CharEqTwo`) and `QRat` (`CharZero`).
-/
import Init

namespace BoundaryBorderRank

/-- Minimal commutative field typeclass over pure `Init` Lean 4.37.0. -/
class Field (F : Type) extends Add F, Sub F, Mul F, Neg F where
  zero : F
  one : F
  inv : F → F
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add_raw : ∀ a : F, zero + a = a
  add_neg_cancel_raw : ∀ a : F, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul_raw : ∀ a : F, one * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  one_ne_zero_raw : one ≠ zero
  inv_zero_raw : inv zero = zero
  mul_inv_cancel_raw : ∀ a : F, a ≠ zero → a * inv a = one

instance {F : Type} [Field F] : OfNat F 0 where ofNat := Field.zero
instance {F : Type} [Field F] : OfNat F 1 where ofNat := Field.one

namespace Field

variable {F : Type} [Field F]

theorem zero_add (a : F) : (0 : F) + a = a := zero_add_raw a
theorem add_neg_cancel (a : F) : a + (-a) = 0 := add_neg_cancel_raw a
theorem one_mul (a : F) : (1 : F) * a = a := one_mul_raw a
theorem one_ne_zero : (1 : F) ≠ 0 := one_ne_zero_raw
theorem inv_zero : inv (0 : F) = 0 := inv_zero_raw
theorem mul_inv_cancel (a : F) (ha : a ≠ 0) : a * inv a = 1 := mul_inv_cancel_raw a ha

instance {F : Type} [Field F] : Std.Associative (α := F) (· + ·) := ⟨Field.add_assoc⟩
instance {F : Type} [Field F] : Std.Commutative (α := F) (· + ·) := ⟨Field.add_comm⟩
instance {F : Type} [Field F] : Std.Associative (α := F) (· * ·) := ⟨Field.mul_assoc⟩
instance {F : Type} [Field F] : Std.Commutative (α := F) (· * ·) := ⟨Field.mul_comm⟩

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : F) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_unique {a b : F} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg_cancel]

theorem neg_zero : -(0 : F) = 0 := by
  symm; apply neg_unique; exact zero_add 0

theorem neg_neg (a : F) : -(-a) = a := by
  symm; apply neg_unique; exact neg_add_cancel a

theorem neg_add (a b : F) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b, ← add_assoc]
    _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
    _ = 0 := zero_add 0

theorem zero_mul (a : F) : (0 : F) * a = 0 := by
  apply add_left_cancel (a := (0 : F) * a)
  rw [← right_distrib, zero_add, add_zero]

theorem mul_zero (a : F) : a * (0 : F) = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  apply neg_unique
  rw [← right_distrib, add_neg_cancel, zero_mul]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem eq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (· + b) h
  rw [sub_add_cancel, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : F} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : inv a * (a * b) = inv a * 0 := congrArg (inv a * ·) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem mul_left_cancel {a b c : F} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : inv a * (a * b) = inv a * (a * c) := congrArg (inv a * ·) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel ha, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : F} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

theorem inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem neg_eq_zero_iff {a : F} : -a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg (- ·) h
    rw [neg_neg, neg_zero] at h1
    exact h1
  · intro h; rw [h, neg_zero]

/-- Canonical homomorphism `ℕ → F`. -/
def ofNat : Nat → F
  | 0 => 0
  | n + 1 => ofNat n + 1

/-- Canonical homomorphism `ℤ → F`. -/
def ofInt : Int → F
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

theorem ofNat_zero : ofNat (F := F) 0 = 0 := rfl
theorem ofNat_one : ofNat (F := F) 1 = 1 := zero_add 1
theorem ofNat_two : ofNat (F := F) 2 = 1 + 1 := by simp only [ofNat, zero_add]

theorem ofNat_add (m n : Nat) : ofNat (F := F) (m + n) = ofNat m + ofNat n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNat_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, ofNat, ofNat, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (F := F) (m * n) = ofNat m * ofNat n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNat_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, ofNat_add, ofNat, ih, left_distrib, mul_one]

theorem ofInt_ofNat (n : Nat) : ofInt (F := F) (Int.ofNat n) = ofNat n := rfl
theorem ofInt_zero : ofInt (F := F) 0 = 0 := rfl
theorem ofInt_one : ofInt (F := F) 1 = 1 := ofNat_one
theorem ofInt_two : ofInt (F := F) 2 = 1 + 1 := ofNat_two

theorem ofInt_neg (z : Int) : ofInt (F := F) (-z) = -ofInt z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ n => rfl
  | negSucc n =>
    change ofNat (n + 1) = -(-(ofNat (n + 1)))
    exact (neg_neg _).symm

private theorem ofNat_sub_aux (m n : Nat) :
    ofInt (F := F) ((m : Int) - (n : Int)) = ofNat m - ofNat n := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
    rw [h1]
    change ofNat k = ofNat (n + k) - ofNat n
    rw [ofNat_add, add_comm (ofNat n), add_sub_cancel]
  · have hlt : m < n := Nat.lt_of_not_le h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : (m : Int) - (n : Int) = Int.negSucc k := by omega
    have h2 : n = m + (k + 1) := by omega
    rw [h1, ofInt, h2]
    rw [ofNat_add m (k + 1), sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem ofInt_add (a b : Int) : ofInt (F := F) (a + b) = ofInt a + ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      have h : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int); omega
      rw [h, ofNat_sub_aux, sub_eq_add_neg]; rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int); omega
      rw [h, ofNat_sub_aux, sub_eq_add_neg, add_comm]; rfl
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h, ofInt, ofInt, ofInt]
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, ofNat_add, neg_add]

theorem ofInt_sub (a b : Int) : ofInt (F := F) (a - b) = ofInt a - ofInt b := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt (F := F) (a * b) = ofInt a * ofInt b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.ofNat m * (-(Int.ofNat (n + 1))) = _
        rw [Int.mul_neg]; rfl
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_mul, ofInt_ofNat, ofInt, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change (-(Int.ofNat (m + 1))) * Int.ofNat n = _
        rw [Int.neg_mul]; rfl
      rw [h, ofInt_neg, ofInt_ofNat, ofNat_mul]
      change -(ofNat (m + 1) * ofNat n) = -(ofNat (m + 1)) * ofNat n
      rw [neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        change (-(Int.ofNat (m + 1))) * (-(Int.ofNat (n + 1))) = _
        rw [Int.neg_mul_neg]; rfl
      rw [h, ofInt_ofNat, ofNat_mul, ofInt, ofInt, neg_mul_neg]

/-- Characteristic predicates over any `Field F`. -/
def CharNeTwo (F : Type) [Field F] : Prop := ofNat (F := F) 2 ≠ 0
def CharEqTwo (F : Type) [Field F] : Prop := ofNat (F := F) 2 = 0
def CharZero (F : Type) [Field F] : Prop := ∀ n : Nat, 1 ≤ n → ofNat (F := F) n ≠ 0
def CharGt (F : Type) [Field F] (M : Nat) : Prop := ∀ n : Nat, 1 ≤ n → n ≤ M → ofNat (F := F) n ≠ 0

theorem charGt_of_charZero (h : CharZero F) (M : Nat) : CharGt F M :=
  fun n h1 _ => h n h1

theorem charNeTwo_of_charZero (h : CharZero F) : CharNeTwo F :=
  h 2 (by omega)

theorem charNeTwo_of_charGt {M : Nat} (hM : 2 ≤ M) (h : CharGt F M) : CharNeTwo F :=
  h 2 (by omega) hM

theorem add_self_eq_zero_of_charEqTwo (h2 : CharEqTwo F) (a : F) : a + a = 0 := by
  have h : (1 + 1 : F) = 0 := by rw [← ofNat_two]; exact h2
  calc a + a = 1 * a + 1 * a := by rw [one_mul]
    _ = (1 + 1) * a := (right_distrib 1 1 a).symm
    _ = 0 * a := by rw [h]
    _ = 0 := zero_mul a

theorem neg_eq_self_of_charEqTwo (h2 : CharEqTwo F) (a : F) : -a = a := by
  symm; exact neg_unique (add_self_eq_zero_of_charEqTwo h2 a)

theorem sub_eq_add_of_charEqTwo (h2 : CharEqTwo F) (a b : F) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_of_charEqTwo h2]

theorem two_mul_eq_add (a : F) : ofNat 2 * a = a + a := by
  rw [ofNat_two, right_distrib, one_mul]

end Field

/-! ## Finite sums over `Fin n` -/

/-- Recursive finite sum `∑_{i : Fin n} f i` in any `Field F`. -/
def finSum {F : Type} [Field F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Integer finite sum for `ofInt` transport. -/
def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

section FinSum
variable {F : Type} [Field F]

@[simp] theorem finSum_zero (f : Fin 0 → F) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finSum_succ, ih, Field.zero_add]

theorem finSum_add (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => exact (Field.zero_add (0 : F)).symm
  | succ n ih =>
    simp only [finSum_succ, ih]
    rw [Field.add_assoc, Field.add_assoc]
    apply congrArg (finSum n (fun i => f i.castSucc) + ·)
    rw [← Field.add_assoc, Field.add_comm (finSum n (fun i => g i.castSucc)), Field.add_assoc]

theorem finSum_neg (n : Nat) (f : Fin n → F) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => exact Field.neg_zero.symm
  | succ n ih => simp only [finSum_succ, ih, Field.neg_add]

theorem finSum_sub (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + (-g i)) := by
    funext i; exact Field.sub_eq_add_neg (f i) (g i)
  rw [h1, finSum_add, finSum_neg, ← Field.sub_eq_add_neg]

theorem finSum_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => exact (Field.mul_zero c).symm
  | succ n ih => simp only [finSum_succ, ih, Field.left_distrib]

theorem finSum_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => exact (Field.zero_mul c).symm
  | succ n ih => simp only [finSum_succ, ih, Field.right_distrib]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_const_zero n).symm
  | succ m ih => simp only [finSum_succ, ih, ← finSum_add]

theorem finSum_ite_eq (n : Nat) (j : Fin n) (v : Fin n → F) :
    finSum n (fun i => if i = j then v i else 0) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum_succ]
    by_cases hj : j.val = n
    · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hj_eq
      have h0 : finSum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then v i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this
          exact ite_eq_right (fun hc => absurd hc hne)
      rw [h0, Field.zero_add]; simp
    · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      let j' : Fin n := ⟨j.val, hlt⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro h; exact hj (congrArg Fin.val h).symm
      rw [ite_eq_right (fun hc => absurd hc hne_last), Field.add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = j then v i.castSucc else 0) =
                    finSum n (fun i : Fin n => if i = j' then v i.castSucc else 0) := by
        apply finSum_congr; intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro h; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
          · intro h; rw [h]; exact hj_eq.symm
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      rw [hcongr, ih j' (fun i => v i.castSucc), ← hj_eq]

theorem finSum_ite_eq_right (n : Nat) (j : Fin n) (v : Fin n → F) :
    finSum n (fun i => if j = i then v i else 0) = v j := by
  rw [finSum_congr (g := fun i => if i = j then v i else 0)]
  · exact finSum_ite_eq n j v
  · intro i
    by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]

theorem finSum_succ_first (n : Nat) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f i.succ) := by
  induction n with
  | zero =>
    rw [finSum_succ, finSum_zero, finSum_zero, Field.zero_add, Field.add_zero]
  | succ n ih =>
    rw [finSum_succ, ih (fun i => f i.castSucc), finSum_succ, Field.add_assoc]
    rfl

theorem finSum_ofInt (n : Nat) (f : Fin n → Int) :
    Field.ofInt (F := F) (finSumInt n f) = finSum n (fun i => Field.ofInt (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSumInt, finSum_succ, Field.ofInt_add, ih]

theorem finSum_add_split (m n : Nat) (f : Fin (m + n) → F) :
    finSum (m + n) f =
      finSum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      finSum n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    rw [finSum_zero, Field.add_zero]
    apply finSum_congr; intro i; rfl
  | succ n ih =>
    have hstep : finSum (m + (n + 1)) f =
        finSum (m + n) (fun k => f k.castSucc) + f ⟨m + n, Nat.lt_succ_self (m + n)⟩ := rfl
    rw [hstep, ih (fun k => f k.castSucc), finSum_succ, Field.add_assoc]
    congr 1

/-- Reindex a `finSum` along an explicit bijection `e : Fin n → Fin n` with inverse `eInv`. -/
theorem finSum_bij {n : Nat} (e eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → F) :
    finSum n (fun i => f (e i)) = finSum n f := by
  have h1 : finSum n (fun i => f (e i)) =
            finSum n (fun i => finSum n (fun j => if j = e i then f j else 0)) := by
    apply finSum_congr; intro i
    exact (finSum_ite_eq n (e i) f).symm
  rw [h1, finSum_swap]
  apply finSum_congr; intro j
  have h2 : finSum n (fun i => if j = e i then f j else 0) =
            finSum n (fun i => if i = eInv j then f j else 0) := by
    apply finSum_congr; intro i
    have hiff : j = e i ↔ i = eInv j := by
      constructor
      · intro h; rw [h, hl]
      · intro h; rw [h, hr]
    exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  rw [h2, finSum_ite_eq]

/-- Swap two indices `p, q : Fin n` (an involution). -/
def swapIdx {n : Nat} (p q i : Fin n) : Fin n :=
  if i = p then q else if i = q then p else i

theorem swapIdx_invol {n : Nat} (p q i : Fin n) : swapIdx p q (swapIdx p q i) = i := by
  unfold swapIdx
  by_cases h1 : i = p
  · subst h1
    by_cases h2 : q = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = q
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem finSum_swapIdx {n : Nat} (p q : Fin n) (f : Fin n → F) :
    finSum n (fun i => f (swapIdx p q i)) = finSum n f :=
  finSum_bij (swapIdx p q) (swapIdx p q) (swapIdx_invol p q) (swapIdx_invol p q) f

/-- Injection skipping a single index `p : Fin (n + 1)`. -/
def removeIdx {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem removeIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : removeIdx p i ≠ p := by
  unfold removeIdx
  by_cases h : i.val < p.val
  · simp only [h, ↓reduceIte]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · simp only [h, ↓reduceIte]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

theorem finSum_split_idx {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → F) :
    finSum (n + 1) f = f p + finSum n (fun i => f (removeIdx p i)) := by
  induction n with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp
    rw [finSum_succ, finSum_zero, finSum_zero, Field.zero_add, Field.add_zero]
  | succ n ih =>
    by_cases hp : p.val = n + 1
    · have hpeq : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.ext hp
      subst hpeq
      rw [finSum_succ, Field.add_comm]
      apply congrArg (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + ·)
      apply finSum_congr; intro i
      unfold removeIdx
      simp only [i.isLt, ↓reduceIte]
      rfl
    · have hlt : p.val < n + 1 := by have := p.isLt; omega
      let p' : Fin (n + 1) := ⟨p.val, hlt⟩
      rw [finSum_succ, ih p' (fun i => f i.castSucc), finSum_succ, Field.add_assoc]
      have hp_eq : p'.castSucc = p := Fin.ext rfl
      rw [hp_eq]
      apply congrArg (f p + ·)
      congr 1
      · apply finSum_congr; intro i
        unfold removeIdx
        by_cases hi : i.val < p.val
        · simp only [Fin.val_castSucc, hi, ↓reduceIte, p']
          rfl
        · simp only [Fin.val_castSucc, hi, ↓reduceIte, p']
          rfl
      · unfold removeIdx
        have hge : ¬ (n < p.val) := by omega
        simp only [hge, ↓reduceIte]

end FinSum

/-! ## Sign Powers, Field Powers, Factorials, Binomial Coefficients & Product Sums -/

namespace Field
variable {F : Type} [Field F]

def signPow (k : Nat) : F := if k % 2 = 0 then 1 else -(1 : F)

theorem signPow_zero : signPow (F := F) 0 = 1 := rfl
theorem signPow_succ (k : Nat) : signPow (F := F) (k + 1) = -signPow k := by
  unfold signPow
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, neg_neg]

theorem signPow_add (a b : Nat) : signPow (F := F) (a + b) = signPow a * signPow b := by
  induction b with
  | zero => rw [Nat.add_zero, signPow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, signPow_succ, signPow_succ, ih, mul_neg]

theorem signPow_mul_self (k : Nat) : signPow (F := F) k * signPow k = 1 := by
  unfold signPow
  by_cases h : k % 2 = 0
  · simp only [h, ↓reduceIte, one_mul]
  · simp only [h, ↓reduceIte, neg_mul_neg, one_mul]

theorem signPow_ne_zero (k : Nat) : signPow (F := F) k ≠ 0 := by
  intro h; have := signPow_mul_self (F := F) k; rw [h, zero_mul] at this
  exact one_ne_zero this.symm

theorem signPow_eq_of_mod2 {a b : Nat} (h : a % 2 = b % 2) :
    signPow (F := F) a = signPow b := by
  unfold signPow; rw [h]

def pow (a : F) : Nat → F
  | 0 => 1
  | k + 1 => pow a k * a

theorem pow_zero (a : F) : pow a 0 = 1 := rfl
theorem pow_one (a : F) : pow a 1 = a := one_mul a
theorem pow_succ (a : F) (k : Nat) : pow a (k + 1) = pow a k * a := rfl

theorem pow_add (a : F) (m n : Nat) : pow a (m + n) = pow a m * pow a n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, Field.mul_assoc]

theorem pow_mul_base (a b : F) (k : Nat) : pow (a * b) k = pow a k * pow b k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [Field.mul_assoc, ← Field.mul_assoc (pow b k), Field.mul_comm (pow b k) a,
        Field.mul_assoc, Field.mul_assoc]

theorem pow_one_base (k : Nat) : pow (1 : F) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem pow_zero_base {k : Nat} (hk : 1 ≤ k) : pow (0 : F) k = 0 := by
  cases k with | zero => omega | succ _ => rw [pow_succ, mul_zero]

theorem pow_ne_zero {a : F} (ha : a ≠ 0) (k : Nat) : pow a k ≠ 0 := by
  induction k with | zero => exact one_ne_zero | succ _ ih => rw [pow_succ]; exact mul_ne_zero ih ha

theorem charGt_mono {M N : Nat} (h : CharGt F N) (hMN : M ≤ N) : CharGt F M :=
  fun n h1 h2 => h n h1 (Nat.le_trans h2 hMN)

end Field

theorem finSum_const {F : Type} [Field F] (n : Nat) (c : F) :
    finSum n (fun _ => c) = Field.ofNat n * c := by
  induction n with
  | zero => rw [finSum, Field.ofNat_zero, Field.zero_mul]
  | succ k ih =>
    rw [finSum_succ, ih]
    change Field.ofNat k * c + c = (Field.ofNat k + 1) * c
    rw [Field.right_distrib, Field.one_mul]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => unfold fact; exact Nat.mul_pos (Nat.succ_pos k) ih

theorem ofNat_fact_ne_zero {F : Type} [Field F] {M n : Nat} (hM : Field.CharGt F M) (hn : n ≤ M) :
    Field.ofNat (F := F) (fact n) ≠ 0 := by
  induction n with
  | zero => rw [fact, Field.ofNat_one]; exact Field.one_ne_zero
  | succ k ih =>
    unfold fact; rw [Field.ofNat_mul]
    exact Field.mul_ne_zero (hM (k + 1) (by omega) hn) (ih (by omega))

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl
theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ _ ih => cases k with | zero => omega | succ _ => rw [choose_succ_succ, ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [choose_succ_succ, ih, choose_eq_zero_of_lt (Nat.lt_succ_self k)]

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [choose_succ_succ, choose_zero_right, ih, Nat.add_comm]

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ _ => omega
  | succ m ih =>
    cases k with
    | zero => rw [Nat.sub_zero, choose_self, choose_zero_right]
    | succ j =>
      by_cases hjm : j = m
      · subst hjm; rw [Nat.sub_self, choose_zero_right, choose_self]
      · have hsub : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
        rw [hsub, choose_succ_succ, choose_succ_succ]
        have ih1 := ih (k := j) (by omega)
        have ih2 := ih (k := j + 1) (by omega)
        have hmj : m - j = (m - (j + 1)) + 1 := by omega
        rw [hmj] at ih1
        rw [ih1, ih2, Nat.add_comm]

theorem succ_mul_choose_succ (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ _ => simp [choose]
  | succ m ih =>
    cases k with
    | zero => rw [choose_zero_right, choose_one_right, Nat.one_mul, Nat.mul_one]
    | succ j =>
      rw [choose_succ_succ (m + 1) (j + 1), Nat.mul_add]
      have h1 := ih (j + 1); have h2 := ih j
      have step : (j + 2) * choose (m + 1) (j + 1) =
          (j + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) := by
        rw [show j + 2 = (j + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
      rw [step, h2, h1]
      have h3 : choose (m + 1) (j + 1) = choose m j + choose m (j + 1) := rfl
      calc (m + 1) * choose m j + choose (m + 1) (j + 1) + (m + 1) * choose m (j + 1)
          = (m + 1) * (choose m j + choose m (j + 1)) + choose (m + 1) (j + 1) := by
              rw [Nat.mul_add]; omega
        _ = (m + 1) * choose (m + 1) (j + 1) + choose (m + 1) (j + 1) := by rw [← h3]
        _ = (m + 2) * choose (m + 1) (j + 1) := by
              rw [show m + 2 = (m + 1) + 1 from rfl, Nat.add_mul (m + 1) 1, Nat.one_mul]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ _ => omega
  | succ m ih =>
    cases k with
    | zero => rw [choose_zero_right, Nat.sub_zero, Nat.one_mul]; unfold fact; rw [Nat.one_mul]
    | succ j =>
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]
      have habs := succ_mul_choose_succ m j
      calc choose (m + 1) (j + 1) * (fact (j + 1) * fact (m - j))
          = ((j + 1) * choose (m + 1) (j + 1)) * (fact j * fact (m - j)) := by
              change choose (m + 1) (j + 1) * (((j + 1) * fact j) * fact (m - j)) = _
              rw [Nat.mul_assoc (j + 1) (fact j), ← Nat.mul_assoc (choose (m + 1) (j + 1)),
                  Nat.mul_comm (choose (m + 1) (j + 1)) (j + 1), Nat.mul_assoc]
        _ = ((m + 1) * choose m j) * (fact j * fact (m - j)) := by rw [habs]
        _ = (m + 1) * (choose m j * (fact j * fact (m - j))) := by rw [Nat.mul_assoc]
        _ = (m + 1) * fact m := by rw [ih j (by omega)]
        _ = fact (m + 1) := rfl

theorem koszul_choose_ratio (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n - k + 1) * choose n (k - 1) = n * choose (n - 1) (k - 1) := by
  have h1 := succ_mul_choose_succ (n - 1) (n - k)
  have hn : n - 1 + 1 = n := by omega
  have hnk : n - k + 1 = n - (k - 1) := by omega
  rw [hn] at h1; rw [hnk] at h1 ⊢
  rw [choose_symm (by omega)] at h1
  have h2 : n - k = (n - 1) - (k - 1) := by omega
  rw [h2, choose_symm (by omega)] at h1
  exact h1

def finToProd (m n : Nat) (k : Fin (m * n)) : Fin m × Fin n :=
  have hn : 0 < n := by
    cases n with | zero => simp only [Nat.mul_zero] at k; exact Fin.elim0 k | succ _ => exact Nat.succ_pos _
  (⟨k.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm m n))⟩,
   ⟨k.val % n, Nat.mod_lt k.val hn⟩)

def prodToFin (m n : Nat) (p : Fin m × Fin n) : Fin (m * n) :=
  ⟨p.1.val * n + p.2.val, by
    have h1 : p.1.val * n + n ≤ m * n := by
      have : p.1.val + 1 ≤ m := p.1.isLt
      calc p.1.val * n + n = (p.1.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n this
    omega⟩

theorem finToProd_prodToFin (m n : Nat) (p : Fin m × Fin n) :
    finToProd m n (prodToFin m n p) = p := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
  unfold finToProd prodToFin
  apply Prod.ext
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
  · apply Fin.ext; dsimp only
    rw [Nat.mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

theorem prodToFin_finToProd (m n : Nat) (k : Fin (m * n)) :
    prodToFin m n (finToProd m n k) = k := by
  unfold prodToFin finToProd; apply Fin.ext; dsimp only
  rw [Nat.mul_comm (k.val / n) n]; exact Nat.div_add_mod k.val n

theorem finSum_prod {F : Type} [Field F] (m n : Nat) (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum (m * n) (fun k => let p := finToProd m n k; f p.1 p.2) := by
  have h1 : finSum (m * n) (fun k => let p := finToProd m n k; f p.1 p.2) =
            finSum (m * n) (fun k => finSum m (fun i => finSum n (fun j =>
              if k = prodToFin m n (i, j) then f i j else 0))) := by
    apply finSum_congr; intro k
    have hsplit : ∀ i : Fin m, finSum n (fun j => if k = prodToFin m n (i, j) then f i j else 0) =
                  if i = (finToProd m n k).1 then f (finToProd m n k).1 (finToProd m n k).2 else 0 := by
      intro i
      by_cases hi : i = (finToProd m n k).1
      · subst hi; simp only [↓reduceIte]
        have hc : finSum n (fun j => if k = prodToFin m n ((finToProd m n k).1, j) then f (finToProd m n k).1 j else 0) =
                  finSum n (fun j => if j = (finToProd m n k).2 then f (finToProd m n k).1 j else 0) := by
          apply finSum_congr; intro j
          have hiff : k = prodToFin m n ((finToProd m n k).1, j) ↔ j = (finToProd m n k).2 := by
            constructor
            · intro h; have := congrArg (fun x => (finToProd m n x).2) h
              rw [finToProd_prodToFin] at this; exact this.symm
            · intro h; rw [h, prodToFin_finToProd]
          exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
        rw [hc, finSum_ite_eq]
      · simp only [hi, ↓reduceIte]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero n
        · intro j
          have hne : k ≠ prodToFin m n (i, j) := by
            intro h; apply hi; have := congrArg (fun x => (finToProd m n x).1) h
            rw [finToProd_prodToFin] at this; exact this.symm
          simp only [hne, ↓reduceIte]
    rw [finSum_congr hsplit, finSum_ite_eq]
  rw [h1, finSum_swap (m := m * n) (n := m)]
  apply finSum_congr; intro i
  rw [finSum_swap (m := m * n) (n := n)]
  apply finSum_congr; intro j
  exact (finSum_ite_eq (m * n) (prodToFin m n (i, j)) (fun _ => f i j)).symm

/-! ## Concrete Field Witnesses (Anti-Vacuity) -/

/-- The finite field `GF(2)` (characteristic 2 witness). -/
abbrev GF2 := Bool

instance : Field GF2 where
  zero := false
  one := true
  add := xor
  sub := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add_raw := by intro a; cases a <;> rfl
  add_neg_cancel_raw := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul_raw := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero_raw := fun h => Bool.noConfusion h
  inv_zero_raw := rfl
  mul_inv_cancel_raw := by intro a ha; cases a; exact absurd rfl ha; rfl

theorem gf2_charEqTwo : Field.CharEqTwo GF2 := rfl

/-- Rational numbers `ℚ` as a quotient of `(num : Int, den : Nat, 0 < den)`. -/
structure RawRat where
  num : Int
  den : Nat
  pos : 0 < den

def rawRatRel (a b : RawRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

theorem rawRatRel_refl (a : RawRat) : rawRatRel a a := rfl
theorem rawRatRel_symm {a b : RawRat} (h : rawRatRel a b) : rawRatRel b a := h.symm
theorem rawRatRel_trans {a b c : RawRat} (hab : rawRatRel a b) (hbc : rawRatRel b c) :
    rawRatRel a c := by
  unfold rawRatRel at *
  have hb : (b.den : Int) ≠ 0 := by have := b.pos; omega
  have h1 : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = (c.num * a.den) * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

def rawRatSetoid : Setoid RawRat where
  r := rawRatRel
  iseqv := ⟨rawRatRel_refl, rawRatRel_symm, rawRatRel_trans⟩

/-- Concrete field of rational numbers `QRat` (characteristic 0 witness). -/
def QRat : Type := Quotient rawRatSetoid

namespace QRat

def mk (n : Int) (d : Nat) (h : 0 < d) : QRat := Quotient.mk rawRatSetoid ⟨n, d, h⟩
def zeroQ : QRat := mk 0 1 (by omega)
def oneQ : QRat := mk 1 1 (by omega)

def rawAdd (a b : RawRat) : RawRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def rawNeg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.pos⟩

def rawMul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.pos b.pos⟩

def rawInv (a : RawRat) : RawRat :=
  if h : a.num = 0 then ⟨0, 1, by omega⟩
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

theorem rawAdd_resp {a a' b b' : RawRat} (ha : rawRatRel a a') (hb : rawRatRel b b') :
    rawRatRel (rawAdd a b) (rawAdd a' b') := by
  unfold rawRatRel rawAdd at *
  simp only [Int.natCast_mul]
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by rw [ha, hb]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem rawNeg_resp {a a' : RawRat} (ha : rawRatRel a a') :
    rawRatRel (rawNeg a) (rawNeg a') := by
  unfold rawRatRel rawNeg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem rawMul_resp {a a' b b' : RawRat} (ha : rawRatRel a a') (hb : rawRatRel b b') :
    rawRatRel (rawMul a b) (rawMul a' b') := by
  unfold rawRatRel rawMul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = (a'.num * b'.num) * (a.den * b.den) := by ac_rfl

theorem rawInv_spec (a : RawRat) (h : a.num ≠ 0) :
    (rawInv a).num * a.num = (a.den : Int) * ((rawInv a).den : Int) := by
  unfold rawInv
  simp only [h, ↓reduceDIte]
  by_cases hpos : 0 < a.num
  · simp only [hpos, ↓reduceIte]
    have : (a.num.natAbs : Int) = a.num := by omega
    rw [this]
  · simp only [hpos, ↓reduceIte]
    have : (a.num.natAbs : Int) = -a.num := by omega
    rw [this, Int.neg_mul, Int.mul_neg]

theorem rawInv_resp {a a' : RawRat} (ha : rawRatRel a a') :
    rawRatRel (rawInv a) (rawInv a') := by
  by_cases h0 : a.num = 0
  · have h0' : a'.num = 0 := by
      unfold rawRatRel at ha; rw [h0, Int.zero_mul] at ha
      have hpos : (a.den : Int) ≠ 0 := by have := a.pos; omega
      rcases Int.mul_eq_zero.mp ha.symm with h | h
      · exact h
      · exact absurd h hpos
    unfold rawRatRel rawInv
    simp only [h0, h0', ↓reduceDIte]
  · have h0' : a'.num ≠ 0 := by
      intro h; unfold rawRatRel at ha; rw [h, Int.zero_mul] at ha
      have hpos : (a'.den : Int) ≠ 0 := by have := a'.pos; omega
      rcases Int.mul_eq_zero.mp ha with h1 | h1
      · exact h0 h1
      · exact hpos h1
    have h1 := rawInv_spec a h0
    have h2 := rawInv_spec a' h0'
    unfold rawRatRel at *
    have hmul : ((rawInv a).num * (rawInv a').den) * (a.num * a'.num) =
                ((rawInv a').num * (rawInv a).den) * (a.num * a'.num) := by
      calc ((rawInv a).num * (rawInv a').den) * (a.num * a'.num)
          = ((rawInv a).num * a.num) * ((rawInv a').den * a'.num) := by ac_rfl
        _ = (a.den * (rawInv a).den) * ((rawInv a').den * a'.num) := by rw [h1]
        _ = ((a'.num * a.den) * (rawInv a').den) * (rawInv a).den := by ac_rfl
        _ = ((a.num * a'.den) * (rawInv a').den) * (rawInv a).den := by rw [← ha]
        _ = (a.num * (a'.den * (rawInv a').den)) * (rawInv a).den := by ac_rfl
        _ = (a.num * ((rawInv a').num * a'.num)) * (rawInv a).den := by rw [← h2]
        _ = ((rawInv a').num * (rawInv a).den) * (a.num * a'.num) := by ac_rfl
    exact Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero h0 h0') hmul

def addQ : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk rawRatSetoid (rawAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawAdd_resp ha hb))

def negQ : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk rawRatSetoid (rawNeg a))
    (fun _ _ ha => Quotient.sound (rawNeg_resp ha))

def mulQ : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk rawRatSetoid (rawMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (rawMul_resp ha hb))

def invQ : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk rawRatSetoid (rawInv a))
    (fun _ _ ha => Quotient.sound (rawInv_resp ha))

def subQ (a b : QRat) : QRat := addQ a (negQ b)

instance : Field QRat where
  zero := zeroQ
  one := oneQ
  add := addQ
  sub := subQ
  neg := negQ
  mul := mulQ
  inv := invQ
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1; · ac_rfl
    congr 1 <;> ac_rfl
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; simp only [Int.natCast_mul]
    rw [Int.add_comm, Int.mul_comm (b.den : Int) (a.den : Int)]
  zero_add_raw := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; simp
  add_neg_cancel_raw := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd rawNeg; dsimp
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp only [Int.natCast_mul]
    ac_rfl
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp only [Int.natCast_mul]
    ac_rfl
  one_mul_raw := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd rawMul; simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  one_ne_zero_raw := by
    intro h
    have h1 : rawRatRel ⟨1, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h
    unfold rawRatRel at h1; dsimp at h1; omega
  inv_zero_raw := by
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawInv; simp
  mul_inv_cancel_raw := fun x => Quotient.inductionOn x fun a ha => by
    have hne : a.num ≠ 0 := by
      intro h
      apply ha
      apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel; dsimp; rw [h]; omega
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawMul; simp only [Int.natCast_mul]
    have hs := rawInv_spec a hne
    change a.num * (rawInv a).num * 1 = 1 * ((a.den : Int) * ((rawInv a).den : Int))
    rw [Int.mul_one, Int.one_mul, Int.mul_comm a.num, hs]

theorem ofNat_eq (n : Nat) : Field.ofNat (F := QRat) n = mk n 1 (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change addQ (Field.ofNat n) oneQ = mk (n + 1) 1 (by omega)
    rw [ih]
    apply Quotient.sound; change rawRatRel _ _; unfold rawRatRel rawAdd; dsimp; omega

theorem charZero : Field.CharZero QRat := by
  intro n hn h0
  rw [ofNat_eq] at h0
  have h1 : rawRatRel ⟨n, 1, by omega⟩ ⟨0, 1, by omega⟩ := Quotient.exact h0
  unfold rawRatRel at h1; dsimp at h1; omega

theorem charNeTwo : Field.CharNeTwo QRat := Field.charNeTwo_of_charZero charZero

end QRat


inductive GF3 where
  | z0 | z1 | z2
  deriving DecidableEq

namespace GF3
def add : GF3 → GF3 → GF3
  | z0, y => y | x, z0 => x
  | z1, z1 => z2 | z1, z2 => z0 | z2, z1 => z0 | z2, z2 => z1
def neg : GF3 → GF3 | z0 => z0 | z1 => z2 | z2 => z1
def sub (x y : GF3) : GF3 := add x (neg y)
def mul : GF3 → GF3 → GF3
  | z0, _ => z0 | _, z0 => z0 | z1, y => y | x, z1 => x | z2, z2 => z1
def inv : GF3 → GF3 | z0 => z0 | z1 => z1 | z2 => z2
instance : Field GF3 where
  add := add; sub := sub; mul := mul; neg := neg; zero := z0; one := z1; inv := inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add_raw := by intro a; cases a <;> rfl
  add_neg_cancel_raw := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul_raw := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero_raw := fun h => GF3.noConfusion h
  inv_zero_raw := rfl
  mul_inv_cancel_raw := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl
theorem charGt_two : Field.CharGt GF3 2 := by
  intro n h1 h2; have : n = 1 ∨ n = 2 := by omega
  rcases this with rfl | rfl <;> exact fun h => GF3.noConfusion h
theorem ofNat_three : Field.ofNat (F := GF3) 3 = 0 := rfl
end GF3

inductive GF5 where
  | z0 | z1 | z2 | z3 | z4
  deriving DecidableEq

namespace GF5
def toNat : GF5 → Nat | z0 => 0 | z1 => 1 | z2 => 2 | z3 => 3 | z4 => 4
def ofNatMod : Nat → GF5
  | 0 => z0 | 1 => z1 | 2 => z2 | 3 => z3 | 4 => z4 | n + 5 => ofNatMod n
def add (x y : GF5) : GF5 := ofNatMod ((toNat x + toNat y) % 5)
def neg : GF5 → GF5 | z0 => z0 | z1 => z4 | z2 => z3 | z3 => z2 | z4 => z1
def sub (x y : GF5) : GF5 := add x (neg y)
def mul (x y : GF5) : GF5 := ofNatMod ((toNat x * toNat y) % 5)
def inv : GF5 → GF5 | z0 => z0 | z1 => z1 | z2 => z3 | z3 => z2 | z4 => z4
instance : Field GF5 where
  add := add; sub := sub; mul := mul; neg := neg; zero := z0; one := z1; inv := inv
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add_raw := by intro a; cases a <;> rfl
  add_neg_cancel_raw := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul_raw := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero_raw := fun h => GF5.noConfusion h
  inv_zero_raw := rfl
  mul_inv_cancel_raw := by intro a ha; cases a; exact absurd rfl ha; rfl; rfl; rfl; rfl
theorem charGt_four : Field.CharGt GF5 4 := by
  intro n h1 h2; have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> exact fun h => GF5.noConfusion h
theorem ofNat_five : Field.ofNat (F := GF5) 5 = 0 := rfl
end GF5


namespace Field

theorem ofInt_ne_zero_of_charGt {F : Type} [Field F] {N : Nat} (hC : Field.CharGt F N) {z : Int}
    (hne : z ≠ 0) (hbnd : z.natAbs ≤ N) : Field.ofInt (F := F) z ≠ 0 := by
  cases z with
  | ofNat k =>
    have h1 : 1 ≤ k := by cases k with | zero => exact absurd rfl hne | succ _ => omega
    have h2 : k ≤ N := by simpa using hbnd
    exact hC k h1 h2
  | negSucc k =>
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : k + 1 ≤ N := by simpa using hbnd
    intro hneg
    have hz : Field.ofNat (F := F) (k + 1) = 0 := by
      have h0 : Field.ofInt (F := F) (Int.negSucc k) = -(Field.ofNat (k + 1)) := rfl
      rw [h0] at hneg
      have := congrArg (fun x => -x) hneg
      rw [Field.neg_neg, Field.neg_zero] at this; exact this
    exact hC (k + 1) h1 h2 hz

end Field

section ListSum

variable {F : Type} [Field F] {α β : Type}

def listSum (L : List α) (f : α → F) : F :=
  match L with
  | [] => 0
  | x :: xs => f x + listSum xs f

theorem listSum_nil (f : α → F) : listSum ([] : List α) f = 0 := rfl

theorem listSum_cons (x : α) (xs : List α) (f : α → F) :
    listSum (x :: xs) f = f x + listSum xs f := rfl

theorem listSum_append (L1 L2 : List α) (f : α → F) :
    listSum (L1 ++ L2) f = listSum L1 f + listSum L2 f := by
  induction L1 with
  | nil => simp [listSum, Field.zero_add]
  | cons x xs ih => simp [listSum, ih, Field.add_assoc]

theorem listSum_congr {L : List α} {f g : α → F} (h : ∀ x ∈ L, f x = g x) :
    listSum L f = listSum L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_zero (L : List α) : listSum L (fun _ => (0 : F)) = 0 := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp [listSum, ih, Field.zero_add]

theorem listSum_add (L : List α) (f g : α → F) :
    listSum L (fun x => f x + g x) = listSum L f + listSum L g := by
  induction L with
  | nil => simp [listSum, Field.zero_add]
  | cons x xs ih =>
    simp only [listSum, ih]
    rw [Field.add_assoc, ← Field.add_assoc (g x), Field.add_comm (g x) (listSum xs f),
        Field.add_assoc, ← Field.add_assoc]

theorem listSum_neg (L : List α) (f : α → F) :
    listSum L (fun x => -(f x)) = -(listSum L f) := by
  induction L with
  | nil => simp [listSum, Field.neg_zero]
  | cons x xs ih => simp [listSum, ih, Field.neg_add]

theorem listSum_sub (L : List α) (f g : α → F) :
    listSum L (fun x => f x - g x) = listSum L f - listSum L g := by
  have h : ∀ x ∈ L, f x - g x = f x + -(g x) := fun x _ => Field.sub_eq_add_neg _ _
  rw [listSum_congr h, listSum_add, listSum_neg, ← Field.sub_eq_add_neg]

theorem listSum_mul_left (c : F) (L : List α) (f : α → F) :
    listSum L (fun x => c * f x) = c * listSum L f := by
  induction L with
  | nil => simp [listSum, Field.mul_zero]
  | cons x xs ih => simp [listSum, ih, Field.left_distrib]

theorem listSum_mul_right (c : F) (L : List α) (f : α → F) :
    listSum L (fun x => f x * c) = listSum L f * c := by
  induction L with
  | nil => simp [listSum, Field.zero_mul]
  | cons x xs ih => simp [listSum, ih, Field.right_distrib]

theorem listSum_swap (L1 : List α) (L2 : List β) (f : α → β → F) :
    listSum L1 (fun a => listSum L2 (fun b => f a b)) =
    listSum L2 (fun b => listSum L1 (fun a => f a b)) := by
  induction L1 with
  | nil =>
    simp only [listSum]
    symm; exact listSum_zero L2
  | cons x xs ih =>
    simp only [listSum, ih, listSum_add]

theorem listSum_map (L : List α) (g : α → β) (f : β → F) :
    listSum (L.map g) f = listSum L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_flatMap (L : List α) (g : α → List β) (f : β → F) :
    listSum (L.flatMap g) f = listSum L (fun x => listSum (g x) f) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, listSum_append, listSum, ih]

theorem listSum_ite_eq [DecidableEq α] {L : List α} (hnd : L.Nodup) {a : α} (ha : a ∈ L) (f : α → F) :
    listSum L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => cases ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [listSum]
    by_cases hya : y = a
    · subst hya
      simp only [↓reduceIte]
      have hz : listSum ys (fun x => if x = y then f x else 0) = 0 := by
        rw [listSum_congr (g := fun _ => (0 : F)), listSum_zero]
        intro x hx
        have hne : x ≠ y := fun h => hnd.1 (h ▸ hx)
        simp [hne]
      rw [hz, Field.add_zero]
    · simp only [hya, ↓reduceIte, Field.zero_add]
      have ha' : a ∈ ys := by
        cases ha with
        | head => exact absurd rfl hya
        | tail _ h => exact h
      exact ih hnd.2 ha'

theorem listSum_ite_eq_symm [DecidableEq α] {L : List α} (hnd : L.Nodup) {a : α} (ha : a ∈ L) (f : α → F) :
    listSum L (fun x => if a = x then f x else 0) = f a := by
  rw [listSum_congr (g := fun x => if x = a then f x else 0)]
  · exact listSum_ite_eq hnd ha f
  · intro x _
    by_cases h : x = a
    · subst h; simp
    · have h' : a ≠ x := fun h2 => h h2.symm
      simp [h, h']

theorem listSum_eq_of_bij [DecidableEq α] [DecidableEq β]
    {L1 : List α} {L2 : List β} (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (e : α → β) (eInv : β → α)
    (he_mem : ∀ a ∈ L1, e a ∈ L2)
    (hi_mem : ∀ b ∈ L2, eInv b ∈ L1)
    (hleft : ∀ a ∈ L1, eInv (e a) = a)
    (hright : ∀ b ∈ L2, e (eInv b) = b)
    (f : α → F) (g : β → F) (hfg : ∀ a ∈ L1, f a = g (e a)) :
    listSum L1 f = listSum L2 g := by
  have h1 : listSum L1 f = listSum L1 (fun a => listSum L2 (fun b => if b = e a then g b else 0)) := by
    apply listSum_congr; intro a ha
    rw [listSum_ite_eq hnd2 (he_mem a ha) g, hfg a ha]
  rw [h1, listSum_swap]
  apply listSum_congr; intro b hb
  have h2 : listSum L1 (fun a => if b = e a then g b else 0) =
            listSum L1 (fun a => if a = eInv b then g b else 0) := by
    apply listSum_congr; intro a ha
    by_cases h : a = eInv b
    · subst h; rw [hright b hb]; simp
    · have h' : b ≠ e a := fun hbe => h (by rw [hbe, hleft a ha])
      simp [h, h']
  rw [h2, listSum_ite_eq hnd1 (hi_mem b hb) (fun _ => g b)]

theorem listSum_eq_finSum (L : List α) (f : α → F) :
    listSum L f = finSum L.length (fun i => f (L[i.val]'i.isLt)) := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, List.length_cons, finSum_succ_first]
    rw [ih]; rfl

end ListSum

/-! ## Finite-Dimensional Rank-Nullity: Surjective `F^n → F^n` Implies Injective (and Vice Versa) -/

section FiniteDimLinAlg

variable {F : Type} [Field F]

/-- Every matrix `M : Fin m → Fin n → F` with `m < n` has a nonzero right kernel vector. -/
theorem exists_nonzero_kernel_field :
    ∀ (m n : Nat), m < n → ∀ (M : Fin m → Fin n → F),
      ∃ x : Fin n → F, (∃ j : Fin n, x j ≠ 0) ∧ ∀ i : Fin m, finSum n (fun j => M i j * x j) = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn _
    refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨⟨0, hn⟩, by simp [Field.one_ne_zero]⟩, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro n hn M
    cases n with
    | zero => omega
    | succ n' =>
      by_cases hrow : ∃ j0 : Fin (n' + 1), M ⟨0, Nat.zero_lt_succ m⟩ j0 ≠ 0
      · obtain ⟨j0, hj0⟩ := hrow
        let c0 := M ⟨0, Nat.zero_lt_succ m⟩ j0
        let c0Inv := Field.inv c0
        let remIdx : Fin n' → Fin (n' + 1) := fun k =>
          if h : k.val < j0.val then ⟨k.val, by have := j0.isLt; omega⟩
          else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        let M' : Fin m → Fin n' → F := fun i k =>
          M i.succ (remIdx k) - M i.succ j0 * (c0Inv * M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k))
        obtain ⟨y, ⟨ky, hky⟩, hMy⟩ := ih n' (by omega) M'
        let xj0 : F := -(c0Inv * finSum n' (fun k => M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k) * y k))
        let x : Fin (n' + 1) → F := fun j =>
          if h1 : j.val < j0.val then y ⟨j.val, by have := j0.isLt; omega⟩
          else if h2 : j = j0 then xj0
          else y ⟨j.val - 1, by
            have := j.isLt; have hne : j.val ≠ j0.val := fun h => h2 (Fin.ext h); omega⟩
        have hx_rem : ∀ k : Fin n', x (remIdx k) = y k := by
          intro k; unfold x remIdx
          by_cases hk : k.val < j0.val
          · simp [hk]
          · have hge : ¬ (k.val + 1 < j0.val) := by omega
            have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (n' + 1)) ≠ j0 := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            simp [hk, hge, hne]
        have hx_j0 : x j0 = xj0 := by
          unfold x; have hlt : ¬ (j0.val < j0.val) := Nat.lt_irrefl _; simp [hlt]
        have hsplit : ∀ f : Fin (n' + 1) → F,
            finSum (n' + 1) f = f j0 + finSum n' (fun k => f (remIdx k)) := by
          intro f
          -- Compare both via `listSum` on `List.finRange` or direct induction using `finSum_ite_eq`:
          have h1 : ∀ j : Fin (n' + 1),
              f j = (if j = j0 then f j0 else 0) + finSum n' (fun k => if j = remIdx k then f (remIdx k) else 0) := by
            intro j
            by_cases hj : j = j0
            · rw [hj]
              have hz : ∀ k : Fin n', (if j0 = remIdx k then f (remIdx k) else 0) = 0 := by
                intro k
                have hne : j0 ≠ remIdx k := by
                  intro h; have hv := congrArg Fin.val h; unfold remIdx at hv
                  by_cases hk : k.val < j0.val <;> simp [hk] at hv <;> omega
                simp [hne]
              rw [finSum_congr hz, finSum_const_zero, Field.add_zero]; simp
            · simp only [hj, ↓reduceIte, Field.zero_add]
              by_cases hlt : j.val < j0.val
              · let k0 : Fin n' := ⟨j.val, by have := j0.isLt; omega⟩
                have hmatch : ∀ k : Fin n',
                    (if j = remIdx k then f (remIdx k) else 0) = if k = k0 then f j else 0 := by
                  intro k
                  by_cases hk : k = k0
                  · subst hk; have heq : remIdx k0 = j := Fin.ext (by unfold remIdx; simp [k0, hlt])
                    simp [heq]
                  · have hne : j ≠ remIdx k := by
                      intro h; apply hk; apply Fin.ext; have hv := congrArg Fin.val h
                      unfold remIdx at hv; by_cases hkl : k.val < j0.val <;> simp [hkl] at hv <;> (dsimp [k0]; omega)
                    simp [hk, hne]
                rw [finSum_congr hmatch, finSum_ite_eq n' k0]
              · let k0 : Fin n' := ⟨j.val - 1, by
                  have := j.isLt; have hne : j.val ≠ j0.val := fun h => hj (Fin.ext h); omega⟩
                have hmatch : ∀ k : Fin n',
                    (if j = remIdx k then f (remIdx k) else 0) = if k = k0 then f j else 0 := by
                  intro k
                  by_cases hk : k = k0
                  · subst hk
                    have hne_val : j.val ≠ j0.val := fun h => hj (Fin.ext h)
                    have hnot : ¬ (k0.val < j0.val) := by dsimp [k0]; omega
                    have heq : remIdx k0 = j := Fin.ext (by unfold remIdx; simp [hnot, k0]; omega)
                    simp [heq]
                  · have hne : j ≠ remIdx k := by
                      intro h; apply hk; apply Fin.ext; have hv := congrArg Fin.val h
                      unfold remIdx at hv; by_cases hkl : k.val < j0.val <;> simp [hkl] at hv <;> (dsimp [k0]; omega)
                    simp [hk, hne]
                rw [finSum_congr hmatch, finSum_ite_eq n' k0]
          rw [finSum_congr h1, finSum_add, finSum_ite_eq (n' + 1) j0 (fun _ => f j0), finSum_swap]
          congr 1; apply finSum_congr; intro k
          exact finSum_ite_eq (n' + 1) (remIdx k) (fun _ => f (remIdx k))
        refine ⟨x, ⟨remIdx ky, by rw [hx_rem ky]; exact hky⟩, fun i => ?_⟩
        by_cases hi : i.val = 0
        · have hieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
          rw [hieq, hsplit, hx_j0]
          have hrem : finSum n' (fun k => M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k) * x (remIdx k)) =
                      finSum n' (fun k => M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k) * y k) :=
            finSum_congr (fun k => by rw [hx_rem k])
          rw [hrem]
          dsimp only [xj0]
          change c0 * -(c0Inv * finSum n' (fun k => M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k) * y k)) +
                 finSum n' (fun k => M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k) * y k) = 0
          rw [Field.mul_neg, ← Field.mul_assoc, Field.mul_inv_cancel c0 hj0, Field.one_mul, Field.neg_add_cancel]
        · let i' : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
          have hieq : i = i'.succ := Fin.ext (by dsimp [i']; omega)
          rw [hieq, hsplit, hx_j0]
          have hrem : finSum n' (fun k => M i'.succ (remIdx k) * x (remIdx k)) =
                      finSum n' (fun k => M i'.succ (remIdx k) * y k) :=
            finSum_congr (fun k => by rw [hx_rem k])
          rw [hrem]
          dsimp only [xj0]
          rw [Field.mul_neg, ← Field.mul_assoc, ← finSum_mul_left, Field.add_comm,
              ← Field.sub_eq_add_neg, ← finSum_sub]
          have hmatch : finSum n' (fun k => M i'.succ (remIdx k) * y k -
                                            M i'.succ j0 * c0Inv * (M ⟨0, Nat.zero_lt_succ m⟩ (remIdx k) * y k)) =
                        finSum n' (fun k => M' i' k * y k) := by
            apply finSum_congr; intro k; dsimp only [M']
            rw [Field.sub_mul, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc]
          rw [hmatch]; exact hMy i'
      · have h0 : ∀ j : Fin (n' + 1), M ⟨0, Nat.zero_lt_succ m⟩ j = 0 := fun j =>
          Classical.byContradiction (fun hne => hrow ⟨j, hne⟩)
        obtain ⟨x, hx0, hMx⟩ := ih (n' + 1) (by omega) (fun i => M i.succ)
        refine ⟨x, hx0, fun i => ?_⟩
        by_cases hi : i.val = 0
        · have hieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
          rw [hieq, finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro j; rw [h0 j, Field.zero_mul]
        · let i' : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
          have hieq : i = i'.succ := Fin.ext (by dsimp [i']; omega)
          rw [hieq]; exact hMx i'

/-- **Square-Matrix Rank-Nullity (`square_inj_of_surj`):**
If a square matrix `A : Fin n → Fin n → F` defines a surjective linear map `F^n → F^n`,
then it is ALSO injective! (Proof: if `A x = 0` with `x ≠ 0`, then `Aᵀ` has a nonzero kernel
vector `y`? Even simpler: apply `exists_nonzero_kernel_field` to `Aᵀ`! No, if `A x = 0` with `x j0 ≠ 0`,
column `j0` is a linear combination of the other `n - 1` columns, so the image of `A` lies in
the span of `n - 1` columns; by `exists_nonzero_kernel_field` on those `n - 1` rows (transposed),
there is a nonzero `y : Fin n → F` orthogonal to all `n - 1` columns, hence orthogonal to all `n` columns,
contradicting surjectivity onto `y` (or onto `e_{i0}` where `y i0 ≠ 0`)!) -/
theorem square_mat_inj_of_surj {n : Nat} (A : Fin n → Fin n → F)
    (hsurj : ∀ b : Fin n → F, ∃ x : Fin n → F, ∀ i, finSum n (fun j => A i j * x j) = b i) :
    ∀ x : Fin n → F, (∀ i, finSum n (fun j => A i j * x j) = 0) → ∀ j, x j = 0 := by
  intro x hAx
  apply Classical.byContradiction
  intro hne
  have hex : ∃ j0 : Fin n, x j0 ≠ 0 := by
    apply Classical.byContradiction; intro h; apply hne; intro j
    exact Classical.byContradiction (fun hj => h ⟨j, hj⟩)
  obtain ⟨j0, hj0⟩ := hex
  cases n with
  | zero => exact Fin.elim0 j0
  | succ n' =>
    let remIdx : Fin n' → Fin (n' + 1) := fun k =>
      if h : k.val < j0.val then ⟨k.val, by have := j0.isLt; omega⟩
      else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
    -- Find nonzero `y : Fin (n' + 1) → F` orthogonal to all columns `remIdx k` (`n' < n' + 1`)!
    obtain ⟨y, ⟨i0, hi0⟩, hy⟩ :=
      exists_nonzero_kernel_field n' (n' + 1) (by omega) (fun k i => A i (remIdx k))
    -- Wait: `y` is also orthogonal to column `j0`, because `∑_j A i j * x j = 0`!
    have hy_all : ∀ j : Fin (n' + 1), finSum (n' + 1) (fun i => y i * A i j) = 0 := by
      -- First check `∑_i y i * A i (remIdx k) = 0`
      have hy_rem : ∀ k : Fin n', finSum (n' + 1) (fun i => y i * A i (remIdx k)) = 0 := by
        intro k
        have hk := hy k
        rw [finSum_congr (fun i => Field.mul_comm (y i) (A i (remIdx k)))]
        exact hk
      -- Now deduce `∑_i y i * A i j0 = 0` from `∑_i y i * (∑_j A i j * x j) = 0`!
      have htot : finSum (n' + 1) (fun j => finSum (n' + 1) (fun i => y i * A i j) * x j) = 0 := by
        have h1 : finSum (n' + 1) (fun i => y i * finSum (n' + 1) (fun j => A i j * x j)) = 0 := by
          rw [finSum_congr (fun i => by rw [hAx i, Field.mul_zero]), finSum_const_zero]
        rw [← h1]
        have h2 : finSum (n' + 1) (fun i => y i * finSum (n' + 1) (fun j => A i j * x j)) =
                  finSum (n' + 1) (fun i => finSum (n' + 1) (fun j => y i * A i j * x j)) := by
          apply finSum_congr; intro i
          rw [← finSum_mul_left]; apply finSum_congr; intro j; rw [Field.mul_assoc]
        rw [h2, finSum_swap]
        apply finSum_congr; intro j; rw [finSum_mul_right]
      -- Split `htot` into `j = j0` and `j ≠ j0` (every `j ≠ j0` is `remIdx k`!)
      have hother : ∀ j : Fin (n' + 1), j ≠ j0 → finSum (n' + 1) (fun i => y i * A i j) = 0 := by
        intro j hne_j
        by_cases hlt : j.val < j0.val
        · let k : Fin n' := ⟨j.val, by have := j0.isLt; omega⟩
          have hk : remIdx k = j := Fin.ext (by unfold remIdx; simp [k, hlt])
          rw [← hk]; exact hy_rem k
        · let k : Fin n' := ⟨j.val - 1, by
            have := j.isLt; have hnv : j.val ≠ j0.val := fun h => hne_j (Fin.ext h); omega⟩
          have hnot : ¬ (k.val < j0.val) := by
            have hnv : j.val ≠ j0.val := fun h => hne_j (Fin.ext h); dsimp [k]; omega
          have hk : remIdx k = j := Fin.ext (by
            have hnv : j.val ≠ j0.val := fun h => hne_j (Fin.ext h)
            unfold remIdx; simp [hnot, k]; omega)
          rw [← hk]; exact hy_rem k
      have hy_j0 : finSum (n' + 1) (fun i => y i * A i j0) = 0 := by
        have hpt : ∀ j : Fin (n' + 1),
            finSum (n' + 1) (fun i => y i * A i j) * x j =
            if j = j0 then finSum (n' + 1) (fun i => y i * A i j0) * x j0 else 0 := by
          intro j
          by_cases hj : j = j0
          · subst hj; simp
          · simp [hj, hother j hj, Field.zero_mul]
        rw [finSum_congr hpt, finSum_ite_eq (n' + 1) j0] at htot
        rcases Field.mul_eq_zero htot with h | h
        · exact h
        · exact absurd h hj0
      intro j
      by_cases hj : j = j0
      · subst hj; exact hy_j0
      · exact hother j hj
    -- Contradiction: pick `b i = if i = i0 then 1 else 0`, by surjectivity `A u = b`, so `y i0 = y · b = y · A u = 0`!
    obtain ⟨u, hu⟩ := hsurj (fun i => if i = i0 then 1 else 0)
    have hdot : finSum (n' + 1) (fun i => y i * (if i = i0 then 1 else 0)) = 0 := by
      have h1 : ∀ i, y i * (if i = i0 then (1 : F) else 0) = y i * finSum (n' + 1) (fun j => A i j * u j) :=
        fun i => by rw [hu i]
      rw [finSum_congr h1]
      have h2 : finSum (n' + 1) (fun i => y i * finSum (n' + 1) (fun j => A i j * u j)) =
                finSum (n' + 1) (fun i => finSum (n' + 1) (fun j => y i * A i j * u j)) := by
        apply finSum_congr; intro i; rw [← finSum_mul_left]; apply finSum_congr; intro j; rw [Field.mul_assoc]
      rw [h2, finSum_swap]
      rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
      intro j; rw [finSum_mul_right, hy_all j, Field.zero_mul]
    have hval : finSum (n' + 1) (fun i => y i * (if i = i0 then (1 : F) else 0)) = y i0 := by
      have hpt : ∀ i : Fin (n' + 1), y i * (if i = i0 then (1 : F) else 0) = if i = i0 then y i else 0 := by
        intro i; by_cases h : i = i0 <;> simp [h, Field.mul_one, Field.mul_zero]
      rw [finSum_congr hpt, finSum_ite_eq (n' + 1) i0 y]
    rw [hval] at hdot
    exact hi0 hdot

/-- **Dual Square-Matrix Rank-Nullity (`square_mat_surj_of_inj`):**
If a square matrix `A : Fin n → Fin n → F` is injective, then it is ALSO surjective! -/
theorem square_mat_surj_of_inj {n : Nat} (A : Fin n → Fin n → F)
    (hinj : ∀ x : Fin n → F, (∀ i, finSum n (fun j => A i j * x j) = 0) → ∀ j, x j = 0) :
    ∀ b : Fin n → F, ∃ x : Fin n → F, ∀ i, finSum n (fun j => A i j * x j) = b i := by
  intro b
  -- Augmented `n × (n + 1)` matrix `[A | -b]` has a nonzero right kernel vector `(x, λ)`!
  let M : Fin n → Fin (n + 1) → F := fun i j =>
    if h : j.val < n then A i ⟨j.val, h⟩ else -(b i)
  obtain ⟨v, ⟨j0, hj0⟩, hMv⟩ := exists_nonzero_kernel_field n (n + 1) (Nat.lt_succ_self n) M
  let lam := v ⟨n, Nat.lt_succ_self n⟩
  have hrow : ∀ i : Fin n, finSum n (fun j => A i j * v j.castSucc) = lam * b i := by
    intro i
    have hi := hMv i
    rw [finSum_succ] at hi
    have hpref : finSum n (fun j => M i j.castSucc * v j.castSucc) =
                 finSum n (fun j => A i j * v j.castSucc) := by
      apply finSum_congr; intro j; dsimp only [M]; simp [Fin.castSucc, j.isLt]
    have hlast : M i ⟨n, Nat.lt_succ_self n⟩ * v ⟨n, Nat.lt_succ_self n⟩ = -(lam * b i) := by
      dsimp only [M, lam]; simp [Field.neg_mul, Field.mul_comm]
    change finSum n (fun j => M i j.castSucc * v j.castSucc) +
           M i ⟨n, Nat.lt_succ_self n⟩ * v ⟨n, Nat.lt_succ_self n⟩ = 0 at hi
    rw [hpref, hlast] at hi
    have hadd := congrArg (fun z => z + lam * b i) hi
    rw [Field.add_assoc, Field.neg_add_cancel, Field.add_zero, Field.zero_add] at hadd
    exact hadd
  have hlam_ne : lam ≠ 0 := by
    intro hlam0
    have hx0 : ∀ j : Fin n, v j.castSucc = 0 :=
      hinj (fun j => v j.castSucc)
        (fun i => by rw [hrow i, hlam0, Field.zero_mul])
    by_cases hj : j0.val < n
    · have hjeq : (⟨j0.val, hj⟩ : Fin n).castSucc = j0 := Fin.ext rfl
      rw [← hjeq] at hj0; exact hj0 (hx0 ⟨j0.val, hj⟩)
    · have hjeq : j0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have hlt := j0.isLt; dsimp; omega)
      rw [hjeq] at hj0; exact hj0 hlam0
  refine ⟨fun j => Field.inv lam * v j.castSucc, fun i => ?_⟩
  have h1 : finSum n (fun j => A i j * (Field.inv lam * v j.castSucc)) =
            Field.inv lam * finSum n (fun j => A i j * v j.castSucc) := by
    rw [← finSum_mul_left]; apply finSum_congr; intro j
    rw [← Field.mul_assoc, Field.mul_comm (A i j) (Field.inv lam), Field.mul_assoc]
  rw [h1, hrow i, ← Field.mul_assoc, Field.mul_comm (Field.inv lam) lam,
      Field.mul_inv_cancel lam hlam_ne, Field.one_mul]

end FiniteDimLinAlg

end BoundaryBorderRank
