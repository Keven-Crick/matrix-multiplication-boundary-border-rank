import BoundaryBorderRank.FPS

/-!
# Algebraic Border-Rank Combinators & Degree-`D` Polynomial Helpers (`BorderOps`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Provides universal characteristic-free combinators for `HasBorderRankGen`:
- `fpsShiftUp`: exact multiplication by `t^s` on `FPS F`.
- `hasBorderRankGen_zero`, `hasBorderRankGen_single`, `hasBorderRankGen_mono`,
  `hasBorderRankGen_add`, `hasBorderRankGen_finSum`, `hasBorderRankGen_linear_map`,
  `hasBorderRankGen_cycle_ABC`, `hasBorderRankGen_embed`.
- `hasBorderRankGen_of_intPoly`: lifts any exact `Z[t]` polynomial degeneration to EVERY field `F`.
- Clean degree-0/1/2/3 `fpsMul` evaluation formulas for symbolic `Z[t]` degenerations.
-/

namespace BoundaryBorderRank

section BorderOps

variable {F : Type} [Field F]

/-- Finite sum of natural numbers over `Fin n`. -/
def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSumNat_const (n c : Nat) : finSumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ n ih =>
    unfold finSumNat
    rw [ih, Nat.succ_mul]

/-! ## Exact Shift-Up (`t^s * f`) on `FPS F` -/

def fpsShiftUp (s : Nat) (f : FPS F) : FPS F :=
  fun d => if d < s then 0 else f (d - s)

theorem fpsShiftUp_lt (s : Nat) (f : FPS F) {d : Nat} (hd : d < s) :
    fpsShiftUp s f d = 0 := by
  unfold fpsShiftUp; simp [hd]

theorem fpsShiftUp_ge (s : Nat) (f : FPS F) {d : Nat} (hd : s ≤ d) :
    fpsShiftUp s f d = f (d - s) := by
  unfold fpsShiftUp
  have hnot : ¬ (d < s) := by omega
  simp [hnot]

theorem fpsMul_shiftUp_left (s : Nat) (f g : FPS F) (d : Nat) :
    fpsMul (fpsShiftUp s f) g d = fpsShiftUp s (fpsMul f g) d := by
  unfold fpsMul
  by_cases hd : d < s
  · rw [fpsShiftUp_lt s _ hd]
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero (d + 1)
    · intro k
      have hk : k.val < s := by have := k.isLt; omega
      rw [fpsShiftUp_lt s f hk, Field.zero_mul]
  · have hge : s ≤ d := by omega
    rw [fpsShiftUp_ge s _ hge]
    have hd_eq : d + 1 = s + (d - s + 1) := by omega
    have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (fn : Nat → F),
        finSum n1 (fun k => fn k.val) = finSum n2 (fun k => fn k.val) := by
      intro n1 n2 he fn; subst he; rfl
    rw [hcast (d + 1) (s + (d - s + 1)) hd_eq (fun k => fpsShiftUp s f k * g (d - k))]
    rw [finSum_add_split s (d - s + 1)]
    have hfirst : finSum s (fun i => fpsShiftUp s f i.val * g (d - i.val)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero s
      · intro i; rw [fpsShiftUp_lt s f i.isLt, Field.zero_mul]
    rw [hfirst, Field.zero_add]
    apply finSum_congr; intro j
    dsimp only
    rw [fpsShiftUp_ge s f (by omega)]
    have h1 : s + j.val - s = j.val := by omega
    have h2 : d - (s + j.val) = d - s - j.val := by omega
    rw [h1, h2]

theorem fpsMul_shiftUp_right (s : Nat) (f g : FPS F) (d : Nat) :
    fpsMul f (fpsShiftUp s g) d = fpsShiftUp s (fpsMul f g) d := by
  rw [fpsMul_comm, fpsMul_shiftUp_left]
  unfold fpsShiftUp
  by_cases hd : d < s
  · simp [hd]
  · simp only [hd, ↓reduceIte]; exact fpsMul_comm g f (d - s)

theorem fpsTensorEvalGen_shiftUp {dA dB dC r : Nat} (s : Nat)
    (a : Fin r → Fin dA → FPS F) (b : Fin r → Fin dB → FPS F) (c : Fin r → Fin dC → FPS F)
    (x : Fin dA) (y : Fin dB) (z : Fin dC) (d : Nat) :
    fpsTensorEvalGen r (fun k i => fpsShiftUp s (a k i)) b c x y z d =
    fpsShiftUp s (fpsTensorEvalGen r a b c x y z) d := by
  unfold fpsTensorEvalGen
  by_cases hd : d < s
  · rw [fpsShiftUp_lt s _ hd]
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero r
    · intro k
      have h1 : fpsMul (fpsShiftUp s (a k x)) (b k y) = fpsShiftUp s (fpsMul (a k x) (b k y)) :=
        funext (fpsMul_shiftUp_left s (a k x) (b k y))
      change fpsMul (fpsMul (fpsShiftUp s (a k x)) (b k y)) (c k z) d = 0
      rw [h1, fpsMul_shiftUp_left, fpsShiftUp_lt s _ hd]
  · have hge : s ≤ d := by omega
    rw [fpsShiftUp_ge s _ hge]
    apply finSum_congr; intro k
    have h1 : fpsMul (fpsShiftUp s (a k x)) (b k y) = fpsShiftUp s (fpsMul (a k x) (b k y)) :=
      funext (fpsMul_shiftUp_left s (a k x) (b k y))
    change fpsMul (fpsMul (fpsShiftUp s (a k x)) (b k y)) (c k z) d = _
    rw [h1, fpsMul_shiftUp_left, fpsShiftUp_ge s _ hge]

theorem hasBorderRankGen_raise_deg {dA dB dC r : Nat} {T : Fin dA → Fin dB → Fin dC → F}
    {D1 D2 : Nat} (hle : D1 ≤ D2)
    (a : Fin r → Fin dA → FPS F) (b : Fin r → Fin dB → FPS F) (c : Fin r → Fin dC → FPS F)
    (hlo : ∀ x y z, ∀ d < D1, fpsTensorEvalGen r a b c x y z d = 0)
    (hhi : ∀ x y z, fpsTensorEvalGen r a b c x y z D1 = T x y z) :
    let a' := fun k i => fpsShiftUp (D2 - D1) (a k i)
    (∀ x y z, ∀ d < D2, fpsTensorEvalGen r a' b c x y z d = 0) ∧
    (∀ x y z, fpsTensorEvalGen r a' b c x y z D2 = T x y z) := by
  intro a'
  constructor
  · intro x y z d hd
    rw [fpsTensorEvalGen_shiftUp]
    by_cases h1 : d < D2 - D1
    · exact fpsShiftUp_lt _ _ h1
    · rw [fpsShiftUp_ge _ _ (by omega)]
      exact hlo x y z (d - (D2 - D1)) (by omega)
  · intro x y z
    rw [fpsTensorEvalGen_shiftUp, fpsShiftUp_ge _ _ (by omega)]
    have hsub : D2 - (D2 - D1) = D1 := by omega
    rw [hsub]; exact hhi x y z

/-! ## Universal Combinators for `HasBorderRankGen` -/

theorem hasBorderRankGen_zero {dA dB dC : Nat} :
    HasBorderRankGen (F := F) (fun (_ : Fin dA) (_ : Fin dB) (_ : Fin dC) => (0 : F)) 0 :=
  ⟨0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
   fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
   fun _ _ _ => rfl⟩

theorem hasBorderRankGen_single {dA dB dC : Nat}
    (u : Fin dA → F) (v : Fin dB → F) (w : Fin dC → F) :
    HasBorderRankGen (F := F) (fun x y z => u x * v y * w z) 1 := by
  refine ⟨0, fun _ x => fpsConst (u x), fun _ y => fpsConst (v y), fun _ z => fpsConst (w z),
    fun _ _ _ _ h => absurd h (Nat.not_lt_zero _), fun x y z => ?_⟩
  unfold fpsTensorEvalGen fpsMul fpsConst
  simp [finSum, Field.zero_add]

theorem hasBorderRankGen_mono {dA dB dC r1 r2 : Nat} {T : Fin dA → Fin dB → Fin dC → F}
    (h : HasBorderRankGen T r1) (hle : r1 ≤ r2) : HasBorderRankGen T r2 := by
  obtain ⟨D, a, b, c, hlo, hhi⟩ := h
  let a' : Fin r2 → Fin dA → FPS F := fun k i => if hk : k.val < r1 then a ⟨k.val, hk⟩ i else fpsZero
  let b' : Fin r2 → Fin dB → FPS F := fun k j => if hk : k.val < r1 then b ⟨k.val, hk⟩ j else fpsZero
  let c' : Fin r2 → Fin dC → FPS F := fun k l => if hk : k.val < r1 then c ⟨k.val, hk⟩ l else fpsZero
  have heval : ∀ x y z d, fpsTensorEvalGen r2 a' b' c' x y z d = fpsTensorEvalGen r1 a b c x y z d := by
    intro x y z d
    unfold fpsTensorEvalGen
    have hsplit : ∀ (m : Nat) (hm : m ≤ r2), r1 ≤ m →
        finSum m (fun k => fpsMul (fpsMul (a' ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ x)
                                          (b' ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ y))
                                  (c' ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩ z) d) =
        finSum r1 (fun k => fpsMul (fpsMul (a k x) (b k y)) (c k z) d) := by
      intro m
      induction m with
      | zero =>
        intro _ hge
        have hr1 : r1 = 0 := by omega
        subst hr1; rfl
      | succ m ihm =>
        intro hm hge
        by_cases hmr1 : r1 = m + 1
        · subst hmr1
          apply finSum_congr; intro k
          dsimp only [a', b', c']; simp [k.isLt]
        · rw [finSum_succ]
          have hprev : finSum m (fun k =>
              fpsMul (fpsMul (a' ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt (Nat.le_succ m)) hm⟩ x)
                             (b' ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt (Nat.le_succ m)) hm⟩ y))
                     (c' ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt (Nat.le_succ m)) hm⟩ z) d) =
              finSum r1 (fun k => fpsMul (fpsMul (a k x) (b k y)) (c k z) d) :=
            ihm (by omega) (by omega)
          have hcast : finSum m (fun i : Fin m =>
              fpsMul (fpsMul (a' ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hm⟩ x)
                             (b' ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hm⟩ y))
                     (c' ⟨i.castSucc.val, Nat.lt_of_lt_of_le i.castSucc.isLt hm⟩ z) d) =
              finSum m (fun k =>
                fpsMul (fpsMul (a' ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt (Nat.le_succ m)) hm⟩ x)
                               (b' ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt (Nat.le_succ m)) hm⟩ y))
                       (c' ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.isLt (Nat.le_succ m)) hm⟩ z) d) :=
            finSum_congr (fun _ => rfl)
          rw [hcast, hprev]
          have hnot : ¬ (m < r1) := by omega
          have hlast : a' ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ x = fpsZero := by
            dsimp only [a']; simp [hnot]
          change finSum r1 (fun k => fpsMul (fpsMul (a k x) (b k y)) (c k z) d) +
                 fpsMul (fpsMul (a' ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ x)
                                (b' ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ y))
                        (c' ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ z) d = _
          rw [hlast]
          have h1 : fpsMul fpsZero (b' ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ y) = fpsZero :=
            funext (fpsZero_mul _)
          rw [h1, fpsZero_mul, Field.add_zero]
    exact hsplit r2 (Nat.le_refl r2) hle
  refine ⟨D, a', b', c', fun x y z d hd => by rw [heval]; exact hlo x y z d hd,
          fun x y z => by rw [heval]; exact hhi x y z⟩

/-- Subadditivity of border rank over any field `F`: `R_bar(T1 + T2) ≤ r1 + r2`. -/
theorem hasBorderRankGen_add {dA dB dC r1 r2 : Nat}
    {T1 T2 : Fin dA → Fin dB → Fin dC → F}
    (h1 : HasBorderRankGen T1 r1) (h2 : HasBorderRankGen T2 r2) :
    HasBorderRankGen (fun x y z => T1 x y z + T2 x y z) (r1 + r2) := by
  obtain ⟨D1, a1, b1, c1, hlo1, hhi1⟩ := h1
  obtain ⟨D2, a2, b2, c2, hlo2, hhi2⟩ := h2
  let D := max D1 D2
  obtain ⟨hlo1', hhi1'⟩ := hasBorderRankGen_raise_deg (Nat.le_max_left D1 D2) a1 b1 c1 hlo1 hhi1
  obtain ⟨hlo2', hhi2'⟩ := hasBorderRankGen_raise_deg (Nat.le_max_right D1 D2) a2 b2 c2 hlo2 hhi2
  let a1' := fun k i => fpsShiftUp (D - D1) (a1 k i)
  let a2' := fun k i => fpsShiftUp (D - D2) (a2 k i)
  let a : Fin (r1 + r2) → Fin dA → FPS F := fun k i =>
    if hk : k.val < r1 then a1' ⟨k.val, hk⟩ i else a2' ⟨k.val - r1, by have := k.isLt; omega⟩ i
  let b : Fin (r1 + r2) → Fin dB → FPS F := fun k j =>
    if hk : k.val < r1 then b1 ⟨k.val, hk⟩ j else b2 ⟨k.val - r1, by have := k.isLt; omega⟩ j
  let c : Fin (r1 + r2) → Fin dC → FPS F := fun k l =>
    if hk : k.val < r1 then c1 ⟨k.val, hk⟩ l else c2 ⟨k.val - r1, by have := k.isLt; omega⟩ l
  have hsum : ∀ x y z d,
      fpsTensorEvalGen (r1 + r2) a b c x y z d =
      fpsTensorEvalGen r1 a1' b1 c1 x y z d + fpsTensorEvalGen r2 a2' b2 c2 x y z d := by
    intro x y z d
    unfold fpsTensorEvalGen
    rw [finSum_add_split r1 r2]
    congr 1
    · apply finSum_congr; intro k; dsimp only [a, b, c]; simp [k.isLt]
    · apply finSum_congr; intro k; dsimp only [a, b, c]
      have hnot : ¬ (r1 + k.val < r1) := by omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨r1 + k.val - r1, by have := k.isLt; omega⟩ : Fin r2) = k := Fin.ext (by dsimp; omega)
      rw [hsub]
  refine ⟨D, a, b, c, fun x y z d hd => ?_, fun x y z => ?_⟩
  · rw [hsum, hlo1' x y z d hd, hlo2' x y z d hd, Field.add_zero]
  · rw [hsum, hhi1' x y z, hhi2' x y z]

/-- Finite subadditivity of border rank over `Fin m`. -/
theorem hasBorderRankGen_finSum {dA dB dC : Nat} :
    ∀ (m : Nat) (T : Fin m → Fin dA → Fin dB → Fin dC → F) (r : Fin m → Nat),
      (∀ i, HasBorderRankGen (T i) (r i)) →
      HasBorderRankGen (fun x y z => finSum m (fun i => T i x y z)) (finSumNat m r) := by
  intro m; induction m with
  | zero => intro _ _ _; exact hasBorderRankGen_zero
  | succ m ihm =>
    intro T r hT
    have hprev := ihm (fun i => T i.castSucc) (fun i => r i.castSucc) (fun i => hT i.castSucc)
    have hlast := hT ⟨m, Nat.lt_succ_self m⟩
    have hadd := hasBorderRankGen_add hprev hlast
    have heq : (fun x y z => finSum (m + 1) (fun i => T i x y z)) =
               (fun x y z => finSum m (fun i => T i.castSucc x y z) + T ⟨m, Nat.lt_succ_self m⟩ x y z) := by
      funext x y z; rw [finSum_succ]
    rw [heq]; exact hadd

/-- Functoriality of `HasBorderRankGen` under linear maps `(LA, LB, LC)` (handles embeddings, relabelings, projections). -/
theorem hasBorderRankGen_linear_map {dA dB dC dA' dB' dC' r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (LA : Fin dA' → Fin dA → F) (LB : Fin dB' → Fin dB → F) (LC : Fin dC' → Fin dC → F)
    (h : HasBorderRankGen T r) :
    HasBorderRankGen (fun x' y' z' =>
      finSum dA (fun x => finSum dB (fun y => finSum dC (fun z =>
        LA x' x * LB y' y * LC z' z * T x y z)))) r := by
  obtain ⟨D, a, b, c, hlo, hhi⟩ := h
  let a' : Fin r → Fin dA' → FPS F := fun k x' d => finSum dA (fun x => LA x' x * a k x d)
  let b' : Fin r → Fin dB' → FPS F := fun k y' d => finSum dB (fun y => LB y' y * b k y d)
  let c' : Fin r → Fin dC' → FPS F := fun k z' d => finSum dC (fun z => LC z' z * c k z d)
  have hmul_sc_l : ∀ (s : F) (f g : FPS F) (d : Nat),
      fpsMul (fun n => s * f n) g d = s * fpsMul f g d := fun s f g d => by
    unfold fpsMul; rw [← finSum_mul_left]; apply finSum_congr; intro k; rw [Field.mul_assoc]
  have hmul_sc_r : ∀ (s : F) (f g : FPS F) (d : Nat),
      fpsMul f (fun n => s * g n) d = s * fpsMul f g d := fun s f g d => by
    rw [fpsMul_comm, hmul_sc_l, fpsMul_comm]
  have heval : ∀ x' y' z' d,
      fpsTensorEvalGen r a' b' c' x' y' z' d =
      finSum dA (fun x => finSum dB (fun y => finSum dC (fun z =>
        LA x' x * LB y' y * LC z' z * fpsTensorEvalGen r a b c x y z d))) := by
    intro x' y' z' d
    unfold fpsTensorEvalGen
    have hterm : ∀ k : Fin r,
        fpsMul (fpsMul (a' k x') (b' k y')) (c' k z') d =
        finSum dA (fun x => finSum dB (fun y => finSum dC (fun z =>
          LA x' x * LB y' y * LC z' z * fpsMul (fpsMul (a k x) (b k y)) (c k z) d))) := by
      intro k
      have hab : fpsMul (a' k x') (b' k y') =
          fun n => finSum dA (fun x => finSum dB (fun y => LA x' x * LB y' y * fpsMul (a k x) (b k y) n)) := by
        funext n
        change fpsMul (fun t => finSum dA (fun x => LA x' x * a k x t))
                      (fun t => finSum dB (fun y => LB y' y * b k y t)) n = _
        rw [fpsMul_finSum_left]; apply finSum_congr; intro x
        rw [fpsMul_finSum_right]; apply finSum_congr; intro y
        rw [hmul_sc_l, hmul_sc_r, Field.mul_assoc]
      rw [hab]
      change fpsMul (fun n => finSum dA (fun x => finSum dB (fun y => LA x' x * LB y' y * fpsMul (a k x) (b k y) n)))
                    (fun n => finSum dC (fun z => LC z' z * c k z n)) d = _
      rw [fpsMul_finSum_left]; apply finSum_congr; intro x
      rw [fpsMul_finSum_left]; apply finSum_congr; intro y
      rw [fpsMul_finSum_right]; apply finSum_congr; intro z
      rw [hmul_sc_l, hmul_sc_r, ← Field.mul_assoc]
    rw [finSum_congr hterm, finSum_swap]
    apply finSum_congr; intro x
    rw [finSum_swap]; apply finSum_congr; intro y
    rw [finSum_swap]; apply finSum_congr; intro z
    rw [← finSum_mul_left]
  refine ⟨D, a', b', c', fun x' y' z' d hd => ?_, fun x' y' z' => ?_⟩
  · rw [heval]
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero _
    · intro x
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero _
      · intro y
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero _
        · intro z; rw [hlo x y z d hd, Field.mul_zero]
  · rw [heval]
    apply finSum_congr; intro x
    apply finSum_congr; intro y
    apply finSum_congr; intro z
    rw [hhi x y z]

/-- Cyclic mode rotation `(A, B, C) → (B, C, A)` preserves border rank. -/
theorem hasBorderRankGen_cycle_ABC {dA dB dC r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (h : HasBorderRankGen T r) :
    HasBorderRankGen (fun y z x => T x y z) r := by
  obtain ⟨D, a, b, c, hlo, hhi⟩ := h
  have hcomm : ∀ y z x d,
      fpsTensorEvalGen r b c a y z x d = fpsTensorEvalGen r a b c x y z d := by
    intro y z x d; unfold fpsTensorEvalGen
    apply finSum_congr; intro k
    rw [fpsMul_comm (fpsMul (b k y) (c k z)) (a k x), ← fpsMul_assoc]
  exact ⟨D, b, c, a, fun y z x d hd => by rw [hcomm]; exact hlo x y z d hd,
         fun y z x => by rw [hcomm]; exact hhi x y z⟩

/-- Reindexing along explicit coordinate maps `(fA, fB, fC)` preserves border rank. -/
theorem hasBorderRankGen_embed {dA dB dC dA' dB' dC' r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (fA : Fin dA → Fin dA') (fB : Fin dB → Fin dB') (fC : Fin dC → Fin dC')
    (h : HasBorderRankGen T r) :
    HasBorderRankGen (fun x' y' z' =>
      finSum dA (fun x => finSum dB (fun y => finSum dC (fun z =>
        (if x' = fA x ∧ y' = fB y ∧ z' = fC z then T x y z else 0))))) r := by
  let LA : Fin dA' → Fin dA → F := fun x' x => if x' = fA x then 1 else 0
  let LB : Fin dB' → Fin dB → F := fun y' y => if y' = fB y then 1 else 0
  let LC : Fin dC' → Fin dC → F := fun z' z => if z' = fC z then 1 else 0
  have hlm := hasBorderRankGen_linear_map LA LB LC h
  have heq : (fun x' y' z' =>
      finSum dA (fun x => finSum dB (fun y => finSum dC (fun z =>
        LA x' x * LB y' y * LC z' z * T x y z)))) =
      (fun x' y' z' =>
        finSum dA (fun x => finSum dB (fun y => finSum dC (fun z =>
          if x' = fA x ∧ y' = fB y ∧ z' = fC z then T x y z else 0)))) := by
    funext x' y' z'
    apply finSum_congr; intro x
    apply finSum_congr; intro y
    apply finSum_congr; intro z
    dsimp only [LA, LB, LC]
    by_cases hx : x' = fA x <;> by_cases hy : y' = fB y <;> by_cases hz : z' = fC z <;>
      simp [hx, hy, hz, Field.one_mul, Field.zero_mul, Field.mul_zero]
  rw [heq] at hlm; exact hlm

/-- Reindexing along explicit coordinate maps `(eA, eB, eC)` preserves border rank. -/
theorem hasBorderRankGen_reindex {dA dB dC dA' dB' dC' r : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (eA : Fin dA' → Fin dA) (eB : Fin dB' → Fin dB) (eC : Fin dC' → Fin dC)
    (h : HasBorderRankGen T r) :
    HasBorderRankGen (fun x' y' z' => T (eA x') (eB y') (eC z')) r := by
  obtain ⟨D, a, b, c, hlo, hhi⟩ := h
  exact ⟨D, fun k x' => a k (eA x'), fun k y' => b k (eB y'), fun k z' => c k (eC z'),
         fun x' y' z' d hd => hlo (eA x') (eB y') (eC z') d hd,
         fun x' y' z' => hhi (eA x') (eB y') (eC z')⟩

/-! ## Exact `Z[t]` Polynomial Degeneration Lift (Valid Over EVERY Field `F`) -/

def intFpsMul (f g : Nat → Int) (d : Nat) : Int :=
  finSumInt (d + 1) (fun k => f k.val * g (d - k.val))

theorem ofInt_intFpsMul (f g : Nat → Int) (d : Nat) :
    Field.ofInt (F := F) (intFpsMul f g d) =
    fpsMul (fun n => Field.ofInt (f n)) (fun n => Field.ofInt (g n)) d := by
  unfold intFpsMul fpsMul
  rw [finSum_ofInt]
  apply finSum_congr; intro k; exact Field.ofInt_mul _ _

def intTensorEval {dA dB dC : Nat} (r : Nat)
    (a : Fin r → Fin dA → Nat → Int) (b : Fin r → Fin dB → Nat → Int) (c : Fin r → Fin dC → Nat → Int)
    (x : Fin dA) (y : Fin dB) (z : Fin dC) (d : Nat) : Int :=
  finSumInt r (fun k => intFpsMul (intFpsMul (a k x) (b k y)) (c k z) d)

/-- Any exact integer polynomial degeneration over `Z[t]` proves `HasBorderRankGen` over EVERY field `F`! -/
theorem hasBorderRankGen_of_intPoly {dA dB dC r D : Nat}
    {TZ : Fin dA → Fin dB → Fin dC → Int}
    (a : Fin r → Fin dA → Nat → Int) (b : Fin r → Fin dB → Nat → Int) (c : Fin r → Fin dC → Nat → Int)
    (hlo : ∀ x y z, ∀ d < D, intTensorEval r a b c x y z d = 0)
    (hhi : ∀ x y z, intTensorEval r a b c x y z D = TZ x y z) :
    HasBorderRankGen (F := F) (fun x y z => Field.ofInt (TZ x y z)) r := by
  refine ⟨D, fun k x d => Field.ofInt (a k x d), fun k y d => Field.ofInt (b k y d),
          fun k z d => Field.ofInt (c k z d), ?_, ?_⟩
  · intro x y z d hd
    have h1 : fpsTensorEvalGen r (fun k x d => Field.ofInt (F := F) (a k x d))
                (fun k y d => Field.ofInt (b k y d)) (fun k z d => Field.ofInt (c k z d)) x y z d =
              Field.ofInt (intTensorEval r a b c x y z d) := by
      unfold fpsTensorEvalGen intTensorEval
      rw [finSum_ofInt]; apply finSum_congr; intro k
      rw [ofInt_intFpsMul]
      have h2 : (fun n => Field.ofInt (F := F) (intFpsMul (a k x) (b k y) n)) =
                fpsMul (fun n => Field.ofInt (a k x n)) (fun n => Field.ofInt (b k y n)) :=
        funext (ofInt_intFpsMul (a k x) (b k y))
      rw [h2]
    rw [h1, hlo x y z d hd, Field.ofInt_zero]
  · intro x y z
    have h1 : fpsTensorEvalGen r (fun k x d => Field.ofInt (F := F) (a k x d))
                (fun k y d => Field.ofInt (b k y d)) (fun k z d => Field.ofInt (c k z d)) x y z D =
              Field.ofInt (intTensorEval r a b c x y z D) := by
      unfold fpsTensorEvalGen intTensorEval
      rw [finSum_ofInt]; apply finSum_congr; intro k
      rw [ofInt_intFpsMul]
      have h2 : (fun n => Field.ofInt (F := F) (intFpsMul (a k x) (b k y) n)) =
                fpsMul (fun n => Field.ofInt (a k x n)) (fun n => Field.ofInt (b k y n)) :=
        funext (ofInt_intFpsMul (a k x) (b k y))
      rw [h2]
    rw [h1, hhi x y z]

/-! ## Exact Degree-0/1/2/3 `fpsMul` Expansion Formulas -/

theorem fpsMul_at_0 (f g : FPS F) :
    fpsMul f g 0 = f 0 * g 0 := by
  unfold fpsMul; simp [finSum, Field.zero_add]

theorem fpsMul_at_1 (f g : FPS F) :
    fpsMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  unfold fpsMul; simp [finSum, Field.zero_add]

theorem fpsMul_at_2 (f g : FPS F) :
    fpsMul f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  unfold fpsMul; simp [finSum, Field.zero_add]

theorem fpsMul_at_3 (f g : FPS F) :
    fpsMul f g 3 = f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0 := by
  unfold fpsMul; simp [finSum, Field.zero_add]

theorem fpsMul3_at_0 (f g h : FPS F) :
    fpsMul (fpsMul f g) h 0 = f 0 * g 0 * h 0 := by
  rw [fpsMul_at_0, fpsMul_at_0]

theorem fpsMul3_at_1 (f g h : FPS F) :
    fpsMul (fpsMul f g) h 1 = f 0 * g 0 * h 1 + (f 0 * g 1 + f 1 * g 0) * h 0 := by
  rw [fpsMul_at_1, fpsMul_at_0, fpsMul_at_1]

theorem fpsMul3_at_2 (f g h : FPS F) :
    fpsMul (fpsMul f g) h 2 =
      f 0 * g 0 * h 2 + (f 0 * g 1 + f 1 * g 0) * h 1 + (f 0 * g 2 + f 1 * g 1 + f 2 * g 0) * h 0 := by
  rw [fpsMul_at_2, fpsMul_at_0, fpsMul_at_1, fpsMul_at_2]

theorem fpsMul3_at_3 (f g h : FPS F) :
    fpsMul (fpsMul f g) h 3 =
      f 0 * g 0 * h 3 +
      (f 0 * g 1 + f 1 * g 0) * h 2 +
      (f 0 * g 2 + f 1 * g 1 + f 2 * g 0) * h 1 +
      (f 0 * g 3 + f 1 * g 2 + f 2 * g 1 + f 3 * g 0) * h 0 := by
  rw [fpsMul_at_3, fpsMul_at_0, fpsMul_at_1, fpsMul_at_2, fpsMul_at_3]

end BorderOps

end BoundaryBorderRank
