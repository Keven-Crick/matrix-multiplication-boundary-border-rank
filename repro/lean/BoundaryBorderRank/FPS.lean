import BoundaryBorderRank.Field

namespace BoundaryBorderRank

section FPS
variable {F : Type} [Field F]

/-! ## Formal Power Series Ring `FPS F := Nat → F` -/

/-- Formal power series `∑_{d=0}^∞ f(d) t^d` over `F`. -/
abbrev FPS (F : Type) := Nat → F

def fpsZero : FPS F := fun _ => 0
def fpsOne : FPS F := fun d => if d = 0 then 1 else 0
def fpsConst (c : F) : FPS F := fun d => if d = 0 then c else 0
def fpsAdd (f g : FPS F) : FPS F := fun d => f d + g d
def fpsNeg (f : FPS F) : FPS F := fun d => -f d
def fpsSub (f g : FPS F) : FPS F := fun d => f d - g d
def fpsMul (f g : FPS F) : FPS F := fun d => finSum (d + 1) (fun k => f k.val * g (d - k.val))
def fpsShift (m : Nat) (f : FPS F) : FPS F := fun d => f (d + m)

theorem fpsMul_zero (f : FPS F) (d : Nat) : fpsMul f fpsZero d = 0 := by
  unfold fpsMul fpsZero
  rw [finSum_congr (g := fun _ => (0 : F))]
  · exact finSum_const_zero (d + 1)
  · intro k; exact Field.mul_zero _

theorem fpsZero_mul (f : FPS F) (d : Nat) : fpsMul fpsZero f d = 0 := by
  unfold fpsMul fpsZero
  rw [finSum_congr (g := fun _ => (0 : F))]
  · exact finSum_const_zero (d + 1)
  · intro k; exact Field.zero_mul _

/-- Well-ordering of `Nat` (pure `Init` replacement for `Nat.find`). -/
theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hkn, hk⟩; exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

theorem fpsMul_one (f : FPS F) (d : Nat) : fpsMul f fpsOne d = f d := by
  unfold fpsMul fpsOne
  rw [finSum_congr (g := fun k : Fin (d + 1) => if k = ⟨d, Nat.lt_succ_self d⟩ then f k.val else 0)]
  · rw [finSum_ite_eq]
  · intro k
    have hiff : d - k.val = 0 ↔ k = ⟨d, Nat.lt_succ_self d⟩ := by
      constructor
      · intro h; exact Fin.ext (by have := k.isLt; dsimp; omega)
      · intro h; rw [h]; simp
    rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
    by_cases hk : k = ⟨d, Nat.lt_succ_self d⟩ <;> simp only [hk, ↓reduceIte, Field.mul_one, Field.mul_zero]

theorem fpsOne_mul (f : FPS F) (d : Nat) : fpsMul fpsOne f d = f d := by
  unfold fpsMul fpsOne
  rw [finSum_congr (g := fun k : Fin (d + 1) => if k = ⟨0, Nat.zero_lt_succ d⟩ then f (d - k.val) else 0)]
  · rw [finSum_ite_eq]; simp
  · intro k
    have hiff : k.val = 0 ↔ k = ⟨0, Nat.zero_lt_succ d⟩ :=
      ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
    by_cases hk : k = ⟨0, Nat.zero_lt_succ d⟩ <;> simp only [hk, ↓reduceIte, Field.one_mul, Field.zero_mul]

theorem fpsMul_comm (f g : FPS F) (d : Nat) : fpsMul f g d = fpsMul g f d := by
  unfold fpsMul
  let rev : Fin (d + 1) → Fin (d + 1) := fun k => ⟨d - k.val, by have := k.isLt; omega⟩
  have hrev : ∀ k : Fin (d + 1), rev (rev k) = k := fun k => Fin.ext (by dsimp [rev]; have := k.isLt; omega)
  rw [← finSum_bij rev rev hrev hrev (fun k => f k.val * g (d - k.val))]
  apply finSum_congr; intro k
  dsimp only [rev]
  have hsub : d - (d - k.val) = k.val := by have := k.isLt; omega
  rw [hsub, Field.mul_comm]

theorem fpsMul_add (f g h : FPS F) (d : Nat) :
    fpsMul f (fpsAdd g h) d = fpsMul f g d + fpsMul f h d := by
  unfold fpsMul fpsAdd
  rw [← finSum_add]
  apply finSum_congr; intro k; exact Field.left_distrib _ _ _

theorem fpsAdd_mul (f g h : FPS F) (d : Nat) :
    fpsMul (fpsAdd f g) h d = fpsMul f h d + fpsMul g h d := by
  rw [fpsMul_comm, fpsMul_add, fpsMul_comm h f, fpsMul_comm h g]

theorem fpsMul_neg (f g : FPS F) (d : Nat) :
    fpsMul f (fpsNeg g) d = -fpsMul f g d := by
  unfold fpsMul fpsNeg
  rw [← finSum_neg]
  apply finSum_congr; intro k; exact Field.mul_neg _ _

theorem fpsNeg_mul (f g : FPS F) (d : Nat) :
    fpsMul (fpsNeg f) g d = -fpsMul f g d := by
  rw [fpsMul_comm, fpsMul_neg, fpsMul_comm]

theorem fpsMul_sub (f g h : FPS F) (d : Nat) :
    fpsMul f (fpsSub g h) d = fpsMul f g d - fpsMul f h d := by
  have h1 : fpsSub g h = fpsAdd g (fpsNeg h) := funext fun n => Field.sub_eq_add_neg (g n) (h n)
  rw [h1, fpsMul_add, fpsMul_neg, ← Field.sub_eq_add_neg]

theorem fpsSub_mul (f g h : FPS F) (d : Nat) :
    fpsMul (fpsSub f g) h d = fpsMul f h d - fpsMul g h d := by
  rw [fpsMul_comm, fpsMul_sub, fpsMul_comm h f, fpsMul_comm h g]

theorem fpsMul_finSum_right (m : Nat) (f : FPS F) (g : Fin m → FPS F) (d : Nat) :
    fpsMul f (fun n => finSum m (fun i => g i n)) d = finSum m (fun i => fpsMul f (g i) d) := by
  induction m with
  | zero => exact fpsMul_zero f d
  | succ m ih =>
    have h1 : (fun n => finSum (m + 1) (fun i => g i n)) =
              fpsAdd (fun n => finSum m (fun i => g i.castSucc n)) (g ⟨m, Nat.lt_succ_self m⟩) := rfl
    rw [h1, fpsMul_add, ih (fun i => g i.castSucc), finSum_succ]

theorem fpsMul_finSum_left (m : Nat) (f : Fin m → FPS F) (g : FPS F) (d : Nat) :
    fpsMul (fun n => finSum m (fun i => f i n)) g d = finSum m (fun i => fpsMul (f i) g d) := by
  rw [fpsMul_comm, fpsMul_finSum_right]
  apply finSum_congr; intro i; exact fpsMul_comm _ _ d

/-- Auxiliary double-sum triangle swap for `fpsMul_assoc`. -/
private theorem finSum_tri_swap (d : Nat) (h : Nat → Nat → F) :
    finSum (d + 1) (fun a => finSum (a.val + 1) (fun b => h b.val (a.val - b.val))) =
    finSum (d + 1) (fun b => finSum (d - b.val + 1) (fun c => h b.val c.val)) := by
  induction d with
  | zero => simp [finSum]
  | succ d ih =>
    rw [finSum_succ]
    simp only [Fin.val_castSucc]
    rw [ih]
    rw [finSum_succ (d + 1) (fun b => finSum (d + 1 - b.val + 1) (fun c => h b.val c.val))]
    have hlast_rhs : finSum (d + 1 - (d + 1) + 1) (fun c => h (d + 1) c.val) = h (d + 1) 0 := by
      have h1 : d + 1 - (d + 1) + 1 = 1 := by omega
      have hcast : ∀ {m : Nat} (hm : m = 1) (f : Fin m → F), finSum m f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; rw [finSum_succ, finSum_zero, Field.zero_add]
      exact hcast h1 _
    rw [hlast_rhs]
    rw [finSum_succ (d + 1) (fun b => h b.val (d + 1 - b.val))]
    have hsub0 : d + 1 - (d + 1) = 0 := Nat.sub_self (d + 1)
    rw [hsub0, ← Field.add_assoc]
    congr 1
    rw [← finSum_add]
    apply finSum_congr; intro b
    simp only [Fin.val_castSucc]
    have hstep : d + 1 - b.val + 1 = (d - b.val + 1) + 1 := by have := b.isLt; omega
    have hcast : ∀ {m n : Nat} (hm : m = n + 1) (f : Fin m → F),
        finSum m f = finSum n (fun c => f ⟨c.val, by omega⟩) + f ⟨n, by omega⟩ := by
      intro m n hm f; subst hm; rfl
    rw [hcast hstep (fun c => h b.val c.val)]
    congr 1
    have hval : d - b.val + 1 = d + 1 - b.val := by have := b.isLt; omega
    exact congrArg (h b.val) hval.symm

theorem fpsMul_assoc (f g h : FPS F) (d : Nat) :
    fpsMul (fpsMul f g) h d = fpsMul f (fpsMul g h) d := by
  unfold fpsMul
  calc finSum (d + 1) (fun a => finSum (a.val + 1) (fun b => f b.val * g (a.val - b.val)) * h (d - a.val))
      = finSum (d + 1) (fun a => finSum (a.val + 1) (fun b => f b.val * (g (a.val - b.val) * h (d - a.val)))) := by
        apply finSum_congr; intro a; rw [← finSum_mul_right]
        apply finSum_congr; intro b; exact Field.mul_assoc _ _ _
    _ = finSum (d + 1) (fun b => finSum (d - b.val + 1) (fun c => f b.val * (g c.val * h (d - (b.val + c.val))))) := by
        have htri := finSum_tri_swap d (fun b c => f b * (g c * h (d - (b + c))))
        rw [← htri]
        apply finSum_congr; intro a; apply finSum_congr; intro b
        have hba : b.val + (a.val - b.val) = a.val := by have := b.isLt; omega
        rw [hba]
    _ = finSum (d + 1) (fun b => f b.val * finSum (d - b.val + 1) (fun c => g c.val * h (d - b.val - c.val))) := by
        apply finSum_congr; intro b
        rw [← finSum_mul_left]
        apply finSum_congr; intro c
        have hsub : d - (b.val + c.val) = d - b.val - c.val := by omega
        rw [hsub]

theorem fpsMul_assoc_fun (f g h : FPS F) : fpsMul (fpsMul f g) h = fpsMul f (fpsMul g h) :=
  funext (fpsMul_assoc f g h)

theorem fpsMul_comm_fun (f g : FPS F) : fpsMul f g = fpsMul g f :=
  funext (fpsMul_comm f g)

theorem fpsZero_mul_fun (f : FPS F) : fpsMul fpsZero f = fpsZero :=
  funext (fpsZero_mul f)

theorem fpsMul_zero_fun (f : FPS F) : fpsMul f fpsZero = fpsZero :=
  funext (fpsMul_zero f)

theorem fpsSub_mul_fun (f g h : FPS F) : fpsMul (fpsSub f g) h = fpsSub (fpsMul f h) (fpsMul g h) :=
  funext (fpsSub_mul f g h)

/-- Explicit multiplicative inverse in `F[[t]]` for any unit `u` (`u 0 ≠ 0`). -/
def fpsInv (u : FPS F) : Nat → F
  | 0 => Field.inv (u 0)
  | d + 1 => -(Field.inv (u 0) * finSum (d + 1) (fun k => u (k.val + 1) * fpsInv u (d - k.val)))

theorem fpsMul_inv_cancel (u : FPS F) (hu : u 0 ≠ 0) (d : Nat) :
    fpsMul u (fpsInv u) d = fpsOne d := by
  cases d with
  | zero =>
    unfold fpsMul fpsOne fpsInv
    rw [finSum_succ, finSum_zero, Field.zero_add]
    simp only [Nat.sub_zero, ↓reduceIte, Field.mul_inv_cancel _ hu]
  | succ d =>
    unfold fpsMul fpsOne
    rw [finSum_succ_first]
    have hfirst : u 0 * fpsInv u (d + 1 - 0) =
                  -(finSum (d + 1) (fun k => u (k.val + 1) * fpsInv u (d - k.val))) := by
      simp only [Nat.sub_zero, fpsInv]
      rw [Field.mul_neg, ← Field.mul_assoc, Field.mul_inv_cancel _ hu, Field.one_mul]
    have hrest : finSum (d + 1) (fun k => u k.succ.val * fpsInv u (d + 1 - k.succ.val)) =
                 finSum (d + 1) (fun k => u (k.val + 1) * fpsInv u (d - k.val)) := by
      apply finSum_congr; intro k
      simp only [Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    rw [hfirst, hrest, Field.neg_add_cancel]
    simp

/-- Shifting a power series vanishing below degree `m` commutes with multiplication. -/
theorem fpsMul_shift_zero (m : Nat) (f g : FPS F) (hf : ∀ d < m, f d = 0) :
    (∀ d < m, fpsMul f g d = 0) ∧
    (∀ d, fpsMul f g (d + m) = fpsMul (fpsShift m f) g d) := by
  constructor
  · intro d hd
    unfold fpsMul
    rw [finSum_congr (g := fun _ => (0 : F))]
    · exact finSum_const_zero (d + 1)
    · intro k; rw [hf k.val (by have := k.isLt; omega), Field.zero_mul]
  · intro d
    unfold fpsMul fpsShift
    have heq : d + m + 1 = m + (d + 1) := by omega
    have hcast : ∀ {a b : Nat} (hab : a = b) (p : Fin a → F) (q : Fin b → F),
        (∀ i : Fin a, p i = q ⟨i.val, hab ▸ i.isLt⟩) → finSum a p = finSum b q := by
      intro a b hab p q hpq; subst hab; exact finSum_congr hpq
    rw [hcast heq _ (fun k : Fin (m + (d + 1)) => f k.val * g (d + m - k.val)) (fun _ => rfl)]
    rw [finSum_add_split]
    have h0 : finSum m (fun i => f i.val * g (d + m - i.val)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero m
      · intro i; rw [hf i.val i.isLt, Field.zero_mul]
    rw [h0, Field.zero_add]
    apply finSum_congr; intro k
    have h1 : m + k.val = k.val + m := Nat.add_comm m k.val
    have h2 : d + m - (k.val + m) = d - k.val := by omega
    change f (m + k.val) * g (d + m - (m + k.val)) = f (k.val + m) * g (d - k.val)
    rw [h1, h2]

/-- DVR Right-Kernel Theorem over `F[[t]]`: every `m × N` matrix over `F[[t]]` with `m < N`
admits a right-kernel vector `x : Fin N → F[[t]]` with `x(0) ≠ 0`. -/
theorem fps_exists_nonzero_kernel :
    ∀ (m N : Nat), m < N → ∀ (V : Fin m → Fin N → FPS F),
      ∃ x : Fin N → FPS F,
        (∃ j : Fin N, x j 0 ≠ 0) ∧
        (∀ i : Fin m, ∀ d : Nat, finSum N (fun j => fpsMul (V i j) (x j) d) = 0)
  | 0, N, hN, _ => by
    refine ⟨fun j => if j = ⟨0, hN⟩ then fpsOne else fpsZero,
            ⟨⟨0, hN⟩, by simp [fpsOne, Field.one_ne_zero]⟩,
            fun i => Fin.elim0 i⟩
  | m + 1, 0, hN, _ => absurd hN (Nat.not_lt_zero _)
  | m + 1, N + 1, hN, V => by
    let row0 : Fin (N + 1) → FPS F := V ⟨0, Nat.zero_lt_succ m⟩
    by_cases hrow0 : ∃ d : Nat, ∃ j : Fin (N + 1), row0 j d ≠ 0
    · obtain ⟨v0, ⟨j0, hj0⟩, hv0_min_raw⟩ := nat_exists_min (fun d => ∃ j : Fin (N + 1), row0 j d ≠ 0) hrow0
      have hv0_min : ∀ d < v0, ∀ j : Fin (N + 1), row0 j d = 0 := fun d hd j =>
        Classical.byContradiction (fun hne => hv0_min_raw d hd ⟨j, hne⟩)
      let u : FPS F := fpsShift v0 (row0 j0)
      have hu0 : u 0 ≠ 0 := by
        change row0 j0 (0 + v0) ≠ 0; rw [Nat.zero_add]; exact hj0
      let uInv : FPS F := fpsInv u
      let q : Fin (N + 1) → FPS F := fun j => fpsShift v0 (row0 j)
      let V' : Fin m → Fin N → FPS F := fun i j =>
        fpsSub (V i.succ (removeIdx j0 j))
          (fpsMul (V i.succ j0) (fpsMul uInv (q (removeIdx j0 j))))
      obtain ⟨y, ⟨jy, hjy⟩, hVy⟩ := fps_exists_nonzero_kernel m N (by omega) V'
      let xj0 : FPS F := fpsNeg (fpsMul uInv (fun d => finSum N (fun j => fpsMul (q (removeIdx j0 j)) (y j) d)))
      let x : Fin (N + 1) → FPS F := fun j =>
        if h1 : j.val < j0.val then y ⟨j.val, by have := j0.isLt; omega⟩
        else if h2 : j = j0 then xj0
        else y ⟨j.val - 1, by
          have := j.isLt
          have hne : j.val ≠ j0.val := fun heq => h2 (Fin.ext heq)
          omega⟩
      have hx_rem : ∀ k : Fin N, x (removeIdx j0 k) = y k := by
        intro k
        unfold x removeIdx
        by_cases hk : k.val < j0.val
        · simp only [hk, ↓reduceIte, ↓reduceDIte]
        · have hge : ¬ (k.val + 1 < j0.val) := by omega
          have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (N + 1)) ≠ j0 := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp only [hk, ↓reduceIte, hge, ↓reduceDIte, hne, Nat.add_sub_cancel]
      have hx_j0 : x j0 = xj0 := by
        unfold x
        have hlt : ¬ (j0.val < j0.val) := Nat.lt_irrefl _
        simp only [hlt, ↓reduceDIte]
      refine ⟨x, ⟨removeIdx j0 jy, by rw [hx_rem jy]; exact hjy⟩, fun i d => ?_⟩
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
        rw [hieq]
        change finSum (N + 1) (fun j => fpsMul (row0 j) (x j) d) = 0
        by_cases hd : d < v0
        · rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero (N + 1)
          · intro j; exact (fpsMul_shift_zero v0 (row0 j) (x j) (fun t ht => hv0_min t ht j)).1 d hd
        · have hd_eq : d = (d - v0) + v0 := by omega
          rw [hd_eq]
          have hshift : ∀ j : Fin (N + 1), fpsMul (row0 j) (x j) ((d - v0) + v0) = fpsMul (q j) (x j) (d - v0) :=
            fun j => (fpsMul_shift_zero v0 (row0 j) (x j) (fun t ht => hv0_min t ht j)).2 (d - v0)
          rw [finSum_congr hshift, finSum_split_idx j0, hx_j0]
          have hrem : finSum N (fun k => fpsMul (q (removeIdx j0 k)) (x (removeIdx j0 k)) (d - v0)) =
                      finSum N (fun k => fpsMul (q (removeIdx j0 k)) (y k) (d - v0)) := by
            apply finSum_congr; intro k; rw [hx_rem k]
          rw [hrem]
          -- `q j0 * xj0 = u * (- (uInv * S)) = - S`!
          have hqj0 : fpsMul (q j0) xj0 (d - v0) =
                      -(finSum N (fun k => fpsMul (q (removeIdx j0 k)) (y k) (d - v0))) := by
            change fpsMul u (fpsNeg (fpsMul uInv (fun t => finSum N (fun k => fpsMul (q (removeIdx j0 k)) (y k) t)))) (d - v0) = _
            rw [fpsMul_neg, ← fpsMul_assoc]
            have h1 : fpsMul u uInv = fpsOne := funext (fpsMul_inv_cancel u hu0)
            rw [h1, fpsOne_mul]
          rw [hqj0, Field.neg_add_cancel]
      · -- `i = i'.succ`
        have hlt : i.val - 1 < m := by have := i.isLt; omega
        let i' : Fin m := ⟨i.val - 1, hlt⟩
        have hieq : i = i'.succ := Fin.ext (by dsimp [i']; omega)
        rw [hieq, finSum_split_idx j0, hx_j0]
        have hrem : finSum N (fun k => fpsMul (V i'.succ (removeIdx j0 k)) (x (removeIdx j0 k)) d) =
                    finSum N (fun k => fpsMul (V i'.succ (removeIdx j0 k)) (y k) d) := by
          apply finSum_congr; intro k; rw [hx_rem k]
        rw [hrem]
        -- Expand `V i'.succ j0 * xj0 = - ∑_k (V i'.succ j0 * uInv * q(rem k)) * y k`
        have hxj0_exp : fpsMul (V i'.succ j0) xj0 d =
            -(finSum N (fun k => fpsMul (fpsMul (V i'.succ j0) (fpsMul uInv (q (removeIdx j0 k)))) (y k) d)) := by
          dsimp only [xj0]
          rw [fpsMul_neg, ← fpsMul_assoc, fpsMul_finSum_right]
          congr 1; apply finSum_congr; intro k
          rw [← fpsMul_assoc, fpsMul_assoc_fun (V i'.succ j0) uInv (q (removeIdx j0 k))]
        rw [hxj0_exp, Field.add_comm, ← Field.sub_eq_add_neg, ← finSum_sub]
        have hmatch : finSum N (fun k => fpsMul (V i'.succ (removeIdx j0 k)) (y k) d -
                                         fpsMul (fpsMul (V i'.succ j0) (fpsMul uInv (q (removeIdx j0 k)))) (y k) d) =
                      finSum N (fun k => fpsMul (V' i' k) (y k) d) := by
          apply finSum_congr; intro k; exact (fpsSub_mul _ _ _ d).symm
        rw [hmatch]
        exact hVy i' d
    · -- Row 0 is identically zero!
      have h0 : ∀ j d, row0 j d = 0 := fun j d =>
        Classical.byContradiction (fun hne => hrow0 ⟨d, j, hne⟩)
      obtain ⟨x, hx0, hVx⟩ := fps_exists_nonzero_kernel m (N + 1) (by omega) (fun i => V i.succ)
      refine ⟨x, hx0, fun i d => ?_⟩
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
        rw [hieq]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (N + 1)
        · intro j
          have hz : row0 j = fpsZero := funext (h0 j)
          change fpsMul (row0 j) (x j) d = 0
          rw [hz, fpsZero_mul]
      · let i' : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
        have hieq : i = i'.succ := Fin.ext (by dsimp [i']; omega)
        rw [hieq]; exact hVx i' d


/-! ## General 3-Tensor Algebraic Border Rank & Flattening Lower Bound (`F[[t]]`) -/

def fpsTensorEvalGen {dA dB dC : Nat} (r : Nat)
    (a : Fin r → Fin dA → FPS F) (b : Fin r → Fin dB → FPS F) (c : Fin r → Fin dC → FPS F)
    (x : Fin dA) (y : Fin dB) (z : Fin dC) : FPS F :=
  fun d => finSum r (fun k => fpsMul (fpsMul (a k x) (b k y)) (c k z) d)

def HasBorderRankGen {dA dB dC : Nat} (T : Fin dA → Fin dB → Fin dC → F) (r : Nat) : Prop :=
  ∃ (D : Nat) (a : Fin r → Fin dA → FPS F) (b : Fin r → Fin dB → FPS F) (c : Fin r → Fin dC → FPS F),
    (∀ x y z, ∀ d < D, fpsTensorEvalGen r a b c x y z d = 0) ∧
    (∀ x y z, fpsTensorEvalGen r a b c x y z D = T x y z)

theorem fps_border_rank_lb_general {dA dB dC N M r r1 : Nat}
    {T : Fin dA → Fin dB → Fin dC → F}
    (K : (Fin N → F) → (Fin M → F))
    (hK_inj : ∀ v : Fin N → F, (∀ row, K v row = 0) → ∀ col, v col = 0)
    (hFactor : ∀ (D : Nat) (a : Fin r → Fin dA → FPS F) (b : Fin r → Fin dB → FPS F) (c : Fin r → Fin dC → FPS F),
      (∀ x y z, ∀ d < D, fpsTensorEvalGen r a b c x y z d = 0) →
      (∀ x y z, fpsTensorEvalGen r a b c x y z D = T x y z) →
      ∃ (R : Fin r → Fin r1 → Fin N → FPS F),
        ∀ (v : Fin N → FPS F),
          (∀ (k : Fin r) (t : Fin r1) (d : Nat), finSum N (fun j => fpsMul (R k t j) (v j) d) = 0) →
          (∀ row : Fin M, K (fun j => v j 0) row = 0))
    (hBR : HasBorderRankGen T r) :
    N ≤ r * r1 := by
  apply Classical.byContradiction
  intro hlt
  have hlt' : r * r1 < N := Nat.lt_of_not_le hlt
  obtain ⟨D, a, b, c, hlo, hhi⟩ := hBR
  obtain ⟨R, hR⟩ := hFactor D a b c hlo hhi
  let A : Fin (r * r1) → Fin N → FPS F := fun idx j =>
    let p := finToProd r r1 idx
    R p.1 p.2 j
  obtain ⟨v, ⟨j0, hj0⟩, hv⟩ := fps_exists_nonzero_kernel (r * r1) N hlt' A
  have hR0 : ∀ (k : Fin r) (t : Fin r1) (d : Nat), finSum N (fun j => fpsMul (R k t j) (v j) d) = 0 := by
    intro k t d
    have hidx := hv (prodToFin r r1 (k, t)) d
    have hA : ∀ j, A (prodToFin r r1 (k, t)) j = R k t j := by
      intro j; show (let p := finToProd r r1 (prodToFin r r1 (k, t)); R p.1 p.2 j) = R k t j
      rw [finToProd_prodToFin]
    rw [finSum_congr (fun j => by rw [hA j])] at hidx
    exact hidx
  have hKv0 : ∀ row, K (fun j => v j 0) row = 0 := hR v hR0
  exact hj0 (hK_inj (fun j => v j 0) hKv0 j0)

end FPS

end BoundaryBorderRank
