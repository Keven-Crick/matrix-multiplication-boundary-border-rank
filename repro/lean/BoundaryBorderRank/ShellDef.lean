import BoundaryBorderRank.KoszulLB

/-!
# One-Layer Boundary Shell `Sh_λ(a, b, c)` & Matrix-Multiplication Decomposition (`ShellDef`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Defines:
- `ModeIdx p q`: canonical 4-block decomposition of `(p + 1) × (q + 1)` matrix coordinates
  (`old i j`, `plus i`, `minus j`, `corner`) with verified bijection `modeToFin / finToMode`.
- `mmTensor a b c`: standard matrix-multiplication tensor `⟨a, b, c⟩` on
  `Fin (a * b) × Fin (b * c) × Fin (c * a)`.
- `shTensor a b c lam`: the one-layer boundary shell `Sh_λ(a, b, c) = H(a, b, c) + λ K(a, b, c)`
  from `arXiv:2612.09548v1`.
- `mm_succ_border_rank_le`: exact unit-step matrix-multiplication border-rank inequality
  `HasBorderRankGen (mmTensor a b c) r0 → HasBorderRankGen (shTensor a b c 1) r1 →
   HasBorderRankGen (mmTensor (a + 1) (b + 1) (c + 1)) (r0 + r1)` over EVERY field `F`.
- `hasBorderRankGen_sh1_of_sh0` and `hasBorderRankGen_sh_cycle`.
-/

namespace BoundaryBorderRank

/-! ## Canonical 4-Block Coordinate Decomposition of `(p + 1) × (q + 1)` -/

inductive ModeIdx (p q : Nat) : Type
  | old (i : Fin p) (j : Fin q)
  | plus (i : Fin p)
  | minus (j : Fin q)
  | corner
  deriving DecidableEq

theorem succ_mul_succ_eq (p q : Nat) : (p + 1) * (q + 1) = p * q + p + q + 1 := by
  have h1 : (p + 1) * (q + 1) = p * (q + 1) + (q + 1) := Nat.succ_mul p (q + 1)
  have h2 : p * (q + 1) = p * q + p := Nat.mul_succ p q
  omega

def modeToFin (p q : Nat) : ModeIdx p q → Fin ((p + 1) * (q + 1))
  | .old i j => ⟨i.val * q + j.val, by
      have h1 : (p + 1) * (q + 1) = p * q + p + q + 1 := succ_mul_succ_eq p q
      have h2 : i.val * q + j.val < p * q := by
        have hi : i.val + 1 ≤ p := i.isLt
        have hm : (i.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
        have hs : (i.val + 1) * q = i.val * q + q := Nat.succ_mul i.val q
        have hj : j.val < q := j.isLt
        omega
      omega⟩
  | .plus i => ⟨p * q + i.val, by
      have h1 : (p + 1) * (q + 1) = p * q + p + q + 1 := succ_mul_succ_eq p q
      have hi : i.val < p := i.isLt
      omega⟩
  | .minus j => ⟨p * q + p + j.val, by
      have h1 : (p + 1) * (q + 1) = p * q + p + q + 1 := succ_mul_succ_eq p q
      have hj : j.val < q := j.isLt
      omega⟩
  | .corner => ⟨p * q + p + q, by
      have h1 : (p + 1) * (q + 1) = p * q + p + q + 1 := succ_mul_succ_eq p q
      omega⟩

def finToMode (p q : Nat) (x : Fin ((p + 1) * (q + 1))) : ModeIdx p q :=
  if h1 : x.val < p * q then
    have hq : 0 < q := by
      cases q with
      | zero => simp at h1
      | succ _ => exact Nat.zero_lt_succ _
    have hi : x.val / q < p := by
      exact (Nat.div_lt_iff_lt_mul hq).2 h1
    .old ⟨x.val / q, hi⟩ ⟨x.val % q, Nat.mod_lt x.val hq⟩
  else if h2 : x.val < p * q + p then
    .plus ⟨x.val - p * q, by omega⟩
  else if h3 : x.val < p * q + p + q then
    .minus ⟨x.val - (p * q + p), by omega⟩
  else
    .corner

theorem finToMode_modeToFin (p q : Nat) (m : ModeIdx p q) :
    finToMode p q (modeToFin p q m) = m := by
  cases m with
  | old i j =>
    have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hlt : i.val * q + j.val < p * q := by
      have hi : i.val + 1 ≤ p := i.isLt
      have hm : (i.val + 1) * q ≤ p * q := Nat.mul_le_mul_right q hi
      have hs : (i.val + 1) * q = i.val * q + q := Nat.succ_mul i.val q
      have hj : j.val < q := j.isLt
      omega
    unfold finToMode modeToFin
    simp only [hlt, ↓reduceDIte]
    have hdiv : (i.val * q + j.val) / q = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * q + j.val) % q = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  | plus i =>
    have h1 : ¬ (p * q + i.val < p * q) := by omega
    have h2 : p * q + i.val < p * q + p := by have := i.isLt; omega
    unfold finToMode modeToFin
    simp only [h1, h2, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  | minus j =>
    have h1 : ¬ (p * q + p + j.val < p * q) := by omega
    have h2 : ¬ (p * q + p + j.val < p * q + p) := by omega
    have h3 : p * q + p + j.val < p * q + p + q := by have := j.isLt; omega
    unfold finToMode modeToFin
    simp only [h1, h2, h3, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  | corner =>
    have h1 : ¬ (p * q + p + q < p * q) := by omega
    have h2 : ¬ (p * q + p + q < p * q + p) := by omega
    have h3 : ¬ (p * q + p + q < p * q + p + q) := by omega
    unfold finToMode modeToFin
    simp only [h1, h2, h3, ↓reduceDIte]

theorem modeToFin_finToMode (p q : Nat) (x : Fin ((p + 1) * (q + 1))) :
    modeToFin p q (finToMode p q x) = x := by
  unfold finToMode
  split
  · rename_i h1
    apply Fin.ext; dsimp only [modeToFin]
    have hq : 0 < q := by
      cases q with
      | zero => simp at h1
      | succ _ => exact Nat.zero_lt_succ _
    rw [Nat.mul_comm (x.val / q) q, Nat.div_add_mod]
  · split
    · apply Fin.ext; dsimp only [modeToFin]; omega
    · split
      · apply Fin.ext; dsimp only [modeToFin]; omega
      · apply Fin.ext; dsimp only [modeToFin]
        have htot : (p + 1) * (q + 1) = p * q + p + q + 1 := succ_mul_succ_eq p q
        have hx := x.isLt
        omega

theorem modeToFin_inj (p q : Nat) {m1 m2 : ModeIdx p q}
    (h : modeToFin p q m1 = modeToFin p q m2) : m1 = m2 := by
  have h1 := congrArg (finToMode p q) h
  rw [finToMode_modeToFin, finToMode_modeToFin] at h1
  exact h1

/-- Canonical bijection between `Fin (p + 1) × Fin (q + 1)` and `ModeIdx p q`. -/
def pairToMode (p q : Nat) (i : Fin (p + 1)) (j : Fin (q + 1)) : ModeIdx p q :=
  if hi : i.val < p then
    if hj : j.val < q then .old ⟨i.val, hi⟩ ⟨j.val, hj⟩
    else .plus ⟨i.val, hi⟩
  else
    if hj : j.val < q then .minus ⟨j.val, hj⟩
    else .corner

/-- Canonical coordinate map `Fin ((p + 1) * (q + 1)) → Fin ((p + 1) * (q + 1))`
mapping standard row-major `(i, j)` of `(p + 1) × (q + 1)` into `modeToFin (pairToMode i j)`. -/
def mmToShellIdx (p q : Nat) (idx : Fin ((p + 1) * (q + 1))) : Fin ((p + 1) * (q + 1)) :=
  let pr := finToProd (p + 1) (q + 1) idx
  modeToFin p q (pairToMode p q pr.1 pr.2)

/-! ## Matrix Multiplication Tensor `mmTensor` and One-Layer Boundary `shTensor` -/

section ShellDef

variable {F : Type} [Field F]

/-- Standard matrix-multiplication tensor `⟨a, b, c⟩` on `(a*b) × (b*c) × (c*a)`. -/
def mmTensor (a b c : Nat) : Fin (a * b) → Fin (b * c) → Fin (c * a) → F :=
  fun x y z =>
    if (finToProd a b x).1 = (finToProd c a z).2 ∧
       (finToProd a b x).2 = (finToProd b c y).1 ∧
       (finToProd b c y).2 = (finToProd c a z).1 then 1 else 0

/-- Mode-indexed one-layer boundary shell `Sh_λ(a, b, c) = H(a, b, c) + λ K(a, b, c)`. -/
def shTensorMode {a b c : Nat} (lam : F) :
    ModeIdx a b → ModeIdx b c → ModeIdx c a → F
  | .old i j,  .plus j',  .minus i' => if i = i' ∧ j = j' then 1 else 0
  | .minus j,  .old j' k, .plus k'  => if j = j' ∧ k = k' then 1 else 0
  | .plus i,   .minus k,  .old k' i' => if k = k' ∧ i = i' then 1 else 0
  | .plus i,   .corner,   .minus i' => if i = i' then 1 else 0
  | .minus j,  .plus j',  .corner   => if j = j' then 1 else 0
  | .corner,   .minus k,  .plus k'  => if k = k' then 1 else 0
  | .corner,   .corner,   .corner   => lam
  | _,         _,         _         => 0

/-- One-layer boundary shell tensor `Sh_λ(a, b, c)` on `Fin ((a+1)*(b+1)) × Fin ((b+1)*(c+1)) × Fin ((c+1)*(a+1))`. -/
def shTensor (a b c : Nat) (lam : F) :
    Fin ((a + 1) * (b + 1)) → Fin ((b + 1) * (c + 1)) → Fin ((c + 1) * (a + 1)) → F :=
  fun x y z => shTensorMode lam (finToMode a b x) (finToMode b c y) (finToMode c a z)

theorem shTensor_modeToFin {a b c : Nat} (lam : F)
    (mx : ModeIdx a b) (my : ModeIdx b c) (mz : ModeIdx c a) :
    shTensor a b c lam (modeToFin a b mx) (modeToFin b c my) (modeToFin c a mz) =
    shTensorMode lam mx my mz := by
  unfold shTensor
  rw [finToMode_modeToFin, finToMode_modeToFin, finToMode_modeToFin]

/-- `Sh_1(a, b, c)` differs from `Sh_0(a, b, c)` by a single rank-1 corner term `α ⊗ β ⊗ γ`. -/
theorem hasBorderRankGen_sh1_of_sh0 {a b c r : Nat}
    (h : HasBorderRankGen (shTensor (F := F) a b c 0) r) :
    HasBorderRankGen (shTensor (F := F) a b c 1) (r + 1) := by
  let u : Fin ((a + 1) * (b + 1)) → F := fun x => if finToMode a b x = .corner then 1 else 0
  let v : Fin ((b + 1) * (c + 1)) → F := fun y => if finToMode b c y = .corner then 1 else 0
  let w : Fin ((c + 1) * (a + 1)) → F := fun z => if finToMode c a z = .corner then 1 else 0
  have hadd := hasBorderRankGen_add h (hasBorderRankGen_single u v w)
  have heq : (fun x y z => shTensor (F := F) a b c 0 x y z + u x * v y * w z) =
             shTensor (F := F) a b c 1 := by
    funext x y z
    unfold shTensor
    dsimp only [u, v, w]
    cases finToMode a b x <;> cases finToMode b c y <;> cases finToMode c a z <;>
      simp [shTensorMode, Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]
  rw [heq] at hadd; exact hadd

/-- Cyclic mode rotation `(A, B, C) → (B, C, A)` preserves `shTensorMode`. -/
private theorem shTensorMode_cycle {a b c : Nat} (lam : F)
    (mx : ModeIdx a b) (my : ModeIdx b c) (mz : ModeIdx c a) :
    shTensorMode lam mx my mz = shTensorMode lam my mz mx := by
  cases mx <;> cases my <;> cases mz <;> unfold shTensorMode
  all_goals first
    | rfl
    | exact ite_congr (propext ⟨fun h => h.symm, fun h => h.symm⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1.symm⟩⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩) (fun _ => rfl) (fun _ => rfl)
    | exact ite_congr (propext ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩) (fun _ => rfl) (fun _ => rfl)

/-- Cyclic symmetry of `Sh_λ`: `R_bar(Sh_λ(b, c, a)) ≤ R_bar(Sh_λ(a, b, c))`. -/
theorem hasBorderRankGen_sh_cycle {a b c r : Nat} {lam : F}
    (h : HasBorderRankGen (shTensor (F := F) a b c lam) r) :
    HasBorderRankGen (shTensor (F := F) b c a lam) r := by
  have hc := hasBorderRankGen_cycle_ABC h
  have heq : (fun y z x => shTensor (F := F) a b c lam x y z) = shTensor (F := F) b c a lam := by
    funext y z x; unfold shTensor; exact shTensorMode_cycle lam _ _ _
  rw [heq] at hc; exact hc

/-- Interior embedding of `⟨a, b, c⟩` into the `.old` block of `ModeIdx`. -/
def mmEmbMode {a b c : Nat} : ModeIdx a b → ModeIdx b c → ModeIdx c a → F
  | .old i j, .old j' k, .old k' i' => if i = i' ∧ j = j' ∧ k = k' then 1 else 0
  | _, _, _ => 0

private theorem mm_add_sh1_eq_mmSucc {a b c : Nat}
    (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) (k k' : Fin (c + 1)) :
    mmEmbMode (F := F) (pairToMode a b i j) (pairToMode b c j' k) (pairToMode c a k' i') +
    shTensorMode (F := F) 1 (pairToMode a b i j) (pairToMode b c j' k) (pairToMode c a k' i') =
    if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  have hlt_eq : ∀ {n : Nat} {u v : Fin (n + 1)} (hu : u.val < n) (hv : v.val < n),
      (⟨u.val, hu⟩ : Fin n) = ⟨v.val, hv⟩ → u = v := fun _ _ h => Fin.ext (by
        have hv' := congrArg Fin.val h; exact hv')
  have hge_eq : ∀ {n : Nat} {u v : Fin (n + 1)}, ¬ (u.val < n) → ¬ (v.val < n) → u = v := fun {n u v} hu hv =>
    Fin.ext (by have := u.isLt; have := v.isLt; omega)
  by_cases hcond : i = i' ∧ j = j' ∧ k = k'
  · rcases hcond with ⟨rfl, rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    unfold pairToMode
    by_cases hi : i.val < a <;> by_cases hj : j.val < b <;> by_cases hk : k.val < c <;>
      simp [hi, hj, hk, mmEmbMode, shTensorMode, Field.add_zero, Field.zero_add]
  · simp only [hcond, ↓reduceIte]
    have h1 : mmEmbMode (F := F) (pairToMode a b i j) (pairToMode b c j' k) (pairToMode c a k' i') = 0 := by
      unfold pairToMode
      by_cases hi : i.val < a <;> by_cases hj : j.val < b <;>
      by_cases hj' : j'.val < b <;> by_cases hk : k.val < c <;>
      by_cases hk' : k'.val < c <;> by_cases hi' : i'.val < a
      · simp only [hi, hj, hj', hk, hk', hi', ↓reduceDIte, mmEmbMode]
        split
        · rename_i hc; exfalso; exact hcond ⟨hlt_eq hi hi' hc.1, hlt_eq hj hj' hc.2.1, hlt_eq hk hk' hc.2.2⟩
        · rfl
      all_goals simp only [hi, hj, hj', hk, hk', hi', ↓reduceDIte, mmEmbMode]
    have h2 : shTensorMode (F := F) 1 (pairToMode a b i j) (pairToMode b c j' k) (pairToMode c a k' i') = 0 := by
      unfold pairToMode
      by_cases hi : i.val < a <;> by_cases hj : j.val < b <;>
      by_cases hj' : j'.val < b <;> by_cases hk : k.val < c <;>
      by_cases hk' : k'.val < c <;> by_cases hi' : i'.val < a
      all_goals
        simp only [hi, hj, hj', hk, hk', hi', ↓reduceDIte, shTensorMode]
        try rfl
        try (exfalso; exact hcond ⟨hge_eq hi hi', hge_eq hj hj', hge_eq hk hk'⟩)
        try (split <;> first
          | rfl
          | (rename_i hc; exfalso; apply hcond; first
             | exact ⟨hlt_eq hi hi' hc.1, hlt_eq hj hj' hc.2, hge_eq hk hk'⟩
             | exact ⟨hlt_eq hi hi' hc.2, hge_eq hj hj', hlt_eq hk hk' hc.1⟩
             | exact ⟨hge_eq hi hi', hlt_eq hj hj' hc.1, hlt_eq hk hk' hc.2⟩
             | exact ⟨hlt_eq hi hi' hc, hge_eq hj hj', hge_eq hk hk'⟩
             | exact ⟨hge_eq hi hi', hlt_eq hj hj' hc, hge_eq hk hk'⟩
             | exact ⟨hge_eq hi hi', hge_eq hj hj', hlt_eq hk hk' hc⟩))
    rw [h1, h2, Field.add_zero]

/-- Exact decomposition `⟨a+1, b+1, c+1⟩ = ⟨a, b, c⟩^{embed} + Sh_1(a, b, c)` under `mmToShellIdx`,
yielding the universal unit-step matrix-multiplication border-rank bound over EVERY field `F`! -/
theorem mm_succ_border_rank_le {a b c r0 r1 : Nat}
    (h0 : HasBorderRankGen (mmTensor (F := F) a b c) r0)
    (h1 : HasBorderRankGen (shTensor (F := F) a b c 1) r1) :
    HasBorderRankGen (mmTensor (F := F) (a + 1) (b + 1) (c + 1)) (r0 + r1) := by
  obtain ⟨D, a0, b0, c0, hlo0, hhi0⟩ := h0
  let aE : Fin r0 → Fin ((a + 1) * (b + 1)) → FPS F := fun k x =>
    match finToMode a b x with | .old i j => a0 k (prodToFin a b (i, j)) | _ => fpsZero
  let bE : Fin r0 → Fin ((b + 1) * (c + 1)) → FPS F := fun k y =>
    match finToMode b c y with | .old j k' => b0 k (prodToFin b c (j, k')) | _ => fpsZero
  let cE : Fin r0 → Fin ((c + 1) * (a + 1)) → FPS F := fun k z =>
    match finToMode c a z with | .old k' i => c0 k (prodToFin c a (k', i)) | _ => fpsZero
  have hemb_eval : ∀ x y z d,
      fpsTensorEvalGen r0 aE bE cE x y z d =
      match finToMode a b x, finToMode b c y, finToMode c a z with
      | .old i j, .old j' k', .old k'' i' =>
        fpsTensorEvalGen r0 a0 b0 c0 (prodToFin a b (i, j)) (prodToFin b c (j', k')) (prodToFin c a (k'', i')) d
      | _, _, _ => 0 := by
    intro x y z d
    unfold fpsTensorEvalGen
    dsimp only [aE, bE, cE]
    cases finToMode a b x <;> cases finToMode b c y <;> cases finToMode c a z
    · rfl
    all_goals
      rw [finSum_congr (g := fun _ => (0 : F))]
      · exact finSum_const_zero r0
      · intro k
        have h0l : ∀ f : FPS F, fpsMul fpsZero f = fpsZero := fun f => funext (fpsZero_mul f)
        have h0r : ∀ f : FPS F, fpsMul f fpsZero = fpsZero := fun f => funext (fpsMul_zero f)
        first
        | exact fpsMul_zero _ d
        | (rw [h0l, fpsZero_mul])
        | (rw [h0r, fpsZero_mul])
  have h0e : HasBorderRankGen (fun x y z => mmEmbMode (F := F) (finToMode a b x) (finToMode b c y) (finToMode c a z)) r0 := by
    refine ⟨D, aE, bE, cE, fun x y z d hd => ?_, fun x y z => ?_⟩
    · rw [hemb_eval]
      cases finToMode a b x <;> cases finToMode b c y <;> cases finToMode c a z <;> try rfl
      exact hlo0 _ _ _ d hd
    · dsimp only; rw [hemb_eval]
      generalize finToMode a b x = mx; generalize finToMode b c y = my; generalize finToMode c a z = mz
      cases mx <;> cases my <;> cases mz <;> try rfl
      dsimp only [mmEmbMode]; rw [hhi0]; unfold mmTensor
      rw [finToProd_prodToFin, finToProd_prodToFin, finToProd_prodToFin]
  have hsum := hasBorderRankGen_add h0e h1
  have hre := hasBorderRankGen_reindex (mmToShellIdx a b) (mmToShellIdx b c) (mmToShellIdx c a) hsum
  have heq : (fun x' y' z' =>
      mmEmbMode (F := F) (finToMode a b (mmToShellIdx a b x'))
        (finToMode b c (mmToShellIdx b c y')) (finToMode c a (mmToShellIdx c a z')) +
      shTensor (F := F) a b c 1 (mmToShellIdx a b x') (mmToShellIdx b c y') (mmToShellIdx c a z')) =
      mmTensor (F := F) (a + 1) (b + 1) (c + 1) := by
    funext x' y' z'
    unfold mmToShellIdx shTensor mmTensor
    rw [finToMode_modeToFin, finToMode_modeToFin, finToMode_modeToFin]
    exact mm_add_sh1_eq_mmSucc _ _ _ _ _ _
  rw [heq] at hre; exact hre

end ShellDef

end BoundaryBorderRank
