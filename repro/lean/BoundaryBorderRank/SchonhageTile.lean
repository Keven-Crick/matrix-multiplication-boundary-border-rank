import BoundaryBorderRank.UniversalBeats

/-!
# Abstract Schönhage Degree-2 Tile & Exact `n = 3` Strict Separation (`SchonhageTile`)

Author: Keven Crick
Pure-`Init` Lean `4.37.0` (`import Init`, zero Mathlib).

Provides:
1. Integer square root `natSqrt` with exact brackets `natSqrt n ^ 2 ≤ n < (natSqrt n + 1)^2`.
2. Boolean cardinality helper `countTrue` + `countTrue_of_inj` + `hasBorderRankGen_filtered_singletons`.
3. **`schonhage_abstract`**: exact `{-1, 0, 1}` degree-2 `Z[t]` degeneration of the Schönhage
   partial-MM tile `((e1 + 1) × (h1 + 1)) ⊕ (e1 * h1)` with border rank `(e1 + 1) * (h1 + 1) + 1`,
   valid over EVERY field `F` (including `GF2`).
4. **`schonhage_embed_sum`**: hypothesis-free coordinate pushforward of `schonhage_abstract`.
5. **`sh0_333_border_rank_le_31`** & **`sh1_333_border_rank_le_32`**: exact characteristic-free
   strict separation `R_bar_F(Sh_1(3, 3, 3)) ≤ 32 < 34` over EVERY field `F`.
-/

namespace BoundaryBorderRank

/-! ## Section 1: Integer Square Root `natSqrt` -/

private def natSqrtAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else natSqrtAux n k

/-- Floor integer square root `⌊√n⌋`. -/
def natSqrt (n : Nat) : Nat := natSqrtAux n n

private theorem natSqrtAux_sq_le (n k : Nat) :
    natSqrtAux n k * natSqrtAux n k ≤ n := by
  induction k with
  | zero => simp [natSqrtAux]
  | succ k ih =>
    unfold natSqrtAux
    by_cases h : (k + 1) * (k + 1) ≤ n
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact ih

private theorem natSqrtAux_lt_succ_sq (n k : Nat) (h : n < (k + 1) * (k + 1)) :
    n < (natSqrtAux n k + 1) * (natSqrtAux n k + 1) := by
  induction k with
  | zero => simp [natSqrtAux] at h ⊢; omega
  | succ k ih =>
    unfold natSqrtAux
    by_cases hle : (k + 1) * (k + 1) ≤ n
    · simp only [hle, ↓reduceIte]; exact h
    · simp only [hle, ↓reduceIte]; exact ih (by omega)

theorem natSqrt_sq_le (n : Nat) : natSqrt n * natSqrt n ≤ n :=
  natSqrtAux_sq_le n n

theorem natSqrt_lt_succ_sq (n : Nat) : n < (natSqrt n + 1) * (natSqrt n + 1) :=
  natSqrtAux_lt_succ_sq n n (by
    have h1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega)

theorem natSqrt_ge_two {n : Nat} (hn : 4 ≤ n) : 2 ≤ natSqrt n := by
  have hlt := natSqrt_lt_succ_sq n
  by_cases h : natSqrt n < 2
  · have hle : natSqrt n + 1 ≤ 2 := by omega
    have hsq : (natSqrt n + 1) * (natSqrt n + 1) ≤ 2 * 2 := Nat.mul_le_mul hle hle
    omega
  · omega

theorem natSqrt_eq_one {n : Nat} (h1 : 1 ≤ n) (h3 : n ≤ 3) : natSqrt n = 1 := by
  have hsq := natSqrt_sq_le n
  have hlt := natSqrt_lt_succ_sq n
  by_cases h0 : natSqrt n = 0
  · rw [h0] at hlt; omega
  · by_cases h2 : 2 ≤ natSqrt n
    · have : 2 * 2 ≤ natSqrt n * natSqrt n := Nat.mul_le_mul h2 h2
      omega
    · omega

/-! ## Section 2: Boolean Counting Helper `countTrue` -/

/-- Number of indices `i : Fin N` where `P i = true`. -/
def countTrue : (N : Nat) → (Fin N → Bool) → Nat
  | 0, _ => 0
  | N + 1, P => countTrue N (fun i => P i.castSucc) + if P ⟨N, Nat.lt_succ_self N⟩ then 1 else 0

theorem countTrue_congr {N : Nat} {P Q : Fin N → Bool} (h : ∀ i, P i = Q i) :
    countTrue N P = countTrue N Q := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold countTrue
    rw [ih (fun i => h i.castSucc), h ⟨N, Nat.lt_succ_self N⟩]

theorem countTrue_false (N : Nat) : countTrue N (fun _ => false) = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => unfold countTrue; rw [ih]; rfl

theorem countTrue_add_neg (N : Nat) (P : Fin N → Bool) :
    countTrue N P + countTrue N (fun i => !P i) = N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold countTrue
    have hprev := ih (fun i => P i.castSucc)
    cases h : P ⟨N, Nat.lt_succ_self N⟩ <;> simp [h] <;> omega

private theorem countTrue_clear_one {N : Nat} (P : Fin N → Bool) (i0 : Fin N) (h0 : P i0 = true) :
    countTrue N P = countTrue N (fun i => if i = i0 then false else P i) + 1 := by
  induction N with
  | zero => exact Fin.elim0 i0
  | succ N ih =>
    unfold countTrue
    by_cases hlast : i0 = ⟨N, Nat.lt_succ_self N⟩
    · subst hlast
      simp only [h0, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
      have hsame : countTrue N (fun i => P i.castSucc) =
                   countTrue N (fun i => if i.castSucc = ⟨N, Nat.lt_succ_self N⟩ then false else P i.castSucc) := by
        apply countTrue_congr; intro i
        have hne : i.castSucc ≠ (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) := by
          intro he; have := congrArg Fin.val he; dsimp at this; have := i.isLt; omega
        simp only [hne, ↓reduceIte]
      rw [hsame]
    · have hlt : i0.val < N := by
        have hne : i0.val ≠ N := fun h => hlast (Fin.ext h)
        have := i0.isLt; omega
      let i0' : Fin N := ⟨i0.val, hlt⟩
      have hcast : i0'.castSucc = i0 := Fin.ext rfl
      have h0' : P i0'.castSucc = true := by rw [hcast]; exact h0
      have hih := ih (fun i => P i.castSucc) i0' h0'
      have hne_last : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) ≠ i0 := fun h => hlast h.symm
      simp only [hne_last, ↓reduceIte]
      have hsame : countTrue N (fun i => if i = i0' then false else P i.castSucc) =
                   countTrue N (fun i => if i.castSucc = i0 then false else P i.castSucc) := by
        apply countTrue_congr; intro i
        have hiff : i = i0' ↔ i.castSucc = i0 :=
          ⟨fun h => by subst h; exact hcast,
           fun h => Fin.ext (by have hv := congrArg Fin.val h; exact hv)⟩
        by_cases hc : i = i0'
        · subst hc; simp only [hcast, ↓reduceIte]
        · have hc' : i.castSucc ≠ i0 := fun h => hc (hiff.mpr h)
          simp only [hc, hc', ↓reduceIte]
      rw [hih, hsame]; omega

/-- If `g : Fin M → Fin N` is injective and its image is `{i | P i = true}`, then `countTrue N P = M`. -/
theorem countTrue_of_inj {M N : Nat} (g : Fin M → Fin N)
    (hg : ∀ u v, g u = g v → u = v) (P : Fin N → Bool)
    (hP : ∀ i, P i = true ↔ ∃ u : Fin M, g u = i) :
    countTrue N P = M := by
  induction M generalizing P with
  | zero =>
    have hf : ∀ i, P i = false := fun i => by
      cases h : P i with
      | false => rfl
      | true => rcases (hP i).mp h with ⟨u, _⟩; exact Fin.elim0 u
    rw [countTrue_congr hf, countTrue_false]
  | succ M ih =>
    let i0 := g ⟨M, Nat.lt_succ_self M⟩
    have h0 : P i0 = true := (hP i0).mpr ⟨⟨M, Nat.lt_succ_self M⟩, rfl⟩
    rw [countTrue_clear_one P i0 h0]
    have hih := ih (fun u => g u.castSucc)
      (fun u v huv => Fin.ext (by have := congrArg Fin.val (hg u.castSucc v.castSucc huv); exact this))
      (fun i => if i = i0 then false else P i)
      (fun i => by
        by_cases hi : i = i0
        · subst hi; simp only [↓reduceIte, Bool.false_eq_true, false_iff]
          intro ⟨u, hu⟩
          have he := hg u.castSucc ⟨M, Nat.lt_succ_self M⟩ hu
          have hv := congrArg Fin.val he; dsimp at hv; have := u.isLt; omega
        · simp only [hi, ↓reduceIte, hP]
          constructor
          · intro ⟨u, hu⟩
            have hne : u ≠ ⟨M, Nat.lt_succ_self M⟩ := fun h => by subst h; exact hi hu.symm
            have hlt : u.val < M := by
              have hnv : u.val ≠ M := fun h => hne (Fin.ext h)
              have := u.isLt; omega
            exact ⟨⟨u.val, hlt⟩, hu⟩
          · intro ⟨u, hu⟩; exact ⟨u.castSucc, hu⟩)
    rw [hih]

section SchonhageTileSection

variable {F : Type} [Field F]

/-- Filtered sum of singletons has border rank `countTrue N P`. -/
theorem hasBorderRankGen_filtered_singletons {dA dB dC N : Nat}
    (P : Fin N → Bool) (fA : Fin N → Fin dA) (fB : Fin N → Fin dB) (fC : Fin N → Fin dC) :
    HasBorderRankGen (F := F)
      (fun x y z => finSum N (fun i => if P i then
        (if x = fA i then (1 : F) else 0) * (if y = fB i then 1 else 0) * (if z = fC i then 1 else 0)
        else 0))
      (countTrue N P) := by
  have hfs := hasBorderRankGen_finSum N
    (fun i x y z => if P i then
      (if x = fA i then (1 : F) else 0) * (if y = fB i then 1 else 0) * (if z = fC i then 1 else 0)
      else 0)
    (fun i => if P i then 1 else 0)
    (fun i => by
      cases hpi : P i with
      | true =>
        simp only [↓reduceIte]
        exact hasBorderRankGen_single (fun x => if x = fA i then 1 else 0)
          (fun y => if y = fB i then 1 else 0) (fun z => if z = fC i then 1 else 0)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hasBorderRankGen_zero)
  have hcnt : ∀ (n : Nat) (Q : Fin n → Bool), finSumNat n (fun i => if Q i then 1 else 0) = countTrue n Q := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro Q; unfold finSumNat countTrue; rw [ih (fun i => Q i.castSucc)]
  rw [hcnt N P] at hfs; exact hfs

/-! ## Section 3: Abstract Degree-2 `{-1, 0, 1}` Schönhage Tile (`schonhage_abstract` & `schonhage_embed_sum`) -/

/-- Canonical Schönhage partial-MM tensor `((e1 + 1) × (h1 + 1)) ⊕ (e1 * h1)` on
`((e1 + 1) + e1 * h1) × ((h1 + 1) + e1 * h1) × ((e1 + 1) * (h1 + 1) + 1)`. -/
def schonhageTensor (e1 h1 : Nat) :
    Fin ((e1 + 1) + e1 * h1) → Fin ((h1 + 1) + e1 * h1) → Fin ((e1 + 1) * (h1 + 1) + 1) → F :=
  fun x y z =>
    if x.val < e1 + 1 then
      if y.val < h1 + 1 then
        if z.val = x.val * (h1 + 1) + y.val then 1 else 0
      else 0
    else
      if y.val < h1 + 1 then 0
      else if x.val - (e1 + 1) = y.val - (h1 + 1) ∧ z.val = (e1 + 1) * (h1 + 1) then 1 else 0

/-- **Abstract Schönhage Degree-2 `{-1, 0, 1}` Tile (`schonhage_abstract`):**
Valid for ALL `e1, h1 : Nat` and EVERY field `F` (including `GF2`), proving
`R_bar_F(schonhageTensor e1 h1) ≤ (e1 + 1) * (h1 + 1) + 1`! -/
theorem schonhage_abstract (e1 h1 : Nat) :
    HasBorderRankGen (schonhageTensor (F := F) e1 h1) ((e1 + 1) * (h1 + 1) + 1) := by
  let aM : Fin (e1 + 1) → Fin (h1 + 1) → Fin ((e1 + 1) + e1 * h1) → FPS F := fun p q x d =>
    if hx : x.val < e1 + 1 then
      match d with | 0 => if x.val = p.val then 1 else 0 | _ => 0
    else
      let u := finToProd e1 h1 ⟨x.val - (e1 + 1), by have := x.isLt; omega⟩
      match d with
      | 1 => if q.val = u.2.val then (if p.val = u.1.val then 1 else if p.val = e1 then -1 else 0) else 0
      | _ => 0
  let bM : Fin (e1 + 1) → Fin (h1 + 1) → Fin ((h1 + 1) + e1 * h1) → FPS F := fun p q y d =>
    if hy : y.val < h1 + 1 then
      match d with | 0 => if y.val = q.val then 1 else 0 | _ => 0
    else
      let v := finToProd e1 h1 ⟨y.val - (h1 + 1), by have := y.isLt; omega⟩
      match d with
      | 1 => if p.val = v.1.val then (if q.val = v.2.val then 1 else if q.val = h1 then -1 else 0) else 0
      | _ => 0
  let cM : Fin (e1 + 1) → Fin (h1 + 1) → Fin ((e1 + 1) * (h1 + 1) + 1) → FPS F := fun p q z d =>
    match d with
    | 0 => if z.val = (e1 + 1) * (h1 + 1) then 1 else 0
    | 2 => if z.val = p.val * (h1 + 1) + q.val then 1 else 0
    | _ => 0
  let aF : Fin ((e1 + 1) * (h1 + 1) + 1) → Fin ((e1 + 1) + e1 * h1) → FPS F := fun k x d =>
    if hk : k.val < (e1 + 1) * (h1 + 1) then
      let pq := finToProd (e1 + 1) (h1 + 1) ⟨k.val, hk⟩
      aM pq.1 pq.2 x d
    else
      match d with | 0 => if x.val < e1 + 1 then -1 else 0 | _ => 0
  let bF : Fin ((e1 + 1) * (h1 + 1) + 1) → Fin ((h1 + 1) + e1 * h1) → FPS F := fun k y d =>
    if hk : k.val < (e1 + 1) * (h1 + 1) then
      let pq := finToProd (e1 + 1) (h1 + 1) ⟨k.val, hk⟩
      bM pq.1 pq.2 y d
    else
      match d with | 0 => if y.val < h1 + 1 then 1 else 0 | _ => 0
  let cF : Fin ((e1 + 1) * (h1 + 1) + 1) → Fin ((e1 + 1) * (h1 + 1) + 1) → FPS F := fun k z d =>
    if hk : k.val < (e1 + 1) * (h1 + 1) then
      let pq := finToProd (e1 + 1) (h1 + 1) ⟨k.val, hk⟩
      cM pq.1 pq.2 z d
    else
      match d with | 0 => if z.val = (e1 + 1) * (h1 + 1) then 1 else 0 | _ => 0
  have hgrid : ∀ (g : Fin (e1 + 1) → Fin (h1 + 1) → F),
      finSum ((e1 + 1) * (h1 + 1)) (fun idx => g (finToProd (e1 + 1) (h1 + 1) idx).1 (finToProd (e1 + 1) (h1 + 1) idx).2) =
      finSum (e1 + 1) (fun p => finSum (h1 + 1) (fun q => g p q)) := by
    intro g
    have hmul : ∀ (n : Nat) (fn : Nat → F),
        finSum (n * (h1 + 1)) (fun i => fn i.val) =
        finSum n (fun p => finSum (h1 + 1) (fun q => fn (p.val * (h1 + 1) + q.val))) := by
      intro n fn
      have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (f : Nat → F),
          finSum n1 (fun i => f i.val) = finSum n2 (fun i => f i.val) := by
        intro n1 n2 he f; subst he; rfl
      induction n with
      | zero => rw [hcast (0 * (h1 + 1)) 0 (Nat.zero_mul _) fn]; rfl
      | succ n ihn =>
        have hstep : (n + 1) * (h1 + 1) = n * (h1 + 1) + (h1 + 1) := Nat.succ_mul n (h1 + 1)
        rw [hcast _ _ hstep fn, finSum_add_split (n * (h1 + 1)) (h1 + 1), ihn, finSum_succ]
        rfl
    let fn : Nat → F := fun k =>
      if hk : k < (e1 + 1) * (h1 + 1) then
        g (finToProd (e1 + 1) (h1 + 1) ⟨k, hk⟩).1 (finToProd (e1 + 1) (h1 + 1) ⟨k, hk⟩).2
      else 0
    have h1' : finSum ((e1 + 1) * (h1 + 1)) (fun idx => g (finToProd (e1 + 1) (h1 + 1) idx).1 (finToProd (e1 + 1) (h1 + 1) idx).2) =
               finSum ((e1 + 1) * (h1 + 1)) (fun idx => fn idx.val) :=
      finSum_congr fun idx => by dsimp only [fn]; simp only [idx.isLt, ↓reduceDIte]
    rw [h1', hmul (e1 + 1) fn]
    apply finSum_congr; intro p; apply finSum_congr; intro q
    have hlt : p.val * (h1 + 1) + q.val < (e1 + 1) * (h1 + 1) := by
      have hp : p.val + 1 ≤ e1 + 1 := p.isLt
      have hm : (p.val + 1) * (h1 + 1) ≤ (e1 + 1) * (h1 + 1) := Nat.mul_le_mul_right (h1 + 1) hp
      have hs : (p.val + 1) * (h1 + 1) = p.val * (h1 + 1) + (h1 + 1) := Nat.succ_mul p.val (h1 + 1)
      have hq := q.isLt; omega
    dsimp only [fn]; simp only [hlt, ↓reduceDIte]
    have hpq : finToProd (e1 + 1) (h1 + 1) ⟨p.val * (h1 + 1) + q.val, hlt⟩ = (p, q) := by
      have hpr : (⟨p.val * (h1 + 1) + q.val, hlt⟩ : Fin ((e1 + 1) * (h1 + 1))) = prodToFin (e1 + 1) (h1 + 1) (p, q) := rfl
      rw [hpr, finToProd_prodToFin]
    rw [hpq]
  have hsum_cancel : ∀ (n : Nat) (u : Fin n),
      finSum (n + 1) (fun p => if p.val = u.val then (1 : F) else if p.val = n then -1 else 0) = 0 := by
    intro n u
    rw [finSum_succ]
    have hne_last : n ≠ u.val := by have := u.isLt; omega
    have hlast : (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = u.val then (1 : F)
                  else if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val = n then -1 else 0) = -1 := by
      dsimp only; simp [hne_last]
    have hfirst : finSum n (fun p : Fin n => if p.castSucc.val = u.val then (1 : F) else if p.castSucc.val = n then -1 else 0) = 1 := by
      rw [finSum_congr (g := fun p : Fin n => if p = u then (1 : F) else 0)]
      · exact finSum_ite_eq n u (fun _ => (1 : F))
      · intro p
        have hnp : p.val ≠ n := by have := p.isLt; omega
        by_cases hp : p = u
        · subst hp; simp
        · have hpv : p.val ≠ u.val := fun h => hp (Fin.ext h)
          simp [hp, hpv, hnp]
    rw [hfirst, hlast, Field.add_neg_cancel]
  have hsplit : ∀ (x : Fin ((e1 + 1) + e1 * h1)) (y : Fin ((h1 + 1) + e1 * h1)) (z : Fin ((e1 + 1) * (h1 + 1) + 1)) (d : Nat),
      fpsTensorEvalGen ((e1 + 1) * (h1 + 1) + 1) aF bF cF x y z d =
      finSum (e1 + 1) (fun p => finSum (h1 + 1) (fun q => fpsMul (fpsMul (aM p q x) (bM p q y)) (cM p q z) d)) +
      fpsMul (fpsMul (aF ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩ x) (bF ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩ y))
             (cF ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩ z) d := by
    intro x y z d
    unfold fpsTensorEvalGen
    rw [finSum_succ]
    congr 1
    rw [← hgrid]
    apply finSum_congr; intro idx
    have hlt : idx.castSucc.val < (e1 + 1) * (h1 + 1) := idx.isLt
    have h1' : aF idx.castSucc x = aM (finToProd (e1 + 1) (h1 + 1) idx).1 (finToProd (e1 + 1) (h1 + 1) idx).2 x := by
      funext t; dsimp only [aF]; simp only [hlt, ↓reduceDIte]; rfl
    have h2' : bF idx.castSucc y = bM (finToProd (e1 + 1) (h1 + 1) idx).1 (finToProd (e1 + 1) (h1 + 1) idx).2 y := by
      funext t; dsimp only [bF]; simp only [hlt, ↓reduceDIte]; rfl
    have h3' : cF idx.castSucc z = cM (finToProd (e1 + 1) (h1 + 1) idx).1 (finToProd (e1 + 1) (h1 + 1) idx).2 z := by
      funext t; dsimp only [cF]; simp only [hlt, ↓reduceDIte]; rfl
    rw [h1', h2', h3']
  refine ⟨2, aF, bF, cF, ?_, ?_⟩
  · -- Degrees `d < 2` (`d = 0` and `d = 1`) vanish identically!
    intro x y z d hd
    rw [hsplit]
    have hlast_not : ¬ ((e1 + 1) * (h1 + 1) < (e1 + 1) * (h1 + 1)) := Nat.lt_irrefl _
    match d with
    | 0 =>
      simp only [fpsMul3_at_0]
      dsimp only [aF, bF, cF, aM, bM, cM]
      simp only [hlast_not, ↓reduceDIte]
      by_cases hx : x.val < e1 + 1 <;> by_cases hy : y.val < h1 + 1
      · simp only [hx, hy, ↓reduceDIte, ↓reduceIte]
        have hhit : finSum (e1 + 1) (fun p => finSum (h1 + 1) (fun q =>
            (if x.val = p.val then (1 : F) else 0) * (if y.val = q.val then 1 else 0) *
            (if z.val = (e1 + 1) * (h1 + 1) then 1 else 0))) =
            if z.val = (e1 + 1) * (h1 + 1) then 1 else 0 := by
          rw [finSum_congr (g := fun p : Fin (e1 + 1) =>
              if p = ⟨x.val, hx⟩ then (if z.val = (e1 + 1) * (h1 + 1) then (1 : F) else 0) else 0)]
          · exact finSum_ite_eq (e1 + 1) ⟨x.val, hx⟩ _
          · intro p
            by_cases hp : p = ⟨x.val, hx⟩
            · subst hp
              simp only [↓reduceIte, Field.one_mul]
              rw [finSum_congr (g := fun q : Fin (h1 + 1) =>
                  if q = ⟨y.val, hy⟩ then (if z.val = (e1 + 1) * (h1 + 1) then (1 : F) else 0) else 0)]
              · exact finSum_ite_eq (h1 + 1) ⟨y.val, hy⟩ _
              · intro q
                by_cases hq : q = ⟨y.val, hy⟩
                · subst hq; simp [Field.one_mul]
                · have hqv : y.val ≠ q.val := fun h => hq (Fin.ext h.symm)
                  simp [hq, hqv, Field.zero_mul]
            · have hpv : x.val ≠ p.val := fun h => hp (Fin.ext h.symm)
              simp only [hp, hpv, ↓reduceIte, Field.zero_mul]
              exact finSum_const_zero (h1 + 1)
        rw [hhit]
        by_cases hz : z.val = (e1 + 1) * (h1 + 1) <;>
          simp [hz, Field.mul_one, Field.mul_zero, Field.add_neg_cancel, Field.add_zero]
      · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.mul_zero, Field.zero_mul, finSum_const_zero, Field.add_zero]
      · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.zero_mul, finSum_const_zero, Field.add_zero]
      · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.zero_mul, finSum_const_zero, Field.add_zero]
    | 1 =>
      simp only [fpsMul3_at_1]
      dsimp only [aF, bF, cF, aM, bM, cM]
      simp only [hlast_not, ↓reduceDIte, Field.mul_zero, Field.zero_mul, Field.add_zero, Field.zero_add]
      by_cases hx : x.val < e1 + 1 <;> by_cases hy : y.val < h1 + 1
      · simp only [hx, hy, ↓reduceDIte, Field.mul_zero, Field.zero_mul, Field.add_zero, finSum_const_zero]
      · simp only [hx, hy, ↓reduceDIte, Field.zero_mul, Field.add_zero]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (e1 + 1)
        · intro p
          by_cases hp : x.val = p.val
          · simp only [hp, ↓reduceIte, Field.one_mul]
            generalize finToProd e1 h1 ⟨y.val - (h1 + 1), by have := y.isLt; omega⟩ = v
            by_cases hpv : p.val = v.1.val
            · simp only [hpv, ↓reduceIte]
              rw [finSum_mul_right, hsum_cancel h1 v.2, Field.zero_mul]
            · simp only [hpv, ↓reduceIte, Field.zero_mul, finSum_const_zero]
          · simp only [hp, ↓reduceIte, Field.zero_mul, finSum_const_zero]
      · simp only [hx, hy, ↓reduceDIte, Field.mul_zero, Field.zero_add]
        rw [finSum_swap]
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (h1 + 1)
        · intro q
          by_cases hq : y.val = q.val
          · simp only [hq, ↓reduceIte, Field.mul_one]
            generalize finToProd e1 h1 ⟨x.val - (e1 + 1), by have := x.isLt; omega⟩ = u
            by_cases hqu : q.val = u.2.val
            · simp only [hqu, ↓reduceIte]
              rw [finSum_mul_right, hsum_cancel e1 u.1, Field.zero_mul]
            · simp only [hqu, ↓reduceIte, Field.zero_mul, finSum_const_zero]
          · simp only [hq, ↓reduceIte, Field.mul_zero, Field.zero_mul, finSum_const_zero]
      · simp only [hx, hy, ↓reduceDIte, Field.zero_mul, Field.mul_zero, Field.add_zero, finSum_const_zero]
    | _ + 2 => omega
  · -- Degree `d = 2` equals `schonhageTensor e1 h1`!
    intro x y z
    rw [hsplit]
    have hlast_not : ¬ ((e1 + 1) * (h1 + 1) < (e1 + 1) * (h1 + 1)) := Nat.lt_irrefl _
    simp only [fpsMul3_at_2]
    dsimp only [aF, bF, cF, aM, bM, cM]
    simp only [hlast_not, ↓reduceDIte, Field.mul_zero, Field.zero_mul, Field.add_zero]
    unfold schonhageTensor
    by_cases hx : x.val < e1 + 1 <;> by_cases hy : y.val < h1 + 1
    · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.mul_zero, Field.zero_mul, Field.add_zero]
      rw [finSum_congr (g := fun p : Fin (e1 + 1) =>
          if p = ⟨x.val, hx⟩ then (if z.val = x.val * (h1 + 1) + y.val then (1 : F) else 0) else 0)]
      · exact finSum_ite_eq (e1 + 1) ⟨x.val, hx⟩ _
      · intro p
        by_cases hp : p = ⟨x.val, hx⟩
        · subst hp
          simp only [↓reduceIte, Field.one_mul]
          rw [finSum_congr (g := fun q : Fin (h1 + 1) =>
              if q = ⟨y.val, hy⟩ then (if z.val = x.val * (h1 + 1) + y.val then (1 : F) else 0) else 0)]
          · exact finSum_ite_eq (h1 + 1) ⟨y.val, hy⟩ _
          · intro q
            by_cases hq : q = ⟨y.val, hy⟩
            · subst hq; simp [Field.one_mul]
            · have hqv : y.val ≠ q.val := fun h => hq (Fin.ext h.symm)
              simp [hq, hqv, Field.zero_mul]
        · have hpv : x.val ≠ p.val := fun h => hp (Fin.ext h.symm)
          simp only [hp, hpv, ↓reduceIte, Field.zero_mul]
          exact finSum_const_zero (h1 + 1)
    · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.mul_zero, Field.zero_mul, Field.add_zero, finSum_const_zero]
    · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.mul_zero, Field.zero_mul, Field.add_zero, finSum_const_zero]
    · simp only [hx, hy, ↓reduceDIte, ↓reduceIte, Field.zero_mul, Field.zero_add, Field.add_zero]
      have hterm : ∀ (u v : Fin e1 × Fin h1) (p : Fin (e1 + 1)) (q : Fin (h1 + 1)),
          (if q.val = u.2.val then (if p.val = u.1.val then (1 : F) else if p.val = e1 then -1 else 0) else 0) *
          (if p.val = v.1.val then (if q.val = v.2.val then (1 : F) else if q.val = h1 then -1 else 0) else 0) *
          (if z.val = (e1 + 1) * (h1 + 1) then 1 else 0) =
          if p = ⟨u.1.val, by have := u.1.isLt; omega⟩ ∧ q = ⟨u.2.val, by have := u.2.isLt; omega⟩ then
            (if u = v ∧ z.val = (e1 + 1) * (h1 + 1) then 1 else 0)
          else 0 := by
        intro u v p q
        by_cases hqu : q.val = u.2.val
        · have hq_lt : q.val ≠ h1 := by have := u.2.isLt; omega
          by_cases hpv : p.val = v.1.val
          · have hp_lt : p.val ≠ e1 := by have := v.1.isLt; omega
            by_cases hpu : p.val = u.1.val
            · have hp_eq : p = ⟨u.1.val, by have := u.1.isLt; omega⟩ := Fin.ext hpu
              have hq_eq : q = ⟨u.2.val, by have := u.2.isLt; omega⟩ := Fin.ext hqu
              have hu1v1 : u.1 = v.1 := Fin.ext (hpu.symm.trans hpv)
              by_cases hqv : q.val = v.2.val
              · have hu2v2 : u.2 = v.2 := Fin.ext (hqu.symm.trans hqv)
                have huv : u = v := Prod.ext hu1v1 hu2v2
                have hA1 : (if q.val = u.2.val then (if p.val = u.1.val then (1 : F) else if p.val = e1 then -1 else 0) else 0) = 1 := by
                  simp only [hqu, hpu, ↓reduceIte]
                have hB1 : (if p.val = v.1.val then (if q.val = v.2.val then (1 : F) else if q.val = h1 then -1 else 0) else 0) = 1 := by
                  simp only [hpv, hqv, ↓reduceIte]
                rw [hA1, hB1, Field.one_mul, Field.one_mul]
                simp only [hp_eq, hq_eq, huv, and_self, true_and, ↓reduceIte]
              · have huv : u ≠ v := fun h => hqv (hqu.trans (congrArg (fun pr => pr.2.val) h))
                have hB0 : (if p.val = v.1.val then (if q.val = v.2.val then (1 : F) else if q.val = h1 then -1 else 0) else 0) = 0 := by
                  simp only [hpv, hqv, hq_lt, ↓reduceIte]
                rw [hB0, Field.mul_zero, Field.zero_mul]
                simp only [hp_eq, hq_eq, huv, and_self, false_and, ↓reduceIte]
            · have hp_ne : p ≠ ⟨u.1.val, by have := u.1.isLt; omega⟩ := fun h => hpu (congrArg Fin.val h)
              have hL : (if q.val = u.2.val then (if p.val = u.1.val then (1 : F) else if p.val = e1 then -1 else 0) else 0) *
                        (if p.val = v.1.val then (if q.val = v.2.val then (1 : F) else if q.val = h1 then -1 else 0) else 0) *
                        (if z.val = (e1 + 1) * (h1 + 1) then 1 else 0) = 0 := by
                simp only [hqu, hpu, hp_lt, ↓reduceIte, Field.zero_mul]
              have hR : (if p = ⟨u.1.val, by have := u.1.isLt; omega⟩ ∧ q = ⟨u.2.val, by have := u.2.isLt; omega⟩ then
                          (if u = v ∧ z.val = (e1 + 1) * (h1 + 1) then (1 : F) else 0) else 0) = 0 := by
                simp only [hp_ne, false_and, ↓reduceIte]
              rw [hL, hR]
          · by_cases hpu : p.val = u.1.val
            · have hp_eq : p = ⟨u.1.val, by have := u.1.isLt; omega⟩ := Fin.ext hpu
              have hq_eq : q = ⟨u.2.val, by have := u.2.isLt; omega⟩ := Fin.ext hqu
              have huv : u ≠ v := fun h => hpv (hpu.trans (congrArg (fun pr => pr.1.val) h))
              have hL : (if q.val = u.2.val then (if p.val = u.1.val then (1 : F) else if p.val = e1 then -1 else 0) else 0) *
                        (if p.val = v.1.val then (if q.val = v.2.val then (1 : F) else if q.val = h1 then -1 else 0) else 0) *
                        (if z.val = (e1 + 1) * (h1 + 1) then 1 else 0) = 0 := by
                simp only [hpv, ↓reduceIte, Field.mul_zero, Field.zero_mul]
              have hR : (if p = ⟨u.1.val, by have := u.1.isLt; omega⟩ ∧ q = ⟨u.2.val, by have := u.2.isLt; omega⟩ then
                          (if u = v ∧ z.val = (e1 + 1) * (h1 + 1) then (1 : F) else 0) else 0) = 0 := by
                simp only [hp_eq, hq_eq, huv, and_self, false_and, ↓reduceIte]
              rw [hL, hR]
            · have hp_ne : p ≠ ⟨u.1.val, by have := u.1.isLt; omega⟩ := fun h => hpu (congrArg Fin.val h)
              simp only [hpv, hp_ne, false_and, ↓reduceIte, Field.mul_zero, Field.zero_mul]
        · have hq_ne : q ≠ ⟨u.2.val, by have := u.2.isLt; omega⟩ := fun h => hqu (congrArg Fin.val h)
          simp only [hqu, hq_ne, and_false, ↓reduceIte, Field.zero_mul]
      have heval : ∀ (u v : Fin e1 × Fin h1),
          finSum (e1 + 1) (fun p => finSum (h1 + 1) (fun q =>
            (if q.val = u.2.val then (if p.val = u.1.val then (1 : F) else if p.val = e1 then -1 else 0) else 0) *
            (if p.val = v.1.val then (if q.val = v.2.val then (1 : F) else if q.val = h1 then -1 else 0) else 0) *
            (if z.val = (e1 + 1) * (h1 + 1) then 1 else 0))) =
          if u = v ∧ z.val = (e1 + 1) * (h1 + 1) then 1 else 0 := by
        intro u v
        rw [finSum_congr (fun p => finSum_congr (fun q => hterm u v p q))]
        rw [finSum_congr (g := fun p : Fin (e1 + 1) =>
            if p = ⟨u.1.val, by have := u.1.isLt; omega⟩ then
              (if u = v ∧ z.val = (e1 + 1) * (h1 + 1) then (1 : F) else 0)
            else 0)]
        · exact finSum_ite_eq (e1 + 1) _ _
        · intro p
          by_cases hp : p = ⟨u.1.val, by have := u.1.isLt; omega⟩
          · subst hp
            simp only [true_and, ↓reduceIte]
            exact finSum_ite_eq (h1 + 1) ⟨u.2.val, by have := u.2.isLt; omega⟩ _
          · simp only [hp, false_and, ↓reduceIte]
            exact finSum_const_zero (h1 + 1)
      rw [heval]
      have huv_iff : finToProd e1 h1 ⟨x.val - (e1 + 1), by have := x.isLt; omega⟩ =
                     finToProd e1 h1 ⟨y.val - (h1 + 1), by have := y.isLt; omega⟩ ↔
                     x.val - (e1 + 1) = y.val - (h1 + 1) := by
        constructor
        · intro h
          have h1' := congrArg (prodToFin e1 h1) h
          rw [prodToFin_finToProd, prodToFin_finToProd] at h1'
          exact congrArg Fin.val h1'
        · intro h
          have hfin : (⟨x.val - (e1 + 1), by have := x.isLt; omega⟩ : Fin (e1 * h1)) =
                      ⟨y.val - (h1 + 1), by have := y.isLt; omega⟩ := Fin.ext h
          rw [hfin]
      exact ite_congr (propext ⟨fun ⟨h1', h2'⟩ => ⟨huv_iff.mp h1', h2'⟩,
                                fun ⟨h1', h2'⟩ => ⟨huv_iff.mpr h1', h2'⟩⟩) (fun _ => rfl) (fun _ => rfl)

/-- **Universal Embedded Schönhage Tile (`schonhage_embed_sum`):**
Pushes `schonhage_abstract` along ANY coordinate maps `(fA_x, fB_y, fC_w, fA_u, fB_v, c_star)`
with ZERO injectivity or disjointness side-conditions! -/
theorem schonhage_embed_sum {dA dB dC : Nat} (e1 h1 : Nat)
    (fA_x : Fin (e1 + 1) → Fin dA) (fB_y : Fin (h1 + 1) → Fin dB)
    (fC_w : Fin (e1 + 1) → Fin (h1 + 1) → Fin dC)
    (fA_u : Fin (e1 * h1) → Fin dA) (fB_v : Fin (e1 * h1) → Fin dB) (c_star : Fin dC) :
    HasBorderRankGen (F := F)
      (fun x' y' z' =>
        (finSum (e1 + 1) fun p => finSum (h1 + 1) fun q =>
          if x' = fA_x p ∧ y' = fB_y q ∧ z' = fC_w p q then (1 : F) else 0) +
        (finSum (e1 * h1) fun u =>
          if x' = fA_u u ∧ y' = fB_v u ∧ z' = c_star then (1 : F) else 0))
      ((e1 + 1) * (h1 + 1) + 1) := by
  let fA : Fin ((e1 + 1) + e1 * h1) → Fin dA := fun x =>
    if hx : x.val < e1 + 1 then fA_x ⟨x.val, hx⟩ else fA_u ⟨x.val - (e1 + 1), by have := x.isLt; omega⟩
  let fB : Fin ((h1 + 1) + e1 * h1) → Fin dB := fun y =>
    if hy : y.val < h1 + 1 then fB_y ⟨y.val, hy⟩ else fB_v ⟨y.val - (h1 + 1), by have := y.isLt; omega⟩
  let fC : Fin ((e1 + 1) * (h1 + 1) + 1) → Fin dC := fun z =>
    if hz : z.val < (e1 + 1) * (h1 + 1) then
      let pq := finToProd (e1 + 1) (h1 + 1) ⟨z.val, hz⟩
      fC_w pq.1 pq.2
    else c_star
  have hemb := hasBorderRankGen_embed fA fB fC (schonhage_abstract (F := F) e1 h1)
  have heq :
      (fun x' y' z' =>
        finSum ((e1 + 1) + e1 * h1) (fun x => finSum ((h1 + 1) + e1 * h1) (fun y => finSum ((e1 + 1) * (h1 + 1) + 1) (fun z =>
          if x' = fA x ∧ y' = fB y ∧ z' = fC z then schonhageTensor (F := F) e1 h1 x y z else 0)))) =
      (fun x' y' z' =>
        (finSum (e1 + 1) fun p => finSum (h1 + 1) fun q =>
          if x' = fA_x p ∧ y' = fB_y q ∧ z' = fC_w p q then (1 : F) else 0) +
        (finSum (e1 * h1) fun u =>
          if x' = fA_u u ∧ y' = fB_v u ∧ z' = c_star then (1 : F) else 0)) := by
    funext x' y' z'
    rw [finSum_add_split (e1 + 1) (e1 * h1)]
    congr 1
    · -- First block `x = p < e1 + 1`: only `y = q < h1 + 1` and `z = p*(h1+1) + q` survives!
      apply finSum_congr; intro p
      rw [finSum_add_split (h1 + 1) (e1 * h1)]
      have hhi0 : finSum (e1 * h1) (fun v => finSum ((e1 + 1) * (h1 + 1) + 1) (fun z =>
          if x' = fA ⟨p.val, by have := p.isLt; omega⟩ ∧
             y' = fB ⟨(h1 + 1) + v.val, by have := v.isLt; omega⟩ ∧ z' = fC z
          then schonhageTensor (F := F) e1 h1 ⟨p.val, by have := p.isLt; omega⟩
                                               ⟨(h1 + 1) + v.val, by have := v.isLt; omega⟩ z else 0)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (e1 * h1)
        · intro v
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro z
            unfold schonhageTensor
            have hnv : ¬ ((h1 + 1) + v.val < h1 + 1) := by omega
            simp only [p.isLt, hnv, ↓reduceIte, ite_self]
      rw [hhi0, Field.add_zero]
      apply finSum_congr; intro q
      have hlt : p.val * (h1 + 1) + q.val < (e1 + 1) * (h1 + 1) := by
        have hp : p.val + 1 ≤ e1 + 1 := p.isLt
        have hm : (p.val + 1) * (h1 + 1) ≤ (e1 + 1) * (h1 + 1) := Nat.mul_le_mul_right (h1 + 1) hp
        have hs : (p.val + 1) * (h1 + 1) = p.val * (h1 + 1) + (h1 + 1) := Nat.succ_mul p.val (h1 + 1)
        have hq := q.isLt; omega
      let z0 : Fin ((e1 + 1) * (h1 + 1) + 1) := ⟨p.val * (h1 + 1) + q.val, by omega⟩
      have hfA : fA ⟨p.val, by have := p.isLt; omega⟩ = fA_x p := by
        dsimp only [fA]; simp only [p.isLt, ↓reduceDIte]
      have hfB : fB ⟨q.val, by have := q.isLt; omega⟩ = fB_y q := by
        dsimp only [fB]; simp only [q.isLt, ↓reduceDIte]
      have hfC : fC z0 = fC_w p q := by
        dsimp only [fC, z0]; simp only [hlt, ↓reduceDIte]
        have hpq : finToProd (e1 + 1) (h1 + 1) ⟨p.val * (h1 + 1) + q.val, hlt⟩ = (p, q) := by
          have hpr : (⟨p.val * (h1 + 1) + q.val, hlt⟩ : Fin ((e1 + 1) * (h1 + 1))) = prodToFin (e1 + 1) (h1 + 1) (p, q) := rfl
          rw [hpr, finToProd_prodToFin]
        rw [hpq]
      rw [finSum_congr (g := fun z : Fin ((e1 + 1) * (h1 + 1) + 1) =>
          if z = z0 then (if x' = fA_x p ∧ y' = fB_y q ∧ z' = fC_w p q then (1 : F) else 0) else 0)]
      · exact finSum_ite_eq _ z0 _
      · intro z
        unfold schonhageTensor
        dsimp only
        simp only [p.isLt, q.isLt, hfA, hfB, ↓reduceIte]
        by_cases hz : z = z0
        · subst hz; simp only [hfC, z0, ↓reduceIte]
        · have hzv : z.val ≠ p.val * (h1 + 1) + q.val := fun h => hz (Fin.ext h)
          simp only [hz, hzv, ↓reduceIte, ite_self]
    · -- Second block `x = (e1 + 1) + u`: only `y = (h1 + 1) + u` and `z = last` survives!
      apply finSum_congr; intro u
      rw [finSum_add_split (h1 + 1) (e1 * h1)]
      have hlo0 : finSum (h1 + 1) (fun q => finSum ((e1 + 1) * (h1 + 1) + 1) (fun z =>
          if x' = fA ⟨(e1 + 1) + u.val, by have := u.isLt; omega⟩ ∧
             y' = fB ⟨q.val, by have := q.isLt; omega⟩ ∧ z' = fC z
          then schonhageTensor (F := F) e1 h1 ⟨(e1 + 1) + u.val, by have := u.isLt; omega⟩
                                               ⟨q.val, by have := q.isLt; omega⟩ z else 0)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : F))]
        · exact finSum_const_zero (h1 + 1)
        · intro q
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro z
            unfold schonhageTensor
            have hnu : ¬ ((e1 + 1) + u.val < e1 + 1) := by omega
            simp only [hnu, q.isLt, ↓reduceIte, ite_self]
      rw [hlo0, Field.zero_add]
      have hfA : fA ⟨(e1 + 1) + u.val, by have := u.isLt; omega⟩ = fA_u u := by
        dsimp only [fA]
        have hnu : ¬ ((e1 + 1) + u.val < e1 + 1) := by omega
        simp only [hnu, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      have hfC_last : fC ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩ = c_star := by
        dsimp only [fC]; have hnot := Nat.lt_irrefl ((e1 + 1) * (h1 + 1)); simp only [hnot, ↓reduceDIte]
      rw [finSum_congr (g := fun v : Fin (e1 * h1) =>
          if v = u then (if x' = fA_u u ∧ y' = fB_v u ∧ z' = c_star then (1 : F) else 0) else 0)]
      · exact finSum_ite_eq (e1 * h1) u _
      · intro v
        have hnu : ¬ ((e1 + 1) + u.val < e1 + 1) := by omega
        have hnv : ¬ ((h1 + 1) + v.val < h1 + 1) := by omega
        by_cases hvu : v = u
        · subst hvu
          have hfB : fB ⟨(h1 + 1) + v.val, by have := v.isLt; omega⟩ = fB_v v := by
            dsimp only [fB]; simp only [hnv, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
          simp only [↓reduceIte]
          rw [finSum_congr (g := fun z : Fin ((e1 + 1) * (h1 + 1) + 1) =>
              if z = ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩ then
                (if x' = fA_u v ∧ y' = fB_v v ∧ z' = c_star then (1 : F) else 0)
              else 0)]
          · exact finSum_ite_eq _ ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩ _
          · intro z
            unfold schonhageTensor
            dsimp only
            simp only [hnu, hnv, hfA, hfB, ↓reduceIte]
            by_cases hz : z = ⟨(e1 + 1) * (h1 + 1), Nat.lt_succ_self _⟩
            · subst hz
              have hsub : (e1 + 1) + v.val - (e1 + 1) = (h1 + 1) + v.val - (h1 + 1) := by omega
              simp only [hfC_last, hsub, and_self, ↓reduceIte]
            · have hzv : z.val ≠ (e1 + 1) * (h1 + 1) := fun h => hz (Fin.ext h)
              simp only [hz, hzv, and_false, ↓reduceIte, ite_self]
        · simp only [hvu, ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F))]
          · exact finSum_const_zero _
          · intro z
            unfold schonhageTensor
            dsimp only
            have hne : (e1 + 1) + u.val - (e1 + 1) ≠ (h1 + 1) + v.val - (h1 + 1) := by
              have hnv' : v.val ≠ u.val := fun h => hvu (Fin.ext h)
              omega
            simp only [hnu, hnv, hne, false_and, ↓reduceIte, ite_self]
  rw [heq] at hemb; exact hemb

/-! ## Section 4: Exact Characteristic-Free `n = 3` Strict Separation (`Sh_0(3,3,3) ≤ 31`, `Sh_1(3,3,3) ≤ 32 < 34`) -/

/-- **Strict Separation at `n = 3` (`sh0_333_border_rank_le_31`):**
Proves `R_bar_F(Sh_0(3, 3, 3)) ≤ 31` over EVERY field `F` (including `GF2`) via
1 Schönhage `(2, 2)` tile (rank `10`, `13` monomials) + 1 rotated `tc2Block(2, 3)` (rank `10`, `12` monomials)
+ `11` singletons = `31`! -/
theorem sh0_333_border_rank_le_31 :
    HasBorderRankGen (shTensor (F := F) 3 3 3 0) 31 := by
  let fA_x : Fin 3 → Fin 16 := fun i => modeToFin 3 3 (.plus i)
  let fB_y : Fin 3 → Fin 16 := fun k => modeToFin 3 3 (.minus k)
  let fC_w : Fin 3 → Fin 3 → Fin 16 := fun i k => modeToFin 3 3 (.old k i)
  let fA_u : Fin 4 → Fin 16 := fun u =>
    match u.val with
    | 0 => modeToFin 3 3 (.minus ⟨0, by omega⟩)
    | 1 => modeToFin 3 3 (.minus ⟨1, by omega⟩)
    | 2 => modeToFin 3 3 (.minus ⟨2, by omega⟩)
    | _ => modeToFin 3 3 .corner
  let fB_v : Fin 4 → Fin 16 := fun u =>
    match u.val with
    | 0 => modeToFin 3 3 (.old ⟨0, by omega⟩ ⟨0, by omega⟩)
    | 1 => modeToFin 3 3 (.old ⟨1, by omega⟩ ⟨0, by omega⟩)
    | 2 => modeToFin 3 3 (.old ⟨2, by omega⟩ ⟨0, by omega⟩)
    | _ => modeToFin 3 3 (.minus ⟨0, by omega⟩)
  let c_star : Fin 16 := modeToFin 3 3 (.plus ⟨0, by omega⟩)
  have hB1 := schonhage_embed_sum (F := F) 2 2 fA_x fB_y fC_w fA_u fB_v c_star
  let gA : Fin 2 → Fin 3 := fun u => ⟨u.val + 1, by have := u.isLt; omega⟩
  let gB : Fin 3 → Fin 3 := fun u => u
  have hgA : ∀ u v, gA u = gA v → u = v := fun u v h => Fin.ext (by have := congrArg Fin.val h; dsimp [gA] at this; omega)
  have hgB : ∀ u v, gB u = gB v → u = v := fun _ _ h => h
  have hne01 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hB2 := hasBorderRankGen_cycle_ABC (tc2Block_border_rank_le (F := F) 3 3 3 2 3 gA gB hgA hgB ⟨0, by omega⟩ ⟨1, by omega⟩ hne01)
  let rA : Fin 11 → Fin 16 := fun u =>
    match u.val with
    | 0 => modeToFin 3 3 (.old ⟨0, by omega⟩ ⟨2, by omega⟩)
    | 1 => modeToFin 3 3 (.old ⟨1, by omega⟩ ⟨2, by omega⟩)
    | 2 => modeToFin 3 3 (.old ⟨2, by omega⟩ ⟨2, by omega⟩)
    | 3 | 4 | 8 => modeToFin 3 3 (.minus ⟨2, by omega⟩)
    | 5 => modeToFin 3 3 (.plus ⟨0, by omega⟩)
    | 6 => modeToFin 3 3 (.plus ⟨1, by omega⟩)
    | 7 => modeToFin 3 3 (.plus ⟨2, by omega⟩)
    | _ => modeToFin 3 3 .corner
  let rB : Fin 11 → Fin 16 := fun u =>
    match u.val with
    | 0 | 1 | 2 | 8 => modeToFin 3 3 (.plus ⟨2, by omega⟩)
    | 3 => modeToFin 3 3 (.old ⟨2, by omega⟩ ⟨1, by omega⟩)
    | 4 => modeToFin 3 3 (.old ⟨2, by omega⟩ ⟨2, by omega⟩)
    | 5 | 6 | 7 => modeToFin 3 3 .corner
    | 9 => modeToFin 3 3 (.minus ⟨1, by omega⟩)
    | _ => modeToFin 3 3 (.minus ⟨2, by omega⟩)
  let rC : Fin 11 → Fin 16 := fun u =>
    match u.val with
    | 0 | 5 => modeToFin 3 3 (.minus ⟨0, by omega⟩)
    | 1 | 6 => modeToFin 3 3 (.minus ⟨1, by omega⟩)
    | 2 | 7 => modeToFin 3 3 (.minus ⟨2, by omega⟩)
    | 3 | 9 => modeToFin 3 3 (.plus ⟨1, by omega⟩)
    | 4 | 10 => modeToFin 3 3 (.plus ⟨2, by omega⟩)
    | _ => modeToFin 3 3 .corner
  have hB3 := hasBorderRankGen_filtered_singletons (F := F) (fun _ : Fin 11 => true) rA rB rC
  have hsum := hasBorderRankGen_add (hasBorderRankGen_add hB1 hB2) hB3
  have hrank : ((2 + 1) * (2 + 1) + 1) + (2 + 3 + max 2 3 + 2) + countTrue 11 (fun _ => true) = 31 := rfl
  rw [hrank] at hsum
  have hmode_inj : ∀ (u : Fin 16) (m : ModeIdx 3 3), (u = modeToFin 3 3 m) ↔ (finToMode 3 3 u = m) := fun u m =>
    ⟨fun h => by subst h; exact finToMode_modeToFin 3 3 m,
     fun h => by rw [← modeToFin_finToMode 3 3 u, h]⟩
  have hfin3 : ∀ (f : Fin 3 → F), finSum 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := fun f => by
    simp [finSum, Field.zero_add]
  have hfin4 : ∀ (f : Fin 4 → F), finSum 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := fun f => by
    simp [finSum, Field.zero_add]
  have hfin11 : ∀ (f : Fin 11 → F), finSum 11 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ +
      f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ + f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ := fun f => by
    simp [finSum, Field.zero_add]
  have hgB_all : ∀ u : Fin 3, ∃ t : Fin 3, gB t = u := fun u => ⟨u, rfl⟩
  have hgA_iff : ∀ u : Fin 3, (∃ t : Fin 2, gA t = u) ↔ 1 ≤ u.val := fun u =>
    ⟨fun ⟨t, ht⟩ => by rw [← ht]; dsimp [gA]; omega,
     fun hu => ⟨⟨u.val - 1, by have := u.isLt; omega⟩, Fin.ext (by dsimp [gA]; omega)⟩⟩
  have hmul3_zero : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R], ¬ (P ∧ Q ∧ R) →
      (if P then (1 : F) else 0) * (if Q then 1 else 0) * (if R then 1 else 0) = 0 := by
    intro P Q R _ _ _ h
    by_cases hp : P
    · by_cases hq : Q
      · have hr : ¬ R := fun hr => h ⟨hp, hq, hr⟩
        simp only [hr, ↓reduceIte, Field.mul_zero]
      · simp only [hq, ↓reduceIte, Field.mul_zero, Field.zero_mul]
    · simp only [hp, ↓reduceIte, Field.zero_mul]
  have heq :
      (fun x y z : Fin 16 =>
        ((finSum 3 fun p => finSum 3 fun q =>
          if x = fA_x p ∧ y = fB_y q ∧ z = fC_w p q then (1 : F) else 0) +
         (finSum 4 fun u =>
          if x = fA_u u ∧ y = fB_v u ∧ z = c_star then (1 : F) else 0)) +
        tc2Block (F := F) 3 3 3 2 3 gA gB ⟨0, by omega⟩ ⟨1, by omega⟩ z x y +
        finSum 11 (fun i => if true then
          (if x = rA i then (1 : F) else 0) * (if y = rB i then 1 else 0) * (if z = rC i then 1 else 0)
          else 0)) =
      shTensor (F := F) 3 3 3 0 := by
    funext x y z
    rw [hfin4, hfin11]
    dsimp only [fA_x, fB_y, fC_w, fA_u, fB_v, c_star, rA, rB, rC]
    unfold tc2Block shTensor
    simp only [hmode_inj, ↓reduceIte]
    generalize finToMode 3 3 x = mx; generalize finToMode 3 3 y = my; generalize finToMode 3 3 z = mz
    cases mx <;> cases my <;> cases mz
    all_goals
      try (simp only [shTensorMode, ModeIdx.old.injEq, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                      reduceCtorEq, ↓reduceIte, and_false, false_and, finSum_const_zero,
                      Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]; done)
    · -- Face A: `.old i j, .plus j', .minus i'`
      rename_i i j j' i'
      simp only [shTensorMode, ModeIdx.old.injEq, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                 reduceCtorEq, ↓reduceIte, and_false, finSum_const_zero, hgB_all, true_and,
                 Field.zero_mul, Field.mul_zero, Field.add_zero, Field.zero_add]
      by_cases hij : i = i' ∧ j = j'
      · rcases hij with ⟨rfl, rfl⟩
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        match iv, jv with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp [Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]
      · have hnot : ¬ (i' = i ∧ ((j = ⟨0, by omega⟩ ∧ j' = ⟨0, by omega⟩) ∨ (j = ⟨1, by omega⟩ ∧ j' = ⟨1, by omega⟩))) := by
          intro ⟨h1, h2⟩; apply hij; refine ⟨h1.symm, ?_⟩
          rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        simp only [hij, hnot, ↓reduceIte, Field.zero_add]
        have h0 := hmul3_zero (i = ⟨0, by omega⟩ ∧ j = ⟨2, by omega⟩) (j' = ⟨2, by omega⟩) (i' = ⟨0, by omega⟩)
          (fun ⟨⟨a, b⟩, c, d⟩ => hij ⟨a.trans d.symm, b.trans c.symm⟩)
        have h1 := hmul3_zero (i = ⟨1, by omega⟩ ∧ j = ⟨2, by omega⟩) (j' = ⟨2, by omega⟩) (i' = ⟨1, by omega⟩)
          (fun ⟨⟨a, b⟩, c, d⟩ => hij ⟨a.trans d.symm, b.trans c.symm⟩)
        have h2 := hmul3_zero (i = ⟨2, by omega⟩ ∧ j = ⟨2, by omega⟩) (j' = ⟨2, by omega⟩) (i' = ⟨2, by omega⟩)
          (fun ⟨⟨a, b⟩, c, d⟩ => hij ⟨a.trans d.symm, b.trans c.symm⟩)
        rw [h0, h1, h2]; simp only [Field.add_zero]
    · -- Face C: `.plus i, .minus k, .old k' i'`
      rename_i i k k' i'
      simp only [shTensorMode, ModeIdx.old.injEq, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                 reduceCtorEq, ↓reduceIte, and_false, Field.zero_mul, Field.mul_zero, Field.add_zero]
      rw [finSum_congr (g := fun p : Fin 3 => if p = i then (if k = k' ∧ i = i' then (1 : F) else 0) else 0)]
      · exact finSum_ite_eq 3 i _
      · intro p
        by_cases hp : p = i
        · subst hp; simp only [↓reduceIte]
          rw [finSum_congr (g := fun q : Fin 3 => if q = k then (if k = k' ∧ p = i' then (1 : F) else 0) else 0)]
          · exact finSum_ite_eq 3 k _
          · intro q
            by_cases hq : q = k
            · subst hq
              simp only [↓reduceIte]
              exact ite_congr (propext ⟨fun ⟨_, _, a, b⟩ => ⟨a.symm, b.symm⟩,
                                        fun ⟨a, b⟩ => ⟨trivial, trivial, a.symm, b.symm⟩⟩) (fun _ => rfl) (fun _ => rfl)
            · have hq' : k ≠ q := fun h => hq h.symm
              simp only [hq, hq', false_and, and_false, ↓reduceIte]
        · have hp' : i ≠ p := fun h => hp h.symm
          simp only [hp, hp', false_and, ↓reduceIte, finSum_const_zero]
    · -- Edge A: `.plus i, .corner, .minus i'`
      rename_i i i'
      simp only [shTensorMode, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                 reduceCtorEq, ↓reduceIte, and_false, finSum_const_zero,
                 Field.zero_mul, Field.mul_zero, Field.add_zero, Field.zero_add]
      rcases i with ⟨iv, hiv⟩; rcases i' with ⟨i'v, hi'v⟩
      match iv, i'v with
      | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]
    · -- Face B: `.minus j, .old j' k, .plus k'`
      rename_i j j' k k'
      simp only [shTensorMode, ModeIdx.old.injEq, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                 reduceCtorEq, ↓reduceIte, and_false, false_and, finSum_const_zero, hgA_iff,
                 Field.zero_mul, Field.mul_zero, Field.add_zero, Field.zero_add]
      by_cases hjk : j = j' ∧ k = k'
      · rcases hjk with ⟨rfl, rfl⟩
        rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
        match jv, kv with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp [Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]
      · have hnot0 : ∀ u : Fin 3, ¬ (j = u ∧ (j' = u ∧ k = ⟨0, by omega⟩) ∧ k' = ⟨0, by omega⟩) := by
          intro u ⟨a, ⟨b, c⟩, d⟩; exact hjk ⟨a.trans b.symm, c.trans d.symm⟩
        have hnot2 : ¬ (1 ≤ k'.val ∧ k' = k ∧ ((j = ⟨0, by omega⟩ ∧ j' = ⟨0, by omega⟩) ∨ (j = ⟨1, by omega⟩ ∧ j' = ⟨1, by omega⟩))) := by
          intro ⟨_, h1, h2⟩; apply hjk; refine ⟨?_, h1.symm⟩
          rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
        simp only [hjk, hnot0 ⟨0, by omega⟩, hnot0 ⟨1, by omega⟩, hnot0 ⟨2, by omega⟩, hnot2,
                   ↓reduceIte, Field.add_zero, Field.zero_add]
        have h3a := hmul3_zero (j = ⟨2, by omega⟩) (j' = ⟨2, by omega⟩ ∧ k = ⟨1, by omega⟩) (k' = ⟨1, by omega⟩)
          (fun ⟨a, ⟨b, c⟩, d⟩ => hjk ⟨a.trans b.symm, c.trans d.symm⟩)
        have h3b := hmul3_zero (j = ⟨2, by omega⟩) (j' = ⟨2, by omega⟩ ∧ k = ⟨2, by omega⟩) (k' = ⟨2, by omega⟩)
          (fun ⟨a, ⟨b, c⟩, d⟩ => hjk ⟨a.trans b.symm, c.trans d.symm⟩)
        rw [h3a, h3b]; simp only [Field.add_zero]
    · -- Edge B: `.minus j, .plus j', .corner`
      rename_i j j'
      simp only [shTensorMode, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                 reduceCtorEq, ↓reduceIte, and_false, finSum_const_zero,
                 Field.zero_mul, Field.mul_zero, Field.add_zero, Field.zero_add]
      rcases j with ⟨jv, hjv⟩; rcases j' with ⟨j'v, hj'v⟩
      match jv, j'v with
      | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]
    · -- Edge C: `.corner, .minus k, .plus k'`
      rename_i k k'
      simp only [shTensorMode, ModeIdx.plus.injEq, ModeIdx.minus.injEq,
                 reduceCtorEq, ↓reduceIte, and_false, false_and, finSum_const_zero,
                 Field.zero_mul, Field.mul_zero, Field.add_zero, Field.zero_add]
      rcases k with ⟨kv, hkv⟩; rcases k' with ⟨k'v, hk'v⟩
      match kv, k'v with
      | 0, 0 | 1, 1 | 2, 2 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [Field.zero_mul, Field.mul_zero, Field.one_mul, Field.add_zero, Field.zero_add]
  rw [heq] at hsum; exact hsum

/-- **Strict Separation at `n = 3` (`sh1_333_border_rank_le_32`):**
Proves `R_bar_F(Sh_1(3, 3, 3)) ≤ 32 < 34` over EVERY field `F` (including `GF2`)! -/
theorem sh1_333_border_rank_le_32 :
    HasBorderRankGen (shTensor (F := F) 3 3 3 1) 32 :=
  hasBorderRankGen_sh1_of_sh0 sh0_333_border_rank_le_31

end SchonhageTileSection

end BoundaryBorderRank
