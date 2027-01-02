/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BoundedMatrix.HalfSpaces
/-!
# Cutting a bounded unit along a hyperplane

Fix a ring; all families of points are locally finite. If every bounded idempotent over `X` is,
after adding a coordinate projection as a block, conjugate by a bounded unit to a coordinate
projection, then every bounded unit over `X × ℝ` is stably monomial: after adding an identity block
and permuting the columns by a bounded permutation, it is a product of bounded elementary matrices.
-/

@[expose] public section

open Set Function

namespace MathlibExt.LinearAlgebra.BoundedMatrix

open Internal

/-- The coordinate projection to a set $S$ of indices is the diagonal matrix with the entry $1$ at
the indices in $S$ and the entry $0$ at all others. -/
noncomputable def indicatorMatrix {ι : Type*} (R : Type*) [Ring R] (S : Set ι) : Matrix ι ι R :=
  open Classical in Matrix.diagonal fun i => if i ∈ S then 1 else 0

/-- A square matrix $A$ over a family of points of a pseudometric space is stably monomial if, for
some locally finite family $q$, the block sum of $A$ and the identity matrix over $q$ becomes a
finite product of bounded elementary matrices when its columns are permuted by a permutation that
moves the points a bounded distance. -/
def IsStablyMonomial {X R ι : Type} [PseudoMetricSpace X] [Ring R] [DecidableEq ι] (p : ι → X)
    (A : Matrix ι ι R) : Prop :=
  open Classical in
  ∃ (κ : Type) (q : κ → X) (σ : Equiv.Perm (ι ⊕ κ)) (d : ℝ), LocallyFiniteFamily q ∧
    (∀ x, dist (Sum.elim p q (σ x)) (Sum.elim p q x) ≤ d) ∧
    IsElementaryProduct (ι := ι ⊕ κ) (Sum.elim p q) ((stabilize A κ).submatrix id σ)

/-- Every bounded unit over a locally finite family of points of $X$, with entries in $R$, is stably
monomial. -/
def UnitsStablyMonomial (X : Type) [PseudoMetricSpace X] (R : Type) [Ring R] : Prop :=
  open Classical in
  ∀ (ι : Type) (p : ι → X) (A : Matrix ι ι R), LocallyFiniteFamily p → IsBoundedUnit p A →
    IsStablyMonomial p A

/-- Every bounded idempotent matrix over a locally finite family of points of $X$, with entries in
$R$, has a block sum with a coordinate projection over another locally finite family that is
conjugate by a bounded unit to a coordinate projection. -/
def IdempotentsStablyTrivial (X : Type) [PseudoMetricSpace X] (R : Type) [Ring R] : Prop :=
  open Classical in
  ∀ (ι : Type) (p : ι → X) (e : Matrix ι ι R), LocallyFiniteFamily p → IsBoundedMatrix p p e →
    bmul e e = e → ∃ (κ : Type) (q : κ → X) (T : Set κ) (S : Set (ι ⊕ κ))
      (U V : Matrix (ι ⊕ κ) (ι ⊕ κ) R), LocallyFiniteFamily q ∧
        IsBoundedMatrix (Sum.elim p q) (Sum.elim p q) U ∧
        IsBoundedMatrix (Sum.elim p q) (Sum.elim p q) V ∧ bmul U V = 1 ∧ bmul V U = 1 ∧
        bmul (bmul U (Matrix.fromBlocks e 0 0 (indicatorMatrix R T))) V = indicatorMatrix R S

section Indicator

variable {ι κ R : Type*} [Ring R]

-- The entries of the matrix of the projection to a set of indices.
theorem Internal.indicatorMatrix_apply (S : Set ι) (i k : ι) [Decidable (i = k)]
    [Decidable (i ∈ S)] :
    indicatorMatrix R S i k = if i = k then if i ∈ S then 1 else 0 else 0 := by
  classical
  unfold indicatorMatrix
  rw [Matrix.diagonal_apply]
  congr

private theorem bmul_indicatorMatrix (A : Matrix κ ι R) (S : Set ι) (i : κ)
    (k : ι) [Decidable (k ∈ S)] :
    bmul A (indicatorMatrix R S) i k = if k ∈ S then A i k else 0 := by
  classical
  rw [bmul, finsum_eq_single _ k fun l hl => by
    rw [indicatorMatrix_apply, ite_eq_right hl, mul_zero], indicatorMatrix_apply, ite_eq_left rfl]
  split_ifs <;> simp

private theorem indicatorMatrix_bmul (A : Matrix ι κ R) (S : Set ι) (i : ι)
    (k : κ) [Decidable (i ∈ S)] :
    bmul (indicatorMatrix R S) A i k = if i ∈ S then A i k else 0 := by
  classical
  rw [bmul, finsum_eq_single _ i fun l hl => by
    rw [indicatorMatrix_apply, ite_eq_right (Ne.symm hl), zero_mul],
    indicatorMatrix_apply, ite_eq_left rfl]
  split_ifs <;> simp

private theorem indicatorMatrix_sumElim (S : Set ι) (T : Set κ) :
    indicatorMatrix R {x | Sum.elim (· ∈ S) (· ∈ T) x} =
      Matrix.fromBlocks (indicatorMatrix R S) 0 0 (indicatorMatrix R T) := by
  classical
  unfold indicatorMatrix
  rw [Matrix.fromBlocks_diagonal]
  congr 1
  · exact Subsingleton.elim _ _
  · funext x
    cases x <;> rfl

private theorem isBoundedMatrix_indicatorMatrix {X : Type*} [PseudoMetricSpace X] (p : ι → X)
    (S : Set ι) :
    IsBoundedMatrix p p (indicatorMatrix R S) := by
  classical
  refine ⟨0, fun i k h => ?_⟩
  rw [indicatorMatrix_apply] at h
  by_cases hik : i = k
  · rw [hik, dist_self]
  · exact absurd (ite_eq_right hik) h

end Indicator

section Extend

variable {X : Type*} [PseudoMetricSpace X] {R : Type*} [Ring R] {J K : Type} [DecidableEq J]
  [DecidableEq K]

open Classical in
-- The extension of a matrix along an injection of index sets by the identity.
private noncomputable def extendMatrix (g : K → J) (U : Matrix K K R) : Matrix J J R := fun i k =>
  if h : i ∈ range g ∧ k ∈ range g then U h.1.choose h.2.choose else if i = k then 1 else 0

variable {g : K → J}

omit [DecidableEq K] in
private theorem extendMatrix_apply (hg : Injective g) (U : Matrix K K R) (a b : K) :
    extendMatrix g U (g a) (g b) = U a b := by
  have h : g a ∈ range g ∧ g b ∈ range g := ⟨mem_range_self a, mem_range_self b⟩
  rw [extendMatrix, dite_eq_left h, hg h.1.choose_spec, hg h.2.choose_spec]

omit [DecidableEq K] in
private theorem extendMatrix_of_notMem (U : Matrix K K R) {i k : J}
    (h : ¬ (i ∈ range g ∧ k ∈ range g)) :
    extendMatrix g U i k = (1 : Matrix J J R) i k := by
  rw [extendMatrix, dite_eq_right h, Matrix.one_apply]

omit [DecidableEq K] in
private theorem extendMatrix_ne_zero {U : Matrix K K R} {i k : J} (h : extendMatrix g U i k ≠ 0) :
    i ∈ range g ↔ k ∈ range g := by
  by_cases h1 : i ∈ range g ∧ k ∈ range g
  · exact ⟨fun _ => h1.2, fun _ => h1.1⟩
  · rw [extendMatrix_of_notMem U h1] at h
    have h2 : i = k := by
      by_contra h2
      exact h (Matrix.one_apply_ne h2)
    rw [h2]

private theorem extendMatrix_one (hg : Injective g) : extendMatrix g (1 : Matrix K K R) = 1 := by
  ext i k
  by_cases h : i ∈ range g ∧ k ∈ range g
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [extendMatrix_apply hg, Matrix.one_apply, Matrix.one_apply]
    simp [hg.eq_iff]
  · exact extendMatrix_of_notMem _ h

omit [DecidableEq K] in
private theorem bmul_extendMatrix (hg : Injective g) (U V : Matrix K K R) :
    bmul (extendMatrix g U) (extendMatrix g V) = extendMatrix g (bmul U V) := by
  ext i k
  by_cases hi : i ∈ range g
  · obtain ⟨a, rfl⟩ := hi
    rw [bmul_apply_of_injective hg fun j hj => (extendMatrix_ne_zero hj).1 (mem_range_self a)]
    by_cases hk : k ∈ range g
    · obtain ⟨b, rfl⟩ := hk
      rw [extendMatrix_apply hg]
      exact finsum_congr fun c => by rw [extendMatrix_apply hg, extendMatrix_apply hg]
    · rw [extendMatrix_of_notMem _ fun h => hk h.2,
        Matrix.one_apply_ne fun h => hk ⟨a, h⟩]
      refine (finsum_congr fun c => ?_).trans finsum_zero
      rw [extendMatrix_of_notMem V fun h => hk h.2,
        Matrix.one_apply_ne fun h => hk ⟨c, h⟩, mul_zero]
  · rw [extendMatrix_of_notMem _ fun h => hi h.1, bmul,
      finsum_eq_single _ i fun j hj => by
        rw [extendMatrix_of_notMem U fun h => hi h.1, Matrix.one_apply_ne hj.symm, zero_mul],
      extendMatrix_of_notMem U fun h => hi h.1, Matrix.one_apply_eq, one_mul,
      extendMatrix_of_notMem V fun h => hi h.1]

omit [DecidableEq K] in
private theorem isBoundedMatrix_extendMatrix (hg : Injective g) {P : J → X} {U : Matrix K K R}
    (hU : IsBoundedMatrix (P ∘ g) (P ∘ g) U) : IsBoundedMatrix P P (extendMatrix g U) := by
  obtain ⟨d, hd⟩ := hU
  refine ⟨max d 0, fun i k hik => ?_⟩
  by_cases h : i ∈ range g ∧ k ∈ range g
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
    rw [extendMatrix_apply hg] at hik
    exact (hd a b hik).trans (le_max_left _ _)
  · rw [extendMatrix_of_notMem U h] at hik
    have h2 : i = k := by
      by_contra h2
      exact hik (Matrix.one_apply_ne h2)
    rw [h2, dist_self]
    exact le_max_right _ _

-- The extension of a stably elementary matrix is stably elementary.
private theorem isStablyElementary_extendMatrix (hg : Injective g) {P : J → X}
    (hP : LocallyFiniteFamily P) {U : Matrix K K R} (hU : IsStablyElementary (P ∘ g) U) :
    IsStablyElementary P (extendMatrix g U) := by
  classical
  refine isStablyElementary_of_split hP (W := range g) (fun i k h => extendMatrix_ne_zero h) ?_ ?_
  · let e : ↥(range g) ≃ K := (Equiv.ofInjective g hg).symm
    have he : ∀ x : ↥(range g), g (e x) = x := fun x => Equiv.apply_ofInjective_symm hg x
    have h1 := hU.submatrix (q := fun i : ↥(range g) => P i) e (d := 0) fun x => by
      rw [comp_apply, he, dist_self]
    convert h1 using 1
    ext x y
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, ← extendMatrix_apply hg U, he, he]
  · have h1 : (extendMatrix g U).submatrix ((↑) : ↥(range g)ᶜ → J) ((↑) : ↥(range g)ᶜ → J) = 1 := by
      ext x y
      rw [Matrix.submatrix_apply, extendMatrix_of_notMem U fun h => x.2 h.1, Matrix.one_apply,
        Matrix.one_apply]
      simp [Subtype.ext_iff]
    rw [h1]
    exact .of_isElementaryProduct .one

end Extend

section Shift

-- The permutation of `J ⊕ (J × ℕ ⊕ J × ℕ)` that moves the first copies of `J × ℕ` one step towards
-- `J`, then `J` to the beginning of the second copies, and these one step away.
private def shiftPerm (J : Type) : Equiv.Perm (J ⊕ ((J × ℕ) ⊕ (J × ℕ))) where
  toFun := Sum.elim (fun j => Sum.inr (Sum.inr (j, 0))) (Sum.elim
    (fun x => Nat.casesOn x.2 (Sum.inl x.1) fun m => Sum.inr (Sum.inl (x.1, m)))
    fun x => Sum.inr (Sum.inr (x.1, x.2 + 1)))
  invFun := Sum.elim (fun j => Sum.inr (Sum.inl (j, 0))) (Sum.elim
    (fun x => Sum.inr (Sum.inl (x.1, x.2 + 1)))
    fun x => Nat.casesOn x.2 (Sum.inl x.1) fun m => Sum.inr (Sum.inr (x.1, m)))
  left_inv := by rintro (j | ⟨j, _ | m⟩ | ⟨j, m⟩) <;> rfl
  right_inv := by rintro (j | ⟨j, m⟩ | ⟨j, _ | m⟩) <;> rfl

end Shift

section Conjugate

variable {X : Type} [PseudoMetricSpace X] {R : Type} [Ring R] {J : Type} [DecidableEq J]

-- A bounded unit over `X × ℝ` that conjugates a coordinate projection onto the upper half space,
-- up to a strip, to another such projection is stably elementary up to the shift permutation.
private theorem isStablyElementary_shift {P : J → X × ℝ} (hP : LocallyFiniteFamily P)
    {C D : Matrix J J R}
    (hC : IsBoundedMatrix P P C) (hD : IsBoundedMatrix P P D) (hCD : bmul C D = 1)
    (hDC : bmul D C = 1) {H S : Set J} (hCH : ∀ i k, C i k ≠ 0 → (i ∈ S ↔ k ∈ H))
    (hDH : ∀ i k, D i k ≠ 0 → (i ∈ H ↔ k ∈ S)) {d : ℝ} (hH : ∀ j ∈ H, -d ≤ (P j).2)
    (hH' : ∀ j ∉ H, (P j).2 ≤ d) (hS : ∀ j ∈ S, -d ≤ (P j).2) (hS' : ∀ j ∉ S, (P j).2 ≤ d) :
    open Classical in
    ∃ q : (J × ℕ) ⊕ (J × ℕ) → X × ℝ, LocallyFiniteFamily q ∧
      (∀ x, dist (Sum.elim P q (shiftPerm J x)) (Sum.elim P q x) ≤ 1) ∧
      IsStablyElementary (Sum.elim P q)
        ((stabilize C ((J × ℕ) ⊕ (J × ℕ))).submatrix id (shiftPerm J)) := by
  classical
  -- the points of the two added families, pushed up over the sets and down off them
  let ε : Set J → J → ℝ := fun T j => if j ∈ T then 1 else -1
  have hε : ∀ T j, |ε T j| = 1 := fun T j => by
    by_cases h : j ∈ T <;> simp [ε, h]
  let r : Set J → J × ℕ → X × ℝ := fun T x => ((P x.1).1, (P x.1).2 + ε T x.1 * (x.2 + 1))
  let q := Sum.elim (r H) (r S)
  have hr : ∀ T : Set J, (∀ j ∈ T, -d ≤ (P j).2) → (∀ j ∉ T, (P j).2 ≤ d) →
      LocallyFiniteFamily (r T) := by
    intro T hT hT' x ρ
    obtain ⟨n, hn⟩ := exists_nat_ge (|x.2| + ρ + d)
    refine ((hP x (ρ + (n + 1))).prod (finite_Iic n)).subset ?_
    rintro ⟨j, m⟩ h
    have h1 : dist (r T (j, m)) x ≤ ρ := h
    have h2 : |((P j).2 + ε T j * (m + 1)) - x.2| ≤ ρ := by
      rw [← Real.dist_eq]
      exact (le_max_right _ _).trans h1
    have h3 : (m : ℝ) ≤ n := by
      have h4 := abs_le.1 h2
      have h5 := abs_le.1 (le_refl |x.2|)
      by_cases hj : j ∈ T
      · have h6 : ε T j = 1 := ite_eq_left hj
        rw [h6] at h4
        linarith [hT j hj, h4.2, h5.2]
      · have h6 : ε T j = -1 := ite_eq_right hj
        rw [h6] at h4
        linarith [hT' j hj, h4.1, h5.1]
    refine ⟨?_, by exact_mod_cast h3⟩
    have h7 : dist (P j) (r T (j, m)) ≤ n + 1 := by
      simp only [r, Prod.dist_eq, dist_self]
      refine max_le (by positivity) ?_
      rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_mul, hε, one_mul,
        abs_of_nonneg (by positivity)]
      linarith
    change dist (P j) x ≤ ρ + (n + 1)
    linarith [dist_triangle (P j) (r T (j, m)) x]
  have hq : LocallyFiniteFamily q := (hr H hH hH').sumElim (hr S hS hS')
  have hPq := hP.sumElim hq
  have hstep : ∀ x, dist (Sum.elim P q (shiftPerm J x)) (Sum.elim P q x) ≤ 1 := by
    have h1 : ∀ T j (a b : ℝ), |a - b| = 1 →
        dist ((P j).1, (P j).2 + ε T j * a) ((P j).1, (P j).2 + ε T j * b) ≤ 1 := by
      intro T j a b hab
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_le zero_le_one (le_of_eq ?_)
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hε, one_mul, hab]
    rintro (j | ⟨j, _ | m⟩ | ⟨j, m⟩)
    · have h2 := h1 S j ((0 : ℕ) + 1) 0 (by simp)
      simpa [shiftPerm, q, r] using h2
    · have h2 := h1 H j 0 ((0 : ℕ) + 1) (by simp)
      simpa [shiftPerm, q, r] using h2
    · have h2 := h1 H j (m + 1) ((m + 1 : ℕ) + 1) (by
        have h3 : ((m : ℝ) + 1) - ((m + 1 : ℕ) + 1) = -1 := by push_cast; ring
        rw [h3, abs_neg, abs_one])
      simpa [shiftPerm, q, r] using h2
    · have h2 := h1 S j ((m + 1 : ℕ) + 1) (m + 1) (by
        have h3 : (((m + 1 : ℕ) : ℝ) + 1) - (m + 1) = 1 := by push_cast; ring
        rw [h3, abs_one])
      simpa [shiftPerm, q, r] using h2
  refine ⟨q, hq, hstep, ?_⟩
  -- the matrix and its inverse
  let σ := shiftPerm J
  have hCs : IsBoundedMatrix (Sum.elim P q) (Sum.elim P q) (stabilize C _) :=
    isBoundedMatrix_fromBlocks hC (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
      (isBoundedMatrix_one q)
  have hDs : IsBoundedMatrix (Sum.elim P q) (Sum.elim P q) (stabilize D _) :=
    isBoundedMatrix_fromBlocks hD (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
      (isBoundedMatrix_one q)
  have hinv : ∀ {A B : Matrix J J R}, IsBoundedMatrix P P A → bmul A B = 1 →
      bmul (stabilize A ((J × ℕ) ⊕ (J × ℕ))) (stabilize B ((J × ℕ) ⊕ (J × ℕ))) = 1 := by
    intro A B hA hAB
    unfold stabilize
    rw [bmul_fromBlocks (hA.finite_row hP) finite_row_zero finite_row_zero finite_row_one]
    simp only [bmul_zero, zero_bmul, bmul_one, add_zero, zero_add, hAB]
    exact Matrix.fromBlocks_one
  -- the sets preserved by the matrix
  let WS : Set (J ⊕ ((J × ℕ) ⊕ (J × ℕ))) := {x | Sum.elim (· ∈ S) (Sum.elim (·.1 ∈ H) (·.1 ∈ S)) x}
  let WH : Set (J ⊕ ((J × ℕ) ⊕ (J × ℕ))) := {x | Sum.elim (· ∈ H) (Sum.elim (·.1 ∈ H) (·.1 ∈ S)) x}
  have hσW : ∀ x, σ x ∈ WH ↔ x ∈ WS := by
    rintro (j | ⟨j, _ | m⟩ | ⟨j, m⟩) <;> exact Iff.rfl
  have hstab : ∀ {A : Matrix J J R} {T T' : Set J}, (∀ i k, A i k ≠ 0 → (i ∈ T ↔ k ∈ T')) →
      ∀ x y : J ⊕ ((J × ℕ) ⊕ (J × ℕ)), stabilize A ((J × ℕ) ⊕ (J × ℕ)) x y ≠ 0 →
        (Sum.elim (· ∈ T) (Sum.elim (·.1 ∈ H) (·.1 ∈ S)) x ↔
          Sum.elim (· ∈ T') (Sum.elim (·.1 ∈ H) (·.1 ∈ S)) y) := by
    intro A T T' hA
    rintro (i | x) (k | y) h
    · exact hA i k h
    · exact absurd rfl h
    · exact absurd rfl h
    · have h1 : x = y := by
        by_contra h1
        exact h (Matrix.one_apply_ne h1)
      rw [h1]
      exact Iff.rfl
  refine isStablyElementary_of_halfSpaces hPq (M := (stabilize C _).submatrix id σ)
    (N := (stabilize D _).submatrix σ id) (W := WS) (c := -d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a, ha⟩ := hCs
    exact ⟨a + 1, fun x y h => by
      have h1 := ha x (σ y) h
      linarith [dist_triangle (Sum.elim P q x) (Sum.elim P q (σ y)) (Sum.elim P q y), hstep y]⟩
  · obtain ⟨a, ha⟩ := hDs
    exact ⟨1 + a, fun x y h => by
      have h1 := ha (σ x) y h
      linarith [dist_triangle_left (Sum.elim P q x) (Sum.elim P q y) (Sum.elim P q (σ x)), hstep x]⟩
  · have h1 := bmul_submatrix (stabilize C ((J × ℕ) ⊕ (J × ℕ))) (stabilize D _) id σ id
    rw [h1, hinv hC hCD]
    rfl
  · ext x y
    have h1 : bmul ((stabilize D ((J × ℕ) ⊕ (J × ℕ))).submatrix σ id)
        ((stabilize C _).submatrix id σ) x y = bmul (stabilize D _) (stabilize C _) (σ x) (σ y) :=
      rfl
    rw [h1, hinv hD hDC, Matrix.one_apply, Matrix.one_apply]
    simp [σ.injective.eq_iff]
  · intro x y h
    exact (hstab hCH x (σ y) h).trans (hσW y)
  · intro x y h
    exact (hσW x).symm.trans (hstab hDH (σ x) y h)
  · have h1 : ∀ T j (m : ℕ), j ∈ T → -d ≤ (P j).2 → -d ≤ (r T (j, m)).2 := by
      intro T j m hj h
      have h2 : ε T j = 1 := ite_eq_left hj
      simp only [r, h2]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rintro (j | ⟨j, m⟩ | ⟨j, m⟩) h
    · exact hS j h
    · exact h1 H j m h (hH j h)
    · exact h1 S j m h (hS j h)
  · have h1 : ∀ T j (m : ℕ), j ∉ T → (P j).2 ≤ d → (r T (j, m)).2 ≤ - -d := by
      intro T j m hj h
      have h2 : ε T j = -1 := ite_eq_right hj
      simp only [r, h2]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rintro (j | ⟨j, m⟩ | ⟨j, m⟩) h
    · rw [neg_neg]
      exact hS' j h
    · exact h1 H j m h (hH' j h)
    · exact h1 S j m h (hS' j h)

end Conjugate

namespace IsStablyMonomial

variable {X : Type} [PseudoMetricSpace X] {R : Type} [Ring R] {ι κ : Type} [DecidableEq ι]
  [DecidableEq κ] {p : ι → X} {q : κ → X} {A : Matrix ι ι R}

private theorem of_stabilize (hq : LocallyFiniteFamily q)
    (h : IsStablyMonomial (Sum.elim p q) (stabilize A κ)) : IsStablyMonomial p A := by
  classical
  obtain ⟨μ, r, σ, d, hr, hσ, h1⟩ := h
  let e : ι ⊕ (κ ⊕ μ) ≃ (ι ⊕ κ) ⊕ μ := (Equiv.sumAssoc ι κ μ).symm
  have he : ∀ x, Sum.elim (Sum.elim p q) r (e x) = Sum.elim p (Sum.elim q r) x := by
    rintro (i | k | m) <;> rfl
  refine ⟨κ ⊕ μ, Sum.elim q r, (e.trans σ).trans e.symm, d, hq.sumElim hr, fun x => ?_, ?_⟩
  · rw [← he, ← he, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hσ (e x)
  · have h2 := h1.submatrix (q := Sum.elim p (Sum.elim q r)) e (d := 0) fun x => by
      rw [he, dist_self]
    convert h2 using 1
    have h3 : ∀ (_ : DecidableEq (κ ⊕ μ)) x y,
        stabilize A (κ ⊕ μ) x (e.symm y) = stabilize (stabilize A κ) μ (e x) y := by
      rintro _ (i | k | m) ((i' | k') | m') <;> simp [e, stabilize, Matrix.one_apply]
    ext x y
    exact h3 _ x (σ (e y))

private theorem of_isStablyElementary (hq : LocallyFiniteFamily q) (σ : Equiv.Perm (ι ⊕ κ)) {d : ℝ}
    (hσ : ∀ x, dist (Sum.elim p q (σ x)) (Sum.elim p q x) ≤ d)
    (h : IsStablyElementary (Sum.elim p q) ((stabilize A κ).submatrix id σ)) :
    IsStablyMonomial p A := by
  classical
  obtain ⟨μ, r, hr, h1⟩ := h
  refine of_stabilize hq ⟨μ, r, σ.sumCongr (Equiv.refl μ), max d 0, hr, ?_, ?_⟩
  · rintro (x | m)
    · exact (hσ x).trans (le_max_left _ _)
    · simp
  · convert h1 using 1
    ext (x | m) (y | m') <;> simp [stabilize, Matrix.one_apply]

end IsStablyMonomial

section Cut

variable {X : Type} [PseudoMetricSpace X] {R : Type} [Ring R]

/-- **Cutting along a hyperplane.** Let $X$ be a pseudometric space and $R$ a ring. Assume that
every bounded idempotent matrix over a locally finite family of points of $X$, with entries in $R$,
is conjugate by a bounded unit to a coordinate projection after adjoining a coordinate projection
over another locally finite family in $X$. Then every bounded unit over a locally finite family of
points of $X\times\mathbb R$, with entries in $R$, is stably monomial: after adding an identity
block over another locally finite family in $X\times\mathbb R$ and permuting the columns by a
permutation of bounded displacement, it is a finite product of bounded elementary matrices. -/
theorem unitsStablyMonomial_prod_real (h : IdempotentsStablyTrivial X R) :
    UnitsStablyMonomial (X × ℝ) R := by
  classical
  rintro ι p A hp ⟨hA, B, hB, hAB, hBA⟩
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  set a := max a₀ 0
  set b := max b₀ 0
  have ha' : HasPropagation p p a A := ha₀.mono (le_max_left _ _)
  have hb' : HasPropagation p p b B := hb₀.mono (le_max_left _ _)
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have hA : IsBoundedMatrix p p A := ⟨a, ha'⟩
  have hB : IsBoundedMatrix p p B := ⟨b, hb'⟩
  set d := a + b
  have hd0 : 0 ≤ d := add_nonneg ha0 hb0
  have hheight : ∀ {i k : ι} {c : ℝ}, dist (p i) (p k) ≤ c → |(p i).2 - (p k).2| ≤ c := by
    intro i k c h
    rw [← Real.dist_eq]
    exact (le_max_right _ _).trans h
  -- the idempotent
  let H₀ : Set ι := {i | 0 ≤ (p i).2}
  let P := indicatorMatrix R H₀
  have hP : IsBoundedMatrix p p P := isBoundedMatrix_indicatorMatrix p H₀
  have hPP : bmul P P = P := by
    ext i k
    rw [indicatorMatrix_bmul]
    simp only [P, indicatorMatrix_apply]
    split_ifs <;> rfl
  let E := bmul (bmul A P) B
  have hAP := hA.bmul hP
  have hE : IsBoundedMatrix p p E := hAP.bmul hB
  have hEE : bmul E E = E := by
    change bmul (bmul (bmul A P) B) (bmul (bmul A P) B) = bmul (bmul A P) B
    rw [bmul_assoc hAP hB hp hp, ← bmul_assoc hB hAP hp hp, ← bmul_assoc hB hA hp hp, hBA, one_bmul,
      ← bmul_assoc hAP hP hp hp, bmul_assoc hA hP hp hp, hPP]
  have hEP : ∀ i k, E i k ≠ P i k → |(p i).2| ≤ d ∧ |(p k).2| ≤ d := by
    intro i k hik
    have h1 : P i k = bmul (bmul P A) B i k := by rw [bmul_assoc hP hA hp hp, hAB, bmul_one]
    rw [h1] at hik
    obtain ⟨j, hj⟩ : ∃ j, bmul A P i j * B j k ≠ bmul P A i j * B j k := by
      by_contra! h2
      exact hik (finsum_congr h2)
    have hjk : B j k ≠ 0 := fun h2 => hj (by rw [h2, mul_zero, mul_zero])
    rw [bmul_indicatorMatrix, indicatorMatrix_bmul] at hj
    have hij : A i j ≠ 0 := fun h2 => hj (by simp [h2])
    have h3 : ¬ (j ∈ H₀ ↔ i ∈ H₀) := fun h2 => hj (by simp only [h2])
    have h4 := abs_le.1 (hheight (ha' i j hij))
    have h5 := abs_le.1 (hheight (hb' j k hjk))
    have h6 : |(p i).2| ≤ a ∧ |(p j).2| ≤ a := by
      by_cases hi : 0 ≤ (p i).2 <;> by_cases hj' : 0 ≤ (p j).2
      · exact absurd ⟨fun _ => hi, fun _ => hj'⟩ h3
      · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · exact absurd ⟨fun h2 => absurd h2 hj', fun h2 => absurd h2 hi⟩ h3
    have h7 := abs_le.1 h6.2
    exact ⟨h6.1.trans (by linarith), abs_le.2 ⟨by linarith, by linarith⟩⟩
  -- the strip
  let I : Set ι := {i | |(p i).2| ≤ d}
  have hEI : ∀ i ∈ I, ∀ k, E i k ≠ 0 → k ∈ I := by
    intro i hi k hik
    by_cases h1 : E i k = P i k
    · rw [h1] at hik
      by_contra hk
      have h2 : i ≠ k := fun h2 => hk (h2 ▸ hi)
      exact hik (by simp only [P, indicatorMatrix_apply, ite_eq_right h2])
    · exact (hEP i k h1).2
  have hEI' : ∀ i ∉ I, ∀ k, E i k = P i k := fun i hi k => by
    by_contra h1
    exact hi (hEP i k h1).1
  let e : Matrix I I R := E.submatrix ((↑) : I → ι) ((↑) : I → ι)
  let pI : I → X := fun i => (p i).1
  have hpI : LocallyFiniteFamily pI := by
    intro x r
    refine ((hp (x, 0) (max r d)).preimage (Subtype.val_injective (p := (· ∈ I))).injOn).subset ?_
    intro i hi
    have h1 : dist (p i).1 x ≤ r := hi
    have h2 : |(p i).2| ≤ d := i.2
    change dist (p i) (x, 0) ≤ max r d
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_le_max h1 h2
  have heb : IsBoundedMatrix pI pI e := by
    obtain ⟨c, hc⟩ := hE
    exact ⟨c, fun i k hik => (le_max_left _ _).trans (hc i k hik)⟩
  have hee : bmul e e = e := (bmul_restrict hEI).trans (by rw [hEE])
  obtain ⟨κ, q, T, S, U, V, hq, hU, hV, hUV, hVU, hconj⟩ := h I pI e hpI heb hee
  have hUV₁ : bmul U V = 1 := by convert hUV
  have hVU₁ : bmul V U = 1 := by convert hVU
  -- the enlarged family
  let Q : ι ⊕ κ → X × ℝ := Sum.elim p fun k => (q k, 0)
  have hq' : LocallyFiniteFamily fun k => (q k, (0 : ℝ)) := by
    intro x r
    refine (hq x.1 r).subset fun k hk => ?_
    have h1 : dist (q k, (0 : ℝ)) x ≤ r := hk
    rw [Prod.dist_eq] at h1
    exact (le_max_left _ _).trans h1
  have hQ : LocallyFiniteFamily Q := hp.sumElim hq'
  let g : I ⊕ κ → ι ⊕ κ := Sum.map ((↑) : I → ι) id
  have hg : Injective g := Sum.map_injective.2 ⟨Subtype.val_injective, injective_id⟩
  have hgQ : ∀ x, |(Q (g x)).2| ≤ d := by
    rintro (i | k)
    · exact i.2
    · change |(0 : ℝ)| ≤ d
      rwa [abs_zero]
  have hgQ' : ∀ x, (Q (g x)).1 = Sum.elim pI q x := by rintro (i | k) <;> rfl
  have hup : ∀ {W : Matrix (I ⊕ κ) (I ⊕ κ) R}, IsBoundedMatrix (Sum.elim pI q) (Sum.elim pI q) W →
      IsBoundedMatrix (Q ∘ g) (Q ∘ g) W := by
    rintro W ⟨c, hc⟩
    refine ⟨max c (d + d), fun x y hxy => ?_⟩
    rw [comp_apply, comp_apply, Prod.dist_eq, hgQ', hgQ', Real.dist_eq]
    refine max_le_max (hc x y hxy) ?_
    have h1 := abs_le.1 (hgQ x)
    have h2 := abs_le.1 (hgQ y)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hU' := isBoundedMatrix_extendMatrix hg (hup hU)
  have hV' := isBoundedMatrix_extendMatrix hg (hup hV)
  have hUV' : bmul (extendMatrix g U) (extendMatrix g V) = 1 := by
    rw [bmul_extendMatrix hg, hUV₁, extendMatrix_one hg]
  have hVU' : bmul (extendMatrix g V) (extendMatrix g U) = 1 := by
    rw [bmul_extendMatrix hg, hVU₁, extendMatrix_one hg]
  have hA' : IsBoundedMatrix Q Q (stabilize A κ) :=
    isBoundedMatrix_fromBlocks hA (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
      (isBoundedMatrix_one _)
  have hB' : IsBoundedMatrix Q Q (stabilize B κ) :=
    isBoundedMatrix_fromBlocks hB (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
      (isBoundedMatrix_one _)
  have hstab : ∀ {A B : Matrix ι ι R}, IsBoundedMatrix p p A → bmul A B = 1 →
      bmul (stabilize A κ) (stabilize B κ) = 1 := by
    intro A B hA hAB
    unfold stabilize
    rw [bmul_fromBlocks (hA.finite_row hp) finite_row_zero finite_row_zero finite_row_one]
    simp only [bmul_zero, zero_bmul, bmul_one, add_zero, zero_add, hAB]
    exact Matrix.fromBlocks_one
  have hAB' := hstab hA hAB
  have hBA' := hstab hB hBA
  let C := bmul (extendMatrix g U) (stabilize A κ)
  let D := bmul (stabilize B κ) (extendMatrix g V)
  have hC : IsBoundedMatrix Q Q C := hU'.bmul hA'
  have hD : IsBoundedMatrix Q Q D := hB'.bmul hV'
  have hCD : bmul C D = 1 := by
    change bmul (bmul _ _) (bmul _ _) = 1
    rw [bmul_assoc hU' hA' hQ hQ, ← bmul_assoc hA' hB' hQ hQ, hAB', one_bmul, hUV']
  have hDC : bmul D C = 1 := by
    change bmul (bmul _ _) (bmul _ _) = 1
    rw [bmul_assoc hB' hV' hQ hQ, ← bmul_assoc hV' hU' hQ hQ, hVU', one_bmul, hBA']
  -- the two sets
  let H : Set (ι ⊕ κ) := {x | Sum.elim (· ∈ H₀) (· ∈ T) x}
  let S' : Set (ι ⊕ κ) := {x | (∃ y ∈ S, g y = x) ∨ (x ∉ range g ∧ x ∈ H)}
  have hS'g : ∀ y, g y ∈ S' ↔ y ∈ S := by
    intro y
    constructor
    · rintro (⟨z, hz, hzy⟩ | ⟨h1, -⟩)
      · rwa [← hg hzy]
      · exact absurd (mem_range_self y) h1
    · exact fun h1 => Or.inl ⟨y, h1, rfl⟩
  have hS'g' : ∀ x ∉ range g, (x ∈ S' ↔ x ∈ H) := by
    intro x hx
    constructor
    · rintro (⟨z, -, rfl⟩ | ⟨-, h1⟩)
      · exact absurd (mem_range_self z) hx
      · exact h1
    · exact fun h1 => Or.inr ⟨hx, h1⟩
  -- the enlarged idempotent
  let E' : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks E 0 0 (indicatorMatrix R T)
  have hAH : bmul (stabilize A κ) (indicatorMatrix R H) = bmul E' (stabilize A κ) := by
    have h1 : indicatorMatrix R H = Matrix.fromBlocks P 0 0 (indicatorMatrix R T) :=
      indicatorMatrix_sumElim H₀ T
    have h2 : bmul E A = bmul A P := by
      change bmul (bmul (bmul A P) B) A = _
      rw [bmul_assoc hAP hB hp hp, hBA, bmul_one]
    unfold stabilize
    rw [h1, bmul_fromBlocks (hA.finite_row hp) finite_row_zero finite_row_zero finite_row_one,
      bmul_fromBlocks (hE.finite_row hp) finite_row_zero finite_row_zero
        ((isBoundedMatrix_indicatorMatrix q T).finite_row hq)]
    simp only [bmul_zero, zero_bmul, bmul_one, one_bmul, add_zero, zero_add, h2]
  have hUE : bmul (extendMatrix g U) E' = bmul (indicatorMatrix R S') (extendMatrix g U) := by
    have h1 : bmul U (Matrix.fromBlocks e 0 0 (indicatorMatrix R T)) = bmul (indicatorMatrix R S)
        U := by
      have hpq := hpI.sumElim hq
      have he' : IsBoundedMatrix (Sum.elim pI q) (Sum.elim pI q)
          (Matrix.fromBlocks e 0 0 (indicatorMatrix R T)) :=
        isBoundedMatrix_fromBlocks heb (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
          (isBoundedMatrix_indicatorMatrix q T)
      rw [← hconj, bmul_assoc (hU.bmul he') hV hpq hpq, hVU₁, bmul_one]
    ext x y
    rw [indicatorMatrix_bmul]
    by_cases hx : x ∈ range g
    · obtain ⟨u, rfl⟩ := hx
      rw [bmul_apply_of_injective hg fun j hj => (extendMatrix_ne_zero hj).1 (mem_range_self u)]
      by_cases hy : y ∈ range g
      · obtain ⟨v, rfl⟩ := hy
        have h3 : ∀ w, E' (g w) (g v) = Matrix.fromBlocks e 0 0 (indicatorMatrix R T) w v := by
          intro w
          rcases w with w | w <;> rcases v with v | v <;> rfl
        simp only [extendMatrix_apply hg, h3, hS'g]
        have h4 := congrFun (congrFun h1 u) v
        rw [indicatorMatrix_bmul] at h4
        exact h4
      · have h3 : ∀ v, E' (g v) y = 0 := by
          intro v
          rcases y with y | y
          · rcases v with v | v
            · by_contra h4
              exact hy ⟨Sum.inl ⟨y, hEI v v.2 y h4⟩, rfl⟩
            · rfl
          · exact absurd ⟨Sum.inr y, rfl⟩ hy
        have h4 : extendMatrix g U (g u) y = 0 := by
          by_contra h4
          exact hy ((extendMatrix_ne_zero h4).1 (mem_range_self u))
        simp only [h3, mul_zero, finsum_zero, h4, ite_self]
    · have h2 : bmul (extendMatrix g U) E' x y = E' x y := by
        rw [bmul, finsum_eq_single _ x fun j hj => by
          rw [extendMatrix_of_notMem U fun h => hx h.1, Matrix.one_apply_ne hj.symm, zero_mul],
          extendMatrix_of_notMem U fun h => hx h.1, Matrix.one_apply_eq, one_mul]
      rw [h2, extendMatrix_of_notMem U fun h => hx h.1]
      simp only [hS'g' x hx]
      rcases x with x | x
      · have hxI : x ∉ I := fun h3 => hx ⟨Sum.inl ⟨x, h3⟩, rfl⟩
        rcases y with y | y
        · change E x y = _
          rw [hEI' x hxI y]
          simp only [P, indicatorMatrix_apply, Matrix.one_apply, Sum.inl.injEq]
          change _ = if x ∈ H₀ then _ else _
          split_ifs <;> rfl
        · simp [E']
      · exact absurd ⟨Sum.inr x, rfl⟩ hx
  have hCH : bmul C (indicatorMatrix R H) = bmul (indicatorMatrix R S') C := by
    have hE' : IsBoundedMatrix Q Q E' :=
      isBoundedMatrix_fromBlocks hE (isBoundedMatrix_zero _ _) (isBoundedMatrix_zero _ _)
        (isBoundedMatrix_indicatorMatrix _ T)
    change bmul (bmul _ _) _ = bmul _ (bmul _ _)
    rw [bmul_assoc hU' hA' hQ hQ, hAH, ← bmul_assoc hU' hE' hQ hQ, hUE,
      bmul_assoc (isBoundedMatrix_indicatorMatrix Q S') hU' hQ hQ]
  have hDH : bmul D (indicatorMatrix R S') = bmul (indicatorMatrix R H) D := by
    have h1 : bmul D (bmul (bmul C (indicatorMatrix R H)) D) =
        bmul D (bmul (bmul (indicatorMatrix R S') C) D) := by rw [hCH]
    rw [bmul_assoc hC (isBoundedMatrix_indicatorMatrix Q H) hQ hQ, ← bmul_assoc hD hC hQ hQ, hDC,
      one_bmul, bmul_assoc (isBoundedMatrix_indicatorMatrix Q S') hC hQ hQ, hCD, bmul_one] at h1
    exact h1.symm
  have hCH' : ∀ x y, C x y ≠ 0 → (x ∈ S' ↔ y ∈ H) := by
    intro x y hxy
    have h1 := congrFun (congrFun hCH x) y
    rw [bmul_indicatorMatrix, indicatorMatrix_bmul] at h1
    by_cases hx : x ∈ S' <;> by_cases hy : y ∈ H <;> simp_all
  have hDH' : ∀ x y, D x y ≠ 0 → (x ∈ H ↔ y ∈ S') := by
    intro x y hxy
    have h1 := congrFun (congrFun hDH x) y
    rw [bmul_indicatorMatrix, indicatorMatrix_bmul] at h1
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ S' <;> simp_all
  -- the heights over the sets
  have hH1 : ∀ x ∈ H, -d ≤ (Q x).2 := by
    rintro (i | k) hx
    · have h1 : 0 ≤ (p i).2 := hx
      change -d ≤ (p i).2
      linarith
    · change -d ≤ (0 : ℝ)
      linarith
  have hH2 : ∀ x ∉ H, (Q x).2 ≤ d := by
    rintro (i | k) hx
    · have h1 : ¬ 0 ≤ (p i).2 := hx
      change (p i).2 ≤ d
      linarith
    · exact hd0
  have hS1 : ∀ x ∈ S', -d ≤ (Q x).2 := by
    rintro x (⟨y, -, rfl⟩ | ⟨-, h1⟩)
    · exact (abs_le.1 (hgQ y)).1
    · exact hH1 x h1
  have hS2 : ∀ x ∉ S', (Q x).2 ≤ d := by
    intro x hx
    by_cases h1 : x ∈ range g
    · obtain ⟨y, rfl⟩ := h1
      exact (abs_le.1 (hgQ y)).2
    · exact hH2 x fun h2 => hx ((hS'g' x h1).2 h2)
  obtain ⟨r, hr, hstep, hshift⟩ :=
    isStablyElementary_shift hQ hC hD hCD hDC hCH' hDH' hH1 hH2 hS1 hS2
  -- undo the conjugation
  have hVe : IsStablyElementary Q (extendMatrix g V) := by
    refine isStablyElementary_extendMatrix hg hQ ?_
    exact isStablyElementary_halfSpace (hQ.comp_injective hg) (ε := 1) (c := -d) (Or.inl rfl)
      (fun x => by rw [one_mul]; exact (abs_le.1 (hgQ x)).1) (hup hV) (hup hU) hVU₁ hUV₁
  have hVs := hVe.stabilize (κ := (( ι ⊕ κ) × ℕ) ⊕ ((ι ⊕ κ) × ℕ)) hQ r
  have hfinal := hVs.bmul (hQ.sumElim hr) hshift
  refine IsStablyMonomial.of_stabilize hq' (IsStablyMonomial.of_isStablyElementary (p := Q) hr
    (shiftPerm (ι ⊕ κ)) hstep ?_)
  convert hfinal using 1
  have h1 := bmul_submatrix (stabilize (extendMatrix g V) (((ι ⊕ κ) × ℕ) ⊕ ((ι ⊕ κ) × ℕ)))
    (stabilize C _) id (Equiv.refl _) (shiftPerm (ι ⊕ κ))
  have h2 : bmul (stabilize (extendMatrix g V) (((ι ⊕ κ) × ℕ) ⊕ ((ι ⊕ κ) × ℕ))) (stabilize C _) =
      stabilize (stabilize A κ) _ := by
    have h3 : bmul (extendMatrix g V) C = stabilize A κ := by
      change bmul _ (bmul _ _) = _
      rw [← bmul_assoc hV' hU' hQ hQ, hVU', one_bmul]
    change bmul (Matrix.fromBlocks _ 0 0 1) (Matrix.fromBlocks _ 0 0 1) = _
    rw [bmul_fromBlocks (hV'.finite_row hQ) finite_row_zero finite_row_zero finite_row_one]
    simp only [bmul_zero, zero_bmul, bmul_one, add_zero, zero_add, h3]
    rfl
  rw [h2] at h1
  exact h1.symm

end Cut

end MathlibExt.LinearAlgebra.BoundedMatrix
