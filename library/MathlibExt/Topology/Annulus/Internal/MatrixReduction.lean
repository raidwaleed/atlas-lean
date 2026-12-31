/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BoundedMatrix.BoundedUnits
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.SetTheory.Cardinal.SchroederBernstein
/-!
# Reduction of a bounded integer matrix to a permutation

A bounded isomorphism between two free modules with bases over a metric space gives a bounded
bijection between the two bases. If the space satisfies `UnitsStablyMonomial` over the integers,
then, after adding an identity block, bounded row operations reduce the matrix of the isomorphism to
the matrix of a bounded bijection.
-/

@[expose] public section

open Set Function

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

section Bijection

variable {X : Type*} [PseudoMetricSpace X] {ι κ : Type*} {p : ι → X} {q : κ → X}

-- The rows of a row-finite integer matrix with a right inverse satisfy the marriage condition.
private theorem exists_injective_of_bmul_eq_one [DecidableEq ι] {A : Matrix ι κ ℤ}
    {B : Matrix κ ι ℤ}
    (hA : ∀ i, {k | A i k ≠ 0}.Finite) (hAB : bmul A B = 1) :
    ∃ f : ι → κ, Injective f ∧ ∀ i, A i (f i) ≠ 0 := by
  classical
  have h1 : ∀ s : Finset ι, s.card ≤ (s.biUnion fun i => (hA i).toFinset).card := by
    intro s
    let N : Finset κ := s.biUnion fun i => (hA i).toFinset
    let v : s → (N → ℤ) := fun i k => A i k
    have hv : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i₀
      -- multiply with the inverse
      have h2 : ∀ k : κ, ∑ i : s, g i * A i k = 0 := fun k => by
        by_cases hk : k ∈ N
        · have h3 := congrFun hg ⟨k, hk⟩
          simpa [v, Finset.sum_apply] using h3
        · refine Finset.sum_eq_zero fun i _ => ?_
          have h3 : A i k = 0 := by
            by_contra h4
            exact hk (Finset.mem_biUnion.2 ⟨i, i.2, by simpa using h4⟩)
          rw [h3, mul_zero]
      have h3 : ∀ i : s, ∑ k ∈ N, A i k * B k i₀ = if (i : ι) = i₀ then 1 else 0 := fun i => by
        have h4 := congrFun (congrFun hAB i) i₀
        rw [Matrix.one_apply, bmul] at h4
        rw [← h4, finsum_eq_sum_of_support_subset]
        intro k hk
        refine Finset.mem_biUnion.2 ⟨i, i.2, ?_⟩
        rw [Set.Finite.mem_toFinset]
        intro h5
        exact hk (by simp only [h5, zero_mul])
      calc g i₀ = ∑ i : s, g i * (if (i : ι) = i₀ then 1 else 0) := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi
              rw [ite_eq_right fun h => hi (Subtype.ext h), mul_zero]
            · simp
        _ = ∑ i : s, g i * ∑ k ∈ N, A i k * B k i₀ := by simp only [h3]
        _ = ∑ k ∈ N, (∑ i : s, g i * A i k) * B k i₀ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            simp only [mul_assoc]
        _ = 0 := by simp only [h2, zero_mul, Finset.sum_const_zero]
    have h2 := hv.fintype_card_le_finrank
    simpa using h2
  obtain ⟨f, hf, h2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 h1
  exact ⟨f, hf, fun i => by simpa using h2 i⟩

-- A bounded isomorphism gives a bounded bijection.
private theorem exists_bounded_equiv [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ ℤ}
    {B : Matrix κ ι ℤ}
    (hp : LocallyFiniteFamily p) (hq : LocallyFiniteFamily q) (hA : IsBoundedMatrix p q A)
    (hB : IsBoundedMatrix q p B) (hAB : bmul A B = 1) (hBA : bmul B A = 1) :
    ∃ (φ : ι ≃ κ) (d : ℝ), ∀ i, dist (p i) (q (φ i)) ≤ d := by
  obtain ⟨f, hf, h1⟩ := exists_injective_of_bmul_eq_one (hA.finite_row hq) hAB
  obtain ⟨g, hg, h2⟩ := exists_injective_of_bmul_eq_one (hB.finite_row hp) hBA
  obtain ⟨d, hd⟩ := hA
  obtain ⟨d', hd'⟩ := hB
  obtain ⟨h, hh, h3⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg
    (fun i k => dist (p i) (q k) ≤ max d d') (fun i => (hd _ _ (h1 i)).trans (le_max_left _ _))
        fun k => by
      rw [dist_comm]
      exact (hd' _ _ (h2 k)).trans (le_max_right _ _)
  exact ⟨Equiv.ofBijective h hh, max d d', h3⟩

end Bijection

section Reduction

variable {X : Type} [PseudoMetricSpace X] {ι κ : Type} {p : ι → X} {q : κ → X}

-- A bounded elementary matrix has a bounded elementary left inverse.
private theorem exists_left_inverse_of_isBoundedElementary [DecidableEq ι] {A : Matrix ι ι ℤ}
    (h : IsBoundedElementary p A) :
    ∃ A' : Matrix ι ι ℤ, IsBoundedElementary p A' ∧ bmul A' A = 1 := by
  obtain ⟨hA, S, hS⟩ := h
  refine ⟨1 + -(A + -1), ⟨(isBoundedMatrix_one p).add (hA.add (isBoundedMatrix_one p).neg).neg, S,
    fun i k h => hS i k fun h' => h ?_⟩, ?_⟩
  · rw [add_sub_cancel_left, Matrix.neg_apply, ← sub_eq_add_neg, h', neg_zero]
  · ext i k
    -- the off-diagonal part has square zero
    have h1 : ∀ j, (1 + -(A + -1)) i j * A j k =
        (if j = i then A i k else 0) - if j = k then (A - 1) i k else 0 := fun j => by
      have h2 : (A - 1) i j * (A - 1) j k = 0 := by
        by_contra h
        exact (hS i j (left_ne_zero_of_mul h)).2 (hS j k (right_ne_zero_of_mul h)).1
      have h3 : (1 + -(A + -1)) i j = (1 : Matrix ι ι ℤ) i j - (A - 1) i j := by
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]
        ring
      have h4 : A j k = (1 : Matrix ι ι ℤ) j k + (A - 1) j k := by
        rw [Matrix.sub_apply, add_sub_cancel]
      rw [h3, sub_mul]
      congr 1
      · rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
        by_cases hj : j = i
        · simp [hj]
        · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj)]
      · rw [h4, mul_add, h2, add_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        by_cases hj : j = k
        · rw [hj]
        · rw [ite_eq_right hj, ite_eq_right hj]
    have h3 : bmul (1 + -(A + -1)) A i k = A i k - (A - 1) i k := by
      refine (finsum_congr h1).trans ((finsum_sub_distrib ?_ ?_).trans ?_)
      · exact (finite_singleton i).subset fun j hj => by_contra fun h => hj (ite_eq_right h)
      · exact (finite_singleton k).subset fun j hj => by_contra fun h => hj (ite_eq_right h)
      · rw [finsum_eq_single _ i fun j hj => ite_eq_right hj,
          finsum_eq_single _ k fun j hj => ite_eq_right hj, ite_eq_left rfl, ite_eq_left rfl]
    rw [h3, Matrix.sub_apply, sub_sub_cancel]

-- A property that is preserved by row operations and holds for a product with a product of
-- elementary matrices holds for the second factor.
private theorem IsElementaryProduct.of_bmul [DecidableEq ι] (hp : LocallyFiniteFamily p)
    {E : Matrix ι ι ℤ}
    (hE : IsElementaryProduct p E) {M : Matrix ι κ ℤ} {Pr : Matrix ι κ ℤ → Prop}
    (hPr : ∀ M E, IsBoundedElementary p E → Pr M → Pr (bmul E M))
    (h : Pr (bmul E M)) : Pr M := by
  induction hE with
  | one => rwa [one_bmul] at h
  | @mul A B hA hB ih =>
    refine ih ?_
    obtain ⟨A', hA', h1⟩ := exists_left_inverse_of_isBoundedElementary hA
    have h2 := hPr _ A' hA' h
    rw [bmul_assoc hA.1 hB.isBoundedMatrix hp hp, ← bmul_assoc hA'.1 hA.1 hp hp, h1, one_bmul] at h2
    exact h2

open Classical in
-- Reduction to a permutation.
theorem exists_reduction (hX : UnitsStablyMonomial X ℤ) {A : Matrix ι κ ℤ} {B : Matrix κ ι ℤ}
    (hp : LocallyFiniteFamily p) (hq : LocallyFiniteFamily q) (hA : IsBoundedMatrix p q A)
    (hB : IsBoundedMatrix q p B) (hAB : bmul A B = 1) (hBA : bmul B A = 1) :
    ∃ (J : Type) (r : J → X) (φ : ι ⊕ J ≃ κ ⊕ J) (d : ℝ), LocallyFiniteFamily r ∧
      (∀ x, dist (Sum.elim p r x) (Sum.elim q r (φ x)) ≤ d) ∧
        ∀ Pr : Matrix (ι ⊕ J) (κ ⊕ J) ℤ → Prop, Pr (Matrix.fromBlocks A 0 0 1) →
          (∀ M E, IsBoundedElementary (Sum.elim p r) E → Pr M → Pr (bmul E M)) →
            Pr fun x y => if y = φ x then 1 else 0 := by
  -- a bounded bijection between the bases
  obtain ⟨ψ, d₀, hψ⟩ := exists_bounded_equiv hp hq hA hB hAB hBA
  let A' : Matrix ι ι ℤ := fun i k => A i (ψ k)
  let B' : Matrix ι ι ℤ := fun i k => B (ψ i) k
  have hA' : IsBoundedMatrix p p A' := by
    obtain ⟨d, hd⟩ := hA
    refine ⟨d + d₀, fun i k h => ?_⟩
    calc dist (p i) (p k) ≤ dist (p i) (q (ψ k)) + dist (q (ψ k)) (p k) := dist_triangle _ _ _
      _ ≤ d + d₀ := add_le_add (hd _ _ h) (by rw [dist_comm]; exact hψ k)
  have hB' : IsBoundedMatrix p p B' := by
    obtain ⟨d, hd⟩ := hB
    refine ⟨d₀ + d, fun i k h => ?_⟩
    calc dist (p i) (p k) ≤ dist (p i) (q (ψ i)) + dist (q (ψ i)) (p k) := dist_triangle _ _ _
      _ ≤ d₀ + d := add_le_add (hψ i) (hd _ _ h)
  have h1 : bmul A' B' = 1 := by
    ext i k
    rw [← hAB, bmul, bmul]
    exact finsum_comp_equiv ψ (f := fun j => A i j * B j k)
  have h2 : bmul B' A' = 1 := by
    ext i k
    have h3 : bmul B' A' i k = bmul B A (ψ i) (ψ k) := rfl
    rw [h3, hBA, Matrix.one_apply, Matrix.one_apply]
    simp [ψ.injective.eq_iff]
  obtain ⟨J, r, σ, d, hr, hσ, hE⟩ := hX ι p A' hp ⟨hA', B', hB', h1, h2⟩
  have hpr := hp.sumElim hr
  -- the bijection
  let φ : ι ⊕ J ≃ κ ⊕ J := σ.trans (ψ.sumCongr (Equiv.refl J))
  have hφ₁ : ∀ x, dist (Sum.elim p r x) (Sum.elim q r (ψ.sumCongr (Equiv.refl J) x)) ≤
      max d₀ 0 := by
    rintro (i | j)
    · exact (hψ i).trans (le_max_left _ _)
    · simp
  refine ⟨J, r, φ, d + max d₀ 0, hr, fun x => ?_, fun Pr h3 h4 => ?_⟩
  · refine (dist_triangle _ (Sum.elim p r (σ x)) _).trans (add_le_add ?_ (hφ₁ (σ x)))
    rw [dist_comm]
    exact hσ x
  · refine IsElementaryProduct.of_bmul hpr hE h4 ?_
    · convert h3 using 1
      ext x y
      have h5 : ∀ z, ((stabilize A' J).submatrix id σ) x z = Matrix.fromBlocks A 0 0 1 x (φ z) := by
        intro z
        have h6 : ∀ (x w : ι ⊕ J), stabilize A' J x w =
            Matrix.fromBlocks A 0 0 1 x (ψ.sumCongr (Equiv.refl J) w) := by
          rintro (i | j) (i' | j') <;> rfl
        exact h6 x (σ z)
      change ∑ᶠ z, ((stabilize A' J).submatrix id σ) x z * (if y = φ z then (1 : ℤ) else 0) = _
      rw [finsum_eq_single _ (φ.symm y)]
      · rw [h5, φ.apply_symm_apply]
        simp
      · intro z hz
        rw [ite_eq_right fun h6 => hz (by rw [h6, φ.symm_apply_apply]), mul_zero]

end Reduction

end MathlibExt.Topology.Annulus.Internal
