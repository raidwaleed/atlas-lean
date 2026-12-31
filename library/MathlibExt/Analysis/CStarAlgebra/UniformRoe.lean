/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Topology.DenseEmbedding

import MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix

/-!
# The uniform Roe algebra of a metric space

The uniform Roe algebra is the operator norm closure of the bounded operators
on `ℓ²(X, ℂ)` whose matrix coefficients vanish beyond some fixed distance.
We prove the matrix coefficient formula for products and construct the
dense inclusion from the finite-propagation star subalgebra.

For the application to a disjoint union of finite graphs, see E. Guentner and
J. Kaminker, *Geometric and Analytic Properties of Groups*, Lecture Notes in
Mathematics 1831 (2004), Proposition 5.2(i).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal InnerProductSpace

namespace MathlibExt.Analysis.CStarAlgebra

noncomputable section

universe u

/-- The Hilbert space of square-summable complex functions on the point set. -/
abbrev UniformRoeL2 (X : Type u) := lp (fun _ : X => ℂ) 2

variable {X : Type u}

/-- The unit vector at a point. -/
def uniformRoeDelta (x : X) : UniformRoeL2 X := by
  classical
  exact lp.single 2 x 1

/-- The matrix coefficient of the actual bounded operator between two point vectors. -/
def uniformRoeCoefficient (T : UniformRoeL2 X →L[ℂ] UniformRoeL2 X) (x y : X) : ℂ :=
  ⟪uniformRoeDelta x, T (uniformRoeDelta y)⟫_ℂ

/-- A matrix coefficient is the corresponding coordinate of the image vector. -/
theorem uniformRoeCoefficient_eq_apply
    (T : UniformRoeL2 X →L[ℂ] UniformRoeL2 X) (x y : X) :
    uniformRoeCoefficient T x y = T (uniformRoeDelta y) x := by
  classical
  change ⟪lp.single 2 x (1 : ℂ), T (uniformRoeDelta y)⟫_ℂ = T (uniformRoeDelta y) x
  simp [lp.inner_single_left, RCLike.inner_apply]

/-- Matrix coefficients multiply by the actual square-summable expansion. -/
theorem hasSum_uniformRoeCoefficient_mul
    (T S : UniformRoeL2 X →L[ℂ] UniformRoeL2 X) (x y : X) :
    HasSum (fun z : X => uniformRoeCoefficient T x z * uniformRoeCoefficient S z y)
      (uniformRoeCoefficient (T * S) x y) := by
  exact MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix.hasSum_matrixEntry_comp
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (UniformRoeL2 X))) T S x y

/-- Taking the adjoint conjugates the transposed matrix coefficient. -/
theorem uniformRoeCoefficient_star
    (T : UniformRoeL2 X →L[ℂ] UniformRoeL2 X) (x y : X) :
    uniformRoeCoefficient (star T) x y = star (uniformRoeCoefficient T y x) := by
  exact MathlibExt.Analysis.InnerProductSpace.HilbertBasisMatrix.matrixEntry_adjoint
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (UniformRoeL2 X))) T x y

variable [MetricSpace X]

/-- All actual matrix coefficients beyond the given metric width vanish. -/
def HasPropagationAtMost (T : UniformRoeL2 X →L[ℂ] UniformRoeL2 X)
    (R : ℝ) : Prop :=
  ∀ x y : X, R < dist x y → uniformRoeCoefficient T x y = 0

/-- Product propagation is bounded by the sum of the two actual widths. -/
theorem hasPropagationAtMost_mul
    {T S : UniformRoeL2 X →L[ℂ] UniformRoeL2 X} {R Q : ℝ}
    (hT : HasPropagationAtMost T R) (hS : HasPropagationAtMost S Q) :
    HasPropagationAtMost (T * S) (R + Q) := by
  intro x y hxy
  have h := hasSum_uniformRoeCoefficient_mul T S x y
  have hZero (z : X) : uniformRoeCoefficient T x z * uniformRoeCoefficient S z y = 0 := by
    by_cases hz : R < dist x z
    · rw [hT x z hz, zero_mul]
    · have hQ : Q < dist z y := by
        by_contra! hq
        exact (not_lt_of_ge ((dist_triangle x z y).trans (add_le_add (le_of_not_gt hz) hq))) hxy
      rw [hS z y hQ, mul_zero]
  simp_rw [hZero] at h
  exact h.unique hasSum_zero

/-- Finite-propagation operators form a unital star subalgebra of the bounded operators. -/
def finitePropagationSubalgebra (X : Type u) [MetricSpace X] :
    StarSubalgebra ℂ (UniformRoeL2 X →L[ℂ] UniformRoeL2 X) where
  carrier := {T | ∃ R : ℝ, 0 ≤ R ∧ HasPropagationAtMost T R}
  zero_mem' := ⟨0, le_rfl, fun x y _ => by simp [uniformRoeCoefficient]⟩
  add_mem' := by
    rintro T S ⟨R, hR, hT⟩ ⟨Q, _, hS⟩
    refine ⟨max R Q, hR.trans (le_max_left _ _), fun x y hxy => ?_⟩
    change ⟪uniformRoeDelta x, T (uniformRoeDelta y) + S (uniformRoeDelta y)⟫_ℂ = 0
    rw [inner_add_right]
    change uniformRoeCoefficient T x y + uniformRoeCoefficient S x y = 0
    rw [hT x y ((le_max_left _ _).trans_lt hxy), hS x y ((le_max_right _ _).trans_lt hxy), add_zero]
  one_mem' := by
    classical
    refine ⟨0, le_rfl, fun x y hxy => ?_⟩
    rw [uniformRoeCoefficient_eq_apply]
    have hne : x ≠ y := dist_pos.mp hxy
    change (lp.single 2 y (1 : ℂ) : UniformRoeL2 X) x = 0
    simp [Pi.single_eq_of_ne hne]
  mul_mem' := by
    rintro T S ⟨R, hR, hT⟩ ⟨Q, hQ, hS⟩
    exact ⟨R + Q, add_nonneg hR hQ, hasPropagationAtMost_mul hT hS⟩
  algebraMap_mem' c := by
    classical
    refine ⟨0, le_rfl, fun x y hxy => ?_⟩
    rw [uniformRoeCoefficient_eq_apply, Algebra.algebraMap_eq_smul_one]
    have hne : x ≠ y := dist_pos.mp hxy
    change c * (lp.single 2 y (1 : ℂ) : UniformRoeL2 X) x = 0
    simp [Pi.single_eq_of_ne hne]
  star_mem' := by
    rintro T ⟨R, hR, hT⟩
    refine ⟨R, hR, fun x y hxy => ?_⟩
    rw [uniformRoeCoefficient_star, hT y x (dist_comm x y ▸ hxy), star_zero]

/-- The norm-closed uniform Roe algebra of a metric space. -/
def uniformRoeSubalgebra (X : Type u) [MetricSpace X] :
    StarSubalgebra ℂ (UniformRoeL2 X →L[ℂ] UniformRoeL2 X) :=
  (finitePropagationSubalgebra X).topologicalClosure

/-- The carrier of the uniform Roe algebra. -/
abbrev UniformRoeAlgebra (X : Type u) [MetricSpace X] :=
  uniformRoeSubalgebra X

instance instCStarAlgebraUniformRoeAlgebra (X : Type u) [MetricSpace X] :
    CStarAlgebra (UniformRoeAlgebra X) := by
  letI : IsClosed (uniformRoeSubalgebra X : Set (UniformRoeL2 X →L[ℂ] UniformRoeL2 X)) := by
    simp [uniformRoeSubalgebra]
  infer_instance

/-- The finite-propagation algebra includes into its operator norm closure. -/
def finitePropagationToUniformRoe (X : Type u) [MetricSpace X] :
    finitePropagationSubalgebra X →⋆ₐ[ℂ] UniformRoeAlgebra X :=
  StarSubalgebra.inclusion (StarSubalgebra.le_topologicalClosure (finitePropagationSubalgebra X))

@[simp]
theorem finitePropagationToUniformRoe_val (X : Type u) [MetricSpace X]
    (T : finitePropagationSubalgebra X) : (finitePropagationToUniformRoe X T).val = T.val := rfl

/-- Finite-propagation operators are norm dense in the uniform Roe algebra. -/
theorem denseRange_finitePropagationToUniformRoe (X : Type u) [MetricSpace X] :
    DenseRange (finitePropagationToUniformRoe X) := by
  let S := finitePropagationSubalgebra X
  let hS : S ≤ S.topologicalClosure := StarSubalgebra.le_topologicalClosure S
  change DenseRange (Set.inclusion hS)
  exact (denseRange_inclusion_iff hS).mpr subset_rfl

end
end MathlibExt.Analysis.CStarAlgebra
