/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A common ray direction for closed unbounded convex sets
-/

public section

/-- In a finite-dimensional real normed space, a closed unbounded convex set contains
parallel rays in a single unit direction from all of its points. -/
theorem Convex.exists_unit_recession_direction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hc : IsClosed C) (hu : ¬ Bornology.IsBounded C) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • e ∈ C := by
  obtain ⟨v, hv, hcone⟩ := not_bounded_iff_exists_ne_zero_mem_asymptoticCone.mp hu
  have he : NormedSpace.normalize v ∈ asymptoticCone ℝ C :=
    smul_mem_asymptoticCone (inv_nonneg.mpr (norm_nonneg v)) hcone
  refine ⟨NormedSpace.normalize v, NormedSpace.norm_normalize hv, ?_⟩
  intro x hx t ht
  rw [add_comm]
  exact hC.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hc ht he hx

/-- Every nonempty closed unbounded convex set in Euclidean three-space has a unit
recession direction common to all its points. The nonemptiness assumption is redundant
because the empty set is bounded. -/
theorem UnboundedRay.common_unit_direction (C : Set (EuclideanSpace ℝ (Fin 3)))
    (_hne : C.Nonempty) (hc : IsClosed C) (hu : ¬ Bornology.IsBounded C) (hC : Convex ℝ C) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → x + t • e ∈ C :=
  hC.exists_unit_recession_direction hc hu
