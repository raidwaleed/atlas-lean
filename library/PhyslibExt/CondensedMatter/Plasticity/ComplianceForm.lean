/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PosSemidefCone
public import PhyslibExt.CondensedMatter.Plasticity.DeviatoricReturnMap

/-!
# Compliance on deviatoric stresses

The inverse elastic operator defines an inner product on the deviatoric stress space.

## i. Overview

The elastic operator acts only on symmetric trace-free stresses. Its symmetry and positivity
refer to the Frobenius inner product. We give the compliance inner product as data, without
replacing the Frobenius norm on this space.

## ii. Key results

`ComplianceForm.inverse_inner_product` gives the inverse and identifies the compliance pairing.

## iii. Table of contents

- A. Stress space and compliance

## iv. References

`Plasticity.deviatoricStresses` and `Plasticity.frobenius_inner_eq_sum_mul` specify the stress
constraints and the double contraction.
-/

@[expose] public section

open scoped Plasticity InnerProductSpace
open MathlibExt.LinearAlgebra.Matrix.PosSemidefCone

namespace ComplianceForm

/-! ## A. Stress space and compliance -/

/-- The real subspace of symmetric trace-free `3 × 3` matrices, with underlying set
`Plasticity.deviatoricStresses`. -/
noncomputable def deviatoricStressSpace : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  symmetricMatrices (Fin 3) ⊓ LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℝ ℝ)

local notation "D" => deviatoricStressSpace

/-- A linear elastic operator on deviatoric stresses that is symmetric and positive definite
for the Frobenius inner product is invertible. Pairing the first stress with the inverse
image of the second in the Frobenius product gives a real inner product on the same space. -/
lemma inverse_inner_product (C : D →ₗ[ℝ] D) (hC : C.IsSymmetric)
    (hpos : ∀ a, a ≠ 0 → 0 < ⟪a, C a⟫_ℝ) :
    ∃ e : D ≃ₗ[ℝ] D, e.toLinearMap = C ∧
      ∃ B : InnerProductSpace.Core ℝ D, ∀ a b, B.inner a b = ⟪a, e.symm b⟫_ℝ := by
  have hinj : Function.Injective C := by
    refine (injective_iff_map_eq_zero C).mpr ?_
    intro a ha
    by_contra h
    exact (hpos a h).ne' (by rw [ha, inner_zero_right])
  let e := LinearEquiv.ofBijective C ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have he : e.toLinearMap.IsSymmetric := hC
  have hdiag (a : D) (ha : a ≠ 0) : 0 < ⟪a, e.symm a⟫_ℝ := by
    have h : 0 < ⟪e.symm a, e (e.symm a)⟫_ℝ :=
      hpos _ (e.symm.map_ne_zero_iff.mpr ha)
    rw [e.apply_symm_apply, real_inner_comm] at h
    exact h
  refine ⟨e, rfl, {
    inner := fun a b => ⟪a, e.symm b⟫_ℝ
    conj_inner_symm := fun a b => (inner_conj_symm _ _).trans (he.toLinearMap_symm a b)
    re_inner_nonneg := ?_
    add_left := fun a b c => inner_add_left a b (e.symm c)
    smul_left := fun a b r => inner_smul_left a (e.symm b) r
    definite := ?_
  }, fun _ _ => rfl⟩
  · intro a
    by_cases ha : a = 0
    · subst a
      simp
    · exact (hdiag a ha).le
  · intro a ha
    by_contra h
    exact (hdiag a h).ne' ha

end ComplianceForm
