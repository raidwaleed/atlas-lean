/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PhyslibExt.CondensedMatter.Plasticity.ComplianceForm

/-!
# Compliance checks

Check the stress space and the compliance of a unit shear for twice the identity.

## i. Overview

The two off-diagonal entries contribute equally. Applying the inverse elastic operator
halves the Frobenius pairing, so the compliance pairing of the shear with itself is one.

## ii. Key results

These examples check the public interface without introducing new declarations.

## iii. Table of contents

- A. Carrier and inverse scaling

## iv. References

`PhyslibExt.CondensedMatter.Plasticity.ComplianceForm`
-/

open scoped Plasticity InnerProductSpace Matrix
open ComplianceForm

local notation "D" => deviatoricStressSpace

/-! ## A. Carrier and inverse scaling -/

example : (D : Set (Matrix (Fin 3) (Fin 3) ℝ)) = Plasticity.deviatoricStresses := rfl

example (a b : D) : ⟪a, b⟫_ℝ = ∑ i, ∑ j, a.val i j * b.val i j :=
  Plasticity.frobenius_inner_eq_sum_mul a.val b.val

example : ∃ s : D, ∃ B : InnerProductSpace.Core ℝ D,
    (∀ a b, B.inner a ((2 : ℝ) • b) = ⟪a, b⟫_ℝ) ∧ B.inner s s = 1 := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  have hσ : σᵀ = σ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ht : σ.trace = 0 := by norm_num [σ, Matrix.trace, Fin.sum_univ_three]
  let s : D := ⟨σ, hσ, ht⟩
  let C : D →ₗ[ℝ] D := (2 : ℝ) • LinearMap.id
  have hC : C.IsSymmetric := by
    intro a b
    exact (real_inner_smul_left a b 2).trans (real_inner_smul_right a b 2).symm
  obtain ⟨e, he, B, hB⟩ := inverse_inner_product C hC fun a ha =>
    (real_inner_smul_right a a 2).symm ▸ mul_pos two_pos (real_inner_self_pos.mpr ha)
  have h (a b : D) : B.inner a ((2 : ℝ) • b) = ⟪a, b⟫_ℝ := by
    have heb : e b = (2 : ℝ) • b := DFunLike.congr_fun he b
    rw [hB, ← heb, e.symm_apply_apply]
  refine ⟨s, B, h, ?_⟩
  have hs := h s s
  rw [show ⟪s, s⟫_ℝ = 2 by
    change ⟪s.val, s.val⟫_ℝ = 2
    rw [Plasticity.frobenius_inner_eq_sum_mul]
    norm_num [s, σ, Fin.sum_univ_three]] at hs
  rw [← B.conj_inner_symm, B.smul_left] at hs
  exact (mul_right_inj' two_ne_zero).mp (hs.trans (mul_one (2 : ℝ)).symm)
