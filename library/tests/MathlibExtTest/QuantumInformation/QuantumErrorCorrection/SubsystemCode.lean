/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.QuantumInformation.QuantumErrorCorrection.SubsystemCode

noncomputable section

open scoped Matrix Kronecker ComplexOrder
open Matrix CompletelyPositiveMap
open MathlibExt.QuantumInformation.QuantumErrorCorrection.SubsystemCode

namespace SubsystemCodeTest

/-- The two projectors `|0⟩⟨0|` and `|1⟩⟨1|` on a qubit add up to the identity. -/
theorem proj_add_proj :
    (single 0 0 1 + single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Dephasing the gauge qubit `B` of a two-qubit code `A ⊗ B` (Kraus operators
`I ⊗ |k⟩⟨k|`) is a channel. -/
theorem sum_gauge_dephasing :
    ∑ k : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ single k k (1 : ℂ))ᴴ *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ single k k (1 : ℂ)) = 1 := by
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_single, star_one,
    ← mul_kronecker_mul, single_mul_single_same, mul_one, Fin.sum_univ_two,
    ← kronecker_add, proj_add_proj, one_kronecker_one]

/-- Dephasing the logical qubit `A` (Kraus operators `|k⟩⟨k| ⊗ I`) is a channel. -/
theorem sum_logical_dephasing :
    ∑ k : Fin 2, (single k k (1 : ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ *
      (single k k (1 : ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_single, star_one,
    ← mul_kronecker_mul, single_mul_single_same, mul_one, Fin.sum_univ_two,
    ← add_kronecker, proj_add_proj, one_kronecker_one]

-- Dephasing the gauge qubit is correctable on the logical qubit, although it is not
-- correctable on the whole code (`I ⊗ |0⟩⟨0|` is not a multiple of the identity): the
-- criterion `P E_aᴴ E_b P = I_A ⊗ g_ab` holds with `g_ab = |a⟩⟨a| |b⟩⟨b|`.
example : ∃ (N : ℕ) (R : Fin N → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    ∑ r, (R r)ᴴ * R r = 1 ∧
      ∀ ρA ρB : Matrix (Fin 2) (Fin 2) ℂ, ρA.PosSemidef → ρA.trace = 1 →
        ρB.PosSemidef → ρB.trace = 1 →
        ∃ ρB' : Matrix (Fin 2) (Fin 2) ℂ, ρB'.PosSemidef ∧ ρB'.trace = 1 ∧
          krausLinearMap R (krausLinearMap
              (fun k : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ single k k (1 : ℂ))
              (1 * (ρA ⊗ₖ ρB) * 1ᴴ)) = 1 * (ρA ⊗ₖ ρB') * 1ᴴ := by
  refine (exists_recovery_iff (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (by simp) _
    sum_gauge_dephasing).2 fun a b => ⟨(single a a (1 : ℂ))ᴴ * single b b 1, ?_⟩
  simp only [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

-- Dephasing the logical qubit is not correctable on it: `E_0ᴴ E_0 = |0⟩⟨0| ⊗ I` is not of the
-- form `I_A ⊗ g`, so no recovery channel exists.
example : ¬ ∃ (N : ℕ) (R : Fin N → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    ∑ r, (R r)ᴴ * R r = 1 ∧
      ∀ ρA ρB : Matrix (Fin 2) (Fin 2) ℂ, ρA.PosSemidef → ρA.trace = 1 →
        ρB.PosSemidef → ρB.trace = 1 →
        ∃ ρB' : Matrix (Fin 2) (Fin 2) ℂ, ρB'.PosSemidef ∧ ρB'.trace = 1 ∧
          krausLinearMap R (krausLinearMap
              (fun k : Fin 2 => single k k (1 : ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
              (1 * (ρA ⊗ₖ ρB) * 1ᴴ)) = 1 * (ρA ⊗ₖ ρB') * 1ᴴ := by
  rw [exists_recovery_iff (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (by simp) _
    sum_logical_dephasing]
  intro h
  obtain ⟨g, hg⟩ := h 0 0
  simp only [conjTranspose_one, Matrix.one_mul, conjTranspose_kronecker,
    conjTranspose_single, star_one, ← mul_kronecker_mul, single_mul_single_same,
    mul_one] at hg
  have h1 := congrFun (congrFun hg (0, 0)) (0, 0)
  have h2 := congrFun (congrFun hg (1, 0)) (1, 0)
  simp [kroneckerMap_apply] at h1 h2
  exact one_ne_zero (h1.trans h2.symm)

end SubsystemCodeTest
