/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Thermodynamics.ResponseBlocks
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

open Matrix MetaMathlibExt MathlibExt.Probability.FokkerPlanck
open PhyslibExt.Thermodynamics.ResponseBlocks WantedExt.Chemistry.ThermodynamicsCoagulation

namespace PhyslibExtTest.Thermodynamics.ResponseBlocks

/-- A coupled two-coordinate energy with a nonzero response gap. -/
private def energy (x : Fin 2 → ℝ) := x 0 * x 0 + x 0 * x 1 + x 1 * x 1

-- The Hessian has off-diagonal entries one, so the two response coefficients differ.

private theorem hess (x : Fin 2 → ℝ) : hessianMatrix energy x = !![2, 1; 1, 2] := by
  have hd (z : Fin 2 → ℝ) (j : Fin 2) :
      deriv (fun t : ℝ => energy (z + t • Pi.single j 1)) 0 =
        if j = 0 then 2 * z 0 + z 1 else z 0 + 2 * z 1 := by
    have h (i : Fin 2) := ((hasDerivAt_id' (0 : ℝ)).const_add (z i))
    fin_cases j
    · have h₀ := h 0
      have h₁ := hasDerivAt_const (0 : ℝ) (z 1)
      simpa [energy, Pi.single_apply, two_mul, add_assoc] using
        (((h₀.fun_mul h₀).fun_add (h₀.fun_mul h₁)).fun_add (h₁.fun_mul h₁)).deriv
    · have h₀ := hasDerivAt_const (0 : ℝ) (z 0)
      have h₁ := h 1
      simpa [energy, Pi.single_apply, two_mul, add_assoc] using
        (((h₀.fun_mul h₀).fun_add (h₀.fun_mul h₁)).fun_add (h₁.fun_mul h₁)).deriv
  ext i j
  rw [hessianMatrix_apply]
  simp only [hd]
  fin_cases i <;> fin_cases j <;>
    norm_num [Pi.single_apply, deriv_fun_add, deriv_fun_mul]

private theorem positive (x : Fin 2 → ℝ) (_hx : x ∈ Set.univ) :
    (hessianMatrix energy x).PosDef := by
  rw [hess, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv (by ext i; fin_cases i <;> simp [h])
    simp only [star_trivial, cons_mulVec, cons_dotProduct, one_mul, dotProduct_of_isEmpty,
      add_zero, empty_mulVec, dotProduct_cons, gt_iff_lt]
    change 0 < v 0 * (2 * v 0 + v 1) + v 1 * (v 0 + 2 * v 1)
    rcases hne with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]

private theorem smooth : ContDiffOn ℝ 2 energy Set.univ := by unfold energy; fun_prop

example : HasResponse (grad energy) 0 (hessianMatrix energy 0)⁻¹ :=
  gradient_response le_rfl _ isOpen_univ energy smooth positive _ (Set.mem_univ _)

example : response (m := 1) energy 0 Finset.univ < response (m := 1) energy 0 ∅ := by
  obtain ⟨h₁, h₂⟩ := response_endpoints (m := 1) le_rfl _ isOpen_univ energy smooth positive 0
    (Set.mem_univ _)
  obtain ⟨_, _, _, hg, _⟩ := leChatelierBraun_scalar_gap (m := 1) le_rfl _ isOpen_univ
    energy smooth positive 0 (Set.mem_univ _)
  rw [h₁, h₂, ← sub_pos]
  unfold blocks
  rw [hg]
  norm_num [hess, toBlocks₁₂, toBlocks₂₂, reindex_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.inv_subsingleton, Ring.inverse_eq_inv, Function.swap]

example : ∃ z : ℝ → Fin 2 → ℝ, z 0 = 0 ∧
    HasDerivAt (fun t => z t 0) (response (m := 1) energy 0 Finset.univ) 0 := by
  obtain ⟨_, z, hz, _, _, hd⟩ := mixed_response (m := 1) le_rfl _ isOpen_univ energy smooth
    positive 0 (Set.mem_univ _) Finset.univ
  exact ⟨z, hz, hd⟩

-- Zero coupling gives equality of the two inverse response blocks.
example :
    let A := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    A⁻¹ = (MathlibExt.LinearAlgebra.Matrix.SchurStrictPositivity.schurComplement A 0 A)⁻¹ := by
  intro A
  have h : (fromBlocks A 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ A).PosDef := by
    rw [transpose_zero, fromBlocks_one]
    exact PosDef.one
  exact (relaxation_and_coupling_gap h).2.2.2.2.1.mpr rfl

example : (hessianMatrix (fun z : Fin 2 → ℝ => z 0 + z 1) 0).det = 0 :=
  homogeneous_singular le_rfl Set.univ isOpen_univ _ (by fun_prop)
    (by intros; simp [mul_add]) 0 (Set.mem_univ _)

end PhyslibExtTest.Thermodynamics.ResponseBlocks
