/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MonopolisticCompetition.DemandManifold
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Tests for `Domains.Economics.MonopolisticCompetition.DemandManifold`

* `linear_mem_demandManifold`: for the linear inverse demand `p₀(x) = 10 - x`, the pairs `(3/2, 0)`
  and `(0, 0)` lie in its demand manifold. The proof uses `demandManifold_eq_image` and takes the
  outputs `x = 4` and `x = 10`.
* `linear_demandElasticity_eq`: for `p₀(x) = 10 - x`, the elasticity `demandElasticity p₀ 4` at
  output `x = 4` is `3/2` and equals `-priceElasticity p₀ (-1) 4`.
* `quadratic_at_zero`: for the inverse demand `p₀(x) = 2 - x - x²`, the output `x = 0` satisfies
  `0 ≤ x` and `0 ≤ p₀(x)`, `p₀` and `p₀'` are differentiable at `0`, and Lean's values
  `demandElasticity p₀ 0` and `demandConvexity p₀ 0` are both `0`.
* `quadratic_zero_not_mem_demandManifold`: for the inverse demand `p₀(x) = 2 - x - x²`, the pair
  `(0, 0)` is not in `demandManifold p₀`.

Together, the last two show that dropping the condition `x * deriv p₀ x ≠ 0` from `demandManifold`
would add the pair `(0, 0)` for `p₀(x) = 2 - x - x²`.
-/

open MathlibExt.Economics.Monopoly MathlibExt.Economics.MonopolisticCompetition

namespace DomainsTest.Economics.MonopolisticCompetition.DemandManifold

private theorem deriv_linear : deriv (fun x : ℝ => 10 - x) = fun _ => -1 := by
  funext x
  simp

private theorem deriv_deriv_linear : deriv (deriv (fun x : ℝ => 10 - x)) = fun _ => 0 := by
  rw [deriv_linear]
  funext x
  simp

theorem linear_mem_demandManifold :
    ((3 / 2 : ℝ), (0 : ℝ)) ∈ demandManifold (fun x : ℝ => 10 - x) ∧
      ((0 : ℝ), (0 : ℝ)) ∈ demandManifold (fun x : ℝ => 10 - x) := by
  rw [demandManifold_eq_image]
  · refine ⟨⟨4, ⟨by norm_num, by norm_num⟩, ?_⟩, ⟨10, ⟨by norm_num, by norm_num⟩, ?_⟩⟩ <;>
      simp only [demandElasticity, demandConvexity] <;>
      rw [deriv_deriv_linear, deriv_linear] <;>
      norm_num
  · intro x _ _
    rw [deriv_linear]
    exact differentiableAt_const _
  · intro x _ _
    rw [deriv_linear]
    norm_num

theorem linear_demandElasticity_eq :
    demandElasticity (fun x : ℝ => 10 - x) 4 = 3 / 2 ∧
      demandElasticity (fun x : ℝ => 10 - x) 4 = -priceElasticity (fun x : ℝ => 10 - x) (-1) 4 := by
  constructor
  · simp only [demandElasticity, deriv_linear]
    norm_num
  · rw [demandElasticity_eq_neg_priceElasticity, deriv_linear]

private theorem deriv_quadratic :
    deriv (fun x : ℝ => 2 - x - x ^ 2) = fun x => -1 - 2 * x := by
  funext x
  have h : HasDerivAt (fun x : ℝ => 2 - x - x ^ 2) (0 - 1 - (2 : ℕ) * x ^ 1) x :=
    (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).sub (hasDerivAt_pow 2 x))
  rw [h.deriv]
  ring

private theorem deriv_deriv_quadratic :
    deriv (deriv (fun x : ℝ => 2 - x - x ^ 2)) = fun _ => -2 := by
  rw [deriv_quadratic]
  funext x
  have h : HasDerivAt (fun x : ℝ => -1 - 2 * x) (0 - 2 * 1) x :=
    (hasDerivAt_const x (-1 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)
  rw [h.deriv]
  ring

theorem quadratic_at_zero :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (fun x : ℝ => 2 - x - x ^ 2) 0 ∧
      DifferentiableAt ℝ (fun x : ℝ => 2 - x - x ^ 2) 0 ∧
      DifferentiableAt ℝ (deriv (fun x : ℝ => 2 - x - x ^ 2)) 0 ∧
      demandElasticity (fun x : ℝ => 2 - x - x ^ 2) 0 = 0 ∧
      demandConvexity (fun x : ℝ => 2 - x - x ^ 2) 0 = 0 := by
  refine ⟨le_rfl, by norm_num, by fun_prop, ?_, by simp [demandElasticity],
    by simp [demandConvexity]⟩
  rw [deriv_quadratic]
  fun_prop

theorem quadratic_zero_not_mem_demandManifold :
    ((0 : ℝ), (0 : ℝ)) ∉ demandManifold (fun x : ℝ => 2 - x - x ^ 2) := by
  rintro ⟨x, hx, -, -, -, hxd, he⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hxd
  have hρ : demandConvexity (fun x : ℝ => 2 - x - x ^ 2) x = 0 := (Prod.ext_iff.mp he).2.symm
  rw [demandConvexity, deriv_deriv_quadratic, deriv_quadratic] at hρ
  have hden : (-1 - 2 * x : ℝ) ≠ 0 := by linarith
  rw [div_eq_zero_iff] at hρ
  rcases hρ with h | h
  · exact hx0 (by linarith)
  · exact hden h

end DomainsTest.Economics.MonopolisticCompetition.DemandManifold
