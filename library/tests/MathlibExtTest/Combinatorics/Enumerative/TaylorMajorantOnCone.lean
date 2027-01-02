/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TaylorMajorantOnCone

/-!
# Tests for the Taylor majorant on a cone

Both tests are in one variable with `A = 1`, of degree `0`, and with the whole space as the cone.

* For `R x = x 0` the theorem gives `|x 0| ≤ 1 / 2` for all sufficiently small nonzero `x`.
* For `R = -1` the constant Taylor coefficient is nonzero, and the test disproves nonvanishing of
  `A + R` on any punctured neighborhood of zero. So the hypothesis that the Taylor coefficients vanish
  up to the degree of `A` cannot be dropped.
-/

namespace MathlibExt.SeveralComplexVariables

example : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 1 → ℂ, ‖x‖ < ε → 0 < ‖x‖ → ‖x 0‖ ≤ 1 / 2 := by
  obtain ⟨ε, hε, h⟩ := exists_taylor_majorant_le_half_on_cone le_rfl (1 : MvPolynomial (Fin 1) ℂ)
    one_ne_zero (MvPolynomial.isHomogeneous_one _ _) Set.univ isClosed_univ
    (fun _ _ _ _ => Set.mem_univ _) (fun x _ _ => by simp) (fun x => x 0)
    (Filter.Eventually.of_forall fun x => differentiableAt_apply 0 x) (fun m hm => by
      rw [(Finsupp.degree_eq_zero_iff m).1 (Nat.le_zero.1 hm), taylorCoeff_zero]
      rfl)
  refine ⟨ε, hε, fun x hx hx₀ => ?_⟩
  simpa using ((h x hx).2.2 (Set.mem_univ x) hx₀).2.1

example : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin 1 → ℂ, ‖x‖ < ε → 0 < ‖x‖ →
    MvPolynomial.eval x (1 : MvPolynomial (Fin 1) ℂ) + (fun _ => -1 : (Fin 1 → ℂ) → ℂ) x ≠ 0 := by
  rintro ⟨ε, hε, h⟩
  refine h (fun _ => ((ε / 2 : ℝ) : ℂ)) ?_ ?_ (by simp)
  · rw [pi_norm_const, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hε
  · rw [pi_norm_const, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_pos hε

end MathlibExt.SeveralComplexVariables
