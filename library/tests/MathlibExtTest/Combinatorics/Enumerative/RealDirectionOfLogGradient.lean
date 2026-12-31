/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RealDirectionOfLogGradient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the real direction of the logarithmic gradient

The polynomial is `X₀ + X₁ - 1` in two variables, whose gradient is `(1, 1)`, and the point is its
zero `w = (i, 1 - i)`.

* The products of the coordinates of `w` with those of the gradient are `i` and `1 - i`, and there
  are no complex number `γ` and real numbers `v₀`, `v₁` with `i = γ v₀` and `1 - i = γ v₁`. So the
  hypothesis that the real span is a proper subspace cannot be dropped.
* By the theorem the tangent space at `w` and the vectors `(i t₀ w₀, i t₁ w₁)` with real `t₀`, `t₁`
  span the whole space over the real numbers.
-/

namespace MvPolynomial

/-- The polynomial `X₀ + X₁ - 1`. -/
private noncomputable def line : MvPolynomial (Fin 2) ℝ := X 0 + X 1 - C 1

/-- The point `(i, 1 - i)`. -/
private def point : Fin 2 → ℂ := ![Complex.I, 1 - Complex.I]

private theorem gradient (j : Fin 2) :
    eval point (pderiv j (line.map (algebraMap ℝ ℂ))) = 1 := by
  fin_cases j <;> simp [line, pderiv_X]

private theorem no_real_direction : ¬ ∃ γ : ℂ, ∃ v : Fin 2 → ℝ, ∀ j, point j * 1 = γ * (v j : ℂ) := by
  rintro ⟨γ, v, h⟩
  have h₀ : Complex.I = γ * v 0 := by simpa [point] using h 0
  have h₁ : 1 - Complex.I = γ * v 1 := by simpa [point] using h 1
  have h₂ : Complex.I * v 1 = (1 - Complex.I) * v 0 := by linear_combination v 1 * h₀ - v 0 * h₁
  have hr := congrArg Complex.re h₂
  have hi := congrArg Complex.im h₂
  simp at hr hi
  rw [← hr] at h₀
  simp at h₀

example : ¬ ∃ γ : ℂ, ∃ v : Fin 2 → ℝ, ∀ j,
    point j * eval point (pderiv j (line.map (algebraMap ℝ ℂ))) = γ * (v j : ℂ) := by
  simpa only [gradient] using no_real_direction

example : Submodule.span ℝ ((tangentSpacePoly (line.map (algebraMap ℝ ℂ)) point : Set (Fin 2 → ℂ)) ∪
    Set.range fun (t : Fin 2 → ℝ) (j : Fin 2) => Complex.I * (t j : ℂ) * point j) = ⊤ := by
  by_contra h
  obtain ⟨γ, -, v, hv⟩ := exists_real_direction_of_log_gradient 2 (by decide) line point
    (fun j => by
      fin_cases j
      · simp [point]
      · intro h
        have := congrArg Complex.re h
        simp [point] at this)
    (by simp [line, point]) (fun h => by simpa [gradient] using congrFun h 0) h
  simp only [gradient] at hv
  exact no_real_direction ⟨γ, v, hv⟩

end MvPolynomial
