/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.HomogeneousGraphPolarFactorization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Tests for the angular form of a homogeneous complex graph

* The theorem applies to the identity map.
* In dimension `1` let `η x = x ^ 2`, which is smooth but not homogeneous of degree one. At `θ = 1`
  the derivative of `Φ` in the direction of `t` is `2 * t + i`, which depends on `t`, while the
  statement would give a value that does not. So the homogeneity cannot be dropped.
-/

open MeasureTheory

namespace WantedExt.Combinatorics

example (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let Φ : ℝ × E → Fin (n + 1) → ℂ := fun p i =>
      ((p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : Metric.sphere (0 : E) 1 → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : Metric.sphere (0 : E) 1) (s : Fin (n + 1) → ℝ)
        (v : Fin (n + 1) → E), (∀ j, inner ℝ θ.val (v j) = 0) →
          (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
            (t : ℂ) ^ n * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ) :=
  homogeneousGraph_polarFactorization n (fun x => x) contDiff_id.contDiffOn fun _ _ _ _ => rfl

/-- The map `Φ` for `η x = x ^ 2` in dimension `1`. -/
private noncomputable def Φ : ℝ × EuclideanSpace ℝ (Fin 1) → Fin 1 → ℂ := fun p _ =>
  (((p.1 * p.2 0) ^ 2 : ℝ) : ℂ) + Complex.I * ((p.1 * p.2 0 : ℝ) : ℂ)

private theorem fderiv_Φ (t : ℝ) :
    fderiv ℝ Φ (t, EuclideanSpace.single 0 1) (1, 0) 0 = 2 * t + Complex.I := by
  have h₀ : DifferentiableAt ℝ Φ (t, EuclideanSpace.single 0 1) := by
    refine differentiableAt_pi.2 fun _ => ?_
    have h : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 1) => p.1 * p.2 0)
        (t, EuclideanSpace.single 0 1) :=
      differentiableAt_fst.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt.comp _ differentiableAt_snd)
    exact (Complex.ofRealCLM.differentiableAt.comp _ (h.pow 2)).add
      ((Complex.ofRealCLM.differentiableAt.comp _ h).const_mul Complex.I)
  have h₁ : HasDerivAt (fun u : ℝ => (u, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))))
      (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  have h₂ := hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt t h₀.hasFDerivAt h₁) 0
  have h₃ : HasDerivAt (fun u : ℝ => ((u ^ 2 : ℝ) : ℂ) + Complex.I * (u : ℂ))
      (2 * t + Complex.I) t := by
    have h₄ := ((hasDerivAt_pow 2 t).ofReal_comp).fun_add
      ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)
    simpa using h₄
  refine h₂.unique (h₃.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_))
  simp [Φ]

example : ¬ ∃ a : ℂ, ∀ t : ℝ, 0 < t →
    fderiv ℝ Φ (t, EuclideanSpace.single 0 1) (1, 0) 0 = (t : ℂ) ^ 0 * a * 1 := by
  rintro ⟨a, h⟩
  have h₁ := h 1 one_pos
  have h₂ := h 2 two_pos
  rw [fderiv_Φ] at h₁ h₂
  have h₃ : (2 : ℂ) = 0 := by
    push_cast at h₁ h₂
    linear_combination h₂ - h₁
  exact two_ne_zero h₃

end WantedExt.Combinatorics
