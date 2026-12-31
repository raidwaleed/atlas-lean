/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.EfficientInfluenceFunction

/-!
# Test for the efficient influence function

For a constant functional, `0` is an influence function, so the efficient influence function is `0`:
every influence function of a constant functional is orthogonal to the tangent space.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.EfficientInfluenceFunction

open MeasureTheory
open WantedExt.Economics.EfficientInfluenceFunctionWanted
open WantedExt.Economics.ParametricSubmodelsWanted

example (𝓧 : Type*) [MeasurableSpace 𝓧] (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model) (r : ℝ)
    (φ : meanZeroL2 𝓧 P₀.1)
    (hφ : ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1),
      (semiparametricDifferentialStructure 𝓧 model P₀).regular γ s →
        HasDerivAt (fun _ : ℝ => r) (inner ℝ φ s) 0) :
    φ ∈ (semiparametricDifferentialStructure 𝓧 model P₀).tangentSpaceᗮ := by
  have h₀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1) :
      HasDerivAt (fun _ : ℝ => r) (inner ℝ (0 : meanZeroL2 𝓧 P₀.1) s) 0 := by
    rw [inner_zero_left]
    exact hasDerivAt_const _ _
  obtain ⟨ψeff, ⟨-, -, huniq⟩, h⟩ :=
    exists_efficientInfluenceFunction_eq_orthogonalProjection 𝓧 model P₀ (fun _ => r)
      ⟨0, fun γ s _ => h₀ γ s⟩
  have h₁ := (h φ hφ).2.1
  rwa [← huniq 0 (Submodule.zero_mem _) fun γ s _ => h₀ γ s, sub_zero] at h₁

end MathlibExtTest.Probability.Statistics.EfficientInfluenceFunction
