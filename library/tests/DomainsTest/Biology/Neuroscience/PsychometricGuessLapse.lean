/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.PsychometricGuessLapse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Tests of the psychometric function with guess and lapse rates

The page's example (2AFC, `γ = 1/2`, `λ = 0.02`, `F(α) = 1/2`: `ψ(α) = 0.74`), the two asymptotes,
the threshold of the identity sigmoid, and the slope of `ψ` as `(1 - γ - λ)` times that of `F`.
-/

open Filter Topology
open Domains.Biology.Neuroscience.PsychometricGuessLapse

namespace DomainsTest.Biology.Neuroscience.PsychometricGuessLapse

/-- The page's example: at the threshold `F(α) = 1/2`, `ψ(α) = 1/2 + 0.48 · 1/2 = 0.74`. -/
example (F : ℝ → ℝ) (α : ℝ) (hF : F α = 1 / 2) :
    psychometric F (1 / 2) (1 / 50) α = 37 / 50 := by
  simp only [psychometric, hF]
  norm_num

/-- Upper asymptote `1 - λ` when `F → 1`. -/
example (F : ℝ → ℝ) (γ lapse : ℝ) (hF : Tendsto F atTop (𝓝 1)) :
    Tendsto (psychometric F γ lapse) atTop (𝓝 (1 - lapse)) := by
  have h := (hF.const_mul (1 - γ - lapse)).const_add γ
  have e : (1 - lapse) = γ + (1 - γ - lapse) * 1 := by ring
  rw [e]
  exact h

/-- Lower asymptote `γ` when `F → 0`. -/
example (F : ℝ → ℝ) (γ lapse : ℝ) (hF : Tendsto F atBot (𝓝 0)) :
    Tendsto (psychometric F γ lapse) atBot (𝓝 γ) := by
  have h := (hF.const_mul (1 - γ - lapse)).const_add γ
  show Tendsto (fun x => γ + (1 - γ - lapse) * F x) atBot (𝓝 γ)
  simpa using h

/-- The threshold of the identity sigmoid at level `p` is `p`. -/
example (p : ℝ) : threshold id p = p := by
  show sInf (Set.Ici p) = p
  exact csInf_Ici

/-- The slope of `ψ` is `(1 - γ - λ)` times the slope of `F`. -/
example (F : ℝ → ℝ) (γ lapse x a : ℝ) (hF : HasDerivAt F a x) :
    HasDerivAt (psychometric F γ lapse) ((1 - γ - lapse) * a) x := by
  exact (hF.const_mul (1 - γ - lapse)).const_add γ

end DomainsTest.Biology.Neuroscience.PsychometricGuessLapse
