/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistepAbsoluteStability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Recurrence, singular-step, interval, openness and decay tests for multistep absolute
stability. -/

namespace MathlibExt.Analysis.Numerical

open Polynomial LinearMultistepData

-- The test-equation equivalence composes with the update without rewriting coefficients.
section

variable {k : ℕ} {hk : 0 < k} {α β : Fin (k + 1) → ℝ} {hα : α (Fin.last k) ≠ 0}
  {h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0}

local notation "M" => linearMultistepMethod k hk α β hα h₀

example (h : ℝ) (lam : ℂ) (y : ℕ → ℂ) (n : ℕ)
    (hdeg : ((M).stabilityPoly (h * lam)).degree = k) :
    (∑ j, (α j : ℂ) * y (n + j.val)) = h * ∑ j, (β j : ℂ) * (lam * y (n + j.val)) ↔
      y (n + k) = -(∑ j : Fin k, ((M).stabilityPoly (h * lam)).coeff j * y (n + j.val)) /
        ((M).stabilityPoly (h * lam)).coeff k :=
  (testEquation_iff (hk := hk) (hα := hα) (h₀ := h₀) h lam y n).trans
    ((M).testEquation_update_iff _ y n hdeg)

end

-- At the parameter one implicit Euler cannot determine the newest sample.
example : (implicitEuler.stabilityPoly 1).degree ≠ (1 : ℕ) := fun h =>
  (degree_stabilityPoly_eq_iff (k := 1) 1).mp h (by norm_num [Fin.last])

-- An open interval strictly inside the real stability interval qualifies; it need not be maximal.
example : explicitEuler.IsExtendedIntervalOfAbsoluteStability ((-1 : ℝ) : EReal) 0 := by
  refine ⟨by exact_mod_cast (by norm_num : (-1 : ℝ) < 0), ?_⟩
  intro x ha hb
  have hx₁ : (-1 : ℝ) < x := by exact_mod_cast ha
  have hx₂ : x < 0 := by exact_mod_cast hb
  rw [absoluteStabilityRegion_explicitEuler]
  simp only [Set.mem_ofPred_eq]
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

-- Implicit Euler is stable along the whole negative real half-line.
example : implicitEuler.IsExtendedIntervalOfAbsoluteStability ⊥ 0 := by
  refine ⟨EReal.bot_lt_coe 0, fun x _ hx ↦ ?_⟩
  have hx₀ : x < 0 := by exact_mod_cast hx
  exact isAStable_implicitEuler (by simpa using hx₀)

open Filter Topology in
example (h : ℝ) (lam : ℂ) :
    (h : ℂ) * lam ∈ explicitEuler.absoluteStabilityRegion ↔
      ∀ y₀ : ℂ, Tendsto (fun n : ℕ ↦ (1 + (h : ℂ) * lam) ^ n * y₀) atTop (𝓝 0) :=
  explicitEuler_mem_iff_decay h lam

-- The general statements apply to explicit Euler, whose polynomials are z - 1 and 1.
private theorem explicitEuler_rho : explicitEuler.rho = X - 1 := by
  ext j
  rcases j with _ | _ | j <;>
    norm_num [explicitEuler, coeff_rho, coeff_sub, coeff_X, coeff_one]

private theorem explicitEuler_sigma : explicitEuler.sigma = 1 := by
  ext j
  rcases j with _ | _ | j <;> norm_num [explicitEuler, coeff_sigma, coeff_one]

example (w : ℂ) : explicitEuler.stabilityPoly w = X - C (1 + w) :=
  stabilityPoly_of_explicitEuler explicitEuler_rho explicitEuler_sigma w

example : explicitEuler.absoluteStabilityRegion = {w : ℂ | ‖1 + w‖ < 1} :=
  absoluteStabilityRegion_of_explicitEuler explicitEuler_rho explicitEuler_sigma

open Filter Topology in
example (h : ℝ) (lam : ℂ) :
    (h : ℂ) * lam ∈ explicitEuler.absoluteStabilityRegion ↔
      ∀ y₀ : ℂ, Tendsto (fun n : ℕ ↦ (1 + (h : ℂ) * lam) ^ n * y₀) atTop (𝓝 0) :=
  explicitEuler_mem_iff_decay_of_coeffs explicitEuler_rho explicitEuler_sigma h lam

private theorem twoStep_last : (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by
  norm_num [Fin.last]

private theorem twoStep_first : (![1, 0, 1] : Fin 3 → ℝ) 0 ≠ 0 := by norm_num

private noncomputable def twoStep : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![1, 0, 1] ![1, 0, 0] twoStep_last (Or.inl twoStep_first)

-- At w = 1 the recurrence is yₙ₊₂ = 0: the root zero is allowed with multiplicity two.
-- At w = 2 the same method has a root at one, which is excluded.
private theorem twoStep_poly (w : ℂ) : twoStep.stabilityPoly w = X ^ 2 + C (1 - w) := by
  ext j
  rw [coeff_stabilityPoly, twoStep, coeff_rho, coeff_sigma, coeff_add, coeff_X_pow, coeff_C]
  rcases j with _ | _ | _ | j <;> norm_num

private theorem twoStep_mem : (1 : ℂ) ∈ twoStep.absoluteStabilityRegion := by
  simp [IsAbsolutelyStable, twoStep_poly, IsRoot]

example : (2 : ℂ) ∉ twoStep.absoluteStabilityRegion := by
  intro h
  have hb := (mem_absoluteStabilityRegion.mp h).2 1 (by norm_num [twoStep_poly, IsRoot])
  norm_num at hb

-- Openness gives stability at every parameter near a stable one.
open Topology in
example : ∀ᶠ w in 𝓝 (1 : ℂ), twoStep.IsAbsolutelyStable w :=
  isOpen_absoluteStabilityRegion.mem_nhds twoStep_mem

end MathlibExt.Analysis.Numerical
