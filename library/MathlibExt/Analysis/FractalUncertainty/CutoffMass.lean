/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SquareMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The effect of a cutoff on square mass

A uniform lower bound on the mass on a set of holes gives a strict contraction of total
mass. The cutoff retains a larger fraction of the mass on the target set.
-/

open MeasureTheory Set Filter

namespace FractalUncertainty

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

/-- Restricting an `L²` representative to any set cannot increase its square mass. -/
public lemma mass_indicator_le (hf : MemLp f 2 μ) (U : Set X) :
    mass μ (U.indicator f) ≤ mass μ f := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hf.norm.integrable_sq ?_
  exact Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _)
    (norm_indicator_le_norm_self f x) 2

/-- Suppose `κ ≤ 1`, `U,W` are measurable, `f,g ∈ L²`, and `g = m f` with `‖m‖ ≤ 1`.
If `‖m‖ ≥ 1-κ/8` on `U`, `‖m‖ ≤ κ/8` on `W` and `W` carries at least a fraction `κ` of
the mass of `f`, then `g` retains at least `1-κ/4` of the mass on `U` and at most `1-κ/2`
of the total mass. -/
public lemma cutoff_mass {U W : Set X} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {κ : ℝ} (hk' : κ ≤ 1)
    (hl : κ * mass μ f ≤ mass μ (W.indicator f)) {m : X → ℂ} (he : ∀ x, g x = m x * f x)
    (hb : ∀ x, ‖m x‖ ≤ 1) (hu : ∀ x ∈ U, 1 - κ / 8 ≤ ‖m x‖) (hw : ∀ x ∈ W, ‖m x‖ ≤ κ / 8) :
    (1 - κ / 4) * mass μ (U.indicator f) ≤ mass μ (U.indicator g) ∧
    mass μ g ≤ (1 - κ / 2) * mass μ f := by
  constructor
  · unfold mass
    rw [← integral_const_mul]
    refine integral_mono ((hf.indicator hU.nullMeasurableSet).norm.integrable_sq.const_mul _)
      (hg.indicator hU.nullMeasurableSet).norm.integrable_sq ?_
    intro x
    by_cases hx : x ∈ U
    · simp only [indicator_of_mem hx, he, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact le_trans (by nlinarith [sq_nonneg κ])
        (pow_le_pow_left₀ (by linarith) (hu x hx) 2)
    simp [hx]
  have h : mass μ g + (1 / 2) * mass μ (W.indicator f) ≤ mass μ f := by
    unfold mass
    have hi := (hf.indicator hW.nullMeasurableSet).norm.integrable_sq
    rw [← integral_const_mul, ← integral_add hg.norm.integrable_sq (hi.const_mul _)]
    refine integral_mono (hg.norm.integrable_sq.add (hi.const_mul _)) hf.norm.integrable_sq ?_
    intro x
    change ‖g x‖ ^ 2 + 1 / 2 * ‖W.indicator f x‖ ^ 2 ≤ ‖f x‖ ^ 2
    rw [he, norm_mul, mul_pow]
    by_cases hx : x ∈ W
    · rw [indicator_of_mem hx, ← add_mul]
      have hc : ‖m x‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [hw x hx]) 2
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    rw [indicator_of_notMem hx, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hb x))
  linarith

end FractalUncertainty
