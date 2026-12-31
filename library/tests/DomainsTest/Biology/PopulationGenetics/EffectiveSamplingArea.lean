/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.EffectiveSamplingArea

/-!
# Tests for the effective sampling area

* On the open unit disc, `effectiveSamplingArea_mem_Icc` applies to every `p` that is measurable
  on the disc with values in `[0, 1]` there.
* For every set `S`, the constant function `1` gives `volume.real S`.
* On the open unit disc, the constant function `2` gives more than the area of the disc.

The open unit disc `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)` serves as a measurable survey
region with finite positive area.
-/

open MeasureTheory Domains.Biology.PopulationGenetics

/-- The open unit disc has positive area. -/
private theorem volume_ball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Metric.measure_ball_pos _ _ one_pos

/-- The area of the open unit disc, as a real number, is positive. -/
private theorem volume_real_ball_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ENNReal.toReal_pos volume_ball_pos.ne' measure_ball_lt_top.ne

/-- On the open unit disc, for every `θ` and every `p` such that `x ↦ p x θ` is measurable on the
disc with values in `[0, 1]` there, the effective sampling area lies between `0` and the area of
the disc. -/
example {Θ : Type*} (p : EuclideanSpace ℝ (Fin 2) → Θ → ℝ) (θ : Θ)
    (hp_meas : Measurable fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => p x θ)
    (hp : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, p x θ ∈ Set.Icc 0 1) :
    effectiveSamplingArea (Metric.ball 0 1) p θ ∈
      Set.Icc 0 (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  effectiveSamplingArea_mem_Icc Metric.isOpen_ball.measurableSet measure_ball_lt_top
    volume_ball_pos hp_meas hp

/-- For every set `S` and every `θ`, perfect detection, `p x θ = 1` everywhere, gives an effective
sampling area equal to `volume.real S`. For measurable `S` of finite positive area this attains the
upper bound of `effectiveSamplingArea_mem_Icc`; when `S` has infinite area, both sides are `0` by
Lean's conventions. -/
example {Θ : Type*} (S : Set (EuclideanSpace ℝ (Fin 2))) (θ : Θ) :
    effectiveSamplingArea S (fun _ _ => (1 : ℝ)) θ = volume.real S := by
  simp [effectiveSamplingArea]

/-- For every `θ`, the hypothesis `p x θ ≤ 1` cannot be dropped: on the open unit disc the constant
function `2`, which is measurable and nonnegative, gives an effective sampling area larger than
the area of the disc. -/
example {Θ : Type*} (θ : Θ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) <
      effectiveSamplingArea (Metric.ball 0 1) (fun _ (_ : Θ) => (2 : ℝ)) θ := by
  have h := volume_real_ball_pos
  simp only [effectiveSamplingArea, setIntegral_const, smul_eq_mul]
  linarith
