/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExpFastAlmostSure
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Exponentially fast almost sure decay: examples

Under a point mass, the geometric sequence $(1/4)^t$ indexed by $\{0, 1, \ldots\}$ decays
exponentially fast with $\gamma = 2$, the constant sequence of norm one does not decay for any
$\gamma > 1$, and the zero family indexed by $\mathbb Z$ decays. -/

namespace MathlibExtTest.Probability.ExpFastAlmostSure

open MeasureTheory Filter Topology MathlibExt.Probability

example : TendstoZeroExpFastAE (Measure.dirac ()) (fun (t : ℕ) (_ : Unit) ↦ (4⁻¹ : ℝ) ^ t)
    (fun _ ↦ measurable_const) := by
  refine ⟨2, by norm_num, Eventually.of_forall fun _ ↦ ?_⟩
  have h : (fun t : ℕ ↦ (2 : ℝ) ^ t * ‖(4⁻¹ : ℝ) ^ t‖) = fun t ↦ (2⁻¹ : ℝ) ^ t := by
    funext t
    rw [norm_pow, Real.norm_of_nonneg (by norm_num), ← mul_pow]
    norm_num
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

example : ¬ TendstoZeroExpFastAE (Measure.dirac ()) (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ))
    (fun _ ↦ measurable_const) := by
  rintro ⟨γ, hγ, h⟩
  rw [ae_dirac_eq, eventually_pure] at h
  simp only [norm_one, mul_one] at h
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt hγ) 0 h

example : TendstoZeroExpFastAE (Measure.dirac ()) (fun (_ : ℤ) (_ : Unit) ↦ (0 : ℝ))
    (fun _ ↦ measurable_const) :=
  ⟨2, by norm_num, Eventually.of_forall fun _ ↦ by simp⟩

end MathlibExtTest.Probability.ExpFastAlmostSure
