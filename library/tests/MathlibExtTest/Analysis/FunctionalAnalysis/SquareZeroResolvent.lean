/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.InnerProductSpace.Dual
import MathlibExt.Analysis.FunctionalAnalysis.SquareZeroResolvent

/-!
# Tests for a rank-one square-zero shift
-/

open InnerProductSpace SquareZeroResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- For the unit Jordan block, the inverse of T - I takes f to -f - e.
example {e f : H} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℂ e f = 0) :
    invShift (rankOne ℂ e f) 1 f = -f - e := by
  have hr : Module.finrank ℂ (LinearMap.range (rankOne ℂ e f).toLinearMap) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp (rank_rankOne (𝕜 := ℂ)
      (norm_ne_zero_iff.mp (he ▸ one_ne_zero)) (norm_ne_zero_iff.mp (hf ▸ one_ne_zero)))
  have hT : (rankOne ℂ e f) ^ 2 = 0 := by
    ext x
    rw [sq, mul_apply_eq_comp, rankOne_apply, rankOne_apply, inner_smul_right,
      inner_eq_zero_symm.mp hef, mul_zero, zero_smul, zero_apply]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := exists_resolvent_block _ hr hT
  rw [(h 1 one_ne_zero).1, sub_apply, smul_apply, smul_apply, rankOne_apply,
    inner_self_eq_one_of_norm_eq_one hf]
  simp

-- The boundary belongs to the closed disk, with equality in the norm test.
example (T : H →L[ℂ] H) (hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1)
    (hT : T ^ 2 = 0) (z : ℂ) (hz : ‖z‖ = Real.sqrt (‖T‖ + 1)) :
    z ∉ spectrum ℂ T ∧ ‖invShift T z‖ = 1 := by
  obtain ⟨_, hσ, _, hdisk, _⟩ := pseudospectrum_eq_closedBall T hr hT
  have hz' : 0 < ‖z‖ := by rw [hz]; positivity
  refine ⟨by simpa [hσ] using norm_pos_iff.mp hz', ?_⟩
  simpa using (hdisk 1 zero_lt_one).2 z (by simpa using hz)

-- On the positive side the relative radius tends to one.
open scoped Topology in
example (T : H →L[ℂ] H) (hr : Module.finrank ℂ (LinearMap.range T.toLinearMap) = 1)
    (hT : T ^ 2 = 0) :
    Filter.Tendsto (fun ε => Real.sqrt (ε * (‖T‖ + ε)) / Real.sqrt (‖T‖ * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  obtain ⟨ha, _, _, _, h⟩ := pseudospectrum_eq_closedBall T hr hT
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp h
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  exact (Real.sqrt_pos.mpr (mul_pos ha hε')).ne'
