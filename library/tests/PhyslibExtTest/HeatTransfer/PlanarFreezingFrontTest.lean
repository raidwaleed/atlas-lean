/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.LeftRightNhds
import PhyslibExt.HeatTransfer.PlanarFreezingFront

/-!
# Planar freezing front checks

Concrete consumers of `PhyslibExt.HeatTransfer.PlanarFreezingFront`: a value of the linear
liquidus, a linear concentration profile behind the front $h(t) = t$ whose liquid and gradient
traces exist and satisfy the solute rejection condition, a uniform profile that violates it, and
a front temperature on the liquidus.

## i. Overview

These are elaboration and non-vacuity checks, not new results.
-/

namespace PhyslibExtTest.HeatTransfer.PlanarFreezingFront

open PhyslibExt.HeatTransfer.PlanarFreezingFront Filter Set
open scoped Topology

/-- The liquid trace of a constant profile is that constant. -/
private lemma tendsto_const_trace (a c : ℝ) :
    Tendsto (fun _ : ℝ => c) (𝓝[>] a) (𝓝 c) :=
  tendsto_const_nhds

-- With slope `Γ = 2` and eutectic concentration `5`, the liquidus temperature at concentration `3`
-- is `-6`.
example : linearLiquidus 2 5 3 (by norm_num) ⟨by norm_num, by norm_num⟩ = -6 := by
  norm_num [linearLiquidus]

/-- The profile `C(z, t) = 2 - z` has liquid trace `1` behind the front `h(1) = 1`. -/
private lemma tendsto_two_sub :
    Tendsto (fun z : ℝ => 2 - z) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
  have h : Tendsto (fun z : ℝ => 2 - z) (𝓝 1) (𝓝 (2 - 1)) :=
    (continuous_const.sub continuous_id).tendsto 1
  norm_num at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The profile `C(z, t) = 2 - z` has gradient `-1` everywhere. -/
private lemma deriv_two_sub : (fun z => deriv (fun z' : ℝ => 2 - z') z) = fun _ => -1 := by
  funext z
  simp

-- The profile `C(z, t) = 2 - z` behind the front `h(t) = t`: at `t = 1` the liquid trace is `1`
-- and the gradient trace is `-1`, so with `D = 1` the condition `-1 * (-1) = 1 * 1` holds.
example : SoluteRejectionCondition 1 2 (fun t => t) (fun z _ => 2 - z) 1 one_pos rfl one_pos
    one_pos (by simp) ⟨1, ⟨zero_le_one, one_le_two⟩, tendsto_two_sub⟩
    (Eventually.of_forall fun _ => (differentiableAt_const _).sub differentiableAt_id)
    ⟨-1, by rw [deriv_two_sub]; exact tendsto_const_nhds⟩ := by
  have hG : limUnder (𝓝[>] (1 : ℝ)) (fun z => deriv (fun z' : ℝ => 2 - z') z) = -1 := by
    rw [deriv_two_sub]
    exact tendsto_const_nhds.limUnder_eq
  simp only [SoluteRejectionCondition, hG, tendsto_two_sub.limUnder_eq, deriv_id'']
  norm_num

-- A uniform profile `C = 1` behind a moving front `h(t) = t` has gradient trace `0`, so it rejects
-- no solute and violates the condition, which would need `0 = 1`.
example (D C_E t : ℝ) (hD : 0 < D) (h0 : (fun t : ℝ => t) 0 = 0) (ht : 0 < t)
    (hh : 0 < (fun t : ℝ => t) t)
    (hh' : 0 < deriv (fun t : ℝ => t) t)
    (hC : ∃ c ∈ Icc 0 C_E, Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] t) (𝓝 c))
    (hCd : ∀ᶠ z in 𝓝[>] t, DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) z)
    (hG : ∃ g, Tendsto (fun z => deriv (fun _ : ℝ => (1 : ℝ)) z) (𝓝[>] t) (𝓝 g)) :
    ¬ SoluteRejectionCondition D C_E (fun t => t) (fun _ _ => 1) t hD h0 ht hh hh' hC hCd hG := by
  simp [SoluteRejectionCondition, tendsto_const_nhds.limUnder_eq]

-- A uniform profile `C = 1` with the front at temperature `-2` lies on the liquidus of slope `2`.
example (C_E t : ℝ) (hC_E : 1 ≤ C_E) (h : ℝ → ℝ) (h0 : h 0 = 0) (ht : 0 < t) (hh : 0 < h t)
    (hh' : 0 < deriv h t) :
    FrontTemperatureCondition 2 C_E h (fun _ _ => 1) (fun _ _ => -2) t two_pos h0 ht hh hh'
      continuousAt_const ⟨1, ⟨zero_le_one, hC_E⟩, tendsto_const_trace (h t) 1⟩
      (Eventually.of_forall fun _ => differentiableAt_const _) ⟨0, by simp⟩ := by
  simp [FrontTemperatureCondition, linearLiquidus, tendsto_const_nhds.limUnder_eq]

end PhyslibExtTest.HeatTransfer.PlanarFreezingFront
