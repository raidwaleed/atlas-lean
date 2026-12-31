/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.StemCellInvasionSpeed
import Domains.Biology.CancerGenomics.StemCellInvasionSpeed.Crossing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

open Set Filter Topology
open Domains.Biology.CancerGenomics.StemCellSlowManifold
open Domains.Biology.CancerGenomics.StemCellInvasionSpeed
open WantedExt.Biology.CancerGenomics.StemCellInvasionSpeedWanted

-- At the transition α = 1, the linear volume limitation is smooth on the closed interval
-- even though the slow manifold has a vertical tangent at zero.
private theorem linear_smooth : ContDiffOn ℝ 1 VolumeLimitation.linear (Icc 0 1) := by
  refine (show ContDiff ℝ 1 (fun x : ℝ => 1 - x) by fun_prop).contDiffOn.congr ?_
  intro x hx
  exact max_eq_left (sub_nonneg.mpr hx.2)

example (c : ℝ) : (∃ φ, IsTravellingFront VolumeLimitation.linear 1 1 c φ) ↔ 2 ≤ c := by
  simpa [invasionSpeed] using
    (invasion_converges_to_minimal_front _ linear_smooth zero_lt_one zero_lt_one).1 c

-- The recentering is common to all spatial points and all tolerances.
example {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h₀ : IsInvasionData u₀)
    (hu : IsReducedSolution VolumeLimitation.linear 1 1 u₀ u) :
    ∃ φ, IsTravellingFront VolumeLimitation.linear 1 1 2 φ ∧ ∃ m : ℝ → ℝ,
      Tendsto (fun t => m t / t) atTop (𝓝 2) ∧
      ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |u (x + m t) t - φ x| < ε := by
  simpa [invasionSpeed] using
    (invasion_converges_to_minimal_front _ linear_smooth zero_lt_one zero_lt_one).2 u₀ u h₀ hu

-- With death rate `1/4` the slow manifold starts at `(0, 3/4)`; `(0, 0)` is the excluded state.
example : slowManifoldGraph VolumeLimitation.linear (1 / 4) 0 = 3 / 4 := by
  obtain ⟨-, -, -, ⟨h, -⟩, -⟩ := invasion_paradox VolumeLimitation.linear
    (α := 1 / 4) (d := 1) (by norm_num) one_pos
  obtain ⟨hv, hF⟩ := h (by norm_num)
  have hF' : max (1 - slowManifoldGraph VolumeLimitation.linear (1 / 4) 0) 0 = 1 / 4 := hF
  rw [max_eq_left (sub_nonneg.2 hv.2.le)] at hF'
  linarith

-- At death rate `1/4` and motility `1` fronts exist exactly from speed `1`, half the speed `2` at
-- death rate `1`.
example : (∃ φ, IsTravellingFront VolumeLimitation.linear (1 / 4) 1 1 φ) ∧
    ¬ ∃ φ, IsTravellingFront VolumeLimitation.linear 1 1 1 φ := by
  obtain ⟨-, -, -, -, -, -, ⟨hs, -⟩, hf, -⟩ := invasion_paradox VolumeLimitation.linear
    (α := 1 / 4) (d := 1) (by norm_num) one_pos
  obtain ⟨-, -, -, -, -, -, ⟨-, hs'⟩, hf', -⟩ := invasion_paradox VolumeLimitation.linear
    (α := 1) (d := 1) one_pos one_pos
  have h : √(1 * (1 / 4) : ℝ) = 1 / 2 := by
    rw [show (1 * (1 / 4) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hf, hf', hs (by norm_num), hs' le_rfl, h, Real.sqrt_one]
  norm_num

-- The initial data need not be assumed continuous or bounded: a solution's trace is continuous.
example {F : VolumeLimitation} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (ha : Antitone u₀)
    (hb : Tendsto u₀ atBot (𝓝 1)) (hx : ∃ a, ∀ x, a < x → u₀ x = 0)
    (hu : IsReducedSolution F 3 1 u₀ u) : ∃ φ, IsTravellingFront F 3 1 2 φ ∧ ∃ m : ℝ → ℝ,
      Tendsto (fun t => m t / t) atTop (𝓝 2) ∧
      ∀ ε > 0, ∀ᶠ t in atTop, ∀ x, |u (x + m t) t - φ x| < ε := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hs⟩, -, hc, -⟩ := invasion_paradox F (α := 3) (d := 1)
    (by norm_num) one_pos
  simpa [hs (by norm_num)] using hc u₀ u ha hb hx hu

-- A translating half-line needs only the finite boundary, also with the signs reversed.
example {a c s l d L : ℝ} {w : ℝ → ℝ → ℝ}
    (h : LinearOn (movingStrip a c s (Ici l)) d L w) (hd : 0 < d) (hL : 0 ≤ L)
    (h₀ : OrderedAt (movingStrip a c s (Ici l)) (fun x t => -w x t) a)
    (hl : ∀ x t, a < t → x - (s + c * t) = l → 0 ≤ w x t) (t : ℝ) :
    OrderedAt (movingStrip a c s (Ici l)) (fun x t => -w x t) t := by
  refine h.neg.moving hd hL isClosed_Ici ordConnected_Ici h₀ ?_ ?_ t
  · intro x u hu hx
    exact neg_nonpos.mpr (hl _ _ hu (hx.unique isLeast_Ici))
  · intro y u _ hy
    obtain ⟨z, hz⟩ := exists_gt (y - (s + c * u))
    exact (hz.not_ge (hy.2 (show z ∈ Ici l from (show l ≤ _ from hy.1).trans hz.le))).elim
