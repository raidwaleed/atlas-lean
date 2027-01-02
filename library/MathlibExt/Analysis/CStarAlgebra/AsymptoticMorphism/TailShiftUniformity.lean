/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Uniform bounds for small real translations on a tail -/

public section

open Filter Set

namespace AsymptoticTime

variable {E : Type*} [PseudoMetricSpace E]

/-- Eventual bounds for individual translations in a right neighborhood of zero
give a uniform bound on one tail for all sufficiently small signed translations. -/
theorem eventually_uniform_translation_bound {f : ℝ → E} (hf : Continuous f)
    {δ ε : ℝ} (hδ : 0 < δ)
    (h : ∀ r ∈ Set.Ioo (0 : ℝ) δ, ∀ᶠ t in atTop, dist (f (t + r)) (f t) ≤ ε) :
    ∃ ρ > 0, ∀ᶠ t in atTop, ∀ r, |r| < ρ → dist (f (t + r)) (f t) ≤ ε + ε := by
  let A (n : ℕ) : Set ℝ := {r | ∀ t : ℝ, (n : ℝ) ≤ t → dist (f (t + r)) (f t) ≤ ε}
  have hclosed (n : ℕ) : IsClosed (A n) := by
    have hA : A n = ⋂ t : ℝ, ⋂ (_ : (n : ℝ) ≤ t), {r | dist (f (t + r)) (f t) ≤ ε} := by
      ext r
      simp only [A, mem_ofPred_eq, mem_iInter]
    rw [hA]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((hf.comp (continuous_const.add continuous_id)).dist continuous_const)
        continuous_const
  have hcover : Set.Ioo (0 : ℝ) δ ⊆ ⋃ n, A n := by
    intro r hr
    obtain ⟨T, hT⟩ := eventually_atTop.mp (h r hr)
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact mem_iUnion.mpr ⟨n, fun t ht => hT t (hn.trans ht)⟩
  have hne : (interior (⋃ n, A n)).Nonempty :=
    (nonempty_Ioo.mpr hδ).mono (interior_maximal hcover isOpen_Ioo)
  obtain ⟨n, a, ha⟩ : ∃ n, (interior (A n)).Nonempty := by
    by_contra! hn
    have hd (n : ℕ) : IsNowhereDense (A n) := by
      change interior (closure (A n)) = ∅
      rw [(hclosed n).closure_eq]
      exact hn n
    rw [interior_iUnion_eq_empty_of_isClosed_nat hclosed hd] at hne
    exact Set.not_nonempty_empty hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  have hmem (r : ℝ) (hr : |r| < ρ) : a + r ∈ A n := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    exact hr
  refine ⟨ρ, hρ, eventually_atTop.mpr ⟨(n : ℝ) + a, fun t ht r hr => ?_⟩⟩
  have ht' : (n : ℝ) ≤ t - a := le_sub_iff_add_le.mpr ht
  have h₁ : dist (f ((t - a) + (a + r))) (f (t - a)) ≤ ε := hmem r hr _ ht'
  have h₂ : dist (f ((t - a) + a)) (f (t - a)) ≤ ε := interior_subset ha _ ht'
  rw [show (t - a) + (a + r) = t + r by abel] at h₁
  rw [sub_add_cancel, dist_comm] at h₂
  exact (dist_triangle _ (f (t - a)) _).trans (add_le_add h₁ h₂)

/-- A continuous real-parameter function with uniformly small translations on
tails is uniformly continuous on each closed right ray. -/
theorem uniformContinuousOn_Ici_of_eventually_uniform_translation_bound {f : ℝ → E}
    (hf : Continuous f) (a : ℝ)
    (h : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ t in atTop, ∀ r, |r| < ρ → dist (f (t + r)) (f t) ≤ ε) :
    UniformContinuousOn f (Set.Ici a) := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  obtain ⟨ρ, hρ, htail⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ := eventually_atTop.mp htail
  let b : ℝ := max a T + 1
  have hc : UniformContinuousOn f (Set.Icc a b) :=
    IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hf.continuousOn
  obtain ⟨σ, hσ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  refine ⟨min ρ (min 1 σ), lt_min hρ (lt_min zero_lt_one hσ), fun t ht s hs hdist => ?_⟩
  by_cases htT : T ≤ t
  · have hdisp : |s - t| < ρ := by
      rw [← Real.dist_eq, dist_comm]
      exact hdist.trans_le (min_le_left _ _)
    have hst := hT t htT (s - t) hdisp
    rw [show t + (s - t) = s by abel] at hst
    rw [dist_comm]
    exact hst.trans_lt (half_lt_self hε)
  · have hlt : t < T := lt_of_not_ge htT
    have hclose : |t - s| < 1 := by
      rw [← Real.dist_eq]
      exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htb : t ≤ b := by
      dsimp [b]
      linarith [le_max_right a T]
    have hsb : s ≤ b := by
      dsimp [b]
      linarith [(abs_lt.mp hclose).1, le_max_right a T]
    exact hsmall t ⟨ht, htb⟩ s ⟨hs, hsb⟩
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))

end AsymptoticTime
