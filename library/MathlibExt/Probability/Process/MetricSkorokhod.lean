/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.Compact

/-! # Metric-valued càdlàg paths on a compact interval -/

open Set Filter
open scoped Topology

/-- A càdlàg function on a compact linear order with its order topology has at most countably
many discontinuities, even for a pseudometric target. -/
public theorem IsCadlag.countable_not_continuousAt {α E : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [CompactSpace α] [PseudoMetricSpace E]
    {x : α → E} (hx : IsCadlag x) : {t | ¬ ContinuousAt x t}.Countable := by
  let bad (ε : ℝ) := {t | ¬ ∀ᶠ s in 𝓝 t, dist (x s) (x t) < ε}
  have finite_bad (ε : ℝ) (hε : 0 < ε) : (bad ε).Finite := by
    by_contra hinf
    obtain ⟨t, ht⟩ := (not_finite.mp hinf).exists_accPt_principal
    -- On each strict side of t, all sufficiently near values lie in one ball of radius ε/2.
    have side {s : Set α} (hs : IsOpen s) {z : E} (hz : Tendsto x (𝓝[s] t) (𝓝 z)) :
        ∀ᶠ u in 𝓝[s] t, u ∉ bad ε := by
      obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp (hz (Metric.ball_mem_nhds z (half_pos hε)))
      filter_upwards [inter_mem_nhdsWithin s (hU.mem_nhds htU)] with u hu
      have hu' : u ∈ U ∩ s := ⟨hu.2, hu.1⟩
      intro hbad
      apply hbad
      filter_upwards [(hU.inter hs).mem_nhds hu'] with v hv
      exact (dist_triangle_right (x v) (x u) z).trans_lt
        ((add_lt_add (Metric.mem_ball.mp (hsub hv)) (Metric.mem_ball.mp (hsub hu'))).trans_eq
          (add_halves ε))
    apply accPt_iff_frequently_nhdsNE.mp ht
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨side isOpen_Iio (hx.tendsto_nhdsLT_leftLim t),
      side isOpen_Ioi (hx.isRightContinuous t)⟩
  apply (countable_iUnion fun n : ℕ =>
    (finite_bad (1 / (n + 1 : ℝ)) (one_div_pos.mpr (Nat.cast_add_one_pos n))).countable).mono
  intro t ht
  simp only [mem_ofPred_eq, Metric.continuousAt_iff', not_forall, exists_prop] at ht
  obtain ⟨ε, hε, h⟩ := ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.mpr ⟨n, fun h' => h (h'.mono fun _ hu => hu.trans hn)⟩

/-- **Discontinuities of a càdlàg path.** For `T > 0`, a metric-valued path on `[0,T]` that
is right-continuous below `T` and has left limits above zero has at most countably many
discontinuities relative to `[0,T]`, possibly including `T`. This specializes
`IsCadlag.countable_not_continuousAt`; positivity is not needed because the interval is
compact even when empty or a singleton. -/
public theorem MathlibExt.countable_discontinuities_of_cadlag {E : Type*} [MetricSpace E]
    {T : ℝ} (_hT : 0 < T) (x : Icc (0 : ℝ) T → E) (hx : IsCadlag x) :
    {t | ¬ ContinuousAt x t}.Countable :=
  hx.countable_not_continuousAt
