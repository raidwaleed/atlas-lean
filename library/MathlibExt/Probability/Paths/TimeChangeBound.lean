/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.Compact

/-! # Finite J1 time-change costs -/

open Set

/-- **J1 time changes have finite cost.** For two càdlàg paths in a metric space on `[0,T]`
with `T > 0`, the J1 distance is nonnegative and bounded above by the finite cost of every
increasing homeomorphism of the interval onto itself. Such maps are exactly the order
isomorphisms of the interval. The cost is the larger of the uniform time displacement and
the uniform distance between the first path and the second path after the time change. -/
public theorem MathlibExt.cadlag_timeChange_cost_finite {E : Type*} [MetricSpace E]
    {T : ℝ} (hT : 0 < T) (x y : Icc (0 : ℝ) T → E) (hx : IsCadlag x) (hy : IsCadlag y) :
    let C := fun φ : Icc (0 : ℝ) T ≃o Icc (0 : ℝ) T =>
      max (⨆ t, edist (φ t) t) (⨆ t, edist (x t) (y (φ t)))
    ∀ φ, 0 ≤ (⨅ ψ, C ψ) ∧ (⨅ ψ, C ψ) ≤ C φ ∧ C φ < ⊤ := by
  intro C φ
  refine ⟨bot_le, iInf_le C φ, max_lt ?_ ?_⟩
  · refine lt_of_le_of_lt (iSup_le fun t => (edist_le_ofReal hT.le).mpr ?_) ENNReal.ofReal_lt_top
    exact (Real.dist_le_of_mem_Icc (φ t).property t.property).trans_eq (sub_zero _)
  · have h := (isBounded_image_of_isCadlag_of_isCompact hx isCompact_univ).union
      (isBounded_image_of_isCadlag_of_isCompact hy isCompact_univ)
    refine lt_of_le_of_lt (iSup_le fun t => ?_) (lt_top_iff_ne_top.mpr h.ediam_ne_top)
    exact Metric.edist_le_ediam_of_mem (Or.inl (mem_image_of_mem x (mem_univ t)))
      (Or.inr (mem_image_of_mem y (mem_univ (φ t))))
