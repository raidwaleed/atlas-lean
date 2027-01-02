/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Positivity

/-! For time indexed by a conditionally complete linear order with its order topology, a continuous
path into a topological space attains any finite first hit of a closed set; if time is also densely
ordered and separable, this hitting time is a stopping time for an adapted process in a
pseudoemetric space with measurable open sets. -/

public section

namespace MeasureTheory

open Set Metric Topology
open scoped NNReal ENNReal

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] {u : ι → Ω → E} {C : Set E} {n : ι} {ω : Ω}

section

variable [TopologicalSpace E]

/-- A finite hitting time of a closed set by a continuous path is attained. -/
theorem hittingAfter_mem_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    (h : hittingAfter u C n ω ≠ ⊤) : u (hittingAfter u C n ω).untopA ω ∈ C := by
  classical
  have hex : ∃ j, n ≤ j ∧ u j ω ∈ C := by
    by_contra hno
    push Not at hno
    exact h (hittingAfter_eq_top_iff.2 hno)
  have hS : IsClosed {i | n ≤ i ∧ u i ω ∈ C} := isClosed_Ici.inter (hC.preimage hu)
  have hmem := hS.csInf_mem hex ⟨n, fun _ hj => hj.1⟩
  rw [hittingAfter, ite_eq_left hex]
  simpa only [WithTop.untopA, WithTop.untopD_coe] using hmem.2

/-- A continuous path hits a closed set by time `t` exactly when it visits it in `[n, t]`. -/
theorem hittingAfter_le_iff_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    {t : ι} : hittingAfter u C n ω ≤ t ↔ ∃ j ∈ Icc n t, u j ω ∈ C := by
  constructor
  · intro h
    have htop : hittingAfter u C n ω ≠ ⊤ := fun h' => by simp [h'] at h
    have hle := le_hittingAfter (u := u) (s := C) (n := n) ω
    refine ⟨(hittingAfter u C n ω).untopA, ?_, hittingAfter_mem_of_isClosed hu hC htop⟩
    lift hittingAfter u C n ω to ι using htop with i' hi'
    simp only [WithTop.untopA, WithTop.untopD_coe]
    exact ⟨mod_cast hle, mod_cast h⟩
  · rintro ⟨j, hj, hjC⟩
    exact (hittingAfter_le_of_mem hj.1 hjC).trans (mod_cast hj.2)

end

/-- Let time be a separable, densely ordered, conditionally complete linear order with its order
topology. For an adapted process with continuous paths in a pseudoemetric space with measurable
open sets, the first visit to a closed set at or after `n` is a stopping time. -/
theorem Adapted.isStoppingTime_hittingAfter_of_isClosed [DenselyOrdered ι]
    [TopologicalSpace.SeparableSpace ι] [PseudoEMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {ℱ : Filtration ι m} (hu : Adapted ℱ u) (hcont : ∀ ω, Continuous fun i => u i ω)
    (hC : IsClosed C) (n : ι) : IsStoppingTime ℱ (hittingAfter u C n) := by
  intro t
  by_cases hnt : n ≤ t
  swap
  · have hempty : {ω | hittingAfter u C n ω ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hnt (mod_cast (le_hittingAfter (u := u) (s := C) (n := n) ω).trans h)
    rw [hempty]
    exact @MeasurableSet.empty _ (ℱ t)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  set D' : Set ι := insert t (D ∩ Icc n t) with hD'
  have hD'c : D'.Countable := (hDc.mono inter_subset_left).insert t
  have hD'sub : D' ⊆ Icc n t := by
    rintro q (rfl | hq)
    · exact ⟨hnt, le_rfl⟩
    · exact hq.2
  have heq : {ω | hittingAfter u C n ω ≤ t} =
      ⋂ k : ℕ, ⋃ q ∈ D', {ω | u q ω ∈ thickening (1 / ((k : ℝ) + 1)) C} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [hittingAfter_le_iff_of_isClosed (hcont ω) hC]
    constructor
    · rintro ⟨j, hj, hjC⟩ k
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hW : IsOpen {i | u i ω ∈ thickening (1 / ((k : ℝ) + 1)) C} :=
        isOpen_thickening.preimage (hcont ω)
      have hjW : u j ω ∈ thickening (1 / ((k : ℝ) + 1)) C := self_subset_thickening hε C hjC
      rcases eq_or_lt_of_le hj.2 with hjt | hjt
      · exact ⟨t, mem_insert t _, hjt ▸ hjW⟩
      · obtain ⟨b, hjb, hb⟩ := exists_Ico_subset_of_mem_nhds (hW.mem_nhds hjW) ⟨t, hjt⟩
        obtain ⟨q, hqD, hq⟩ := hDd.exists_between (lt_min hjb hjt)
        refine ⟨q, mem_insert_of_mem t ⟨hqD, hj.1.trans hq.1.le, hq.2.le.trans
          (min_le_right _ _)⟩, hb ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩⟩
    · intro h
      have hφ : Continuous fun i => infEDist (u i ω) C := continuous_infEDist.comp (hcont ω)
      obtain ⟨j, hj, hmin⟩ := (isCompact_Icc (a := n) (b := t)).exists_isMinOn
        ⟨n, le_rfl, hnt⟩ hφ.continuousOn
      refine ⟨j, hj, ?_⟩
      have hzero : infEDist (u j ω) C = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
        obtain ⟨q, hqD, hq⟩ := h k
        have h1 : infEDist (u j ω) C ≤ infEDist (u q ω) C := hmin (hD'sub hqD)
        have h2 : infEDist (u q ω) C < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          mem_thickening_iff_infEDist_lt.1 hq
        have h3 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ (ε : ENNReal) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk.le
        rw [zero_add]
        exact (h1.trans h2.le).trans h3
      rw [← hC.closure_eq]
      exact mem_closure_iff_infEDist_zero.2 hzero
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hD'c fun q hq => ?_
  exact ℱ.mono (hD'sub hq).2 _ ((hu q) isOpen_thickening.measurableSet)

end MeasureTheory
