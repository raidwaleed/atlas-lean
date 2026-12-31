/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# From bounded void tests to all Borel sets
-/

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt

private theorem void_probability_iUnion {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : Ω → Measure X)
    (hN : ∀ A : Set X, MeasurableSet A → MeasurableSet {w | N w A = 0})
    {B : ℕ → Set X} (hB : Monotone B) (hm : ∀ n, MeasurableSet (B n)) :
    μ {w | N w (⋃ n, B n) = 0} = ⨅ n, μ {w | N w (B n) = 0} := by
  have heq : {w | N w (⋃ n, B n) = 0} = ⋂ n, {w | N w (B n) = 0} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter, measure_iUnion_null_iff]
  have ha : Antitone (fun n => {w | N w (B n) = 0}) :=
    fun _ _ hij _ hw => measure_mono_null (hB hij) hw
  rw [heq]
  exact ha.measure_iInter (fun n => (hN _ (hm n)).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩

variable {X Ω Ω' : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Let `N` and `M` assign Borel measures on a metric space to outcomes in two probability
spaces. If all Borel void events are measurable and the void probabilities agree on bounded
Borel sets, the void probabilities agree on every Borel set. -/
public theorem void_probability_eq_of_bounded (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : Ω → Measure X) (M : Ω' → Measure X)
    (hN : ∀ A : Set X, MeasurableSet A → MeasurableSet {w | N w A = 0})
    (hM : ∀ A : Set X, MeasurableSet A → MeasurableSet {w | M w A = 0})
    (h : ∀ B : Set X, MeasurableSet B → Bornology.IsBounded B →
      μ {w | N w B = 0} = ν {w | M w B = 0})
    (A : Set X) (hA : MeasurableSet A) : μ {w | N w A = 0} = ν {w | M w A = 0} := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, _⟩
  · exact h ∅ hA Bornology.isBounded_empty
  let B (n : ℕ) := A ∩ Metric.ball x n
  have hm (n : ℕ) : MeasurableSet (B n) := hA.inter measurableSet_ball
  have hB : Monotone B := fun _ _ hij =>
    inter_subset_inter_right A (Metric.ball_subset_ball (Nat.cast_le.mpr hij))
  have hcover : (⋃ n, B n) = A := by
    unfold B
    rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
  rw [← hcover, void_probability_iUnion μ N hN hB hm, void_probability_iUnion ν M hM hB hm]
  exact iInf_congr fun n => h (B n) (hm n) (Metric.isBounded_ball.subset inter_subset_right)

/-- Two simple locally finite point processes on a complete separable metric space have the
same void probabilities on all Borel sets if they agree on bounded Borel sets. Each process
has measurable counts and each sample is a countable sum of finite integer-valued measures.
Simplicity holds almost surely simultaneously at all points, whereas local finiteness holds
almost surely for each bounded Borel set. Only count measurability is needed for the reduction. -/
public theorem point_process_void_probability_eq_of_bounded [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (μ : Measure Ω) (ν : Measure Ω')
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : Ω → Measure X) (M : Ω' → Measure X)
    (hN : ∀ B : Set X, MeasurableSet B → Measurable fun w => N w B)
    (hM : ∀ B : Set X, MeasurableSet B → Measurable fun w => M w B)
    (_hNcount : ∀ w, ∃ m : ℕ → Measure X, N w = Measure.sum m ∧
      ∀ i B, MeasurableSet B → ∃ k : ℕ, m i B = k)
    (_hMcount : ∀ w, ∃ m : ℕ → Measure X, M w = Measure.sum m ∧
      ∀ i B, MeasurableSet B → ∃ k : ℕ, m i B = k)
    (_hNsimple : μ {w | ∀ x : X, N w {x} ≤ 1} = 1)
    (_hMsimple : ν {w | ∀ x : X, M w {x} ≤ 1} = 1)
    (_hNfin : ∀ B : Set X, MeasurableSet B → Bornology.IsBounded B → μ {w | N w B < ∞} = 1)
    (_hMfin : ∀ B : Set X, MeasurableSet B → Bornology.IsBounded B → ν {w | M w B < ∞} = 1)
    (h : ∀ B : Set X, MeasurableSet B → Bornology.IsBounded B →
      μ {w | N w B = 0} = ν {w | M w B = 0})
    (A : Set X) (hA : MeasurableSet A) : μ {w | N w A = 0} = ν {w | M w A = 0} :=
  void_probability_eq_of_bounded μ ν N M (fun B hB => hN B hB (measurableSet_singleton 0))
    (fun B hB => hM B hB (measurableSet_singleton 0)) h A hA

end MathlibExt
