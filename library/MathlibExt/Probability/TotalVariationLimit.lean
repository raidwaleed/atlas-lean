/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DobrushinContraction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.MetricSpace.Cauchy

/-!
**Limits of probability measures in total variation.** A uniform Cauchy bound on the masses of
measurable events gives a countably additive probability law, without a topology on the state
space. Uniformity permits the limit in time to pass through the limit of finite disjoint unions.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Function
open MathlibExt.Probability.TotalVariationDistance MathlibExt.InformationTheory.MeasurePinsker

namespace MeasureTheory.ProbabilityMeasure

variable {X : Type*} [MeasurableSpace X]

private abbrev Event (X : Type*) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

private theorem limit_countably_additive (μ : ℕ → ProbabilityMeasure X) (v : Event X → ℝ)
    (hv : TendstoUniformly (fun n (s : Event X) ↦ (μ n : Measure X).real s.val) v atTop)
    {f : ℕ → Set X} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ v ⟨f i, hf i⟩) (v ⟨⋃ i, f i, .iUnion hf⟩) := by
  classical
  set U : ℕ → Event X := fun k ↦ ⟨⋃ i ∈ Finset.range k, f i,
    .biUnion (Finset.range k).countable_toSet fun i _ ↦ hf i⟩ with hU
  have hmass (n k : ℕ) : (μ n : Measure X).real (U k).val =
      ∑ i ∈ Finset.range k, (μ n : Measure X).real (f i) :=
    measureReal_biUnion_finset (fun _ _ _ _ h ↦ hd h) (fun i _ ↦ hf i)
  have hsum (k : ℕ) : v (U k) = ∑ i ∈ Finset.range k, v ⟨f i, hf i⟩ :=
    tendsto_nhds_unique (hv.tendsto_at (U k)) ((tendsto_finsetSum _
      (fun i _ ↦ hv.tendsto_at ⟨f i, hf i⟩)).congr (fun n ↦ (hmass n k).symm))
  have hrow (n : ℕ) : Tendsto (fun k ↦ (μ n : Measure X).real (U k).val) atTop
      (𝓝 ((μ n : Measure X).real (⋃ i, f i))) := by
    have heq : (⋃ k, (U k).val) = ⋃ i, f i := by
      ext x
      simp only [hU, mem_iUnion, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hi⟩⟩
    have hmono : Monotone (fun k ↦ (U k).val) := fun _ _ h ↦
      Set.biUnion_mono (Finset.range_mono h) fun _ _ ↦ Subset.rfl
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (heq ▸ tendsto_measure_iUnion_atTop (μ := (μ n : Measure X)) hmono)
  have hp (i : ℕ) : 0 ≤ v ⟨f i, hf i⟩ := ge_of_tendsto' (hv.tendsto_at _) fun _ ↦
    measureReal_nonneg
  apply (hasSum_iff_tendsto_nat_of_nonneg hp _).2
  exact ((hv.comp U).tendsto_of_eventually_tendsto (Eventually.of_forall hrow)
    (hv.tendsto_at ⟨_, .iUnion hf⟩)).congr hsum

/-- **Uniform Cauchy bounds persist at a probability limit.** On any measurable space, if
$d_{TV}(\mu_n,\mu_m)\le b_n$ for $m\ge n$ and $b_n\to0$, there is a probability measure $\pi$
with $d_{TV}(\mu_n,\pi)\le b_n$ for every $n$.

Source: the limit is constructed here by uniform convergence on events. Its application to
stationary spiking-network laws is motivated by [S. Habenschuss, Z. Jonke and W. Maass,
*Stochastic computations in cortical microcircuit models* (Theorem 1)][habenschuss2013stochastic]
(not read; unverified). -/
theorem exists_totalVariationLimit (μ : ℕ → ProbabilityMeasure X) (b : ℕ → ℝ)
    (hb : Tendsto b atTop (𝓝 0)) (hc : ∀ n m, n ≤ m →
      totalVariationDist (μ n : Measure X) (μ m : Measure X) ≤ b n) :
    ∃ π : ProbabilityMeasure X, ∀ n : ℕ,
      totalVariationDist (μ n : Measure X) (π : Measure X) ≤ b n := by
  have hev (s : Event X) (n m : ℕ) (hn : n ≤ m) :
      dist ((μ n : Measure X).real s.val) ((μ m : Measure X).real s.val) ≤ b n :=
    (abs_sub_le_totalVariationDist s.property).trans (hc n m hn)
  choose v hv using fun s ↦ cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' b (hev s) hb)
  have hdist (n : ℕ) (s : Event X) : dist ((μ n : Measure X).real s.val) (v s) ≤ b n :=
    le_of_tendsto (tendsto_const_nhds.dist (hv s))
      ((eventually_ge_atTop n).mono fun m hm ↦ hev s n m hm)
  have hu : TendstoUniformly (fun n (s : Event X) ↦ (μ n : Measure X).real s.val) v atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hb.eventually_lt_const hε] with n hn s
    rw [dist_comm]
    exact (hdist n s).trans_lt hn
  have hpos (s : Event X) : 0 ≤ v s := ge_of_tendsto' (hv s) fun _ ↦ measureReal_nonneg
  have hz : v ⟨∅, MeasurableSet.empty⟩ = 0 := tendsto_nhds_unique
    (hv _) (by simp)
  have hone : v ⟨univ, MeasurableSet.univ⟩ = 1 := tendsto_nhds_unique
    (hv _) (by simp)
  set π := Measure.ofMeasurable (fun s hs ↦ ENNReal.ofReal (v ⟨s, hs⟩))
    (by rw [hz, ENNReal.ofReal_zero]) (fun {f} hf hd ↦ by
      have hsum := limit_countably_additive μ v hu hf hd
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hpos ⟨f i, hf i⟩) hsum.summable])
  have hπ (s : Event X) : π s.val = ENNReal.ofReal (v s) := Measure.ofMeasurable_apply _ s.property
  refine ⟨⟨π, ⟨by rw [hπ ⟨_, .univ⟩, hone, ENNReal.ofReal_one]⟩⟩, fun n ↦ ?_⟩
  apply ciSup_le
  intro s
  change |(μ n : Measure X).real s.val - (π s.val).toReal| ≤ b n
  rw [hπ, ENNReal.toReal_ofReal (hpos s)]
  exact hdist n s

end MeasureTheory.ProbabilityMeasure
