/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.DriftBounds

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ}

theorem persistence_of_drift (hK : Solves d K)
    (hI : ∀ t, ∀ z ∈ inner n m, K t z (inner n m)ᶜ = 0)
    {W : State n m → ℝ} {T : ℝ≥0} {κ L D : ℝ} (hW : Drift K W T κ L D) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : State n m, (∀ i, 0 < x.1 i) →
      1 - ε ≤ liminf (fun t : ℝ≥0 => (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)}) atTop := by
  obtain ⟨B, hB, hb⟩ := hW.eventually_moment_le hK hI
  have hr : 0 < B / ε := div_pos hB hε
  obtain ⟨C, hC, hi, hm⟩ := hW.compact (B / ε)
  obtain ⟨δ, hδ, hf⟩ := exists_floor hC hi
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hs : MeasurableSet {z : State n m | ∀ i, δ ≤ (z.1 i : ℝ)} := by
    rw [Set.ofPred_forall]
    exact .iInter fun i => measurableSet_le measurable_const
      ((measurable_pi_apply i).comp measurable_fst).coe_nnreal_real
  have key : ∀ᶠ t in atTop, 1 - ε ≤ (K t x).real {z | ∀ i, δ ≤ (z.1 i : ℝ)} := by
    filter_upwards [hb x hx] with t ht
    have := hK.markov t
    have hsub : {z : State n m | ∀ i, δ ≤ (z.1 i : ℝ)}ᶜ ⊆
        (inner n m)ᶜ ∪ {z | ENNReal.ofReal (B / ε) ≤ ENNReal.ofReal (W z)} := by
      intro z hz
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_le] at hn
      exact hz (hf z (hm z hn.1 ((ENNReal.ofReal_lt_ofReal_iff hr).mp hn.2).le))
    have hmark := mul_meas_ge_le_lintegral₀ (μ := K t x)
      hW.measurable.ennreal_ofReal.aemeasurable (ENNReal.ofReal (B / ε))
    have hp : K t x {z : State n m | ∀ i, δ ≤ (z.1 i : ℝ)}ᶜ ≤ ENNReal.ofReal ε := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hI t x hx, zero_add]
      refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top).mp ((hmark.trans ht).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hr.le, div_mul_cancel₀ _ hε.ne']
    have hq : (K t x).real {z : State n m | ∀ i, δ ≤ (z.1 i : ℝ)}ᶜ ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε.le hp
    rw [measureReal_compl hs, probReal_univ] at hq
    linarith
  refine le_liminf_of_le ?_ key
  exact IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_map.mpr (.of_forall fun t => by
    have := hK.markov t
    exact measureReal_le_one)⟩

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
