/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SequentialMutantsExistsAeTendstoCellCount
import MathlibExt.Probability.Distributions.ExponentialMoments
public import DomainsTest.Biology.CancerGenomics.SequentialMutants

/-!
# Tests for the almost sure limits of sequential mutant populations

The rates `path4` have four types with net rates `1, 0, 1, 2`, so that type `2` is less fit than
its predecessor, type `3` is as fit as the fittest of its predecessors and type `4` is fitter than
all of them. The rates `DomainsTest.Biology.CancerGenomics.SequentialMutants.flat` have equally fit types, so that the multiplicity `r_n` grows with
`n`. The tests read off the explicit normalizations and the relations between the limits for these
rates, and derive from the theorem that the conditioning event has positive probability, the
conditional mean of the first limit, a law of large numbers for the ratio of two successive
populations, and the exponential law of the third limit for `path4`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open Domains.Biology.CancerGenomics.SequentialMutants
open WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

namespace DomainsTest.Biology.CancerGenomics.SequentialMutantsExistsAeTendstoCellCount

/-- Net rates `λ_1 = 1`, `λ_2 = 0`, `λ_3 = 1`, `λ_4 = 2`, death rate `1` and mutation rate `1 / 2`
for every type. -/
noncomputable def path4 : Rates :=
  ⟨fun n => if n = 2 then 1 else if n = 4 then 3 else 2, fun _ => 1, fun _ => 1 / 2⟩

theorem path4_h1 : path4.β 1 < path4.α 1 := by
  simp only [path4]
  norm_num

theorem path4_nu (i : ℕ) : 0 < path4.ν i := by
  simp only [path4]
  norm_num

theorem netRate_one : netRate path4 1 = 1 := by
  simp only [netRate, path4]
  norm_num

theorem netRate_two : netRate path4 2 = 0 := by
  simp only [netRate, path4]
  norm_num

theorem netRate_three : netRate path4 3 = 1 := by
  simp only [netRate, path4]
  norm_num

theorem netRate_four : netRate path4 4 = 2 := by
  simp only [netRate, path4]
  norm_num

theorem runMax_path4_one : runMax path4 1 = 1 := by rw [runMax_one, netRate_one]

theorem runMax_path4_two : runMax path4 2 = 1 := by
  rw [runMax_succ, runMax_path4_one, netRate_two]
  norm_num

theorem runMax_path4_three : runMax path4 3 = 1 := by
  rw [runMax_succ, runMax_path4_two, netRate_three, max_self]

theorem runMax_path4_four : runMax path4 4 = 2 := by
  rw [runMax_succ, runMax_path4_three, netRate_four]
  norm_num

theorem maxCount_path4_one : maxCount path4 1 = 1 := by
  simp [maxCount, runMax_path4_one, netRate_one, Finset.filter_singleton]

theorem maxCount_path4_two : maxCount path4 2 = 1 := by
  rw [maxCount_succ_of_lt path4 (by rw [netRate_two, runMax_path4_one]; norm_num),
    maxCount_path4_one]

theorem maxCount_path4_three : maxCount path4 3 = 2 := by
  rw [maxCount_succ_of_eq path4 (by rw [netRate_three, runMax_path4_two]), maxCount_path4_two]

theorem maxCount_path4_four : maxCount path4 4 = 1 :=
  maxCount_succ_of_gt path4 (by rw [netRate_four, runMax_path4_three]; norm_num)

/-- All three regimes at once: conditioned on type-`1` survival, with four types of net rates `1, 0, 1, 2`, the populations grow like
`e^t`, `e^t`, `t e^t` and `e^{2 t}`, the first limit is exponential of rate `1 / 2`, and the second
and third limits are `V_1 / 2` and `V_1 / 4`. -/
theorem path4_limits :
    ∃ V : ℕ → Steps 4 → ℝ, HasLaw (V 1) (expMeasure (1 / 2))
        ((exactMeasure path4 4)[|survivalSet path4 4]) ∧
      ∀ᵐ ω ∂(exactMeasure path4 4)[|survivalSet path4 4],
        0 < V 1 ω ∧ 0 < V 4 ω ∧
        Tendsto (fun t => (cellCount path4 4 1 ω t : ℝ) / exp t) atTop (𝓝 (V 1 ω)) ∧
        Tendsto (fun t => (cellCount path4 4 2 ω t : ℝ) / exp t) atTop (𝓝 (V 1 ω / 2)) ∧
        Tendsto (fun t => (cellCount path4 4 3 ω t : ℝ) / (t * exp t)) atTop (𝓝 (V 1 ω / 4)) ∧
        Tendsto (fun t => (cellCount path4 4 4 ω t : ℝ) / exp (2 * t)) atTop (𝓝 (V 4 ω)) := by
  obtain ⟨V, hV, hV1, hlt, heq⟩ :=
    exists_ae_tendsto_cellCount path4 path4_h1 4 fun i _ _ => path4_nu i
  have hα : (path4.α 1 : ℝ) = 2 := by simp [path4]
  have hν : ∀ i, (path4.ν i : ℝ) = 1 / 2 := fun i => by simp [path4]
  refine ⟨V, by simpa [netRate_one, hα] using hV1 (by norm_num), ?_⟩
  filter_upwards [hV 1 le_rfl (by norm_num), hV 2 (by norm_num) (by norm_num),
    hV 3 (by norm_num) (by norm_num), hV 4 (by norm_num) le_rfl,
    hlt 1 le_rfl (by norm_num) (by rw [netRate_two, runMax_path4_one]; norm_num),
    heq 2 (by norm_num) (by norm_num) (by rw [netRate_three, runMax_path4_two])]
    with ω h1 h2 h3 h4 h5 h6
  have e2 : V 2 ω = V 1 ω / 2 := by
    rw [h5, hν, runMax_path4_one, netRate_two]
    ring
  have e3 : V 3 ω = V 1 ω / 4 := by
    rw [h6, hν, e2, maxCount_path4_two]
    push_cast
    ring
  refine ⟨h1.1, h4.1, ?_, ?_, ?_, ?_⟩
  · simpa [maxCount_path4_one, runMax_path4_one] using h1.2
  · simpa [maxCount_path4_two, runMax_path4_two, e2] using h2.2
  · simpa [maxCount_path4_three, runMax_path4_three, e3] using h3.2
  · simpa [maxCount_path4_four, runMax_path4_four] using h4.2

/-- Equal fitness with a multiplicity above one: conditioned on type-`1` survival, for three equally fit types the populations grow
like `e^t`, `t e^t` and `t² e^t`, and the third limit is `V_1 / 8`, where the factor `1 / 2` of
`V_3 = ν_2 V_2 / r_2` comes from `r_2 = 2`. -/
theorem neutral_limits :
    ∃ V : Steps 3 → ℝ, HasLaw V (expMeasure (1 / 2))
        ((exactMeasure DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3)[|survivalSet DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3]) ∧
      ∀ᵐ ω ∂(exactMeasure DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3)[|survivalSet DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3],
        0 < V ω ∧
        Tendsto (fun t => (cellCount DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3 1 ω t : ℝ) / exp t) atTop (𝓝 (V ω)) ∧
        Tendsto (fun t => (cellCount DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3 2 ω t : ℝ) / (t * exp t)) atTop (𝓝 (V ω / 2)) ∧
        Tendsto (fun t => (cellCount DomainsTest.Biology.CancerGenomics.SequentialMutants.flat 3 3 ω t : ℝ) / (t ^ 2 * exp t)) atTop
          (𝓝 (V ω / 8)) := by
  have hν : ∀ i, (DomainsTest.Biology.CancerGenomics.SequentialMutants.flat.ν i : ℝ) = 1 / 2 := fun i => by simp [DomainsTest.Biology.CancerGenomics.SequentialMutants.flat]
  have hα : (DomainsTest.Biology.CancerGenomics.SequentialMutants.flat.α 1 : ℝ) = 2 := by simp [DomainsTest.Biology.CancerGenomics.SequentialMutants.flat]
  obtain ⟨V, hV, hV1, -, heq⟩ := exists_ae_tendsto_cellCount DomainsTest.Biology.CancerGenomics.SequentialMutants.flat
    (by simp only [DomainsTest.Biology.CancerGenomics.SequentialMutants.flat]; norm_num) 3 fun i _ _ => by simp only [DomainsTest.Biology.CancerGenomics.SequentialMutants.flat]; norm_num
  refine ⟨V 1, by simpa [DomainsTest.Biology.CancerGenomics.SequentialMutants.netRate_flat, hα] using hV1 (by norm_num), ?_⟩
  filter_upwards [hV 1 le_rfl (by norm_num), hV 2 (by norm_num) (by norm_num),
    hV 3 (by norm_num) le_rfl,
    heq 1 le_rfl (by norm_num) (by rw [DomainsTest.Biology.CancerGenomics.SequentialMutants.netRate_flat, DomainsTest.Biology.CancerGenomics.SequentialMutants.runMax_flat]),
    heq 2 (by norm_num) (by norm_num) (by rw [DomainsTest.Biology.CancerGenomics.SequentialMutants.netRate_flat, DomainsTest.Biology.CancerGenomics.SequentialMutants.runMax_flat])]
    with ω h1 h2 h3 h4 h5
  have e2 : V 2 ω = V 1 ω / 2 := by
    rw [h4, hν, DomainsTest.Biology.CancerGenomics.SequentialMutants.maxCount_flat]
    push_cast
    ring
  have e3 : V 3 ω = V 1 ω / 8 := by
    rw [h5, hν, e2, DomainsTest.Biology.CancerGenomics.SequentialMutants.maxCount_flat]
    push_cast
    ring
  refine ⟨h1.1, ?_, ?_, ?_⟩
  · simpa [(DomainsTest.Biology.CancerGenomics.SequentialMutants.maxCount_flat 1), (DomainsTest.Biology.CancerGenomics.SequentialMutants.runMax_flat 1)] using h1.2
  · simpa [(DomainsTest.Biology.CancerGenomics.SequentialMutants.maxCount_flat 2), (DomainsTest.Biology.CancerGenomics.SequentialMutants.runMax_flat 2), e2] using h2.2
  · simpa [(DomainsTest.Biology.CancerGenomics.SequentialMutants.maxCount_flat 3), (DomainsTest.Biology.CancerGenomics.SequentialMutants.runMax_flat 3), e3] using h3.2

/-- The conditioning event has positive probability, so the almost sure statements are not vacuous:
the exponential law of the first limit has mass one. -/
theorem measure_survivalSet_ne_zero (p : Rates) (h1 : p.β 1 < p.α 1) {N : ℕ} (hN : 1 ≤ N)
    (hν : ∀ i, 1 ≤ i → i < N → 0 < p.ν i) : exactMeasure p N (survivalSet p N) ≠ 0 := by
  obtain ⟨V, -, hV1, -, -⟩ := exists_ae_tendsto_cellCount p h1 N hν
  have hl := netRate_one_pos p h1
  have := isProbabilityMeasure_expMeasure (div_pos hl (alpha_pos_of_netRate_pos p hl))
  intro h0
  have h2 := (hV1 hN).map_eq
  rw [cond_eq_zero_of_meas_eq_zero h0, Measure.map_zero] at h2
  exact IsProbabilityMeasure.ne_zero (expMeasure (netRate p 1 / p.α 1)) h2.symm

example : exactMeasure path4 4 (survivalSet path4 4) ≠ 0 :=
  measure_survivalSet_ne_zero path4 path4_h1 (by norm_num) fun i _ _ => path4_nu i

/-- Conditional on survival, the limit of `Z_1(t) / e^t` has mean `α_1 / λ_1 = 2`. -/
example : ∃ V : Steps 4 → ℝ,
    (∀ᵐ ω ∂(exactMeasure path4 4)[|survivalSet path4 4],
      Tendsto (fun t => (cellCount path4 4 1 ω t : ℝ) / exp t) atTop (𝓝 (V ω))) ∧
    ∫ ω, V ω ∂(exactMeasure path4 4)[|survivalSet path4 4] = 2 := by
  obtain ⟨V, hlaw, hV⟩ := path4_limits
  refine ⟨V 1, hV.mono fun ω h => h.2.2.1, ?_⟩
  rw [hlaw.integral_eq_inv_of_expMeasure (by norm_num)]
  norm_num

/-- For any rates with `β_1 < α_1`, `ν_1 > 0`, and a less fit second type, the ratio of the first two populations tends to the
constant `ν_1 / (λ_1 - λ_2)`, almost surely on survival. -/
example (p : Rates) (h1 : p.β 1 < p.α 1) (hν : 0 < p.ν 1) (h2 : netRate p 2 < netRate p 1) :
    ∀ᵐ ω ∂(exactMeasure p 2)[|survivalSet p 2],
      Tendsto (fun t => (cellCount p 2 2 ω t : ℝ) / cellCount p 2 1 ω t) atTop
        (𝓝 (p.ν 1 / (netRate p 1 - netRate p 2))) := by
  obtain ⟨V, hV, -, hlt, -⟩ := exists_ae_tendsto_cellCount p h1 2 fun i hi hi2 => by
    obtain rfl : i = 1 := by omega
    exact hν
  have h2' : netRate p (1 + 1) < runMax p 1 := by rwa [runMax_one]
  filter_upwards [hV 1 le_rfl (by norm_num), hV 2 (by norm_num) le_rfl,
    hlt 1 le_rfl (by norm_num) h2'] with ω h3 h4 h5
  have hr : maxCount p 2 = maxCount p 1 := maxCount_succ_of_lt p h2'
  have hd : runMax p 2 = runMax p 1 := max_eq_left h2'.le
  have h6 := h4.2.div h3.2 h3.1.ne'
  have e : V 2 ω / V 1 ω = p.ν 1 / (netRate p 1 - netRate p 2) := by
    have := h3.1.ne'
    rw [h5, runMax_one]
    field_simp
  rw [e] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Pi.div_apply, hr, hd]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- The first three types of `path4` are no fitter than type `1`, so with
`hasLaw_expMeasure_of_fittest` the third limit is exponential of rate `ω_3⁻¹ = 2`. -/
example : ∃ V : Steps 3 → ℝ, HasLaw V (expMeasure 2)
      ((exactMeasure path4 3)[|survivalSet path4 3]) ∧
    ∀ᵐ ω ∂(exactMeasure path4 3)[|survivalSet path4 3],
      Tendsto (fun t => (cellCount path4 3 3 ω t : ℝ) / (t * exp t)) atTop (𝓝 (V ω)) := by
  obtain ⟨V, hV, hV1, hlt, heq⟩ :=
    exists_ae_tendsto_cellCount path4 path4_h1 3 fun i _ _ => path4_nu i
  have hfit : ∀ i, 1 ≤ i → i ≤ 3 → netRate path4 i ≤ netRate path4 1 := by
    intro i hi hi3
    interval_cases i
    · exact le_rfl
    · rw [netRate_one, netRate_two]; norm_num
    · rw [netRate_one, netRate_three]
  have hlaw := hasLaw_expMeasure_of_fittest path4 path4_h1 (fun i _ _ => path4_nu i) hfit V
    (hV1 (by norm_num)) hlt heq 3 (by norm_num) le_rfl
  have hs : (scale path4 3)⁻¹ = 2 := by
    have hα : (path4.α 1 : ℝ) = 2 := by simp [path4]
    have hν : ∀ i, (path4.ν i : ℝ) = 1 / 2 := fun i => by simp [path4]
    rw [scale_succ path4 (by norm_num : 1 ≤ 2), scale_succ path4 le_rfl, scale_one, netRate_one,
      netRate_two, netRate_three, runMax_path4_one, runMax_path4_two, maxCount_path4_two, hα, hν,
      hν]
    norm_num
  rw [hs] at hlaw
  refine ⟨V 3, hlaw, ?_⟩
  filter_upwards [hV 3 (by norm_num) le_rfl] with ω h
  simpa [maxCount_path4_three, runMax_path4_three] using h.2

end DomainsTest.Biology.CancerGenomics.SequentialMutantsExistsAeTendstoCellCount
