/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RenewalProcessesComplete

/-!
# Tests for renewal process specification

Concrete positive test of `renewalProcess_specification` (deterministic unit-gap renewal process),
plus a negative boundary test showing that dropping the strict-positivity probability assumption
$P(X_1 > 0) > 0$ breaks the specification.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open MathlibExt.Probability.RenewalProcessesWanted

namespace MathlibExtTest.Probability.RenewalProcessesComplete

/-- Deterministic renewal process with unit interarrival gaps $X_n \equiv 1$ on `Unit`. -/
noncomputable def constOneRenewal : RenewalProcess (Measure.dirac ()) where
  gap := fun _ _ => (1 : ℝ)
  measurable_gap := fun _ => measurable_const
  gap_nonneg := fun _ _ => zero_le_one
  indep_gap := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · have h1 : (⋂ i ∈ S, (fun _ : Unit => (1 : ℝ)) ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩; simpa using h
      have h2 : ∀ i ∈ S, (Measure.dirac () : Measure Unit) ((fun _ : Unit => (1 : ℝ)) ⁻¹' sets i) =
          1 := fun i hi => by
        have : (fun _ : Unit => (1 : ℝ)) ⁻¹' sets i = Set.univ := by
          ext ⟨⟩; simpa using h i hi
        rw [this, measure_univ]
      rw [h1, measure_univ, Finset.prod_eq_one h2]
    · push Not at h
      obtain ⟨i₀, hi₀, hni₀⟩ := h
      have h1 : (⋂ i ∈ S, (fun _ : Unit => (1 : ℝ)) ⁻¹' sets i) = ∅ := by
        ext ⟨⟩; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, hni₀⟩
      have h2 : (Measure.dirac () : Measure Unit) ((fun _ : Unit => (1 : ℝ)) ⁻¹' sets i₀) = 0 := by
        have : (fun _ : Unit => (1 : ℝ)) ⁻¹' sets i₀ = ∅ := by ext ⟨⟩; simpa using hni₀
        rw [this, measure_empty]
      rw [h1, measure_empty, Finset.prod_eq_zero hi₀ h2]
  identDistrib_gap := fun _ => IdentDistrib.refl measurable_const.aemeasurable
  measure_gap_pos := by
    have h : {ω : Unit | (0 : ℝ) < 1} = Set.univ := by ext; simp
    rw [h, measure_univ]
    exact zero_lt_one

/-- Positive nonzero test for `renewalProcess_specification`: on `constOneRenewal`,
$\mathbb{E}[X_1] = 1$, the process is positive recurrent with rate $1$, and the $n$-th epoch is
$n$ with count $3$ at $t = 3$. -/
theorem constOneRenewal_spec :
    constOneRenewal.meanGap = 1 ∧
    constOneRenewal.IsPositiveRecurrent ∧
    constOneRenewal.rate = 1 ∧
    PoissonProcess.arrivalTime constOneRenewal.gap 3 () = 3 ∧
    PoissonProcess.count constOneRenewal.gap 3 () = 3 := by
  have hspec := renewalProcess_specification constOneRenewal
  have hmean : constOneRenewal.meanGap = 1 := by
    rw [constOneRenewal.meanGap_eq_of_integrable (integrable_const 1)]
    simp [constOneRenewal]
  have hpos_rec : constOneRenewal.IsPositiveRecurrent :=
    hspec.2.2.2.2.1.2 ⟨by rw [hmean]; exact zero_lt_one, by rw [hmean]; exact ENNReal.one_lt_top⟩
  have hrate : constOneRenewal.rate = 1 := by
    have h1 := hspec.2.2.2.1.2
    rw [hmean, inv_one] at h1
    have hnn := hspec.2.2.2.1.1
    simpa [ENNReal.ofReal_eq_one] using h1
  have harr : PoissonProcess.arrivalTime constOneRenewal.gap 3 () = 3 := by
    simp [PoissonProcess.arrivalTime, constOneRenewal]
  have hcnt : PoissonProcess.count constOneRenewal.gap 3 () = 3 := by
    have hae := hspec.2.1
    rw [ae_dirac_iff MeasurableSet.of_discrete] at hae
    have hiff := (hae.2 3).2.2.1
    have hle : 3 ≤ PoissonProcess.count constOneRenewal.gap 3 () := by
      refine (hiff 3).1 ?_
      rw [harr]
      norm_num
    have hlt : ¬ (4 ≤ PoissonProcess.count constOneRenewal.gap 3 ()) := by
      intro h4
      have h4' := (hiff 4).2 h4
      simp [PoissonProcess.arrivalTime, constOneRenewal] at h4'
      norm_num at h4'
    omega
  exact ⟨hmean, hpos_rec, hrate, harr, hcnt⟩

/-- Negative boundary test: dropping ONLY $P(X_1 > 0) > 0$ (taking constant zero gaps
$X_n \equiv 0$ on `Unit`, which are still measurable, nonnegative, independent, and identically
distributed) violates the conclusion of `renewalProcess_specification`: the epochs stay at $0$
(failing divergence to $\infty$), the renewal set at $t = 0$ is infinite, and the mean gap is
$0$ rather than strictly positive. -/
theorem zeroGap_fails_specification :
    ¬ Tendsto (fun n => PoissonProcess.arrivalTime (fun _ (_ : Unit) => (0 : ℝ)) n ()) atTop atTop ∧
    ¬ {n : ℕ | 1 ≤ n ∧
        PoissonProcess.arrivalTime (fun _ (_ : Unit) => (0 : ℝ)) n () ≤ (0 : ℝ≥0)}.Finite ∧
    ∫⁻ _ : Unit, ENNReal.ofReal (0 : ℝ) ∂(Measure.dirac ()) = 0 := by
  have harr0 : ∀ n : ℕ, PoissonProcess.arrivalTime (fun _ (_ : Unit) => (0 : ℝ)) n () = 0 := by
    intro n; simp [PoissonProcess.arrivalTime]
  refine ⟨?_, ?_, by simp⟩
  · simp_rw [harr0]
    intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (eventually_gt_atTop (1 : ℝ)))
    linarith [hN N le_rfl]
  · simp_rw [harr0]
    have hset : {n : ℕ | 1 ≤ n ∧ (0 : ℝ) ≤ ((0 : ℝ≥0) : ℝ)} = Set.Ici 1 := by
      ext n; simp
    rw [hset]
    exact Set.Ici_infinite 1

end MathlibExtTest.Probability.RenewalProcessesComplete
