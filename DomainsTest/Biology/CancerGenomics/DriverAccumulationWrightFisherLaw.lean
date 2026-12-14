/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisherLaw

/-!
# Tests for `DriverAccumulationWrightFisherLaw`

Provides:
1. A positive nonzero test for `pathLaw_transition` at $t = 0$, $d = 2$, $k = 1$, $u = 1/2$,
   $s = 1$, $N \equiv 1$, $m_0 = (1, 0)$, $A = \{\text{fun } \_ \Rightarrow m_0\}$, and
   $b = (1, 0)$, proving both the transition identity and exact positive mass $1 / 4 > 0$.
2. A positive nonzero test for `genotypeClassCounts_offspring` with $n = 1$, $m = 1$,
   $z_0 = (\text{false}, \text{false})$ ($0 < k = 1$), proving exact equality of measures and
   positive singleton mass $1 / 4 > 0$ at $(1, 0)$.
3. A genuine negative boundary test for `genotypeClassCounts_offspring` dropping only
   `hz : ∀ a, driverCount P.d (z a) < P.k`: with $d = 2, k = 1, u = 1/2, s = 1, n = 2, m = 1$,
   $z_0 = (\text{false}, \text{false})$ ($0$ drivers) and $z_1 = (\text{true}, \text{true})$
   ($2$ drivers $> k = 1$), the microscopic offspring mass at class $0$ is
   $\frac{1}{5} \cdot \frac{1}{4} = \frac{1}{20}$, whereas the macroscopic `nextGenLaw` mass is
   $\frac{1}{3} \cdot \frac{1}{4} = \frac{1}{12} \ne \frac{1}{20}$.
-/

namespace DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherLaw

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open WantedExt.Biology.DriverAccumulationWrightFisherWanted
open scoped ENNReal

private noncomputable abbrev testParams : Params where
  d := 2
  k := 1
  u := 1 / 2
  s := 1
  one_le_k := le_rfl
  k_le_d := by decide
  u_pos := by norm_num
  u_lt_one := by norm_num
  s_nonneg := by norm_num

private abbrev state0 : Fin 2 → ℕ := ![1, 0]

private lemma sum_state0 : ∑ i : Fin 2, state0 i = 1 := by
  simp [state0, Fin.sum_univ_two]

private lemma classProb_state0_zero :
    classProb testParams (freq state0) 0 = 1 / 4 := by
  simp [classProb, relFitness, meanAbsoluteFitness, freq, childClassProb,
    Fin.sum_univ_two, state0]
  norm_num

/-- Positive nonzero test for `pathLaw_transition`: at $t = 0$, $N \equiv 1$, $m_0 = (1, 0)$,
$A = \{ \text{fun } \_ \Rightarrow m_0 \}$, $b = (1, 0)$, the transition probability equals the
exact positive value $1 / 4$. -/
example :
    pathLaw testParams (fun _ => 1) state0
        {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _) ∧ ω 1 = state0} =
      ∫⁻ ω in {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _)},
        nextGenLaw testParams 1 (ω 0) state0 ∂pathLaw testParams (fun _ => 1) state0 ∧
    (0 : ℝ≥0∞) < pathLaw testParams (fun _ => 1) state0
        {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _) ∧ ω 1 = state0} := by
  have hEq := pathLaw_transition testParams (fun _ => 1) state0 0 {fun _ => state0} state0
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hae : ∀ᵐ ω ∂pathLaw testParams (fun _ => 1) state0,
      ω ∈ {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _)} := by
    filter_upwards [ae_eval_zero_pathLaw testParams (fun _ => 1) state0] with ω hω
    simp only [Set.mem_singleton_iff]
    funext r
    fin_cases r
    exact hω
  have hset_eq : (∫⁻ ω in {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _)},
      nextGenLaw testParams 1 (ω 0) state0 ∂pathLaw testParams (fun _ => 1) state0) =
      nextGenLaw testParams 1 state0 state0 := by
    have hcongr : ∀ᵐ ω ∂(pathLaw testParams (fun _ => 1) state0).restrict
        {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _)},
        nextGenLaw testParams 1 (ω 0) state0 = nextGenLaw testParams 1 state0 state0 := by
      filter_upwards [ae_restrict_of_ae (ae_eval_zero_pathLaw testParams (fun _ => 1) state0)]
        with ω hω
      rw [hω]
    have hmeas_one : pathLaw testParams (fun _ => 1) state0
        {ω | (fun r : Fin 1 => ω r.val) ∈ ({fun _ => state0} : Set _)} = 1 := by
      rw [← measure_univ (μ := pathLaw testParams (fun _ => 1) state0)]
      exact measure_congr (ae_eq_univ.2 hae)
    rw [lintegral_congr_ae hcongr, setLIntegral_const, hmeas_one, mul_one]
  rw [hset_eq, nextGenLaw_apply testParams 1 (by rw [sum_state0]; decide) state0,
    multinomialReal_eq_factorial_div sum_state0]
  have hval : (1 : ℕ).factorial / (∏ i : Fin 2, ((state0 i).factorial : ℝ)) *
      ∏ i : Fin 2, classProb testParams (freq state0) i ^ state0 i = 1 / 4 := by
    simp only [Fin.prod_univ_two, state0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      pow_one, pow_zero, one_mul, classProb_state0_zero]
  rw [hval]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- Positive nonzero test for `genotypeClassCounts_offspring`: for $n = 1$, $m = 1$,
$z_0 = (\text{false}, \text{false})$ ($0 < k = 1$), the pushed-forward offspring class counts
equal `nextGenLaw`, with strictly positive mass $1 / 4$ at $(1, 0)$. -/
example :
    let z : Fin 1 → Fin 2 → Bool := fun _ _ => false
    Measure.map (genotypeClassCounts testParams.d testParams.k 1)
        (Measure.pi fun _ : Fin 1 => genotypeOffspringLaw testParams 1 z) =
      (nextGenLaw testParams 1 (genotypeClassCounts testParams.d testParams.k 1 z)).toMeasure ∧
    (0 : ℝ≥0∞) < Measure.map (genotypeClassCounts testParams.d testParams.k 1)
        (Measure.pi fun _ : Fin 1 => genotypeOffspringLaw testParams 1 z) {state0} := by
  intro z
  have hz : ∀ a : Fin 1, driverCount testParams.d (z a) < testParams.k := fun a => by
    fin_cases a; decide
  have hEq := genotypeClassCounts_offspring testParams 1 1 z zero_lt_one zero_lt_one hz
  refine ⟨hEq, ?_⟩
  have hc : genotypeClassCounts testParams.d testParams.k 1 z = state0 := by
    ext j
    fin_cases j <;> decide
  rw [hEq, hc, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton state0),
    nextGenLaw_apply testParams 1 (by rw [sum_state0]; decide) state0,
    multinomialReal_eq_factorial_div sum_state0]
  have hval : (1 : ℕ).factorial / (∏ i : Fin 2, ((state0 i).factorial : ℝ)) *
      ∏ i : Fin 2, classProb testParams (freq state0) i ^ state0 i = 1 / 4 := by
    simp only [Fin.prod_univ_two, state0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      pow_one, pow_zero, one_mul, classProb_state0_zero]
  rw [hval]
  exact ENNReal.ofReal_pos.2 (by norm_num)

/-- Genuine negative boundary test for `genotypeClassCounts_offspring`: dropping only
`hz : ∀ a, driverCount P.d (z a) < P.k` (keeping $n = 2 > 0$, $m = 1 > 0$, $d = 2$, $k = 1$,
$u = 1/2$, $s = 1$), with $z_0 = (\text{false}, \text{false})$ ($0$ drivers) and
$z_1 = (\text{true}, \text{true})$ ($2$ drivers $> k$), the offspring class-0 mass is
$\frac{1}{20} \ne \frac{1}{12}$, so the measures are not equal. -/
example :
    let z : Fin 2 → Fin 2 → Bool := ![fun _ => false, fun _ => true]
    Measure.map (genotypeClassCounts testParams.d testParams.k 1)
        (Measure.pi fun _ : Fin 1 => genotypeOffspringLaw testParams 2 z) ≠
      (nextGenLaw testParams 1 (genotypeClassCounts testParams.d testParams.k 2 z)).toMeasure := by
  intro z hEq
  have hsing := congrArg (fun μ => μ {state0}) hEq
  have hc : genotypeClassCounts testParams.d testParams.k 2 z = ![1, 1] := by
    ext j
    fin_cases j <;> decide
  have hRHS : (nextGenLaw testParams 1
      (genotypeClassCounts testParams.d testParams.k 2 z)).toMeasure {state0} =
      ENNReal.ofReal (1 / 12) := by
    rw [hc, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton state0),
      nextGenLaw_apply testParams 1 (by decide) state0,
      multinomialReal_eq_factorial_div sum_state0]
    congr 1
    simp [Fin.prod_univ_two, state0, classProb, relFitness, meanAbsoluteFitness, freq,
      childClassProb, Fin.sum_univ_two]
    norm_num
  have hLHS : Measure.map (genotypeClassCounts testParams.d testParams.k 1)
      (Measure.pi fun _ : Fin 1 => genotypeOffspringLaw testParams 2 z) {state0} =
      ENNReal.ofReal (1 / 20) := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton state0)]
    have hpre : genotypeClassCounts testParams.d testParams.k 1 ⁻¹' {state0} =
        Set.univ.pi fun _ : Fin 1 => ({fun _ => false} : Set (Fin 2 → Bool)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · intro hf r
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr
        have h0 : genotypeClassCounts testParams.d testParams.k 1 f 0 = 1 := by
          rw [hf]; rfl
        simp only [genotypeClassCounts, histogram, card_eq_one] at h0
        rcases h0 with ⟨r0, hr0⟩
        have hmem : (0 : Fin 1) ∈ univ.filter fun r : Fin 1 =>
            errorClass testParams.d testParams.k (f r) = 0 := by
          have : r0 = 0 := Subsingleton.elim r0 0
          rw [hr0, this]; exact mem_singleton_self 0
        simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, errorClass, testParams,
          Fin.val_zero, Nat.min_eq_zero_iff] at hmem
        have hdc : driverCount 2 (f 0) = 0 := by omega
        simp only [driverCount, card_eq_zero, filter_eq_empty_iff] at hdc
        ext a
        cases hfa : f 0 a
        · rfl
        · exact (hdc (mem_univ a) hfa).elim
      · intro hf
        have hf_eq : f = fun _ _ => false := by
          funext r a
          exact congrFun (hf r) a
        subst hf_eq
        ext j
        fin_cases j <;> decide
    have : IsFiniteMeasure (genotypeOffspringLaw testParams 2 z) := (isFiniteMeasure_iff _).2 <| by
      unfold genotypeOffspringLaw
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine ENNReal.sum_lt_top.2 fun a _ => ?_
      rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    rw [hpre, Measure.pi_pi, Fin.prod_univ_one]
    unfold genotypeOffspringLaw
    rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two]
    have hdc0 : driverCount testParams.d (z 0) = 0 := by decide
    have hdc1 : driverCount testParams.d (z 1) = 2 := by decide
    have hsum_w : ∑ b : Fin 2, (1 + testParams.s) ^ driverCount testParams.d (z b) = 5 := by
      rw [Fin.sum_univ_two, hdc0, hdc1]
      norm_num
    have hmap1 : Measure.map (fun η : Fin 2 → Bool => fun gene => z 1 gene || η gene)
        (Measure.pi fun _ : Fin 2 =>
          bernoulliMeasure true false (⟨testParams.u, testParams.u_pos.le,
            testParams.u_lt_one.le⟩ : unitInterval)) {fun _ => false} = 0 := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hempty : (fun η : Fin 2 → Bool => fun gene => z 1 gene || η gene) ⁻¹'
          {fun _ => false} = ∅ := by
        ext η
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        have h0 := congrFun h 0
        simp [z] at h0
      rw [hempty, measure_empty]
    have hmap0 : Measure.map (fun η : Fin 2 → Bool => fun gene => z 0 gene || η gene)
        (Measure.pi fun _ : Fin 2 =>
          bernoulliMeasure true false (⟨testParams.u, testParams.u_pos.le,
            testParams.u_lt_one.le⟩ : unitInterval)) {fun _ => false} =
        ENNReal.ofReal (1 / 4) := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      have hpre0 : (fun η : Fin 2 → Bool => fun gene => z 0 gene || η gene) ⁻¹'
          {fun _ => false} = Set.univ.pi fun _ : Fin 2 => ({false} : Set Bool) := by
        ext η; simp [z, funext_iff]
      rw [hpre0, Measure.pi_pi, Fin.prod_univ_two]
      have hber : bernoulliMeasure true false
          (⟨testParams.u, testParams.u_pos.le, testParams.u_lt_one.le⟩ : unitInterval)
          {false} = ENNReal.ofReal (1 / 2) := by
        rw [bernoulliMeasure_apply _ (measurableSet_singleton false)]
        simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte,
          ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1
        ext
        simp [unitInterval.symm]
        norm_num
      rw [hber, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    simp only [smul_apply, smul_eq_mul, hsum_w, hdc0, hmap0, hmap1, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hLHS, hRHS] at hsing
  have h12 : (1 / 20 : ℝ) = 1 / 12 :=
    (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 hsing
  norm_num at h12

end DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherLaw
