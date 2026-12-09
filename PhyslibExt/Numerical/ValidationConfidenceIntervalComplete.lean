/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Numerical.ValidationConfidenceInterval
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Distributions.StudentT
import MathlibExt.Probability.Statistics.NormalTheory
import MathlibExt.Probability.Statistics.Slutsky

/-!
# Asymptotic coverage of the validation confidence interval

The finite-sample normal law is proved in `PhyslibExt.Numerical.ValidationConfidenceInterval`.
For i.i.d. samples, normal or not, with finite, positive variance, the desired limit uses the
first `n` observations, the actual sample standard deviation, and the actual Student t critical
point for that `n`. Neither a known population scale nor a normal critical point is substituted.

## References

* W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and
  Experiment: Validation Metrics*, SAND2005-4302, §4.1.1–4.1.2.
-/

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal

/-! ### Student-t quantile convergence -/

private lemma integral_id_chiSquareMeasure {k : ℕ} (hk : 0 < k) :
    ∫ x : ℝ, x ∂chiSquareMeasure k = (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure (a := (k : ℝ) / 2) (b := 1 / 2) (c := 0)
    (by positivity) (by norm_num) (by norm_num) 1
  simp only [pow_one, zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero,
    ascPochhammer_one, Polynomial.eval_X, Nat.cast_one] at h
  rw [chiSquareMeasure, h, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
  have hpow : ((1 / 2 : ℝ) ^ ((k : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

private lemma integral_sq_chiSquareMeasure {k : ℕ} (hk : 0 < k) :
    ∫ x : ℝ, x ^ 2 ∂chiSquareMeasure k = (k : ℝ) * ((k : ℝ) + 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure (a := (k : ℝ) / 2) (b := 1 / 2) (c := 0)
    (by positivity) (by norm_num) (by norm_num) 2
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero, ascPochhammer_succ_right,
    ascPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_one, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at h
  rw [chiSquareMeasure, h, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_two]
  have hpow : ((1 / 2 : ℝ) ^ ((k : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp

private lemma chiSquareMeasure_div_sub_one_gt_le {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    (chiSquareMeasure k).real {v : ℝ | δ < |v / (k : ℝ) - 1|} ≤ 2 / ((k : ℝ) * δ ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : IsProbabilityMeasure (chiSquareMeasure k) := isProbabilityMeasure_chiSquareMeasure hk
  have h1 : Integrable (fun x : ℝ => x) (chiSquareMeasure k) :=
    integrable_id_gammaMeasure (by positivity) (by norm_num)
  have h2 : Integrable (fun x : ℝ => x ^ 2) (chiSquareMeasure k) :=
    integrable_sq_gammaMeasure (by positivity) (by norm_num)
  have h2' : Integrable (fun v : ℝ => (k : ℝ)⁻¹ ^ 2 * v ^ 2) (chiSquareMeasure k) :=
    h2.const_mul _
  have h1' : Integrable (fun v : ℝ => 2 * (k : ℝ)⁻¹ * v) (chiSquareMeasure k) :=
    h1.const_mul _
  have hsub' : Integrable (fun v : ℝ => (k : ℝ)⁻¹ ^ 2 * v ^ 2 - 2 * (k : ℝ)⁻¹ * v)
      (chiSquareMeasure k) := h2'.sub h1'
  have hInt : Integrable (fun v : ℝ => (v / (k : ℝ) - 1) ^ 2) (chiSquareMeasure k) := by
    have heq : (fun v : ℝ => (v / (k : ℝ) - 1) ^ 2) =
        fun v => (k : ℝ)⁻¹ ^ 2 * v ^ 2 - 2 * (k : ℝ)⁻¹ * v + 1 := by
      ext v; ring
    rw [heq]
    exact hsub'.add (integrable_const 1)
  have hval : ∫ v : ℝ, (v / (k : ℝ) - 1) ^ 2 ∂chiSquareMeasure k = 2 / (k : ℝ) := by
    have heq : (fun v : ℝ => (v / (k : ℝ) - 1) ^ 2) =
        fun v => (k : ℝ)⁻¹ ^ 2 * v ^ 2 - 2 * (k : ℝ)⁻¹ * v + 1 := by
      ext v; ring
    rw [heq, integral_add hsub' (integrable_const 1),
      integral_sub h2' h1', integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_sq_chiSquareMeasure hk,
      integral_id_chiSquareMeasure hk]
    field_simp
    ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := chiSquareMeasure k)
    (ae_of_all _ fun v => sq_nonneg (v / (k : ℝ) - 1)) hInt (δ ^ 2)
  have hsub : {v : ℝ | δ < |v / (k : ℝ) - 1|} ⊆ {v : ℝ | δ ^ 2 ≤ (v / (k : ℝ) - 1) ^ 2} := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rw [← sq_abs (v / (k : ℝ) - 1)]
    exact pow_le_pow_left₀ hδ.le hv.le 2
  have hmono : (chiSquareMeasure k).real {v : ℝ | δ < |v / (k : ℝ) - 1|} ≤
      (chiSquareMeasure k).real {v : ℝ | δ ^ 2 ≤ (v / (k : ℝ) - 1) ^ 2} :=
    measureReal_mono hsub
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [hval] at hmarkov
  have hdiv : (chiSquareMeasure k).real {v : ℝ | δ ^ 2 ≤ (v / (k : ℝ) - 1) ^ 2} ≤
      (2 / (k : ℝ)) / δ ^ 2 := by
    rw [le_div_iff₀ hδ2, mul_comm]
    exact hmarkov
  calc (chiSquareMeasure k).real {v : ℝ | δ < |v / (k : ℝ) - 1|}
      ≤ (2 / (k : ℝ)) / δ ^ 2 := hmono.trans hdiv
    _ = 2 / ((k : ℝ) * δ ^ 2) := by rw [div_div]

private lemma cdf_studentTMeasure_bounds {k : ℕ} (hk : 0 < k) {x δ : ℝ} (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    cdf (gaussianReal 0 1) (x * Real.sqrt (1 - δ)) -
        (chiSquareMeasure k).real {v : ℝ | δ < |v / (k : ℝ) - 1|} ≤
      cdf (studentTMeasure k) x ∧
    cdf (studentTMeasure k) x ≤
      cdf (gaussianReal 0 1) (x * Real.sqrt (1 + δ)) +
        (chiSquareMeasure k).real {v : ℝ | δ < |v / (k : ℝ) - 1|} := by
  have : IsProbabilityMeasure (chiSquareMeasure k) := isProbabilityMeasure_chiSquareMeasure hk
  have : IsProbabilityMeasure (studentTMeasure k) := isProbabilityMeasure_studentTMeasure hk
  set Q : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (chiSquareMeasure k) with hQ_def
  have hZ : HasLaw Prod.fst (gaussianReal 0 1) Q :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp)⟩
  have hV : HasLaw Prod.snd (chiSquareMeasure k) Q :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp)⟩
  have hZV : IndepFun Prod.fst Prod.snd Q := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [hQ_def]
  have hmap : Q.map (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / (k : ℝ))) = studentTMeasure k :=
    map_div_sqrt_chiSquare_eq_studentT hk hZ hV hZV
  have hg : Measurable (fun p : ℝ × ℝ => p.1 / Real.sqrt (p.2 / (k : ℝ))) := by fun_prop
  have hcdf_t : cdf (studentTMeasure k) x =
      Q.real {p : ℝ × ℝ | p.1 / Real.sqrt (p.2 / (k : ℝ)) ≤ x} := by
    rw [cdf_eq_real, ← hmap, measureReal_def, Measure.map_apply hg measurableSet_Iic,
      ← measureReal_def]
    rfl
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | δ < |p.2 / (k : ℝ) - 1|} with hB_def
  have hB_meas : MeasurableSet B := by
    refine measurableSet_lt measurable_const ?_
    fun_prop
  have hB_prob : Q.real B = (chiSquareMeasure k).real {v : ℝ | δ < |v / (k : ℝ) - 1|} := by
    have hpre : B = Prod.snd ⁻¹' {v : ℝ | δ < |v / (k : ℝ) - 1|} := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd
      (measurableSet_lt measurable_const (by fun_prop)), hV.map_eq, ← measureReal_def]
  have hE_prob : ∀ r : ℝ, Q.real {p : ℝ × ℝ | p.1 ≤ r} = cdf (gaussianReal 0 1) r := by
    intro r
    have hpre : {p : ℝ × ℝ | p.1 ≤ r} = Prod.fst ⁻¹' Set.Iic r := rfl
    rw [hpre, cdf_eq_real, measureReal_def, ← Measure.map_apply measurable_fst measurableSet_Iic,
      hZ.map_eq, ← measureReal_def]
  have h1sub : 0 < 1 - δ := by linarith
  have h1add : 0 < 1 + δ := by linarith
  constructor
  · have hsub : {p : ℝ × ℝ | p.1 ≤ x * Real.sqrt (1 - δ)} ⊆
        {p : ℝ × ℝ | p.1 / Real.sqrt (p.2 / (k : ℝ)) ≤ x} ∪ B := by
      intro p hp
      by_cases hBp : p ∈ B
      · exact Or.inr hBp
      · left
        simp only [hB_def, Set.mem_ofPred_eq, not_lt, abs_le] at hBp
        have hv_ge : 1 - δ ≤ p.2 / (k : ℝ) := by linarith [hBp.1]
        have hs_ge : Real.sqrt (1 - δ) ≤ Real.sqrt (p.2 / (k : ℝ)) := Real.sqrt_le_sqrt hv_ge
        have hs_pos : 0 < Real.sqrt (p.2 / (k : ℝ)) :=
          lt_of_lt_of_le (Real.sqrt_pos.mpr h1sub) hs_ge
        rw [Set.mem_ofPred_eq, div_le_iff₀ hs_pos]
        exact (hp : p.1 ≤ x * Real.sqrt (1 - δ)).trans (mul_le_mul_of_nonneg_left hs_ge hx.le)
    have hle := (measureReal_mono (μ := Q) hsub).trans (measureReal_union_le _ _)
    rw [hE_prob, ← hcdf_t, hB_prob] at hle
    linarith
  · have hsub : {p : ℝ × ℝ | p.1 / Real.sqrt (p.2 / (k : ℝ)) ≤ x} ⊆
        {p : ℝ × ℝ | p.1 ≤ x * Real.sqrt (1 + δ)} ∪ B := by
      intro p hp
      by_cases hBp : p ∈ B
      · exact Or.inr hBp
      · left
        simp only [hB_def, Set.mem_ofPred_eq, not_lt, abs_le] at hBp
        have hv_ge : 1 - δ ≤ p.2 / (k : ℝ) := by linarith [hBp.1]
        have hv_le : p.2 / (k : ℝ) ≤ 1 + δ := by linarith [hBp.2]
        have hs_pos : 0 < Real.sqrt (p.2 / (k : ℝ)) :=
          Real.sqrt_pos.mpr (lt_of_lt_of_le h1sub hv_ge)
        have hs_le : Real.sqrt (p.2 / (k : ℝ)) ≤ Real.sqrt (1 + δ) := Real.sqrt_le_sqrt hv_le
        rw [Set.mem_ofPred_eq, div_le_iff₀ hs_pos] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left hs_le hx.le)
    have hle := (measureReal_mono (μ := Q) hsub).trans (measureReal_union_le _ _)
    rw [← hcdf_t, hE_prob, hB_prob] at hle
    exact hle

private lemma tendsto_cdfQuantile_studentTMeasure {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun k : ℕ => cdfQuantile (studentTMeasure k) u) atTop
      (𝓝 (cdfQuantile (gaussianReal 0 1) u)) := by
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  set z := cdfQuantile (gaussianReal 0 1) u with hz_def
  have hΦz : cdf (gaussianReal 0 1) z = u :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu01
  have hz_pos : 0 < z := by
    by_contra hle
    have h1 : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) 0 :=
      monotone_cdf _ (not_lt.mp hle)
    rw [hΦz, cdf_gaussianReal_zero] at h1
    linarith [hu.1]
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) := continuous_cdf_gaussianReal 0 one_ne_zero
  have hΦ_strict : StrictMono (cdf (gaussianReal 0 1)) := strictMono_cdf_gaussianReal 0 one_ne_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := min (ε / 2) (z / 2) with hε'_def
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos hz_pos)
  have hx1_pos : 0 < z - ε' := by linarith [min_le_right (ε / 2) (z / 2)]
  have hx2_pos : 0 < z + ε' := by linarith
  -- Upper tail: find δ₁ ∈ (0, 1) with Φ((z - ε') * √(1 + δ₁)) < u
  have hlt1 : cdf (gaussianReal 0 1) (z - ε') < u := by
    rw [← hΦz]; exact hΦ_strict (by linarith)
  have htend1 : Tendsto (fun δ : ℝ => cdf (gaussianReal 0 1) ((z - ε') * Real.sqrt (1 + δ)))
      (𝓝 0) (𝓝 (cdf (gaussianReal 0 1) (z - ε'))) := by
    have hcont : Continuous (fun δ : ℝ =>
        cdf (gaussianReal 0 1) ((z - ε') * Real.sqrt (1 + δ))) :=
      hΦ_cont.comp (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add
        continuous_id)))
    simpa using hcont.tendsto 0
  have hev1 : ∀ᶠ δ in 𝓝 (0 : ℝ),
      cdf (gaussianReal 0 1) ((z - ε') * Real.sqrt (1 + δ)) < u :=
    htend1.eventually (gt_mem_nhds hlt1)
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.eventually_nhds_iff.mp hev1
  set δ1 := min (r1 / 2) (1 / 2 : ℝ) with hδ1_def
  have hδ1_pos : 0 < δ1 := lt_min (half_pos hr1_pos) (by norm_num)
  have hδ1_lt1 : δ1 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hΦ1_lt : cdf (gaussianReal 0 1) ((z - ε') * Real.sqrt (1 + δ1)) < u :=
    hr1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ1_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr1_pos))
  -- Lower tail: find δ₂ ∈ (0, 1) with u < Φ((z + ε') * √(1 - δ₂))
  have hlt2 : u < cdf (gaussianReal 0 1) (z + ε') := by
    rw [← hΦz]; exact hΦ_strict (by linarith)
  have htend2 : Tendsto (fun δ : ℝ => cdf (gaussianReal 0 1) ((z + ε') * Real.sqrt (1 - δ)))
      (𝓝 0) (𝓝 (cdf (gaussianReal 0 1) (z + ε'))) := by
    have hcont : Continuous (fun δ : ℝ =>
        cdf (gaussianReal 0 1) ((z + ε') * Real.sqrt (1 - δ))) :=
      hΦ_cont.comp (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
        continuous_id)))
    simpa using hcont.tendsto 0
  have hev2 : ∀ᶠ δ in 𝓝 (0 : ℝ),
      u < cdf (gaussianReal 0 1) ((z + ε') * Real.sqrt (1 - δ)) :=
    htend2.eventually (lt_mem_nhds hlt2)
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.eventually_nhds_iff.mp hev2
  set δ2 := min (r2 / 2) (1 / 2 : ℝ) with hδ2_def
  have hδ2_pos : 0 < δ2 := lt_min (half_pos hr2_pos) (by norm_num)
  have hδ2_lt1 : δ2 < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hΦ2_gt : u < cdf (gaussianReal 0 1) ((z + ε') * Real.sqrt (1 - δ2)) :=
    hr2 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ2_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr2_pos))
  -- Choose N large enough for both Markov bounds
  set gap1 := u - cdf (gaussianReal 0 1) ((z - ε') * Real.sqrt (1 + δ1))
  set gap2 := cdf (gaussianReal 0 1) ((z + ε') * Real.sqrt (1 - δ2)) - u
  have hgap1 : 0 < gap1 := sub_pos.mpr hΦ1_lt
  have hgap2 : 0 < gap2 := sub_pos.mpr hΦ2_gt
  obtain ⟨N1, hN1⟩ := exists_nat_gt (2 / (gap1 * δ1 ^ 2))
  obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / (gap2 * δ2 ^ 2))
  refine ⟨max 1 (max N1 N2), fun k hk => ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hk)
  have hk1 : (N1 : ℝ) ≤ k := by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk2 : (N2 : ℝ) ≤ k := by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hbound1 : 2 / ((k : ℝ) * δ1 ^ 2) < gap1 := by
    have hk_gt : 2 / (gap1 * δ1 ^ 2) < (k : ℝ) := lt_of_lt_of_le hN1 hk1
    rw [div_lt_iff₀ (by positivity)] at hk_gt ⊢
    linarith
  have hbound2 : 2 / ((k : ℝ) * δ2 ^ 2) < gap2 := by
    have hk_gt : 2 / (gap2 * δ2 ^ 2) < (k : ℝ) := lt_of_lt_of_le hN2 hk2
    rw [div_lt_iff₀ (by positivity)] at hk_gt ⊢
    linarith
  have : IsProbabilityMeasure (studentTMeasure k) := isProbabilityMeasure_studentTMeasure hk_pos
  have hlow : z - ε' ≤ cdfQuantile (studentTMeasure k) u := by
    have hupper := (cdf_studentTMeasure_bounds hk_pos hx1_pos hδ1_pos hδ1_lt1).2
    have hmark := chiSquareMeasure_div_sub_one_gt_le hk_pos hδ1_pos
    have hcdf_lt : cdf (studentTMeasure k) (z - ε') < u := by linarith
    by_contra hnot
    have hq_le : cdfQuantile (studentTMeasure k) u ≤ z - ε' := le_of_not_ge hnot
    have hu_le : u ≤ cdf (studentTMeasure k) (z - ε') :=
      (cdfQuantile_le_iff (studentTMeasure k) hu01).mp hq_le
    linarith
  have hhigh : cdfQuantile (studentTMeasure k) u ≤ z + ε' := by
    have hlower := (cdf_studentTMeasure_bounds hk_pos hx2_pos hδ2_pos hδ2_lt1).1
    have hmark := chiSquareMeasure_div_sub_one_gt_le hk_pos hδ2_pos
    have hu_le : u ≤ cdf (studentTMeasure k) (z + ε') := by linarith
    exact (cdfQuantile_le_iff (studentTMeasure k) hu01).mpr hu_le
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith

/-! ### Sample variance consistency and CLT coverage -/

private lemma sampleVarUnbiased_eq_moment_form (x : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun i : Fin n => x i) =
      ((n : ℝ) / ((n : ℝ) - 1)) *
        ((∑ i ∈ range n, (x i) ^ 2) / (n : ℝ) -
          ((∑ i ∈ range n, x i) / (n : ℝ)) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div,
    MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin]
  have hsum1 : (∑ i : Fin n, x i) = ∑ i ∈ range n, x i := Fin.sum_univ_eq_sum_range x n
  have hsum2 : (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2) =
      ∑ i ∈ range n, (x i - (∑ j ∈ range n, x j) / (n : ℝ)) ^ 2 := by
    rw [hsum1, Fin.sum_univ_eq_sum_range (fun i => (x i - (∑ j ∈ range n, x j) / (n : ℝ)) ^ 2) n]
  rw [hsum2]
  set s1 := ∑ i ∈ range n, x i
  set s2 := ∑ i ∈ range n, (x i) ^ 2
  have hexpand : ∑ i ∈ range n, (x i - s1 / (n : ℝ)) ^ 2 = s2 - s1 ^ 2 / (n : ℝ) := by
    have hterm : ∀ i ∈ range n,
        (x i - s1 / (n : ℝ)) ^ 2 = (x i) ^ 2 - 2 * (s1 / (n : ℝ)) * x i + (s1 / (n : ℝ)) ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hexpand]
  field_simp

private lemma hasLaw_sqrt_mul_std {c : ℝ} (hc : 0 ≤ c) :
    HasLaw (fun x : ℝ => Real.sqrt c * x) (gaussianReal 0 c.toNNReal) (gaussianReal 0 1) where
  aemeasurable := by fun_prop
  map_eq := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt hc, Real.coe_toNNReal _ hc]

private lemma gaussianReal_std_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

private lemma gaussianReal_std_Icc_real {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Set.Icc (-r) r) = 2 * cdf (gaussianReal 0 1) r - 1 := by
  have hneg : -r ≤ r := by linarith
  have hIcc_eq : Set.Icc (-r) r = {-r} ∪ Set.Ioc (-r) r := by
    ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hneg⟩
      · exact ⟨h1.le, h2⟩
  have hIic_eq : Set.Iic r = Set.Iic (-r) ∪ Set.Ioc (-r) r :=
    (Set.Iic_union_Ioc_eq_Iic hneg).symm
  have hdisj1 : Disjoint ({-r} : Set ℝ) (Set.Ioc (-r) r) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hdisj2 : Disjoint (Set.Iic (-r)) (Set.Ioc (-r) r) := Set.Iic_disjoint_Ioc le_rfl
  have h1 : (gaussianReal 0 1).real (Set.Icc (-r) r) =
      (gaussianReal 0 1).real (Set.Ioc (-r) r) := by
    rw [hIcc_eq, measureReal_union hdisj1 measurableSet_Ioc, measureReal_def,
      gaussianReal_std_singleton, ENNReal.toReal_zero, zero_add]
  have h2 : (gaussianReal 0 1).real (Set.Iic r) =
      (gaussianReal 0 1).real (Set.Iic (-r)) + (gaussianReal 0 1).real (Set.Ioc (-r) r) := by
    rw [hIic_eq, measureReal_union hdisj2 measurableSet_Ioc]
  rw [h1]
  rw [← cdf_eq_real, ← cdf_eq_real, cdf_gaussianReal_neg] at h2
  linarith

private lemma tendsto_measureReal_abs_le_of_tendstoInDistribution_std {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ}
    (hZ : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1))
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => P.real {ω | |Z n ω| ≤ r}) atTop
      (𝓝 (2 * cdf (gaussianReal 0 1) r - 1)) := by
  have hfront_sub : frontier (Set.Icc (-r) r) ⊆ {-r, r} := by
    rw [frontier_Icc (by linarith : -r ≤ r)]
  have hnull : (gaussianReal 0 1) (frontier (Set.Icc (-r) r)) = 0 := by
    refine measure_mono_null hfront_sub ?_
    rw [Set.insert_eq (-r) {r}, measure_union_null_iff]
    exact ⟨gaussianReal_std_singleton (-r), gaussianReal_std_singleton r⟩
  have hnull_map : ((gaussianReal 0 1).map (id : ℝ → ℝ)) (frontier (Set.Icc (-r) r)) = 0 := by
    simpa [Measure.map_id] using hnull
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hZ.tendsto hnull_map
  have hreal : Tendsto (fun n : ℕ => ((P.map (Z n)) (Set.Icc (-r) r)).toReal) atTop
      (𝓝 (((gaussianReal 0 1) (Set.Icc (-r) r)).toReal)) := by
    have hcont : ContinuousAt ENNReal.toReal
        (((gaussianReal 0 1).map (id : ℝ → ℝ)) (Set.Icc (-r) r)) :=
      ENNReal.continuousAt_toReal (measure_ne_top _ _)
    have h := hcont.tendsto.comp hport
    simpa only [Function.comp_def, ProbabilityMeasure.coe_mk, Measure.map_id] using h
  have hgoal : (fun n : ℕ => P.real {ω | |Z n ω| ≤ r}) =
      fun n => ((P.map (Z n)) (Set.Icc (-r) r)).toReal := by
    funext n
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hZ.forall_aemeasurable n)
      measurableSet_Icc]
    congr 2
    ext ω
    simp [abs_le]
  rw [← measureReal_def, gaussianReal_std_Icc_real hr] at hreal
  rwa [hgoal]

private lemma aemeasurable_sampleStdDev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (fun ω =>
      MathlibExt.Probability.ContinuousDistributions.sampleStdDev X n ω) P := by
  have hmean : AEMeasurable (fun ω =>
      MathlibExt.Probability.FiniteProbability.sampleMean (fun i : Fin n => X i ω)) P := by
    have heq : (fun ω =>
        MathlibExt.Probability.FiniteProbability.sampleMean (fun i : Fin n => X i ω)) =
        fun ω => (∑ i : Fin n, X i ω) / (Fintype.card (Fin n) : ℝ) := by
      ext ω
      exact MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div _
    rw [heq]
    exact (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n))
      fun i _ => hX i.val).div_const _
  have hvar : AEMeasurable (fun ω =>
      MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun i : Fin n => X i ω)) P := by
    have heq : (fun ω =>
        MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun i : Fin n => X i ω)) =
        fun ω => (∑ i : Fin n,
          (X i ω - MathlibExt.Probability.FiniteProbability.sampleMean
            (fun j : Fin n => X j ω)) ^ 2) / ((Fintype.card (Fin n) : ℝ) - 1) := by
      ext ω
      exact MathlibExt.Probability.FiniteProbability.sampleVarUnbiased_eq_sum_div _
    rw [heq]
    refine (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ => ?_).div_const _
    exact ((hX i.val).sub hmean).pow_const 2
  exact Real.continuous_sqrt.measurable.comp_aemeasurable hvar

/-- For an i.i.d. sequence of measurements with finite, positive variance, the coverage probability
of the validation interval for the fixed prediction minus the population mean tends to `1 - α`
for `0 < α < 1`. The interval uses the first `n` observations and the upper `α/2` Student t
critical point for `n - 1` degrees of freedom; values with `n < 2` do not affect the limit. -/
theorem validationInterval_coverage_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => P.real {ω | model - (∫ z, X 0 z ∂P) ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  set μ : ℝ := ∫ z, X 0 z ∂P with hμ_def
  set σ : ℝ := Real.sqrt (variance (X 0) P) with hσ_def
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hVar
  set u : ℝ := 1 - α / 2 with hu_def
  have hu_half : u ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  set z : ℝ := cdfQuantile (gaussianReal 0 1) u with hz_def
  have hΦz : cdf (gaussianReal 0 1) z = u :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero) hu01
  have hz_pos : 0 < z := by
    by_contra hle
    have h1 : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) 0 :=
      monotone_cdf _ (not_lt.mp hle)
    rw [hΦz, cdf_gaussianReal_zero] at h1
    linarith [hu_half.1]
  -- Step 1: Student-t quantile convergence t_{n-1, u} → z
  have htcrit_tend : Tendsto (fun n : ℕ => cdfQuantile (studentTMeasure (n - 1)) u) atTop (𝓝 z) :=
    (tendsto_cdfQuantile_studentTMeasure hu_half).comp
      (tendsto_sub_atTop_nat 1)
  -- Step 2: Almost sure convergence of sampleStdDev X n → σ via SLLN
  have hInt1 : Integrable (X 0) P := hSq.integrable one_le_two
  have hInt2 : Integrable (fun ω => (X 0 ω) ^ 2) P := hSq.integrable_sq
  have hSLLN1 : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (∑ i ∈ range n, X i ω) / (n : ℝ)) atTop (𝓝 μ) :=
    strong_law_ae_real X hInt1 (fun _ _ hij => hIndep.indepFun hij) hIdent
  have hSLLN2 : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (∑ i ∈ range n, (X i ω) ^ 2) / (n : ℝ)) atTop
        (𝓝 (∫ ω, (X 0 ω) ^ 2 ∂P)) :=
    strong_law_ae_real (fun i ω => (X i ω) ^ 2) hInt2
      (fun _ _ hij => (hIndep.indepFun hij).comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2))
      (fun i => (hIdent i).comp (measurable_id.pow_const 2))
  have hBessel : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h1
    have hinv : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / (n : ℝ))⁻¹) atTop (𝓝 (1⁻¹ : ℝ)) :=
      h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (Eventually.mono (eventually_ge_atTop 2) fun n hn => ?_)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hn).ne'
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp
  have hsd_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ =>
        MathlibExt.Probability.ContinuousDistributions.sampleStdDev X n ω) atTop (𝓝 σ) := by
    filter_upwards [hSLLN1, hSLLN2] with ω h1 h2
    have hvar_eq : variance (X 0) P = (∫ ω, (X 0 ω) ^ 2 ∂P) - μ ^ 2 := variance_eq_sub hSq
    have hvar_tend : Tendsto (fun n : ℕ =>
        MathlibExt.Probability.FiniteProbability.sampleVarUnbiased (fun i : Fin n => X i ω))
        atTop (𝓝 (variance (X 0) P)) := by
      have hprod : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 1)) *
          ((∑ i ∈ range n, (X i ω) ^ 2) / (n : ℝ) -
            ((∑ i ∈ range n, X i ω) / (n : ℝ)) ^ 2))
          atTop (𝓝 (1 * ((∫ ω, (X 0 ω) ^ 2 ∂P) - μ ^ 2))) :=
        hBessel.mul (h2.sub (h1.pow 2))
      rw [one_mul, ← hvar_eq] at hprod
      exact hprod.congr' (Eventually.mono (eventually_ge_atTop 2) fun n hn =>
        (sampleVarUnbiased_eq_moment_form (fun i => X i ω) hn).symm)
    simpa only [MathlibExt.Probability.ContinuousDistributions.sampleStdDev, hσ_def,
      Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hvar_tend
  -- Random threshold c_n(ω) := t_{n-1, u} * (s_n(ω) / σ) → z a.e., hence in probability
  set c : ℕ → Ω → ℝ := fun n ω =>
    cdfQuantile (studentTMeasure (n - 1)) u *
      (MathlibExt.Probability.ContinuousDistributions.sampleStdDev X n ω / σ) with hc_def
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i => (hIdent i).aemeasurable_fst
  have hc_aemeas : ∀ n, AEMeasurable (c n) P := fun n =>
    aemeasurable_const.mul ((aemeasurable_sampleStdDev hX_meas n).div_const _)
  have hc_ae : ∀ᵐ ω ∂P, Tendsto (fun n => c n ω) atTop (𝓝 z) := by
    filter_upwards [hsd_ae] with ω hsd
    have hdiv : Tendsto (fun n =>
        MathlibExt.Probability.ContinuousDistributions.sampleStdDev X n ω / σ) atTop (𝓝 1) := by
      simpa [div_self hσ_pos.ne'] using hsd.div_const σ
    simpa [hc_def, mul_one] using htcrit_tend.mul hdiv
  have hc_prob : TendstoInMeasure P c atTop (fun _ => z) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hc_aemeas n).aestronglyMeasurable) hc_ae
  -- Step 3: Standardized sample mean Z_n →ᵈ N(0, 1) by CLT
  set Z : ℕ → Ω → ℝ := fun n ω =>
    ((Real.sqrt n)⁻¹ * (∑ i ∈ range n, X i ω - (n : ℝ) * μ)) / σ with hZ_def
  have hclt_raw : TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * (∑ i ∈ range n, X i ω - (n : ℝ) * μ)) atTop
      (fun x : ℝ => σ * x) (fun _ => P) (gaussianReal 0 1) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub (hasLaw_sqrt_mul_std (variance_nonneg _ _))
      hSq hIndep hIdent
  have hZ_dist : TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
    have hcomp := hclt_raw.continuous_comp (g := fun y : ℝ => y / σ) (continuous_id.div_const σ)
    refine hcomp.congr (fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun x => ?_)
    simp [mul_div_cancel_left₀ x hσ_pos.ne']
  -- Step 4: Coverage event equals {|Z_n| ≤ c_n} for all n ≥ 1
  have hevent : ∀ n : ℕ, 1 ≤ n →
      {ω | model - μ ∈ validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) u)} = {ω | |Z n ω| ≤ c n ω} := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    ext ω
    simp only [Set.mem_ofPred_eq, mem_validationInterval_iff, validationErrorEstimate,
      MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => X i ω) n]
    have hZ_eq : |Z n ω| =
        |model - (∑ i ∈ range n, X i ω) / (n : ℝ) - (model - μ)| * Real.sqrt (n : ℝ) / σ := by
      rw [hZ_def, abs_div, abs_of_pos hσ_pos, abs_mul, abs_inv, abs_of_pos hsq_pos]
      have halg : (Real.sqrt (n : ℝ))⁻¹ * (∑ i ∈ range n, X i ω - (n : ℝ) * μ) =
          -((model - (∑ i ∈ range n, X i ω) / (n : ℝ) - (model - μ)) * Real.sqrt (n : ℝ)) := by
        have hsq2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp
        rw [hsq2]
        ring
      rw [← abs_of_pos hsq_pos, ← abs_inv, ← abs_mul, halg, abs_neg, abs_mul, abs_of_pos hsq_pos]
    rw [hZ_eq, hc_def]
    dsimp only [MathlibExt.Probability.ContinuousDistributions.sampleStdDev]
    rw [← mul_div_assoc (cdfQuantile (studentTMeasure (n - 1)) u) _ σ,
      div_le_div_iff_of_pos_right hσ_pos, le_div_iff₀ hsq_pos]
  -- Step 5: Sandwich P(|Z_n| ≤ c_n) between P(|Z_n| ≤ z ± δ) ∓ P(|c_n - z| > δ)
  rw [Metric.tendsto_atTop]
  intro η hη
  have hΦ_cont : Continuous (fun r : ℝ => 2 * cdf (gaussianReal 0 1) r - 1) :=
    (continuous_const.mul (continuous_cdf_gaussianReal 0 one_ne_zero)).sub continuous_const
  have hval_z : 2 * cdf (gaussianReal 0 1) z - 1 = 1 - α := by
    rw [hΦz, hu_def]; ring
  have hcont_at : ContinuousAt (fun r : ℝ => 2 * cdf (gaussianReal 0 1) r - 1) z :=
    hΦ_cont.continuousAt
  obtain ⟨r0, hr0_pos, hr0⟩ := Metric.continuousAt_iff.mp hcont_at (η / 3) (by linarith)
  set δ := min (r0 / 2) (z / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min (half_pos hr0_pos) (half_pos hz_pos)
  have hz_sub_nonneg : 0 ≤ z - δ := by linarith [min_le_right (r0 / 2) (z / 2)]
  have hz_add_nonneg : 0 ≤ z + δ := by linarith
  have hclose_sub : |(2 * cdf (gaussianReal 0 1) (z - δ) - 1) - (1 - α)| < η / 3 := by
    rw [← hval_z, ← Real.dist_eq]
    apply hr0
    rw [Real.dist_eq, show z - δ - z = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0_pos)
  have hclose_add : |(2 * cdf (gaussianReal 0 1) (z + δ) - 1) - (1 - α)| < η / 3 := by
    rw [← hval_z, ← Real.dist_eq]
    apply hr0
    rw [Real.dist_eq, show z + δ - z = δ by ring, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0_pos)
  have hZ_sub := tendsto_measureReal_abs_le_of_tendstoInDistribution_std hZ_dist hz_sub_nonneg
  have hZ_add := tendsto_measureReal_abs_le_of_tendstoInDistribution_std hZ_dist hz_add_nonneg
  have hc_bad : Tendsto (fun n : ℕ => P.real {ω | δ ≤ |c n ω - z|}) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_dist.mp hc_prob) δ hδ_pos
    have hcont : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
    have h2 := hcont.tendsto.comp h
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero, Real.dist_eq] using h2
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hZ_sub (η / 3) (by linarith)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hZ_add (η / 3) (by linarith)
  obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp hc_bad (η / 3) (by linarith)
  refine ⟨max 1 (max N1 (max N2 N3)), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hN1n : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hN2n : N2 ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hN3n : N3 ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  rw [hevent n hn1]
  have hlow_sub : {ω | |Z n ω| ≤ z - δ} ⊆ {ω | |Z n ω| ≤ c n ω} ∪ {ω | δ ≤ |c n ω - z|} := by
    intro ω hω
    by_cases hbad : δ ≤ |c n ω - z|
    · exact Or.inr hbad
    · left
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hlt : |c n ω - z| < δ := lt_of_not_ge hbad
      linarith [(abs_lt.mp hlt).1]
  have hhigh_sub : {ω | |Z n ω| ≤ c n ω} ⊆ {ω | |Z n ω| ≤ z + δ} ∪ {ω | δ ≤ |c n ω - z|} := by
    intro ω hω
    by_cases hbad : δ ≤ |c n ω - z|
    · exact Or.inr hbad
    · left
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hlt : |c n ω - z| < δ := lt_of_not_ge hbad
      linarith [(abs_lt.mp hlt).2]
  have hlow_ineq : P.real {ω | |Z n ω| ≤ z - δ} ≤
      P.real {ω | |Z n ω| ≤ c n ω} + P.real {ω | δ ≤ |c n ω - z|} :=
    (measureReal_mono hlow_sub).trans (measureReal_union_le _ _)
  have hhigh_ineq : P.real {ω | |Z n ω| ≤ c n ω} ≤
      P.real {ω | |Z n ω| ≤ z + δ} + P.real {ω | δ ≤ |c n ω - z|} :=
    (measureReal_mono hhigh_sub).trans (measureReal_union_le _ _)
  have hd1 := hN1 n hN1n
  have hd2 := hN2 n hN2n
  have hd3 := hN3 n hN3n
  rw [Real.dist_eq] at hd1 hd2 hd3 ⊢
  rw [abs_lt] at hd1 hd2 hd3 hclose_sub hclose_add ⊢
  rw [sub_zero] at hd3
  constructor <;> linarith

end PhyslibExt.ValidationConfidenceInterval
