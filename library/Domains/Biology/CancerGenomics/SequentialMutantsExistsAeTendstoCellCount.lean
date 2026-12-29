/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SequentialMutants
import Domains.Biology.Dynamics.StochasticCRNRegeneration
import MathlibExt.MeasureTheory.Measure.LaplaceDeterminacy
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Martingale.Convergence

/-!
# Almost sure limits of sequential mutant populations

This module proves
`WantedExt.Biology.CancerGenomics.SequentialMutantsWanted.exists_ae_tendsto_cellCount`: in the
sequential-mutation model with `N` tracked types, `β_1 < α_1` and `ν_i > 0` for `1 ≤ i < N`,
conditioned on the survival of the type-`1` population, each rescaled population
`Z_n(t) / (t^{r_n - 1} e^{δ_n t})` with `1 ≤ n ≤ N` converges almost surely to a positive limit
`V_n`; if `N ≥ 1`, then `V_1` is exponential of rate `λ_1 / α_1`; and `V_{n+1}` is
`ν_n V_n / (δ_n - λ_{n+1})` if `λ_{n+1} < δ_n` and `ν_n V_n / r_n` if `λ_{n+1} = δ_n`.

## Proof outline

All probabilistic estimates are made on the jump chain `Y_k` with its jump times `T_k`.

* One step of the chain changes the number of type-`(n + 1)` cells by `1`, `-1` or `0` with
  explicit probabilities. Hence the increments of that number, compensated by the time integral of
  its drift `λ_{n+1} Z_{n+1} + ν_n Z_n`, are martingale differences with explicit conditional
  variances.
* The discounted occupations of the types `1, …, n + 1` are finite in mean for every discount
  rate above `δ_{n+1}`, so the martingale with weights `e^{-κ T_k}` is bounded in `L²` when
  `2 κ > δ_{n+1}`. It converges almost surely, and summation by parts shows that the fluctuation
  `Z_{n+1}(t) - Z_{n+1}(0) - ∫_0^t (λ_{n+1} Z_{n+1} + ν_n Z_n)` is almost surely `O(e^{κ t})`. The
  proof takes `κ = 3 δ_{n+1} / 4`.
* Variation of constants along the path then gives the limit of `Z_{n+1}` from that of `Z_n`,
  by dominated convergence, in the three cases `λ_{n+1} < δ_n`, `λ_{n+1} = δ_n` and
  `δ_n < λ_{n+1}`.
* For a solution `g` of the backward equation of a birth–death process with `0 ≤ g ≤ 1` and a
  bounded-above primitive of `1 - g`, `g(T_k)^{Z_{n+1}(T_k)}`
  times the exponential of the accumulated immigration weight has constant mean. For type `1` this
  gives the conditional Laplace transforms of `V_1`. Lévy's upward theorem then shows that `V_1 = 0`
  exactly on extinction, up to a null set, and the Laplace transform identifies the conditional law
  of `V_1`. For a type with `δ_n < λ_{n+1}`, Fatou's lemma shows that its limit is not zero when
  type `n` persists.

## Main results

* `WantedExt.Biology.CancerGenomics.SequentialMutantsWanted.exists_ae_tendsto_cellCount`: the almost
  sure limits, the exponential law of the first limit and the relations between successive limits.

## References

* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Results, Eqs. (1) and (3);
  Methods, Proposition 1, Lemma 2 and Corollary 1.
  <https://doi.org/10.1371/journal.pcbi.1011289>, PMCID PMC10359018.
* M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
  populations", preprint arXiv:2208.02088v3 (2023), Proposition 5.1, Lemma 5.3 and Corollary 5.4.
  <https://arxiv.org/abs/2208.02088v3>
-/

namespace WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open Domains.Biology.CancerGenomics.SequentialMutants

open scoped NNReal

section Helpers

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open scoped ENNReal

/-! ### Variation of constants and limits of convolutions -/

section

/-- If `R` is the fluctuation of `X` around the drift `l X + W`, then `X - R` solves the linear
equation with rate `l` driven by `W + l R`. -/
private lemma variation_of_constants {X W : ℝ → ℝ} {l : ℝ}
    (hX : Measurable X) (hW : Measurable W)
    (hXi : ∀ t, 0 ≤ t → IntervalIntegrable X volume 0 t)
    (hWi : ∀ t, 0 ≤ t → IntervalIntegrable W volume 0 t)
    (hXr : ∀ t, 0 ≤ t → ContinuousWithinAt X (Set.Ici t) t)
    (hWr : ∀ t, 0 ≤ t → ContinuousWithinAt W (Set.Ici t) t)
    {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ t → R t = X t - X 0 - ∫ s in (0)..t, (l * X s + W s))
    {t : ℝ} (ht : 0 ≤ t) :
    exp (-(l * t)) * (X t - R t) = X 0 + ∫ s in (0)..t, exp (-(l * s)) * (W s + l * R s) := by
  set U : ℝ → ℝ := fun t => X 0 + ∫ s in (0)..t, (l * X s + W s) with hU
  have hUt : ∀ s, 0 ≤ s → X s - R s = U s := fun s hs => by simp only [hR s hs, hU]; ring
  have hf : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => l * X s + W s) volume 0 t := fun t ht =>
    ((hXi t ht).const_mul l).add (hWi t ht)
  have hfm : Measurable fun s => l * X s + W s := (hX.const_mul l).add hW
  have hUc : ContinuousOn U (Set.uIcc 0 t) := by
    refine continuousOn_const.add ?_
    exact intervalIntegral.continuousOn_primitive_interval' (hf t ht) (by simp)
  have hder : ∀ x ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivWithinAt
      (fun s => exp (-(l * s)) * U s) (exp (-(l * x)) * (W x + l * R x)) (Set.Ioi x) x := by
    intro x hx
    rw [min_eq_left ht, max_eq_right ht] at hx
    have hx0 := hx.1.le
    have h1 : HasDerivWithinAt U (l * X x + W x) (Set.Ioi x) x := by
      have := intervalIntegral.integral_hasDerivWithinAt_right (hf x hx0) (s := Set.Ici x)
        (t := Set.Ioi x) (hfm.stronglyMeasurable.stronglyMeasurableAtFilter)
        ((((hXr x hx0).const_smul l).add (hWr x hx0)).mono Set.Ioi_subset_Ici_self)
      exact (this.const_add (X 0)).mono Set.Ioi_subset_Ici_self
    have h2 : HasDerivWithinAt (fun s => exp (-(l * s))) (exp (-(l * x)) * (-l)) (Set.Ioi x) x := by
      have := (((hasDerivAt_id x).const_mul l).neg).exp
      simpa using this.hasDerivWithinAt
    have h3 := h2.mul h1
    refine h3.congr_deriv ?_
    have := hUt x hx0
    have hR' : R x = X x - U x := by linarith
    rw [hR']
    ring
  have hcont : ContinuousOn (fun s => exp (-(l * s)) * U s) (Set.uIcc 0 t) :=
    (by fun_prop : Continuous fun s : ℝ => exp (-(l * s))).continuousOn.mul hUc
  have hint : IntervalIntegrable (fun s => exp (-(l * s)) * (W s + l * R s)) volume 0 t := by
    have h1 : IntervalIntegrable (fun s => W s + l * (X s - U s)) volume 0 t :=
      (hWi t ht).add (((hXi t ht).sub hUc.intervalIntegrable).const_mul l)
    refine (h1.continuousOn_mul (g := fun s => exp (-(l * s))) (by fun_prop)).congr ?_
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    have := hUt s hs.1.le
    have hR' : R s = X s - U s := by linarith
    simp only [hR']
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont hder hint
  rw [this, hUt t ht]
  simp [hU]

/-- The case `l < d` of a source growing faster than the homogeneous solution: a source of order
`w s ^ m e^{d s}` gives a solution of order `w / (d - l) t ^ m e^{d t}`. -/
private lemma tendsto_conv_of_lt {h : ℝ → ℝ} (hm : Measurable h) {l d w C : ℝ} {m : ℕ} (hld : l < d)
    (hC : ∀ s, 0 ≤ s → |h s| ≤ C * (1 + s) ^ m * exp (d * s))
    (hlim : Tendsto (fun s => h s / (s ^ m * exp (d * s))) atTop (𝓝 w)) :
    Tendsto (fun t => (exp (l * t) * ∫ s in (0)..t, exp (-(l * s)) * h s) /
      (t ^ m * exp (d * t))) atTop (𝓝 (w / (d - l))) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 le_rfl)
    simpa using this
  set F : ℝ → ℝ → ℝ := fun t u => (Set.Ioc 0 t).indicator
    (fun u => exp (l * u) * h (t - u) / (t ^ m * exp (d * t))) u with hF
  have hEq : ∀ t, 0 < t → (exp (l * t) * ∫ s in (0)..t, exp (-(l * s)) * h s) /
      (t ^ m * exp (d * t)) = ∫ u in Set.Ioi 0, F t u := by
    intro t ht
    have h1 : ∫ s in (0)..t, exp (-(l * s)) * h s =
        ∫ u in (0)..t, exp (-(l * (t - u))) * h (t - u) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun s => exp (-(l * s)) * h s) t
      simp only [sub_zero, sub_self] at this
      exact this.symm
    have h2 : ∫ u in Set.Ioi 0, F t u =
        ∫ u in Set.Ioc 0 t, exp (l * u) * h (t - u) / (t ^ m * exp (d * t)) := by
      rw [hF, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self]
    rw [h2, h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
      intervalIntegral.integral_of_le ht.le]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [← mul_assoc, ← exp_add]
    ring_nf
  have hlim2 : ∫ u in Set.Ioi 0, w * exp (-(d - l) * u) = w / (d - l) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, exp_zero,
      neg_div_neg_eq, mul_one_div]
  rw [← hlim2]
  refine Tendsto.congr' (f₁ := fun t => ∫ u in Set.Ioi 0, F t u) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (hEq t ht).symm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => C * 2 ^ m * exp (-(d - l) * u)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t => ?_
    refine Measurable.aestronglyMeasurable (Measurable.indicator ?_ measurableSet_Ioc)
    exact ((by fun_prop : Measurable fun u => exp (l * u)).mul
      (hm.comp (measurable_const.sub measurable_id))).div_const _
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine Eventually.of_forall fun u => ?_
    simp only [hF]
    by_cases hu : u ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hu, norm_eq_abs, abs_div, abs_mul, abs_exp,
        abs_of_pos (by positivity : 0 < t ^ m * exp (d * t)), div_le_iff₀ (by positivity)]
      have h1 := hC (t - u) (by linarith [hu.2])
      have h2 : (1 + (t - u)) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith [hu.2])
        (by linarith [hu.1]) m
      calc exp (l * u) * |h (t - u)| ≤ exp (l * u) * (C * (2 * t) ^ m * exp (d * (t - u))) := by
            gcongr
            refine h1.trans ?_
            gcongr
        _ = C * 2 ^ m * exp (-(d - l) * u) * (t ^ m * exp (d * t)) := by
            rw [mul_pow, show d * (t - u) = -(d - l) * u + d * t + -(l * u) by ring, exp_add,
              exp_add, exp_neg]
            field_simp
    · rw [Set.indicator_of_notMem hu, norm_zero]
      positivity
  · exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    have hu : 0 < u := hu
    have h1 : Tendsto (fun t => h (t - u) / ((t - u) ^ m * exp (d * (t - u)))) atTop (𝓝 w) :=
      hlim.comp (tendsto_atTop_add_const_right _ (-u) tendsto_id)
    have h2 : Tendsto (fun t : ℝ => ((t - u) / t) ^ m) atTop (𝓝 1) := by
      have h3 : Tendsto (fun t : ℝ => 1 - u / t) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      have h4 : Tendsto (fun t : ℝ => (1 - u / t) ^ m) atTop (𝓝 ((1 - 0) ^ m)) := h3.pow m
      simp only [sub_zero, one_pow] at h4
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      congr 1
      field_simp
    have h5 := (h1.mul h2).mul_const (exp (-(d - l) * u))
    rw [mul_one] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop u] with t ht
    have ht0 : 0 < t := hu.trans ht
    have : 0 < t - u := by linarith
    simp only [hF]
    rw [Set.indicator_of_mem (show u ∈ Set.Ioc 0 t from ⟨hu, ht.le⟩), div_pow]
    have e1 : exp (d * t) = exp (d * (t - u)) * exp (d * u) := by rw [← exp_add]; ring_nf
    have e2 : exp (-(d - l) * u) = exp (l * u) / exp (d * u) := by rw [← exp_sub]; ring_nf
    rw [e1, e2]
    field_simp

/-- The resonant case `l = d`: a source of order `w s ^ m e^{d s}` gives a solution of order
`w / (m + 1) t ^ (m + 1) e^{d t}`. -/
private lemma tendsto_conv_of_eq {h : ℝ → ℝ} (hm : Measurable h) {d w C : ℝ} {m : ℕ}
    (hC : ∀ s, 0 ≤ s → |h s| ≤ C * (1 + s) ^ m * exp (d * s))
    (hlim : Tendsto (fun s => h s / (s ^ m * exp (d * s))) atTop (𝓝 w)) :
    Tendsto (fun t => (exp (d * t) * ∫ s in (0)..t, exp (-(d * s)) * h s) /
      (t ^ (m + 1) * exp (d * t))) atTop (𝓝 (w / (m + 1))) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 le_rfl)
    simpa using this
  have hEq : ∀ t, 0 < t → (exp (d * t) * ∫ s in (0)..t, exp (-(d * s)) * h s) /
      (t ^ (m + 1) * exp (d * t)) =
        ∫ v in (0)..(1 : ℝ), exp (-(d * (t * v))) * h (t * v) / t ^ m := by
    intro t ht
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun s => exp (-(d * s)) * h s) ht.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h1
    rw [intervalIntegral.integral_div, h1]
    field_simp
    ring
  have hlim2 : ∫ v in (0)..(1 : ℝ), w * v ^ m = w / (m + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
    field_simp
  rw [← hlim2]
  refine Tendsto.congr' (f₁ := fun t => ∫ v in (0)..(1 : ℝ),
    exp (-(d * (t * v))) * h (t * v) / t ^ m) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using (hEq t ht).symm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C * 2 ^ m) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun t => Measurable.aestronglyMeasurable ?_
    exact ((by fun_prop : Measurable fun v : ℝ => exp (-(d * (t * v)))).mul
      (hm.comp (measurable_const.mul measurable_id))).div_const _
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine Eventually.of_forall fun v hv => ?_
    rw [Set.uIoc_of_le zero_le_one] at hv
    have htv : 0 ≤ t * v := mul_nonneg (by linarith) hv.1.le
    have h1 := hC (t * v) htv
    have h2 : (1 + t * v) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith)
      (by nlinarith [hv.2]) m
    rw [norm_eq_abs, abs_div, abs_mul, abs_exp, abs_of_pos (by positivity : 0 < t ^ m),
      div_le_iff₀ (by positivity)]
    calc exp (-(d * (t * v))) * |h (t * v)| ≤
          exp (-(d * (t * v))) * (C * (2 * t) ^ m * exp (d * (t * v))) := by
            gcongr
            refine h1.trans ?_
            gcongr
      _ = C * 2 ^ m * t ^ m := by
          rw [mul_pow, exp_neg]
          field_simp
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun v hv => ?_
    rw [Set.uIoc_of_le zero_le_one] at hv
    have h1 : Tendsto (fun t => h (t * v) / ((t * v) ^ m * exp (d * (t * v)))) atTop (𝓝 w) :=
      hlim.comp (tendsto_id.atTop_mul_const hv.1)
    refine (h1.mul_const (v ^ m)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have := hv.1
    rw [exp_neg, mul_pow]
    field_simp

/-- The case `d < l` of a source growing slower than the homogeneous solution: the discounted
source has a convergent integral. -/
private lemma exists_tendsto_of_gt {h : ℝ → ℝ} (hm : Measurable h) {l d C : ℝ} {m : ℕ} (hld : d < l)
    (hC : ∀ s, 0 ≤ s → |h s| ≤ C * (1 + s) ^ m * exp (d * s)) :
    ∃ v, Tendsto (fun t => ∫ s in (0)..t, exp (-(l * s)) * h s) atTop (𝓝 v) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 le_rfl)
    simpa using this
  set e := (l - d) / 2
  have he : 0 < e := by simp only [e]; linarith
  -- `(1 + s) ^ m ≤ K * exp (e * s)`
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ s, 0 ≤ s → (1 + s) ^ m ≤ K * exp (e * s) := by
    refine ⟨(m.factorial : ℝ) / e ^ m * exp e, by positivity, fun s hs => ?_⟩
    have h1 := pow_div_factorial_le_exp (e * (1 + s)) (by positivity) m
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (1 + s) ^ m * e ^ m = e ^ m * (1 + s) ^ m := by ring
      _ ≤ exp (e * (1 + s)) * m.factorial := h1
      _ = m.factorial * exp e * exp (e * s) := by
          rw [show e * (1 + s) = e + e * s by ring, exp_add]; ring
  have hint : IntegrableOn (fun s => exp (-(l * s)) * h s) (Set.Ioi 0) := by
    refine Integrable.mono' (g := fun s => C * K * exp (-e * s))
      ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _)
      ((by fun_prop : Measurable fun s : ℝ => exp (-(l * s))).mul hm).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    have hs : 0 < s := hs
    rw [norm_eq_abs, abs_mul, abs_exp]
    calc exp (-(l * s)) * |h s| ≤ exp (-(l * s)) * (C * (K * exp (e * s)) * exp (d * s)) := by
          gcongr
          refine (hC s hs.le).trans ?_
          gcongr
          exact hK s hs.le
      _ = C * K * (exp (-(l * s)) * exp (e * s) * exp (d * s)) := by ring
      _ = C * K * exp (-e * s) := by
          rw [← exp_add, ← exp_add]
          congr 2
          simp only [e]; ring
  exact ⟨_, intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id⟩

/-- A limit and a local bound give a global bound. -/
private lemma exists_bound_of_tendsto {W : ℝ → ℝ} {d w : ℝ} {m : ℕ} (hd : 0 ≤ d)
    (hloc : ∀ t, ∃ B, ∀ s, 0 ≤ s → s ≤ t → |W s| ≤ B)
    (hlim : Tendsto (fun s => W s / (s ^ m * exp (d * s))) atTop (𝓝 w)) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → |W s| ≤ C * (1 + s) ^ m * exp (d * s) := by
  have h1 : ∀ᶠ s in atTop, |W s / (s ^ m * exp (d * s))| < |w| + 1 :=
    hlim.abs.eventually_lt_const (by linarith)
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (h1.and (eventually_gt_atTop 0))
  obtain ⟨B, hB⟩ := hloc t0
  refine ⟨|w| + 1 + |B|, by positivity, fun s hs => ?_⟩
  have h2 : 1 ≤ (1 + s) ^ m := one_le_pow₀ (by linarith)
  have h3 : 1 ≤ exp (d * s) := one_le_exp (by positivity)
  rcases le_total s t0 with h | h
  · calc |W s| ≤ |B| * 1 * 1 := by rw [mul_one, mul_one]; exact (hB s hs h).trans (le_abs_self B)
      _ ≤ (|w| + 1 + |B|) * (1 + s) ^ m * exp (d * s) := by
        have h6 : |B| ≤ |w| + 1 + |B| := by linarith [abs_nonneg w]
        exact mul_le_mul (mul_le_mul h6 h2 zero_le_one (by positivity)) h3 zero_le_one
          (by positivity)
  · obtain ⟨h4, h5⟩ := ht0 s h
    rw [abs_div, abs_of_pos (by positivity : 0 < s ^ m * exp (d * s)),
      div_lt_iff₀ (by positivity)] at h4
    calc |W s| ≤ (|w| + 1) * (s ^ m * exp (d * s)) := h4.le
      _ ≤ (|w| + 1 + |B|) * ((1 + s) ^ m * exp (d * s)) := by
        have h6 : s ^ m ≤ (1 + s) ^ m := pow_le_pow_left₀ hs (by linarith) m
        exact mul_le_mul (by linarith [abs_nonneg B])
          (mul_le_mul_of_nonneg_right h6 (exp_pos _).le) (by positivity) (by positivity)
      _ = _ := by ring

end

/-! ### The one-step law of the jump chain -/

section

variable (p : Rates) (N : ℕ)

/-- The holding rate of the chain at the state `y`. -/
private noncomputable def rateQ (y : Fin (N + 1) → ℕ) : ℝ :=
  EventJumpHold.holdRate (eventRate p N) y

/-- The jump law of the chain at the state `y`. -/
private noncomputable def jumpP (y : Fin (N + 1) → ℕ) : PMF (Fin (N + 1) → ℕ) :=
  EventJumpHold.jumpPMF (eventRate p N) (eventSucc N) (eventRate_nonneg p N) y

/-- The state `Y_k` after `k` events. -/
private def chainY (k : ℕ) (ω : Steps N) : Fin (N + 1) → ℕ := ctmcJumpChain (initialState N) ω k

/-- The time `T_k` of the `k`-th event. -/
private noncomputable def timeT (k : ℕ) (ω : Steps N) : ℝ :=
  JumpHold.jumpTime (rateQ p N) (initialState N) ω k

/-- Number of cells of type `n`, zero beyond `N`. -/
private def cellNum (n : ℕ) (y : Fin (N + 1) → ℕ) : ℕ := if h : n ≤ N then y ⟨n, by omega⟩ else 0

/-- The rate at which the number of type-`(n + 1)` cells increases by one. -/
private noncomputable def upR (n : ℕ) (y : Fin (N + 1) → ℕ) : ℝ :=
  p.α (n + 1) * cellNum N (n + 1) y + p.ν n * cellNum N n y

/-- The rate at which the number of type-`(n + 1)` cells decreases by one. -/
private noncomputable def dnR (n : ℕ) (y : Fin (N + 1) → ℕ) : ℝ := p.β (n + 1) * cellNum N (n + 1) y

private lemma rateQ_pos (y) : 0 < rateQ p N y :=
  EventJumpHold.holdRate_pos _ (eventRate_nonneg p N) y

private lemma upR_nonneg (n y) : 0 ≤ upR p N n y := by unfold upR; positivity

private lemma dnR_nonneg (n y) : 0 ≤ dnR p N n y := by unfold dnR; positivity

private lemma chainY_zero (ω) : chainY N 0 ω = initialState N := rfl

private lemma chainY_succ (k ω) : chainY N (k + 1) ω = (ω k).1 (chainY N k ω) := rfl

private lemma timeT_zero (ω) : timeT p N 0 ω = 0 :=
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration.jumpTime_zero

private lemma timeT_succ (k ω) :
    timeT p N (k + 1) ω = timeT p N k ω + (ω k).2 / rateQ p N (chainY N k ω) :=
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration.jumpTime_succ k

/-- The law of the steps is the input law of the jump chain with jump law `jumpP`. -/
private lemma exactMeasure_eq : exactMeasure p N = JumpHold.inputMeasure (jumpP p N) := rfl

section Generator

variable {N} {n : ℕ} (hn : n + 1 ≤ N)
include hn

private lemma cnt_succ_div (y : Fin (N + 1) → ℕ) :
    cellNum N (n + 1) (eventSucc N (0, ⟨n + 1, by omega⟩) y) = cellNum N (n + 1) y + 1 := by
  simp [cellNum, eventSucc, hn]

private lemma cnt_succ_death (y : Fin (N + 1) → ℕ) :
    cellNum N (n + 1) (eventSucc N (1, ⟨n + 1, by omega⟩) y) = cellNum N (n + 1) y - 1 := by
  simp [cellNum, eventSucc, hn]

private lemma cnt_succ_mut (y : Fin (N + 1) → ℕ) :
    cellNum N (n + 1) (eventSucc N (2, ⟨n, by omega⟩) y) = cellNum N (n + 1) y + 1 := by
  simp [cellNum, eventSucc, hn, show n < N by omega]

private lemma cnt_succ_other (y : Fin (N + 1) → ℕ) (e : Fin 3 × Fin (N + 1))
    (h0 : e ≠ (0, ⟨n + 1, by omega⟩)) (h1 : e ≠ (1, ⟨n + 1, by omega⟩))
    (h2 : e ≠ (2, ⟨n, by omega⟩)) :
    cellNum N (n + 1) (eventSucc N e y) = cellNum N (n + 1) y := by
  obtain ⟨k, i⟩ := e
  simp only [cellNum, hn, dite_eq_left, eventSucc]
  fin_cases k
  · have : (⟨n + 1, by omega⟩ : Fin (N + 1)) ≠ i := fun h => h0 (by simp [h])
    simp [Function.update_of_ne this]
  · have : (⟨n + 1, by omega⟩ : Fin (N + 1)) ≠ i := fun h => h1 (by simp [h])
    simp [Function.update_of_ne this]
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_false]
    split_ifs with h
    · have : (⟨n + 1, by omega⟩ : Fin (N + 1)) ≠ ⟨(i : ℕ) + 1, by omega⟩ := fun h' => h2 (by
        simp only [Fin.mk.injEq, Nat.add_right_cancel_iff] at h'
        simp [h'])
      simp [Function.update_of_ne this]
    · rfl

/-- Splitting a sum over the events by their effect on the number of type-`(n + 1)` cells. -/
private lemma up_dn_le_total (y : Fin (N + 1) → ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ EventJumpHold.totalRate (eventRate p N) y = upR p N n y + dnR p N n y + r ∧
      ∀ F : ℕ → ℝ≥0∞, ∀ t : ℝ, 0 < t →
        ∑ e, ENNReal.ofReal (eventRate p N e y / t) * F (cellNum N (n + 1) (eventSucc N e y)) =
          ENNReal.ofReal (upR p N n y / t) * F (cellNum N (n + 1) y + 1) +
          ENNReal.ofReal (dnR p N n y / t) * F (cellNum N (n + 1) y - 1) +
          ENNReal.ofReal (r / t) * F (cellNum N (n + 1) y) := by
  classical
  set e0 : Fin 3 × Fin (N + 1) := (0, ⟨n + 1, by omega⟩)
  set e1 : Fin 3 × Fin (N + 1) := (1, ⟨n + 1, by omega⟩)
  set e2 : Fin 3 × Fin (N + 1) := (2, ⟨n, by omega⟩)
  have h01 : e0 ≠ e1 := by simp [e0, e1]
  have h02 : e0 ≠ e2 := by simp [e0, e2]
  have h12 : e1 ≠ e2 := by simp [e1, e2]
  set s : Finset (Fin 3 × Fin (N + 1)) := {e0, e1, e2}
  have hs : ∀ {M : Type} [AddCommMonoid M] (f : Fin 3 × Fin (N + 1) → M),
      ∑ e, f e = f e0 + (f e1 + f e2) + ∑ e ∈ sᶜ, f e := by
    intro M _ f
    rw [← Finset.sum_add_sum_compl s f]
    congr 1
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
  have r0 : eventRate p N e0 y = p.α (n + 1) * cellNum N (n + 1) y := by
    simp [eventRate, e0, cellNum, hn]
  have r1 : eventRate p N e1 y = p.β (n + 1) * cellNum N (n + 1) y := by
    simp [eventRate, e1, cellNum, hn]
  have r2 : eventRate p N e2 y = p.ν n * cellNum N n y := by
    simp [eventRate, e2, cellNum, show n ≤ N by omega]
  refine ⟨∑ e ∈ sᶜ, eventRate p N e y, Finset.sum_nonneg fun e _ => eventRate_nonneg p N e y, ?_,
    ?_⟩
  · rw [EventJumpHold.totalRate, hs, r0, r1, r2, upR, dnR]; ring
  · intro F t ht
    rw [hs, cnt_succ_div hn, cnt_succ_death hn, cnt_succ_mut hn, r0, r1, r2]
    have hrest : ∑ e ∈ sᶜ, ENNReal.ofReal (eventRate p N e y / t) *
        F (cellNum N (n + 1) (eventSucc N e y)) =
        ENNReal.ofReal ((∑ e ∈ sᶜ, eventRate p N e y) / t) * F (cellNum N (n + 1) y) := by
      rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun e _ =>
        div_nonneg (eventRate_nonneg p N e y) ht.le, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [s, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      rw [cnt_succ_other hn y e he.1 he.2.1 he.2.2]
    rw [hrest, upR, dnR, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    ring

private lemma up_dn_le_rateQ (y : Fin (N + 1) → ℕ) : upR p N n y + dnR p N n y ≤ rateQ p N y := by
  obtain ⟨r, hr, htot, -⟩ := up_dn_le_total p hn y
  unfold rateQ EventJumpHold.holdRate
  split_ifs with h
  · have := upR_nonneg p N n y; have := dnR_nonneg p N n y; linarith
  · linarith

/-- The law of the number of type-`(n + 1)` cells after one event. -/
private lemma lintegral_jumpP (y : Fin (N + 1) → ℕ) (F : ℕ → ℝ≥0∞) :
    ∫⁻ y', F (cellNum N (n + 1) y') ∂(jumpP p N y).toMeasure =
      ENNReal.ofReal (upR p N n y / rateQ p N y) * F (cellNum N (n + 1) y + 1) +
      ENNReal.ofReal (dnR p N n y / rateQ p N y) * F (cellNum N (n + 1) y - 1) +
      ENNReal.ofReal ((rateQ p N y - upR p N n y - dnR p N n y) / rateQ p N y) *
        F (cellNum N (n + 1) y) := by
  obtain ⟨r, hr, htot, hF⟩ := up_dn_le_total p hn y
  have hu := upR_nonneg p N n y
  have hd := dnR_nonneg p N n y
  by_cases h : EventJumpHold.totalRate (eventRate p N) y = 0
  · have hq : rateQ p N y = 1 := EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ h
    have h1 : upR p N n y = 0 := by linarith
    have h2 : dnR p N n y = 0 := by linarith
    rw [jumpP, EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h, PMF.toMeasure_pure,
      lintegral_dirac, hq, h1, h2]
    simp
  · have hq : rateQ p N y = EventJumpHold.totalRate (eventRate p N) y :=
      EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h
    have hqpos := rateQ_pos p N y
    have hr' : rateQ p N y - upR p N n y - dnR p N n y = r := by rw [hq, htot]; ring
    rw [hr', ← hF F _ hqpos, jumpP]
    unfold EventJumpHold.jumpPMF
    rw [dite_eq_right h]
    rw [← PMF.toMeasure_map (p := EventJumpHold.eventPMF (eventRate p N) (eventRate_nonneg p N) y h)
      (fun e => eventSucc N e y) (measurable_of_countable _),
      lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_fintype]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm, hq]
    rfl

end Generator

end

/-! ### The past, the step formula and its moments -/

section

variable (p : Rates) (N : ℕ)

/-- The σ-algebra of the first `k` steps. -/
private def past : Filtration ℕ (inferInstance : MeasurableSpace (Steps N)) where
  seq k := MathlibExt.Biology.Dynamics.StochasticCRNRegeneration.pastSigma k
  mono' _ _ h := biSup_mono fun _ hj => lt_of_lt_of_le hj h
  le' _ := iSup₂_le fun j _ => (measurable_pi_apply j).comap_le

private lemma measurable_step (k : ℕ) : Measurable[past N (k + 1)] fun ω : Steps N => ω k :=
  (comap_measurable (fun ω : Steps N => ω k)).mono
    (le_iSup₂ (f := fun j (_ : j ∈ Set.Iio (k + 1)) =>
      MeasurableSpace.comap (fun ω : Steps N => ω j) inferInstance) k
        (Set.mem_Iio.2 k.lt_succ_self))
    le_rfl

private lemma measurable_apply :
    Measurable fun x : (Fin (N + 1) → ℕ) × ((Fin (N + 1) → ℕ) → (Fin (N + 1) → ℕ)) × ℝ =>
      x.2.1 x.1 :=
  measurable_from_prod_countable_right fun y => (measurable_pi_apply y).comp measurable_fst

private lemma measurable_chainY (k : ℕ) : Measurable[past N k] (chainY N k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (measurable_apply N).comp
      ((ih.mono ((past N).mono k.le_succ) le_rfl).prodMk (measurable_step N k))

private lemma measurable_timeT (k : ℕ) : Measurable[past N k] (timeT p N k) := by
  induction k with
  | zero =>
    have : timeT p N 0 = fun _ => 0 := funext (timeT_zero p N)
    rw [this]
    exact measurable_const
  | succ k ih =>
    have h1 := ih.mono ((past N).mono k.le_succ) le_rfl
    have h2 := (measurable_chainY N k).mono ((past N).mono k.le_succ) le_rfl
    have h3 : Measurable (rateQ p N) := measurable_of_countable _
    have : timeT p N (k + 1) =
        fun ω => timeT p N k ω + (ω k).2 / rateQ p N (chainY N k ω) := funext (timeT_succ p N k)
    rw [this]
    exact h1.add ((measurable_step N k).snd.div (h3.comp h2))

/-- On an event of the past, a function of the past is independent of the next step. -/
private lemma map_restrict_step (k : ℕ) {α : Type*} [MeasurableSpace α] {Z : Steps N → α}
    (hZ : Measurable[past N k] Z) {A : Set (Steps N)} (hA : MeasurableSet[past N k] A) :
    (((exactMeasure p N).restrict A).map fun ω => (Z ω, ω k)) =
      (((exactMeasure p N).restrict A).map Z).prod (JumpHold.stepMeasure (jumpP p N)) := by
  have hZ' : Measurable Z := hZ.mono ((past N).le k) le_rfl
  have hA' : MeasurableSet A := (past N).le k _ hA
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply (hZ'.prodMk (measurable_pi_apply k)) (hs.prod ht),
    Measure.map_apply hZ' hs,
    Measure.restrict_apply ((hZ'.prodMk (measurable_pi_apply k)) (hs.prod ht)),
    Measure.restrict_apply (hZ' hs)]
  have hind := ctmc_indep_infinitePi (JumpHold.stepMeasure (jumpP p N)) k
  rw [Indep_iff] at hind
  have h1 : MeasurableSet[past N k] (Z ⁻¹' s ∩ A) := (hZ hs).inter hA
  have h2 : MeasurableSet[⨆ j ∈ Set.Ici k,
      MeasurableSpace.comap (fun ω : Steps N => ω j) inferInstance]
      ((fun ω : Steps N => ω k) ⁻¹' t) :=
    (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici k) =>
      MeasurableSpace.comap (fun ω : Steps N => ω j) inferInstance) k Set.self_mem_Ici) _
      ⟨t, ht, rfl⟩
  have h3 := hind _ _ h1 h2
  have hset : (fun ω => (Z ω, ω k)) ⁻¹' s ×ˢ t ∩ A =
      (Z ⁻¹' s ∩ A) ∩ (fun ω : Steps N => ω k) ⁻¹' t := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [hset, exactMeasure_eq, JumpHold.inputMeasure, h3,
    ← Measure.map_apply (measurable_pi_apply k) ht, Measure.infinitePi_map_eval]

/-- Expectation of a function of the new count and the clock, one step from `y`. -/
private noncomputable def stepE (n : ℕ) (y : Fin (N + 1) → ℕ) (F : ℕ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (upR p N n y / rateQ p N y) * ∫⁻ s, F (cellNum N (n + 1) y + 1) s ∂expMeasure 1 +
  ENNReal.ofReal (dnR p N n y / rateQ p N y) * ∫⁻ s, F (cellNum N (n + 1) y - 1) s ∂expMeasure 1 +
  ENNReal.ofReal ((rateQ p N y - upR p N n y - dnR p N n y) / rateQ p N y) *
    ∫⁻ s, F (cellNum N (n + 1) y) s ∂expMeasure 1

/-- The step formula: the mean over an event of the past of a function of the past, of the new
number of type-`(n + 1)` cells and of the clock. -/
private lemma lintegral_step {n : ℕ} (hn : n + 1 ≤ N) (k : ℕ) {α : Type*} [MeasurableSpace α]
    {Z : Steps N → α} (hZ : Measurable[past N k] Z) {Φ : α → ℕ → ℝ → ℝ≥0∞}
    (hΦ : Measurable fun x : α × ℕ × ℝ => Φ x.1 x.2.1 x.2.2)
    {A : Set (Steps N)} (hA : MeasurableSet[past N k] A) :
    ∫⁻ ω in A, Φ (Z ω) (cellNum N (n + 1) (chainY N (k + 1) ω)) (ω k).2 ∂exactMeasure p N =
      ∫⁻ ω in A, stepE p N n (chainY N k ω) (Φ (Z ω)) ∂exactMeasure p N := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hcnt : Measurable (cellNum N (n + 1)) := measurable_of_countable _
  have hZY : Measurable[past N k] fun ω => (Z ω, chainY N k ω) := hZ.prodMk (measurable_chainY N k)
  have hZY' := hZY.mono ((past N).le k) le_rfl
  set Ψ : (α × (Fin (N + 1) → ℕ)) × ((Fin (N + 1) → ℕ) → (Fin (N + 1) → ℕ)) × ℝ → ℝ≥0∞ :=
    fun x => Φ x.1.1 (cellNum N (n + 1) (x.2.1 x.1.2)) x.2.2 with hΨ
  have hΨm : Measurable Ψ := by
    refine hΦ.comp (measurable_fst.fst.prodMk (Measurable.prodMk ?_ measurable_snd.snd))
    exact hcnt.comp ((measurable_apply N).comp (measurable_fst.snd.prodMk measurable_snd))
  have h1 : ∫⁻ ω in A, Φ (Z ω) (cellNum N (n + 1) (chainY N (k + 1) ω)) (ω k).2 ∂exactMeasure p N =
      ∫⁻ x, Ψ x ∂(((exactMeasure p N).restrict A).map fun ω => ((Z ω, chainY N k ω), ω k)) := by
    rw [lintegral_map hΨm (hZY'.prodMk (measurable_pi_apply k))]
    rfl
  rw [h1, map_restrict_step p N k hZY hA, lintegral_prod _ hΨm.aemeasurable,
    lintegral_map hΨm.lintegral_prod_right' hZY']
  refine lintegral_congr fun ω => ?_
  set y := chainY N k ω
  set z := Z ω
  have hF : Measurable fun x : ℕ × ℝ => Φ z x.1 x.2 :=
      hΦ.comp (measurable_const.prodMk measurable_id)
  have hG : Measurable fun m : ℕ => ∫⁻ s, Φ z m s ∂expMeasure 1 := measurable_of_countable _
  have hGc : Measurable fun y' : Fin (N + 1) → ℕ =>
      ∫⁻ s, Φ z (cellNum N (n + 1) y') s ∂expMeasure 1 := hG.comp hcnt
  have h2 : ∫⁻ e, Ψ ((z, y), e) ∂JumpHold.stepMeasure (jumpP p N) =
      ∫⁻ y', ∫⁻ s, Φ z (cellNum N (n + 1) y') s ∂expMeasure 1 ∂(jumpP p N y).toMeasure := by
    have hΨz : Measurable fun e => Ψ ((z, y), e) := hΨm.comp (measurable_const.prodMk measurable_id)
    rw [JumpHold.stepMeasure, lintegral_prod _ hΨz.aemeasurable,
      ← Measure.infinitePi_map_eval (fun x => (jumpP p N x).toMeasure) y,
      lintegral_map (hGc : Measurable fun y' : Fin (N + 1) → ℕ =>
        ∫⁻ s, Φ z (cellNum N (n + 1) y') s ∂expMeasure 1) (measurable_pi_apply y)]
  rw [h2, lintegral_jumpP p hn y fun m => ∫⁻ s, Φ z m s ∂expMeasure 1, stepE]

/-- A second moment of the exponential law of rate one. -/
private lemma lintegral_sq_exp (A B : ℝ) :
    ∫⁻ s, ENNReal.ofReal ((A - B * s) ^ 2) ∂expMeasure 1 =
      ENNReal.ofReal (A ^ 2 - 2 * A * B + 2 * B ^ 2) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h1 : Integrable (fun s : ℝ => s) (expMeasure 1) := integrable_id_expMeasure one_pos
  have h2 : Integrable (fun s : ℝ => s ^ 2) (expMeasure 1) := integrable_pow_expMeasure one_pos 2
  have hint : Integrable (fun s : ℝ => A ^ 2 - 2 * A * B * s + B ^ 2 * s ^ 2) (expMeasure 1) :=
    ((integrable_const _).sub (h1.const_mul _)).add (h2.const_mul _)
  have hfun : (fun s : ℝ => (A - B * s) ^ 2) =
      fun s => A ^ 2 - 2 * A * B * s + B ^ 2 * s ^ 2 := by funext s; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [hfun]; exact hint)
    (Eventually.of_forall fun s => sq_nonneg _), hfun]
  congr 1
  have h3 : Integrable (fun s : ℝ => A ^ 2 - 2 * A * B * s) (expMeasure 1) :=
    (integrable_const _).sub (h1.const_mul _)
  rw [integral_add h3 (h2.const_mul _), integral_sub (integrable_const _) (h1.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_const]
  have e1 : ∫ s : ℝ, s ∂expMeasure 1 = 1 := by
    have := integral_id_expMeasure (r := 1) one_pos
    simpa using this
  have e2 : ∫ s : ℝ, s ^ 2 ∂expMeasure 1 = 2 := by
    have := integral_pow_expMeasure (r := 1) one_pos 2
    simpa using this
  rw [e1, e2]
  simp
  ring

variable {N} {n : ℕ} (hn : n + 1 ≤ N)
include hn

omit hn in
private lemma dn_pred (y : Fin (N + 1) → ℕ) (f : ℝ → ℝ≥0∞) (c : ℝ) :
    ENNReal.ofReal (dnR p N n y / c) * f ((cellNum N (n + 1) y - 1 : ℕ) : ℝ) =
      ENNReal.ofReal (dnR p N n y / c) * f ((cellNum N (n + 1) y : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos (cellNum N (n + 1) y) with h | h
  · simp [dnR, h]
  · rw [Nat.cast_sub h, Nat.cast_one]

/-- Conditional second moment of the compensated increment. -/
private lemma stepE_sq (y : Fin (N + 1) → ℕ) (σ w : ℝ) :
    stepE p N n y (fun m s => ENNReal.ofReal ((σ + w * ((m : ℝ) - cellNum N (n + 1) y -
      (upR p N n y - dnR p N n y) * (s / rateQ p N y))) ^ 2)) =
      ENNReal.ofReal (σ ^ 2 + w ^ 2 * ((upR p N n y + dnR p N n y) / rateQ p N y)) := by
  have hq := rateQ_pos p N y
  have hu := upR_nonneg p N n y
  have hd := dnR_nonneg p N n y
  have hr : 0 ≤ rateQ p N y - upR p N n y - dnR p N n y := by
    have := up_dn_le_rateQ p hn y; linarith
  have key : ∀ M : ℝ, ∫⁻ s, ENNReal.ofReal ((σ + w * (M - cellNum N (n + 1) y -
      (upR p N n y - dnR p N n y) * (s / rateQ p N y))) ^ 2) ∂expMeasure 1 =
      ENNReal.ofReal ((σ + w * (M - cellNum N (n + 1) y)) ^ 2 - 2 *
        (σ + w * (M - cellNum N (n + 1) y)) *
        (w * (upR p N n y - dnR p N n y) / rateQ p N y) +
        2 * (w * (upR p N n y - dnR p N n y) / rateQ p N y) ^ 2) := by
    intro M
    rw [← lintegral_sq_exp]
    refine lintegral_congr fun s => ?_
    congr 2
    ring
  have hpos : ∀ A B : ℝ, 0 ≤ A ^ 2 - 2 * A * B + 2 * B ^ 2 := fun A B => by
    nlinarith [sq_nonneg (A - B), sq_nonneg B]
  unfold stepE
  simp only [key]
  rw [dn_pred p y (fun M => ENNReal.ofReal ((σ + w * (M - cellNum N (n + 1) y)) ^ 2 -
    2 * (σ + w * (M - cellNum N (n + 1) y)) * (w * (upR p N n y - dnR p N n y) / rateQ p N y) +
        2 * (w * (upR p N n y - dnR p N n y) / rateQ p N y) ^ 2)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hpos _ _))
      (mul_nonneg (by positivity) (hpos _ _)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (by positivity) (hpos _ _))
      (mul_nonneg (by positivity) (hpos _ _))) (mul_nonneg (by positivity) (hpos _ _))]
  congr 1
  push_cast
  field_simp
  ring

/-- One-step balance of the discounted mean. -/
private lemma stepE_discount (y : Fin (N + 1) → ℕ) (t : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hl : netRate p (n + 1) ≤ γ) :
    stepE p N n y (fun m s => ENNReal.ofReal (exp (-(γ * (t + s / rateQ p N y))) * m)) +
      ENNReal.ofReal (γ - netRate p (n + 1)) *
        ENNReal.ofReal (exp (-(γ * t)) * cellNum N (n + 1) y / (rateQ p N y + γ)) =
      ENNReal.ofReal (exp (-(γ * t)) * cellNum N (n + 1) y) +
        ENNReal.ofReal (p.ν n) * ENNReal.ofReal
          (exp (-(γ * t)) * cellNum N n y / (rateQ p N y + γ)) := by
  have hq := rateQ_pos p N y
  have hu := upR_nonneg p N n y
  have hd := dnR_nonneg p N n y
  have hr : 0 ≤ rateQ p N y - upR p N n y - dnR p N n y := by
    have := up_dn_le_rateQ p hn y; linarith
  have hE := exp_pos (-(γ * t))
  have key : ∀ M : ℕ, ∫⁻ s, ENNReal.ofReal (exp (-(γ * (t + s / rateQ p N y))) * M) ∂expMeasure 1 =
      ENNReal.ofReal (exp (-(γ * t)) * (rateQ p N y / (rateQ p N y + γ)) * M) := by
    intro M
    have h := JumpHold.lintegral_exp_neg_mul_expMeasure_one (div_nonneg hγ.le hq.le)
    have hfun : ∀ s : ℝ, ENNReal.ofReal (exp (-(γ * (t + s / rateQ p N y))) * M) =
        ENNReal.ofReal (exp (-(γ * t)) * M) * ENNReal.ofReal (exp (-(γ / rateQ p N y * s))) := by
      intro s
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -(γ * (t + s / rateQ p N y)) = -(γ * t) + -(γ / rateQ p N y * s) by ring, exp_add]
      ring
    simp_rw [hfun]
    rw [lintegral_const_mul _ (by fun_prop), h, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  unfold stepE
  simp only [key]
  rw [dn_pred p y (fun M => ENNReal.ofReal (exp (-(γ * t)) *
      (rateQ p N y / (rateQ p N y + γ)) * M))]
  have hm : dnR p N n y / rateQ p N y * (exp (-(γ * t)) * (rateQ p N y / (rateQ p N y + γ)) *
      ((cellNum N (n + 1) y : ℝ) - 1)) = 0 ∨ (1 : ℝ) ≤ cellNum N (n + 1) y := by
    rcases Nat.eq_zero_or_pos (cellNum N (n + 1) y) with h | h
    · left; simp [dnR, h]
    · right; exact_mod_cast h
  have hm' : 0 ≤ dnR p N n y / rateQ p N y * (exp (-(γ * t)) *
      (rateQ p N y / (rateQ p N y + γ)) * ((cellNum N (n + 1) y : ℝ) - 1)) := by
    rcases hm with h | h
    · exact h.ge
    · have : 0 ≤ (cellNum N (n + 1) y : ℝ) - 1 := by linarith
      positivity
  have hgl : 0 ≤ γ - netRate p (n + 1) := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) hm', ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  push_cast
  unfold upR dnR netRate
  field_simp
  ring

end

/-! ### Almost sure properties of the steps -/

section

variable (p : Rates) (N : ℕ)

/-- Good step sequences: positive clocks, no explosion, and every step an event of positive rate or
no change of state. -/
private structure Good (ω : Steps N) : Prop where
  pos : ∀ k, 0 < (ω k).2
  tends : Tendsto (fun k => timeT p N k ω) atTop atTop
  step : ∀ k, chainY N (k + 1) ω = chainY N k ω ∨
    ∃ e, 0 < eventRate p N e (chainY N k ω) ∧ chainY N (k + 1) ω = eventSucc N e (chainY N k ω)

private lemma jumpP_support (y y' : Fin (N + 1) → ℕ) (h : y' ∈ (jumpP p N y).support) :
    y' = y ∨ ∃ e, 0 < eventRate p N e y ∧ y' = eventSucc N e y := by
  unfold jumpP EventJumpHold.jumpPMF at h
  split_ifs at h with h0
  · left
    simpa using h
  · right
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    refine ⟨e, ?_, rfl⟩
    rw [EventJumpHold.eventPMF, PMF.mem_support_ofFintype_iff] at he
    refine lt_of_le_of_ne (eventRate_nonneg p N e y) fun h1 => he ?_
    rw [← h1]
    simp

private lemma rateQ_le (y : Fin (N + 1) → ℕ) :
    rateQ p N y ≤ 1 + EventJumpHold.totalRate (eventRate p N) y := by
  unfold rateQ EventJumpHold.holdRate
  have : 0 ≤ EventJumpHold.totalRate (eventRate p N) y :=
    Finset.sum_nonneg fun e _ => eventRate_nonneg p N e y
  split_ifs <;> linarith

/-- Total number of cells. -/
private def totalNum (y : Fin (N + 1) → ℕ) : ℕ := ∑ i, y i

private lemma tot_eventSucc_le (e : Fin 3 × Fin (N + 1)) (y : Fin (N + 1) → ℕ) :
    totalNum N (eventSucc N e y) ≤ totalNum N y + 1 := by
  have key : ∀ i : Fin (N + 1), ∀ v,
      v ≤ y i + 1 → totalNum N (Function.update y i v) ≤ totalNum N y + 1 := by
    intro i v hv
    unfold totalNum
    have h1 : ∑ j ∈ univ.erase i, Function.update y i v j = ∑ j ∈ univ.erase i, y j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) v y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ y (Finset.mem_univ i),
      Function.update_self, h1]
    omega
  unfold eventSucc
  split_ifs
  · exact key _ _ le_rfl
  · exact key _ _ (by omega)
  · exact key _ _ le_rfl
  · omega

/-- A bound for all rates per cell. -/
private lemma exists_totalRate_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ y : Fin (N + 1) → ℕ,
    EventJumpHold.totalRate (eventRate p N) y ≤ c * totalNum N y := by
  set r : Fin 3 × Fin (N + 1) → ℝ := fun e =>
    if e.1 = 0 then (p.α e.2 : ℝ) else if e.1 = 1 then (p.β e.2 : ℝ) else (p.ν e.2 : ℝ) with hr
  have hr0 : ∀ e, 0 ≤ r e := fun e => by simp only [hr]; split_ifs <;> positivity
  refine ⟨∑ e, r e, Finset.sum_nonneg fun e _ => hr0 e, fun y => ?_⟩
  rw [EventJumpHold.totalRate, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => ?_
  have : (y e.2 : ℝ) ≤ totalNum N y := by
    exact_mod_cast Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.2)
  exact mul_le_mul_of_nonneg_left this (hr0 e)

private lemma lintegral_tot_le (y : Fin (N + 1) → ℕ) :
    ENNReal.ofReal (rateQ p N y) * ∫⁻ y', ((totalNum N y' : ℝ≥0) : ℝ≥0∞) ∂(jumpP p N y).toMeasure ≤
      ENNReal.ofReal (rateQ p N y * totalNum N y + EventJumpHold.totalRate (eventRate p N) y) := by
  by_cases h : EventJumpHold.totalRate (eventRate p N) y = 0
  · have hq : rateQ p N y = 1 := EventJumpHold.holdRate_eq_one_of_totalRate_eq_zero _ _ h
    rw [jumpP, EventJumpHold.jumpPMF_eq_pure_of_totalRate_eq_zero _ _ _ _ h, PMF.toMeasure_pure,
      lintegral_dirac, hq, h]
    simp
  · have hq : rateQ p N y = EventJumpHold.totalRate (eventRate p N) y :=
      EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero _ _ h
    have hqpos := rateQ_pos p N y
    have h1 : ∫⁻ y', ((totalNum N y' : ℝ≥0) : ℝ≥0∞) ∂(jumpP p N y).toMeasure ≤
        ENNReal.ofReal (totalNum N y + 1) := by
      have : ∀ᵐ y' ∂(jumpP p N y).toMeasure, ((totalNum N y' : ℝ≥0) : ℝ≥0∞) ≤
          ENNReal.ofReal (totalNum N y + 1) := by
        have hs : ∀ᵐ y' ∂(jumpP p N y).toMeasure, y' ∈ (jumpP p N y).support := by
          rw [ae_iff]
          exact (PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)).2
            (Set.disjoint_left.2 fun a ha h => h ha)
        filter_upwards [hs] with y' hy'
        have : totalNum N y' ≤ totalNum N y + 1 := by
          rcases jumpP_support p N y y' hy' with rfl | ⟨e, -, rfl⟩
          · omega
          · exact tot_eventSucc_le N e y
        rw [show ((totalNum N y : ℝ) + 1) = ((totalNum N y + 1 : ℕ) : ℝ) by push_cast; ring,
          ENNReal.ofReal_natCast, ENNReal.coe_natCast]
        exact_mod_cast this
      refine (lintegral_mono_ae this).trans ?_
      simp
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_mul hqpos.le, ← hq]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- The chain does not explode. -/
private lemma ae_tendsto_timeT :
    ∀ᵐ ω ∂exactMeasure p N, Tendsto (fun k => timeT p N k ω) atTop atTop := by
  obtain ⟨c, hc, hle⟩ := exists_totalRate_le p N
  refine JumpHold.ae_tendsto_jumpTime_atTop (P := jumpP p N) (V := fun y => (totalNum N y : ℝ≥0))
    (rateQ_pos p N) hc ?_ ?_ (initialState N)
  · intro y
    refine (lintegral_tot_le p N y).trans ?_
    have hq := rateQ_pos p N y
    have : ((totalNum N y : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (totalNum N y) := by
      rw [ENNReal.ofReal_natCast]; simp
    rw [this, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hle y
    linarith
  · intro m
    refine ⟨1 + c * m, fun y hy => (rateQ_le p N y).trans ?_⟩
    have h1 : (totalNum N y : ℝ) ≤ m := by
      have : ((totalNum N y : ℝ≥0) : ℝ) < m := by exact_mod_cast hy
      simpa using this.le
    have h2 := hle y
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    linarith

/-- Almost every step sequence is good. -/
private lemma ae_good : ∀ᵐ ω ∂exactMeasure p N, Good p N ω := by
  filter_upwards [StochasticCRNRegeneration.ae_clock_pos (jumpP p N), ae_tendsto_timeT p N,
    JumpHold.ae_step_mem_support (jumpP p N)] with ω h1 h2 h3
  exact ⟨h1, h2, fun k => jumpP_support p N _ _ (h3 k _)⟩

variable {p N}

/-- There are never cells of type zero. -/
private lemma Good.cnt_zero {ω : Steps N} (h : Good p N ω) (k : ℕ) :
    cellNum N 0 (chainY N k ω) = 0 := by
  induction k with
  | zero => simp [cellNum, chainY_zero, initialState]
  | succ k ih =>
    rcases h.step k with h1 | ⟨⟨j, i⟩, he, h1⟩
    · rw [h1, ih]
    · rw [h1]
      have h0 : chainY N k ω 0 = 0 := by simpa [cellNum] using ih
      have hi : j = 0 ∨ j = 1 → (0 : Fin (N + 1)) ≠ i := by
        rintro hj rfl
        simp [eventRate, h0] at he
      simp only [cellNum, Nat.zero_le, dite_eq_left, eventSucc]
      split_ifs with h2 h3 h4
      · simpa [Function.update_of_ne (hi (Or.inl h2))] using h0
      · simpa [Function.update_of_ne (hi (Or.inr h3))] using h0
      · have : (⟨0, by omega⟩ : Fin (N + 1)) ≠ ⟨(i : ℕ) + 1, by omega⟩ := by simp
        rw [Function.update_of_ne this]
        exact h0
      · exact h0

private lemma cnt_diff_event {n : ℕ} (hn : n + 1 ≤ N) (y : Fin (N + 1) → ℕ)
    (e : Fin 3 × Fin (N + 1)) :
    |(cellNum N (n + 1) (eventSucc N e y) : ℝ) - cellNum N (n + 1) y| ≤ 1 := by
  by_cases h0 : e = (0, ⟨n + 1, by omega⟩)
  · rw [h0, cnt_succ_div hn]; simp
  by_cases h1 : e = (1, ⟨n + 1, by omega⟩)
  · rw [h1, cnt_succ_death hn]
    rcases Nat.eq_zero_or_pos (cellNum N (n + 1) y) with h | h
    · simp [h]
    · rw [Nat.cast_sub h]; simp
  by_cases h2 : e = (2, ⟨n, by omega⟩)
  · rw [h2, cnt_succ_mut hn]; simp
  rw [cnt_succ_other hn y e h0 h1 h2]
  simp

/-- An event changes the number of cells of a type by at most one. -/
private lemma Good.cnt_diff {ω : Steps N} (h : Good p N ω) {n : ℕ} (hn : n + 1 ≤ N) (k : ℕ) :
    |(cellNum N (n + 1) (chainY N (k + 1) ω) : ℝ) - cellNum N (n + 1) (chainY N k ω)| ≤ 1 := by
  rcases h.step k with h1 | ⟨e, -, h1⟩
  · rw [h1]; simp
  · rw [h1]; exact cnt_diff_event hn _ e

/-- Extinction of type one is absorbing. -/
private lemma Good.cnt_one_absorb {ω : Steps N} (h : Good p N ω) (hN : 1 ≤ N) {k : ℕ}
    (hk : cellNum N 1 (chainY N k ω) = 0) {j : ℕ} (hj : k ≤ j) :
    cellNum N 1 (chainY N j ω) = 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact hk
  | succ j hj ih =>
    have hz := h.cnt_zero j
    set y := chainY N j ω
    rcases h.step j with h1 | ⟨e, he, h1⟩
    · rw [h1]; exact ih
    · rw [h1]
      have hn : 0 + 1 ≤ N := hN
      by_cases h0 : e = (0, ⟨0 + 1, by omega⟩)
      · have : eventRate p N e y = p.α 1 * cellNum N 1 y := by simp [h0, eventRate, cellNum, hN]
        rw [this, ih] at he
        simp at he
      by_cases h1 : e = (1, ⟨0 + 1, by omega⟩)
      · rw [h1]
        have := cnt_succ_death hn y
        simp only [zero_add] at this ⊢
        rw [this, ih]
      by_cases h2 : e = (2, ⟨0, by omega⟩)
      · have : eventRate p N e y = p.ν 0 * cellNum N 0 y := by simp [h2, eventRate, cellNum]
        rw [this, hz] at he
        simp at he
      have := cnt_succ_other hn y e h0 h1 h2
      simp only [zero_add] at this
      rw [this, ih]

private lemma Good.timeT_lt {ω : Steps N} (h : Good p N ω) (k : ℕ) :
    timeT p N k ω < timeT p N (k + 1) ω := by
  rw [timeT_succ]
  have := div_pos (h.pos k) (rateQ_pos p N (chainY N k ω))
  linarith

private lemma Good.timeT_mono {ω : Steps N} (h : Good p N ω) : Monotone fun k => timeT p N k ω :=
  StochasticCRNRegeneration.jumpTime_mono (rateQ_pos p N) fun k => (h.pos k).le

private lemma Good.timeT_nonneg {ω : Steps N} (h : Good p N ω) (k : ℕ) : 0 ≤ timeT p N k ω := by
  have := h.timeT_mono (Nat.zero_le k)
  simpa [timeT_zero] using this

end

/-! ### The compensated martingale -/

section

variable (p : Rates) (N : ℕ)

private lemma measurable_chainY' (k : ℕ) : Measurable (chainY N k) :=
  (measurable_chainY N k).mono ((past N).le k) le_rfl

private lemma measurable_timeT' (k : ℕ) : Measurable (timeT p N k) :=
  (measurable_timeT p N k).mono ((past N).le k) le_rfl

/-- Discounted occupation of type `n` at step `k`. -/
private noncomputable def occupation (n : ℕ) (γ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (exp (-(γ * timeT p N k ω)) * cellNum N n (chainY N k ω) /
    (rateQ p N (chainY N k ω) + γ)) ∂exactMeasure p N

/-- The mean of the discounted number of type-`n` cells at step `k`. -/
private noncomputable def discMean (n : ℕ) (γ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (exp (-(γ * timeT p N k ω)) * cellNum N n (chainY N k ω)) ∂exactMeasure p N

private lemma measurable_occ (n : ℕ) (γ : ℝ) (k : ℕ) : Measurable fun ω => ENNReal.ofReal
    (exp (-(γ * timeT p N k ω)) * cellNum N n (chainY N k ω) / (rateQ p N (chainY N k ω) + γ)) := by
  have h1 := measurable_timeT' p N k
  have h2 : Measurable fun ω => (cellNum N n (chainY N k ω) : ℝ) :=
    (measurable_of_countable fun y => (cellNum N n y : ℝ)).comp (measurable_chainY' N k)
  have h3 : Measurable fun ω => rateQ p N (chainY N k ω) :=
    (measurable_of_countable (rateQ p N)).comp (measurable_chainY' N k)
  fun_prop

private lemma measurable_disc (n : ℕ) (γ : ℝ) (k : ℕ) : Measurable fun ω => ENNReal.ofReal
    (exp (-(γ * timeT p N k ω)) * cellNum N n (chainY N k ω)) := by
  have h1 := measurable_timeT' p N k
  have h2 : Measurable fun ω => (cellNum N n (chainY N k ω) : ℝ) :=
    (measurable_of_countable fun y => (cellNum N n y : ℝ)).comp (measurable_chainY' N k)
  fun_prop

private lemma disc_succ {n : ℕ} (hn : n + 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) (hl : netRate p (n + 1) ≤ γ)
    (k : ℕ) :
    discMean p N (n + 1) γ (k + 1) + ENNReal.ofReal (γ - netRate p (n + 1)) * occupation p N
      (n + 1) γ k =
      discMean p N (n + 1) γ k + ENNReal.ofReal (p.ν n) * occupation p N n γ k := by
  have hZ : Measurable[past N k] fun ω => (timeT p N k ω, chainY N k ω) :=
    (measurable_timeT p N k).prodMk (measurable_chainY N k)
  have hΦ : Measurable fun x : (ℝ × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
      ENNReal.ofReal (exp (-(γ * (x.1.1 + x.2.2 / rateQ p N x.1.2))) * x.2.1) := by
    have h3 : Measurable fun x : (ℝ × (Fin (N + 1) → ℕ)) × ℕ × ℝ => rateQ p N x.1.2 :=
      (measurable_of_countable (rateQ p N)).comp measurable_fst.snd
    have h4 : Measurable fun x : (ℝ × (Fin (N + 1) → ℕ)) × ℕ × ℝ => (x.2.1 : ℝ) :=
      (measurable_of_countable fun m : ℕ => (m : ℝ)).comp measurable_snd.fst
    fun_prop
  have h := lintegral_step p N hn k hZ (Φ := fun z m s =>
    ENNReal.ofReal (exp (-(γ * (z.1 + s / rateQ p N z.2))) * m)) hΦ (A := Set.univ)
    MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  have h1 : discMean p N (n + 1) γ (k + 1) = ∫⁻ ω, stepE p N n (chainY N k ω) (fun m s =>
      ENNReal.ofReal (exp (-(γ * (timeT p N k ω + s / rateQ p N (chainY N k ω)))) * m))
      ∂exactMeasure p N := by
    rw [← h, discMean]
    refine lintegral_congr fun ω => ?_
    rw [timeT_succ]
  rw [h1, occupation, occupation, discMean, ← lintegral_const_mul _ (measurable_occ p N _ _ _),
    ← lintegral_const_mul _ (measurable_occ p N _ _ _),
    ← lintegral_add_right _ ((measurable_occ p N _ _ _).const_mul _),
    ← lintegral_add_right _ ((measurable_occ p N _ _ _).const_mul _)]
  refine lintegral_congr fun ω => ?_
  exact stepE_discount p hn _ _ hγ hl

private lemma disc_zero_ne_top (n : ℕ) (γ : ℝ) : discMean p N n γ 0 ≠ ⊤ := by
  simp only [discMean, chainY_zero, timeT_zero, lintegral_const, measure_univ, mul_one]
  exact ENNReal.ofReal_ne_top

private lemma sum_occ_eq {n : ℕ} (hn : n + 1 ≤ N) {γ : ℝ} (hγ : 0 < γ) (hl : netRate p (n + 1) ≤ γ)
    (K : ℕ) :
    discMean p N (n + 1) γ K +
      ENNReal.ofReal (γ - netRate p (n + 1)) * ∑ k ∈ range K, occupation p N (n + 1) γ k =
      discMean p N (n + 1) γ 0 + ENNReal.ofReal (p.ν n) * ∑ k ∈ range K, occupation p N n γ k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, mul_add]
    calc _ = (discMean p N (n + 1) γ (K + 1) +
          ENNReal.ofReal (γ - netRate p (n + 1)) * occupation p N (n + 1) γ K) +
          ENNReal.ofReal (γ - netRate p (n + 1)) * ∑ k ∈ range K, occupation p N (n + 1) γ k := by
            ring
      _ = (discMean p N (n + 1) γ K +
          ENNReal.ofReal (γ - netRate p (n + 1)) * ∑ k ∈ range K, occupation p N (n + 1) γ k) +
          ENNReal.ofReal (p.ν n) * occupation p N n γ K := by rw [disc_succ p N hn hγ hl]; ring
      _ = _ := by rw [ih]; ring

/-- The discounted occupation of type `n` is finite for discounts above `δ_n`. -/
private lemma exists_sum_occ_le (h1 : p.β 1 < p.α 1) (n : ℕ) (hn : n ≤ N) {γ : ℝ}
    (hγ : runMax p n < γ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ K, ∑ k ∈ range K, occupation p N n γ k ≤ C := by
  have hγ0 : 0 < γ := (runMax_pos p h1 n).trans hγ
  induction n with
  | zero =>
    refine ⟨0, ENNReal.zero_ne_top, fun K => ?_⟩
    refine (Finset.sum_eq_zero fun k _ => ?_).le
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_good p N] with ω hω
    simp [hω.cnt_zero k]
  | succ n ih =>
    have hle1 : runMax p n ≤ runMax p (n + 1) := le_max_left _ _
    have hle2 : netRate p (n + 1) ≤ runMax p (n + 1) := le_max_right _ _
    obtain ⟨C, hC, hCle⟩ := ih (by omega) (hle1.trans_lt hγ)
    have hg : 0 < γ - netRate p (n + 1) := by linarith
    have hg' : ENNReal.ofReal (γ - netRate p (n + 1)) ≠ 0 := by simpa using hg
    refine ⟨(discMean p N (n + 1) γ 0 + ENNReal.ofReal (p.ν n) * C) /
      ENNReal.ofReal (γ - netRate p (n + 1)), ?_, fun K => ?_⟩
    · exact ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨disc_zero_ne_top p N _ _,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC⟩) hg'
    · rw [ENNReal.le_div_iff_mul_le (Or.inl hg') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      calc _ ≤ discMean p N (n + 1) γ K + ENNReal.ofReal (γ - netRate p (n + 1)) *
            ∑ k ∈ range K, occupation p N (n + 1) γ k := le_add_self
        _ = _ := sum_occ_eq p N hn hγ0 (hle2.trans hγ.le) K
        _ ≤ _ := by gcongr; exact hCle K

/-- The holding rate is bounded below. -/
private lemma exists_le_rateQ : ∃ c : ℝ, 0 < c ∧ ∀ y, c ≤ rateQ p N y := by
  set r : Fin 3 × Fin (N + 1) → ℝ := fun e =>
    if e.1 = 0 then (p.α e.2 : ℝ) else if e.1 = 1 then (p.β e.2 : ℝ) else (p.ν e.2 : ℝ) with hr
  have hr0 : ∀ e, 0 ≤ r e := fun e => by simp only [hr]; split_ifs <;> positivity
  obtain ⟨e0, -, he0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3 × Fin (N + 1)))
    (fun e => if r e = 0 then 1 else r e) Finset.univ_nonempty
  set c := if r e0 = 0 then 1 else r e0
  have hc : 0 < c := by
    simp only [c]
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne (hr0 e0) (Ne.symm h)
  refine ⟨min 1 c, lt_min one_pos hc, fun y => ?_⟩
  unfold rateQ EventJumpHold.holdRate
  split_ifs with h
  · exact min_le_left _ _
  · refine (min_le_right _ _).trans ?_
    obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have he' : r e * y e.2 ≠ 0 := he
    have hre : r e ≠ 0 := left_ne_zero_of_mul he'
    have hy : y e.2 ≠ 0 := by exact_mod_cast right_ne_zero_of_mul he'
    have h1 : c ≤ r e := by simpa [hre] using he0 e (Finset.mem_univ e)
    have h2 : (1 : ℝ) ≤ y e.2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
    calc c ≤ r e := h1
      _ ≤ r e * y e.2 := le_mul_of_one_le_right (hr0 e) h2
      _ = eventRate p N e y := rfl
      _ ≤ _ := Finset.single_le_sum (f := fun e => eventRate p N e y)
        (fun e _ => eventRate_nonneg p N e y) (Finset.mem_univ e)

/-- Compensated increment of the number of type-`(n + 1)` cells. -/
private noncomputable def compIncr (n k : ℕ) (ω : Steps N) : ℝ :=
  cellNum N (n + 1) (chainY N (k + 1) ω) - cellNum N (n + 1) (chainY N k ω) -
    (upR p N n (chainY N k ω) - dnR p N n (chainY N k ω)) *
      ((ω k).2 / rateQ p N (chainY N k ω))

/-- Conditional variance rate. -/
private noncomputable def varR (n : ℕ) (y : Fin (N + 1) → ℕ) : ℝ :=
  (upR p N n y + dnR p N n y) / rateQ p N y

private lemma varR_nonneg (n y) : 0 ≤ varR p N n y :=
  div_nonneg (add_nonneg (upR_nonneg p N n y) (dnR_nonneg p N n y)) (rateQ_pos p N y).le

private lemma measurable_incr (n k : ℕ) : Measurable[past N (k + 1)] (compIncr p N n k) := by
  have h1 : Measurable[past N (k + 1)] fun ω => (cellNum N (n + 1) (chainY N (k + 1) ω) : ℝ) :=
    (measurable_of_countable fun y => (cellNum N (n + 1) y : ℝ)).comp (measurable_chainY N (k + 1))
  have h2' := (measurable_chainY N k).mono ((past N).mono k.le_succ) le_rfl
  have h2 : Measurable[past N (k + 1)] fun ω => (cellNum N (n + 1) (chainY N k ω) : ℝ) :=
    (measurable_of_countable fun y => (cellNum N (n + 1) y : ℝ)).comp h2'
  have h3 : Measurable[past N (k + 1)] fun ω =>
      upR p N n (chainY N k ω) - dnR p N n (chainY N k ω) :=
    (measurable_of_countable fun y => upR p N n y - dnR p N n y).comp h2'
  have h4 : Measurable[past N (k + 1)] fun ω => rateQ p N (chainY N k ω) :=
    (measurable_of_countable (rateQ p N)).comp h2'
  exact (h1.sub h2).sub (h3.mul ((measurable_step N k).snd.div h4))

/-- Conditional second moments of the compensated increments. -/
private lemma lintegral_sq_incr {n : ℕ} (hn : n + 1 ≤ N) (k : ℕ) {σ w : Steps N → ℝ}
    (hσ : Measurable[past N k] σ) (hw : Measurable[past N k] w)
    {A : Set (Steps N)} (hA : MeasurableSet[past N k] A) :
    ∫⁻ ω in A, ENNReal.ofReal ((σ ω + w ω * compIncr p N n k ω) ^ 2) ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal (σ ω ^ 2 + w ω ^ 2 * varR p N n (chainY N k ω))
        ∂exactMeasure p N := by
  have hZ : Measurable[past N k] fun ω => ((σ ω, w ω), chainY N k ω) :=
    (hσ.prodMk hw).prodMk (measurable_chainY N k)
  have hΦ : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
      ENNReal.ofReal ((x.1.1.1 + x.1.1.2 * ((x.2.1 : ℝ) - cellNum N (n + 1) x.1.2 -
        (upR p N n x.1.2 - dnR p N n x.1.2) * (x.2.2 / rateQ p N x.1.2))) ^ 2) := by
    have h3 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ => rateQ p N x.1.2 :=
      (measurable_of_countable (rateQ p N)).comp measurable_fst.snd
    have h4 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ => (x.2.1 : ℝ) :=
      (measurable_of_countable fun m : ℕ => (m : ℝ)).comp measurable_snd.fst
    have h5 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
        (cellNum N (n + 1) x.1.2 : ℝ) :=
      (measurable_of_countable fun y => (cellNum N (n + 1) y : ℝ)).comp measurable_fst.snd
    have h6 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
        upR p N n x.1.2 - dnR p N n x.1.2 :=
      (measurable_of_countable fun y => upR p N n y - dnR p N n y).comp measurable_fst.snd
    fun_prop
  refine (lintegral_step p N hn k hZ (Φ := fun z m s =>
    ENNReal.ofReal ((z.1.1 + z.1.2 * ((m : ℝ) - cellNum N (n + 1) z.2 -
        (upR p N n z.2 - dnR p N n z.2) * (s / rateQ p N z.2))) ^ 2)) hΦ hA).trans ?_
  exact lintegral_congr fun ω => stepE_sq p hn _ _ _

/-- Weighted compensated increments with finite variance are martingale differences. -/
private lemma setIntegral_incr {n : ℕ} (hn : n + 1 ≤ N) (k : ℕ) {w : Steps N → ℝ}
    (hw : Measurable[past N k] w)
    (hfin : ∫⁻ ω, ENNReal.ofReal (w ω ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N ≠ ⊤) :
    Integrable (fun ω => w ω * compIncr p N n k ω) (exactMeasure p N) ∧
      ∀ A, MeasurableSet[past N k] A →
        ∫ ω in A, w ω * compIncr p N n k ω ∂exactMeasure p N = 0 := by
  have hm : Measurable fun ω => w ω * compIncr p N n k ω :=
    (hw.mono ((past N).le _) le_rfl).mul ((measurable_incr p N n k).mono ((past N).le _) le_rfl)
  have hv : Measurable fun ω => w ω ^ 2 * varR p N n (chainY N k ω) :=
    ((hw.mono ((past N).le _) le_rfl).pow_const 2).mul
      ((measurable_of_countable (varR p N n)).comp (measurable_chainY' N k))
  have h0 : ∀ A, MeasurableSet[past N k] A →
      ∫⁻ ω in A, ENNReal.ofReal ((w ω * compIncr p N n k ω) ^ 2) ∂exactMeasure p N =
        ∫⁻ ω in A, ENNReal.ofReal (w ω ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N := by
    intro A hA
    have := lintegral_sq_incr p N hn k (σ := fun _ => 0) measurable_const hw hA
    simpa using this
  have h1 : ∀ A, MeasurableSet[past N k] A →
      ∫⁻ ω in A, ENNReal.ofReal ((1 + w ω * compIncr p N n k ω) ^ 2) ∂exactMeasure p N =
        exactMeasure p N A +
          ∫⁻ ω in A, ENNReal.ofReal (w ω ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N := by
    intro A hA
    have := lintegral_sq_incr p N hn k (σ := fun _ => 1) measurable_const hw hA
    rw [this]
    have h2 : ∀ ω, ENNReal.ofReal ((1 : ℝ) ^ 2 + w ω ^ 2 * varR p N n (chainY N k ω)) =
        1 + ENNReal.ofReal (w ω ^ 2 * varR p N n (chainY N k ω)) := by
      intro ω
      rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg (sq_nonneg _) (varR_nonneg p N n _))]
      simp
    simp_rw [h2]
    rw [lintegral_add_left measurable_const]
    simp
  have hsq : Integrable (fun ω => (w ω * compIncr p N n k ω) ^ 2) (exactMeasure p N) := by
    refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
    have := h0 Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at this
    rw [this]
    exact hfin.lt_top
  have hint : Integrable (fun ω => w ω * compIncr p N n k ω) (exactMeasure p N) := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [norm_eq_abs]
    simp only [Pi.add_apply]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w ω * compIncr p N n k ω - 1),
      sq_nonneg (w ω * compIncr p N n k ω + 1)]
  refine ⟨hint, fun A hA => ?_⟩
  have hA' : MeasurableSet A := (past N).le k _ hA
  have hfinA : ∫⁻ ω in A, ENNReal.ofReal (w ω ^ 2 * varR p N n (chainY N k ω))
      ∂exactMeasure p N ≠ ⊤ := ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)
  have hm1 : Measurable fun ω => (1 + w ω * compIncr p N n k ω) ^ 2 :=
    (measurable_const.add hm).pow_const 2
  have e1 : ∫ ω in A, (1 + w ω * compIncr p N n k ω) ^ 2 ∂exactMeasure p N =
      (exactMeasure p N).real A + ∫ ω in A, (w ω * compIncr p N n k ω) ^ 2 ∂exactMeasure p N := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
      hm1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
      (hm.pow_const 2).aestronglyMeasurable, h0 A hA, h1 A hA,
      ENNReal.toReal_add (measure_ne_top _ _) hfinA, measureReal_def]
  have e2 : ∫ ω in A, (1 + w ω * compIncr p N n k ω) ^ 2 ∂exactMeasure p N =
      (exactMeasure p N).real A + 2 * ∫ ω in A, w ω * compIncr p N n k ω ∂exactMeasure p N +
        ∫ ω in A, (w ω * compIncr p N n k ω) ^ 2 ∂exactMeasure p N := by
    have : ∀ ω, (1 + w ω * compIncr p N n k ω) ^ 2 =
        (1 + 2 * (w ω * compIncr p N n k ω)) + (w ω * compIncr p N n k ω) ^ 2 := fun ω => by ring
    simp_rw [this]
    have i1 : IntegrableOn (fun ω => 1 + 2 * (w ω * compIncr p N n k ω)) A (exactMeasure p N) :=
      ((integrable_const (1 : ℝ)).add (hint.const_mul 2)).integrableOn
    rw [integral_add i1 hsq.integrableOn,
      integral_add (integrable_const (1 : ℝ)).integrableOn (hint.const_mul 2).integrableOn,
      integral_const_mul]
    simp [measureReal_def]
  linarith

/-- The normalized martingale. -/
private noncomputable def martS (n : ℕ) (κ : ℝ) (K : ℕ) (ω : Steps N) : ℝ :=
  ∑ k ∈ range K, exp (-(κ * timeT p N k ω)) * compIncr p N n k ω

private lemma martS_succ (n : ℕ) (κ : ℝ) (K : ℕ) (ω : Steps N) : martS p N n κ (K + 1) ω =
    martS p N n κ K ω + exp (-(κ * timeT p N K ω)) * compIncr p N n K ω := by
  simp [martS, sum_range_succ]

private lemma measurable_weight (κ : ℝ) (k : ℕ) :
    Measurable[past N k] fun ω => exp (-(κ * timeT p N k ω)) :=
  measurable_exp.comp ((measurable_timeT p N k).const_mul κ).neg

private lemma measurable_martS (n : ℕ) (κ : ℝ) (K : ℕ) :
    Measurable[past N K] (martS p N n κ K) := by
  unfold martS
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have hk : k + 1 ≤ K := mem_range.1 hk
  exact ((measurable_weight p N κ k).mono ((past N).mono (by omega)) le_rfl).mul
    ((measurable_incr p N n k).mono ((past N).mono hk) le_rfl)

/-- The variances of the weighted compensated increments are summable. -/
private lemma exists_sum_var_le (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : n + 1 ≤ N) {κ : ℝ}
    (hκ : runMax p (n + 1) < 2 * κ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ K, ∑ k ∈ range K, ∫⁻ ω, ENNReal.ofReal
      (exp (-(κ * timeT p N k ω)) ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N ≤ C := by
  have hγ : 0 < 2 * κ := (runMax_pos p h1 _).trans hκ
  obtain ⟨C1, hC1, hC1'⟩ := exists_sum_occ_le p N h1 (n + 1) hn hκ
  obtain ⟨C2, hC2, hC2'⟩ := exists_sum_occ_le p N h1 n (by omega)
    ((le_max_left _ _ : runMax p n ≤ runMax p (n + 1)).trans_lt hκ)
  obtain ⟨c, hc, hcq⟩ := exists_le_rateQ p N
  set B : ℝ := ((p.α (n + 1) : ℝ) + p.β (n + 1) + p.ν n) * (1 + 2 * κ / c) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨ENNReal.ofReal B * (C1 + C2), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨hC1, hC2⟩), fun K => ?_⟩
  refine le_trans ?_ (mul_le_mul_right (add_le_add (hC1' K) (hC2' K)) _)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hmo : Measurable fun ω => ENNReal.ofReal (exp (-(2 * κ * timeT p N k ω)) *
      cellNum N (n + 1) (chainY N k ω) / (rateQ p N (chainY N k ω) + 2 * κ)) +
      ENNReal.ofReal (exp (-(2 * κ * timeT p N k ω)) *
      cellNum N n (chainY N k ω) / (rateQ p N (chainY N k ω) + 2 * κ)) :=
    (measurable_occ p N (n + 1) (2 * κ) k).add (measurable_occ p N n (2 * κ) k)
  rw [occupation, occupation, ← lintegral_add_left (measurable_occ p N _ _ _),
    ← lintegral_const_mul _ hmo]
  refine lintegral_mono fun ω => ?_
  set y := chainY N k ω
  have hq := rateQ_pos p N y
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : exp (-(κ * timeT p N k ω)) ^ 2 = exp (-(2 * κ * timeT p N k ω)) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e1]
  have h2 : upR p N n y + dnR p N n y ≤ ((p.α (n + 1) : ℝ) + p.β (n + 1) + p.ν n) *
      (cellNum N (n + 1) y + cellNum N n y) := by
    unfold upR dnR
    have a1 : (0 : ℝ) ≤ p.α (n + 1) := NNReal.coe_nonneg _
    have a2 : (0 : ℝ) ≤ p.β (n + 1) := NNReal.coe_nonneg _
    have a3 : (0 : ℝ) ≤ p.ν n := NNReal.coe_nonneg _
    have b1 : (0 : ℝ) ≤ cellNum N (n + 1) y := Nat.cast_nonneg _
    have b2 : (0 : ℝ) ≤ cellNum N n y := Nat.cast_nonneg _
    nlinarith [mul_nonneg a1 b2, mul_nonneg a2 b2, mul_nonneg a3 b1]
  have h3 : 1 / rateQ p N y ≤ (1 + 2 * κ / c) / (rateQ p N y + 2 * κ) := by
    rw [div_le_div_iff₀ hq (by positivity)]
    have : 2 * κ ≤ 2 * κ / c * rateQ p N y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left (hcq y) hγ.le
    linarith
  have h4 : varR p N n y ≤ B * (cellNum N (n + 1) y + cellNum N n y) / (rateQ p N y + 2 * κ) := by
    unfold varR
    calc (upR p N n y + dnR p N n y) / rateQ p N y
        = (upR p N n y + dnR p N n y) * (1 / rateQ p N y) := by ring
      _ ≤ (((p.α (n + 1) : ℝ) + p.β (n + 1) + p.ν n) * (cellNum N (n + 1) y + cellNum N n y)) *
          ((1 + 2 * κ / c) / (rateQ p N y + 2 * κ)) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = _ := by rw [hB]; ring
  calc exp (-(2 * κ * timeT p N k ω)) * varR p N n y
      ≤ exp (-(2 * κ * timeT p N k ω)) *
        (B * (cellNum N (n + 1) y + cellNum N n y) / (rateQ p N y + 2 * κ)) :=
        mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    _ = _ := by ring

/-- The normalized martingale is almost surely bounded. -/
private lemma ae_bdd_martS (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : n + 1 ≤ N) {κ : ℝ}
    (hκ : runMax p (n + 1) < 2 * κ) :
    ∀ᵐ ω ∂exactMeasure p N, ∃ B, 0 ≤ B ∧ ∀ K, |martS p N n κ K ω| ≤ B := by
  obtain ⟨C, hC, hCle⟩ := exists_sum_var_le p N h1 hn hκ
  have hsq : ∀ K, ∫⁻ ω, ENNReal.ofReal (martS p N n κ K ω ^ 2) ∂exactMeasure p N =
      ∑ k ∈ range K, ∫⁻ ω, ENNReal.ofReal
        (exp (-(κ * timeT p N k ω)) ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N := by
    intro K
    induction K with
    | zero => simp [martS]
    | succ K ih =>
      have := lintegral_sq_incr p N hn K (measurable_martS p N n κ K) (measurable_weight p N κ K)
        (A := Set.univ) MeasurableSet.univ
      simp only [Measure.restrict_univ] at this
      rw [sum_range_succ, ← ih]
      simp_rw [martS_succ]
      rw [this, ← lintegral_add_left]
      · refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (varR_nonneg p N n _))]
      · exact (((measurable_martS p N n κ K).mono
        ((past N).le _) le_rfl).pow_const 2).ennreal_ofReal
  have hfin : ∀ k, ∫⁻ ω, ENNReal.ofReal
      (exp (-(κ * timeT p N k ω)) ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N ≠ ⊤ :=
    fun k => ne_top_of_le_ne_top hC ((single_le_sum (f := fun k => ∫⁻ ω, ENNReal.ofReal
      (exp (-(κ * timeT p N k ω)) ^ 2 * varR p N n (chainY N k ω)) ∂exactMeasure p N)
      (fun _ _ => zero_le) (mem_range.2 k.lt_succ_self)).trans (hCle (k + 1)))
  have hstep := fun k => setIntegral_incr p N hn k (measurable_weight p N κ k) (hfin k)
  have hint : ∀ K, Integrable (martS p N n κ K) (exactMeasure p N) := fun K =>
    integrable_finsetSum _ fun k _ => (hstep k).1
  have hmart : Martingale (martS p N n κ) (past N) (exactMeasure p N) := by
    refine martingale_of_setIntegral_eq_succ
      (fun K => (measurable_martS p N n κ K).stronglyMeasurable) hint fun K A hA => ?_
    simp_rw [martS_succ]
    rw [integral_add (hint K).integrableOn (hstep K).1.integrableOn, (hstep K).2 A hA, add_zero]
  have hbdd : ⨆ K, eLpNorm (martS p N n κ K) 1 (exactMeasure p N) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun K => ?_)
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC.lt_top⟩)
    rw [eLpNorm_one_eq_lintegral_eNorm (hint K).1]
    calc ∫⁻ ω, ‖martS p N n κ K ω‖ₑ ∂exactMeasure p N
        ≤ ∫⁻ ω, (1 + ENNReal.ofReal (martS p N n κ K ω ^ 2)) ∂exactMeasure p N := by
          refine lintegral_mono fun ω => ?_
          rw [eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (martS p N n κ K ω - 1),
            sq_nonneg (martS p N n κ K ω + 1)]
      _ = 1 + ∫⁻ ω, ENNReal.ofReal (martS p N n κ K ω ^ 2) ∂exactMeasure p N := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      _ ≤ 1 + C := add_le_add le_rfl ((hsq K).trans_le (hCle K))
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω hω
  obtain ⟨c, hc⟩ := hω
  obtain ⟨B, hB⟩ := hc.abs.bddAbove_range
  exact ⟨max B 0, le_max_right _ _, fun K => (hB ⟨K, rfl⟩).trans (le_max_left _ _)⟩

end

/-! ### The continuous-time path -/

section

variable (p : Rates) (N : ℕ)

/-- The state of the path at time `t`. -/
private noncomputable def pathX (ω : Steps N) (t : ℝ) : Fin (N + 1) → ℕ :=
  JumpHold.path (rateQ p N) (initialState N) ω t

private lemma cellCount_eq (n : ℕ) (ω : Steps N) (t : ℝ) :
    cellCount p N n ω t = cellNum N n (pathX p N ω t) := rfl

variable {p N}
variable {ω : Steps N} (h : Good p N ω)
include h

private lemma Good.path_eq {t : ℝ} {k : ℕ} (h1 : timeT p N k ω ≤ t) (h2 : t < timeT p N (k + 1) ω) :
    pathX p N ω t = chainY N k ω :=
  JumpHold.path_eq_ctmcJumpChain (rateQ_pos p N) (fun j => (h.pos j).le) h1 h2

private lemma Good.path_timeT (k : ℕ) : pathX p N ω (timeT p N k ω) = chainY N k ω :=
  h.path_eq le_rfl (h.timeT_lt k)

private lemma Good.exists_index {t : ℝ} (ht : 0 ≤ t) :
    ∃ k, timeT p N k ω ≤ t ∧ t < timeT p N (k + 1) ω :=
  StochasticCRNRegeneration.exists_jumpTime_le_lt h.tends ht

private lemma Good.measurable_path : Measurable (pathX p N ω) :=
  StochasticCRNRegeneration.measurable_path (rateQ_pos p N) (fun k => (h.pos k).le) h.tends

private lemma Good.measurable_comp (f : (Fin (N + 1) → ℕ) → ℝ) :
    Measurable fun t => f (pathX p N ω t) :=
  (measurable_of_countable f).comp h.measurable_path

private lemma Good.right_cont (f : (Fin (N + 1) → ℕ) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun t => f (pathX p N ω t)) (Set.Ici t) t := by
  obtain ⟨k, h1, h2⟩ := h.exists_index ht
  have hev : (fun s => f (pathX p N ω s)) =ᶠ[𝓝[≥] t] fun _ => f (chainY N k ω) := by
    filter_upwards [Ico_mem_nhdsGE h2] with s hs
    rw [h.path_eq (h1.trans hs.1) hs.2]
  exact (continuousWithinAt_const (b := f (chainY N k ω))).congr_of_eventuallyEq hev
    (by simp only [h.path_eq h1 h2])

private lemma Good.local_bound (f : (Fin (N + 1) → ℕ) → ℝ) (t : ℝ) :
    ∃ B, ∀ s, 0 ≤ s → s ≤ t → |f (pathX p N ω s)| ≤ B := by
  obtain ⟨K, hK⟩ := (h.tends.eventually_gt_atTop t).exists
  refine ⟨∑ k ∈ range K, |f (chainY N k ω)|, fun s hs hst => ?_⟩
  obtain ⟨k, h1, h2⟩ := h.exists_index hs
  have hkK : k < K := by
    by_contra hc
    have := h.timeT_mono (not_lt.1 hc)
    simp only at this
    linarith
  rw [h.path_eq h1 h2]
  exact single_le_sum (f := fun k => |f (chainY N k ω)|) (fun _ _ => abs_nonneg _)
    (mem_range.2 hkK)

private lemma Good.intervalIntegrable (f : (Fin (N + 1) → ℕ) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => f (pathX p N ω s)) volume 0 t := by
  obtain ⟨B, hB⟩ := h.local_bound f t
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne
    (h.measurable_comp f).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => hB s hs.1.le hs.2)

private lemma Good.integral_piece (f : (Fin (N + 1) → ℕ) → ℝ) {t : ℝ} {k : ℕ}
    (h1 : timeT p N k ω ≤ t) (h2 : t ≤ timeT p N (k + 1) ω) :
    ∫ s in (timeT p N k ω)..t, f (pathX p N ω s) = f (chainY N k ω) * (t - timeT p N k ω) := by
  have : ∫ s in (timeT p N k ω)..t, f (pathX p N ω s) =
      ∫ _s in (timeT p N k ω)..t, f (chainY N k ω) := by
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
    simp only [h.path_eq hs.1 (hs.2.trans_le h2)]
  rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma Good.integral_timeT (f : (Fin (N + 1) → ℕ) → ℝ) (k : ℕ) :
    ∫ s in (0)..(timeT p N k ω), f (pathX p N ω s) =
      ∑ j ∈ range k, f (chainY N j ω) * ((ω j).2 / rateQ p N (chainY N j ω)) := by
  induction k with
  | zero => simp [timeT_zero]
  | succ k ih =>
    have i1 := h.intervalIntegrable f (h.timeT_nonneg k)
    have i2 := h.intervalIntegrable f (h.timeT_nonneg (k + 1))
    rw [sum_range_succ, ← ih,
      ← intervalIntegral.integral_add_adjacent_intervals i1 (i1.symm.trans i2),
      h.integral_piece f (h.timeT_lt k).le le_rfl, timeT_succ]
    ring

/-- The time integral of an observable of the path. -/
private lemma Good.integral_path (f : (Fin (N + 1) → ℕ) → ℝ) {t : ℝ} {k : ℕ}
    (h1 : timeT p N k ω ≤ t) (h2 : t < timeT p N (k + 1) ω) :
    ∫ s in (0)..t, f (pathX p N ω s) =
      ∑ j ∈ range k, f (chainY N j ω) * ((ω j).2 / rateQ p N (chainY N j ω)) +
        f (chainY N k ω) * (t - timeT p N k ω) := by
  have i1 := h.intervalIntegrable f (h.timeT_nonneg k)
  have i2 := h.intervalIntegrable f ((h.timeT_nonneg k).trans h1)
  rw [← h.integral_timeT, ← intervalIntegral.integral_add_adjacent_intervals i1 (i1.symm.trans i2),
    h.integral_piece f h1 h2.le]

end

/-! ### The fluctuation bound -/

section

variable {p : Rates} {N : ℕ}

/-- Summation by parts for the compensated increments. -/
private lemma Good.abel_bound {ω : Steps N} (h : Good p N ω) {n : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ)
    (hB : ∀ K, |martS p N n κ K ω| ≤ B) (K : ℕ) :
    |∑ k ∈ range K, compIncr p N n k ω| ≤ 2 * B * exp (κ * timeT p N K ω) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have key : |∑ k ∈ range K, compIncr p N n k ω - exp (κ * timeT p N K ω) * martS p N n κ K ω| ≤
      B * (exp (κ * timeT p N K ω) - 1) := by
    induction K with
    | zero => simp [martS, timeT_zero]
    | succ K ih =>
      have hmono : exp (κ * timeT p N K ω) ≤ exp (κ * timeT p N (K + 1) ω) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left (h.timeT_lt K).le hκ)
      have hinc : compIncr p N n K ω = exp (κ * timeT p N K ω) *
          (martS p N n κ (K + 1) ω - martS p N n κ K ω) := by
        rw [martS_succ, exp_neg]
        have := (exp_pos (κ * timeT p N K ω)).ne'
        field_simp
        ring
      have e1 : ∑ k ∈ range (K + 1), compIncr p N n k ω -
          exp (κ * timeT p N (K + 1) ω) * martS p N n κ (K + 1) ω =
          (∑ k ∈ range K, compIncr p N n k ω - exp (κ * timeT p N K ω) * martS p N n κ K ω) -
          (exp (κ * timeT p N (K + 1) ω) - exp (κ * timeT p N K ω)) * martS p N n κ (K + 1) ω := by
        rw [sum_range_succ, hinc]; ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hmono)]
      have := mul_le_mul_of_nonneg_left (hB (K + 1)) (sub_nonneg.2 hmono)
      linarith
  have h1 : |exp (κ * timeT p N K ω) * martS p N n κ K ω| ≤ exp (κ * timeT p N K ω) * B := by
    rw [abs_mul, abs_exp]
    exact mul_le_mul_of_nonneg_left (hB K) (exp_pos _).le
  have h2 := abs_sub_abs_le_abs_sub (∑ k ∈ range K, compIncr p N n k ω)
    (exp (κ * timeT p N K ω) * martS p N n κ K ω)
  linarith

/-- The fluctuation of the type-`(n + 1)` population around its drift. -/
private noncomputable def fluct (p : Rates) (N n : ℕ) (ω : Steps N) (t : ℝ) : ℝ :=
  cellNum N (n + 1) (pathX p N ω t) - cellNum N (n + 1) (pathX p N ω 0) -
    ∫ s in (0)..t, (netRate p (n + 1) * cellNum N (n + 1) (pathX p N ω s) +
      p.ν n * cellNum N n (pathX p N ω s))

private lemma Good.fluct_bound {ω : Steps N} (h : Good p N ω) {n : ℕ} (hn : n + 1 ≤ N) {κ B : ℝ}
    (hκ : 0 ≤ κ) (hB : ∀ K, |martS p N n κ K ω| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    |fluct p N n ω t| ≤ (4 * B + 1) * exp (κ * t) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨k, h1, h2⟩ := h.exists_index ht
  set b : (Fin (N + 1) → ℕ) → ℝ :=
    fun y => netRate p (n + 1) * cellNum N (n + 1) y + p.ν n * cellNum N n y
    with hb
  have hbud : ∀ y, upR p N n y - dnR p N n y = b y := fun y => by
    simp only [hb, upR, dnR, netRate]; ring
  have h0 : pathX p N ω 0 = chainY N 0 ω := by
    have := h.path_timeT 0
    rwa [timeT_zero] at this
  have hsum : ∑ j ∈ range k, compIncr p N n j ω =
      cellNum N (n + 1) (chainY N k ω) - cellNum N (n + 1) (chainY N 0 ω) -
        ∑ j ∈ range k, b (chainY N j ω) * ((ω j).2 / rateQ p N (chainY N j ω)) := by
    simp only [compIncr, hbud]
    rw [sum_sub_distrib, sum_range_sub (fun j => (cellNum N (n + 1) (chainY N j ω) : ℝ))]
  have e1 : fluct p N n ω t = ∑ j ∈ range k, compIncr p N n j ω -
      b (chainY N k ω) * (t - timeT p N k ω) := by
    have := h.integral_path b h1 h2
    simp only [hb] at this
    rw [fluct, this, hsum, h.path_eq h1 h2, h0]
    simp only [hb]
    ring
  have hE1 : 1 ≤ exp (κ * timeT p N k ω) := one_le_exp (mul_nonneg hκ (h.timeT_nonneg k))
  have e2 : |b (chainY N k ω) * (t - timeT p N k ω)| ≤ 1 + 2 * B * exp (κ * timeT p N k ω) := by
    have hH : t - timeT p N k ω ≤ (ω k).2 / rateQ p N (chainY N k ω) := by
      rw [timeT_succ] at h2; linarith
    have h3 : |b (chainY N k ω) * ((ω k).2 / rateQ p N (chainY N k ω))| ≤
        1 + 2 * B * exp (κ * timeT p N k ω) := by
      have h4 : b (chainY N k ω) * ((ω k).2 / rateQ p N (chainY N k ω)) =
          ((cellNum N (n + 1) (chainY N (k + 1) ω) : ℝ) - cellNum N (n + 1) (chainY N k ω)) -
            compIncr p N n k ω := by
        simp only [compIncr, hbud]; ring
      have h5 : compIncr p N n k ω = exp (κ * timeT p N k ω) *
          (martS p N n κ (k + 1) ω - martS p N n κ k ω) := by
        rw [martS_succ, exp_neg]
        have := (exp_pos (κ * timeT p N k ω)).ne'
        field_simp
        ring
      rw [h4]
      refine (abs_sub _ _).trans (add_le_add (h.cnt_diff hn k) ?_)
      rw [h5, abs_mul, abs_exp]
      have := (abs_sub (martS p N n κ (k + 1) ω) (martS p N n κ k ω)).trans
        (add_le_add (hB (k + 1)) (hB k))
      nlinarith [exp_pos (κ * timeT p N k ω)]
    refine le_trans ?_ h3
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact hH
  have e3 := h.abel_bound hκ hB k
  have e4 : exp (κ * timeT p N k ω) ≤ exp (κ * t) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hκ)
  rw [e1]
  refine (abs_sub _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left e4 hB0]

end

/-! ### The exponential martingale -/

section

variable (p : Rates) (N : ℕ)

/-- One-step identity for a solution `g` of the backward equation and a primitive `L` of `1 - g`. -/
private lemma stepE_exp {N} {n : ℕ} (hn : n + 1 ≤ N) (y : Fin (N + 1) → ℕ) (t a : ℝ) {g L : ℝ → ℝ}
    {K : ℝ}
    (hg : ∀ s, HasDerivAt g
      (-(p.α (n + 1) * g s ^ 2 + p.β (n + 1) - (p.α (n + 1) + p.β (n + 1)) * g s)) s)
    (hL : ∀ s, HasDerivAt L (1 - g s) s) (g0 : ∀ s, 0 ≤ g s) (g1 : ∀ s, g s ≤ 1)
    (hK : ∀ s, L s ≤ K) :
    stepE p N n y (fun m s => ENNReal.ofReal (g (t + s / rateQ p N y) ^ m *
      exp (a + p.ν n * cellNum N n y * (L (t + s / rateQ p N y) - L t)))) =
      ENNReal.ofReal (g t ^ cellNum N (n + 1) y * exp a) := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set q := rateQ p N y with hqdef
  set m := cellNum N (n + 1) y with hm
  set w : ℝ := p.ν n * cellNum N n y with hw
  have hq : 0 < q := rateQ_pos p N y
  have hu : 0 ≤ upR p N n y := upR_nonneg p N n y
  have hd : 0 ≤ dnR p N n y := dnR_nonneg p N n y
  have hr : 0 ≤ q - upR p N n y - dnR p N n y := by
    have := up_dn_le_rateQ p hn y; linarith
  have hw0 : 0 ≤ w := by positivity
  have hgm : Measurable g := (continuous_iff_continuousAt.2 fun s => (hg s).continuousAt).measurable
  have hLm : Measurable L := (continuous_iff_continuousAt.2 fun s => (hL s).continuousAt).measurable
  set E : ℝ → ℝ := fun s => exp (a + w * (L (t + s / q) - L t)) with hE
  set G : ℝ → ℝ := fun s => g (t + s / q) with hG
  have hGm : Measurable G := hgm.comp (by fun_prop)
  have hEm : Measurable E := by
    have : Measurable fun s => L (t + s / q) := hLm.comp (by fun_prop)
    fun_prop
  set f : ℝ → ℝ := fun s => (upR p N n y * G s ^ (m + 1) + dnR p N n y * G s ^ (m - 1) +
    (q - upR p N n y - dnR p N n y) * G s ^ m) / q * E s with hf
  have hG0 : ∀ s, 0 ≤ G s := fun s => g0 _
  have hG1 : ∀ s, G s ≤ 1 := fun s => g1 _
  have hE0 : ∀ s, 0 < E s := fun s => exp_pos _
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    have := hG0 s; have := (hE0 s).le
    simp only [hf]
    positivity
  have h1 : stepE p N n y (fun m s => ENNReal.ofReal (g (t + s / q) ^ m *
      exp (a + w * (L (t + s / q) - L t)))) = ∫⁻ s, ENNReal.ofReal (f s) ∂expMeasure 1 := by
    have hMm : ∀ M : ℕ, Measurable fun s => ENNReal.ofReal (G s ^ M * E s) := fun M =>
      ((hGm.pow_const M).mul hEm).ennreal_ofReal
    change ENNReal.ofReal (upR p N n y / q) * ∫⁻ s, ENNReal.ofReal (G s ^ (m + 1) * E s) ∂_ +
      ENNReal.ofReal (dnR p N n y / q) * ∫⁻ s, ENNReal.ofReal (G s ^ (m - 1) * E s) ∂_ +
      ENNReal.ofReal ((q - upR p N n y - dnR p N n y) / q) *
        ∫⁻ s, ENNReal.ofReal (G s ^ m * E s) ∂_ = _
    rw [← lintegral_const_mul _ (hMm _), ← lintegral_const_mul _ (hMm _),
      ← lintegral_const_mul _ (hMm _), ← lintegral_add_left ((hMm _).const_mul _),
      ← lintegral_add_right _ ((hMm _).const_mul _)]
    refine lintegral_congr fun s => ?_
    have := hG0 s; have := (hE0 s).le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [hf]
    ring
  rw [h1]
  -- the primitive
  set F : ℝ → ℝ := fun s => -(exp (-s) * (G s ^ m * E s)) with hF
  have hder : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F (exp (-s) * f s) s := by
    intro s _
    have a1 : HasDerivAt (fun s => t + s / q) (1 / q) s :=
      ((hasDerivAt_id s).div_const q).const_add t
    have a2 : HasDerivAt G (-(p.α (n + 1) * G s ^ 2 + p.β (n + 1) -
        (p.α (n + 1) + p.β (n + 1)) * G s) * (1 / q)) s := (hg _).comp s a1
    have a3 : HasDerivAt (fun s => L (t + s / q)) ((1 - G s) * (1 / q)) s := (hL _).comp s a1
    have a4 : HasDerivAt E (E s * (w * ((1 - G s) * (1 / q)))) s :=
      (((a3.sub_const (L t)).const_mul w).const_add a).exp
    have a5 : HasDerivAt (fun s => exp (-s)) (exp (-s) * (-1)) s := (hasDerivAt_neg s).exp
    have a6 := (a5.mul ((a2.pow m).mul a4)).neg
    refine a6.congr_deriv ?_
    simp only [hf, Pi.mul_apply, Pi.pow_apply]
    have hq' := hq.ne'
    have hup : upR p N n y = p.α (n + 1) * m + w := rfl
    have hdn : dnR p N n y = p.β (n + 1) * m := rfl
    rw [hup, hdn]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · rw [hm0]
      field_simp
      push_cast
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  have hpos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ exp (-s) * f s := fun s _ =>
    mul_nonneg (exp_pos _).le (hf0 s)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hb : ∀ s, |F s| ≤ exp (-s) * exp (a + w * (K - L t)) := fun s => by
      have h3 : G s ^ m ≤ 1 := pow_le_one₀ (hG0 s) (hG1 s)
      have h4 : E s ≤ exp (a + w * (K - L t)) := by
        refine exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right (hK (t + s / q)) (L t)) hw0
        linarith
      simp only [hF]
      rw [abs_neg, abs_of_nonneg (by have := hG0 s; have := (hE0 s).le; positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      calc G s ^ m * E s ≤ 1 * E s := mul_le_mul_of_nonneg_right h3 (hE0 s).le
        _ ≤ _ := by rw [one_mul]; exact h4
    refine squeeze_zero_norm hb ?_
    have := (tendsto_exp_neg_atTop_nhds_zero).mul_const (exp (a + w * (K - L t)))
    rwa [zero_mul] at this
  have hint := integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim
  have hfun : (fun s : ℝ => 1 * exp (-(1 * s)) * f s) = fun s => exp (-s) * f s := by
    funext s; rw [one_mul, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_expMeasure_iff one_pos).2
    (by rw [hfun]; exact hint)) (Eventually.of_forall hf0),
    integral_expMeasure_eq_setIntegral one_pos, hfun, hval]
  congr 1
  simp [hF, hE, hG]

/-- Accumulated immigration weight. -/
private noncomputable def immigration (n : ℕ) (L : ℝ → ℝ) (K : ℕ) (ω : Steps N) : ℝ :=
  ∑ k ∈ range K, p.ν n * cellNum N n (chainY N k ω) * (L (timeT p N (k + 1) ω) - L (timeT p N k ω))

/-- The exponential martingale: `g(T_K)` to the power of the number of type-`(n + 1)` cells, times
the exponential of the accumulated immigration weight. -/
private noncomputable def expMart (n : ℕ) (g L : ℝ → ℝ) (K : ℕ) (ω : Steps N) : ℝ :=
  g (timeT p N K ω) ^ cellNum N (n + 1) (chainY N K ω) * exp (immigration p N n L K ω)

private lemma measurable_immigration (n : ℕ) {L : ℝ → ℝ} (hL : Measurable L) (K : ℕ) :
    Measurable[past N K] (immigration p N n L K) := by
  unfold immigration
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have hk : k + 1 ≤ K := mem_range.1 hk
  have h1 : Measurable[past N K] fun ω => (p.ν n * cellNum N n (chainY N k ω) : ℝ) :=
    (measurable_of_countable fun y => (p.ν n * cellNum N n y : ℝ)).comp
      ((measurable_chainY N k).mono ((past N).mono (by omega)) le_rfl)
  have h2 : Measurable[past N K] fun ω => L (timeT p N (k + 1) ω) :=
    hL.comp ((measurable_timeT p N (k + 1)).mono ((past N).mono hk) le_rfl)
  have h3 : Measurable[past N K] fun ω => L (timeT p N k ω) :=
    hL.comp ((measurable_timeT p N k).mono ((past N).mono (by omega)) le_rfl)
  exact h1.mul (h2.sub h3)

private lemma measurable_expMart (n : ℕ) {g L : ℝ → ℝ} (hg : Measurable g) (hL : Measurable L)
    (K : ℕ) :
    Measurable[past N K] (expMart p N n g L K) := by
  have h1 : Measurable fun x : ℝ × ℕ => x.1 ^ x.2 := measurable_from_prod_countable_left fun m => by
    simpa using measurable_id.pow_const m
  have h2 : Measurable[past N K] fun ω => (g (timeT p N K ω), cellNum N (n + 1) (chainY N K ω)) :=
    (hg.comp (measurable_timeT p N K)).prodMk
      ((measurable_of_countable (cellNum N (n + 1))).comp (measurable_chainY N K))
  exact (h1.comp h2).mul (measurable_exp.comp (measurable_immigration p N n hL K))

/-- The exponential martingale has constant mean on events of the past. -/
private lemma lintegral_expMart_succ {n : ℕ} (hn : n + 1 ≤ N) {g L : ℝ → ℝ} {K : ℝ}
    (hg : ∀ s, HasDerivAt g
      (-(p.α (n + 1) * g s ^ 2 + p.β (n + 1) - (p.α (n + 1) + p.β (n + 1)) * g s)) s)
    (hL : ∀ s, HasDerivAt L (1 - g s) s) (g0 : ∀ s, 0 ≤ g s) (g1 : ∀ s, g s ≤ 1)
    (hK : ∀ s, L s ≤ K) (k : ℕ) {A : Set (Steps N)} (hA : MeasurableSet[past N k] A) :
    ∫⁻ ω in A, ENNReal.ofReal (expMart p N n g L (k + 1) ω) ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal (expMart p N n g L k ω) ∂exactMeasure p N := by
  have hgm : Measurable g := (continuous_iff_continuousAt.2 fun s => (hg s).continuousAt).measurable
  have hLm : Measurable L := (continuous_iff_continuousAt.2 fun s => (hL s).continuousAt).measurable
  have hZ : Measurable[past N k] fun ω =>
      ((timeT p N k ω, immigration p N n L k ω), chainY N k ω) :=
    ((measurable_timeT p N k).prodMk (measurable_immigration p N n hLm k)).prodMk
      (measurable_chainY N k)
  have hΦ : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
      ENNReal.ofReal (g (x.1.1.1 + x.2.2 / rateQ p N x.1.2) ^ x.2.1 *
        exp (x.1.1.2 + p.ν n * cellNum N n x.1.2 *
          (L (x.1.1.1 + x.2.2 / rateQ p N x.1.2) - L x.1.1.1))) := by
    have h3 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ => rateQ p N x.1.2 :=
      (measurable_of_countable (rateQ p N)).comp measurable_fst.snd
    have h5 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
        (p.ν n * cellNum N n x.1.2 : ℝ) :=
      (measurable_of_countable fun y => (p.ν n * cellNum N n y : ℝ)).comp measurable_fst.snd
    have h6 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
        x.1.1.1 + x.2.2 / rateQ p N x.1.2 := by fun_prop
    have h1 : Measurable fun x : ℝ × ℕ => x.1 ^ x.2 :=
      measurable_from_prod_countable_left fun m => by simpa using measurable_id.pow_const m
    have h7 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ =>
        g (x.1.1.1 + x.2.2 / rateQ p N x.1.2) ^ x.2.1 :=
      h1.comp ((hgm.comp h6).prodMk measurable_snd.fst)
    have h8 := hLm.comp h6
    have h9 : Measurable fun x : ((ℝ × ℝ) × (Fin (N + 1) → ℕ)) × ℕ × ℝ => L x.1.1.1 :=
      hLm.comp measurable_fst.fst.fst
    exact (h7.mul (measurable_exp.comp
      (measurable_fst.fst.snd.add (h5.mul (h8.sub h9))))).ennreal_ofReal
  have h := lintegral_step p N hn k hZ (Φ := fun z m s =>
    ENNReal.ofReal (g (z.1.1 + s / rateQ p N z.2) ^ m *
        exp (z.1.2 + p.ν n * cellNum N n z.2 * (L (z.1.1 + s / rateQ p N z.2) - L z.1.1)))) hΦ hA
  have h1 : ∫⁻ ω in A, ENNReal.ofReal (expMart p N n g L (k + 1) ω) ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal (g (timeT p N k ω + (ω k).2 / rateQ p N (chainY N k ω)) ^
        cellNum N (n + 1) (chainY N (k + 1) ω) * exp
          (immigration p N n L k ω + p.ν n * cellNum N n (chainY N k ω) *
          (L (timeT p N k ω + (ω k).2 / rateQ p N (chainY N k ω)) - L (timeT p N k ω))))
        ∂exactMeasure p N := by
    refine lintegral_congr fun ω => ?_
    rw [expMart, immigration, sum_range_succ, timeT_succ]
    rfl
  rw [h1, h]
  exact lintegral_congr fun ω => stepE_exp p hn _ _ _ hg hL g0 g1 hK

private lemma lintegral_expMart_of_le {n : ℕ} (hn : n + 1 ≤ N) {g L : ℝ → ℝ} {K : ℝ}
    (hg : ∀ s, HasDerivAt g
      (-(p.α (n + 1) * g s ^ 2 + p.β (n + 1) - (p.α (n + 1) + p.β (n + 1)) * g s)) s)
    (hL : ∀ s, HasDerivAt L (1 - g s) s) (g0 : ∀ s, 0 ≤ g s) (g1 : ∀ s, g s ≤ 1)
    (hK : ∀ s, L s ≤ K) {k j : ℕ} (hkj : k ≤ j) {A : Set (Steps N)}
    (hA : MeasurableSet[past N k] A) :
    ∫⁻ ω in A, ENNReal.ofReal (expMart p N n g L j ω) ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal (expMart p N n g L k ω) ∂exactMeasure p N := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [lintegral_expMart_succ p N hn hg hL g0 g1 hK j ((past N).mono hj _ hA), ih]

/-- Generating-function solution `1 - r x e^{-l s} / (r + x e^{-l s})`. -/
private noncomputable def backSol (r l x s : ℝ) : ℝ :=
  1 - r * (x * exp (-(l * s))) / (r + x * exp (-(l * s)))

/-- A primitive of `1 - backSol r l x`, for `r = l / a`. -/
private noncomputable def backPrim (a r l x s : ℝ) : ℝ := -(1 / a) * log (r + x * exp (-(l * s)))

variable {a b l r x : ℝ}

private lemma backSol_nonneg (hr0 : 0 < r) (hr1 : r ≤ 1) (hx : 0 ≤ x) (s : ℝ) :
    0 ≤ backSol r l x s := by
  unfold backSol
  have : 0 ≤ x * exp (-(l * s)) := by positivity
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith

private lemma backSol_le_one (hr0 : 0 < r) (hx : 0 ≤ x) (s : ℝ) : backSol r l x s ≤ 1 := by
  unfold backSol
  have : 0 ≤ x * exp (-(l * s)) := by positivity
  have : 0 ≤ r * (x * exp (-(l * s))) / (r + x * exp (-(l * s))) := by positivity
  linarith

private lemma hasDerivAt_backSol (ha : 0 < a) (hl : l = a - b) (hl0 : 0 < l) (hr : r = l / a)
    (hx : 0 ≤ x)
    (s : ℝ) :
    HasDerivAt (backSol r l x) (-(a * backSol r l x s ^ 2 + b - (a + b) * backSol r l x s)) s := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have h1 : HasDerivAt (fun s => x * exp (-(l * s))) (x * (exp (-(l * s)) * (-(l * 1)))) s :=
    ((((hasDerivAt_id s).const_mul l).neg).exp).const_mul x
  have hpos : 0 ≤ x * exp (-(l * s)) := by positivity
  have hne : r + x * exp (-(l * s)) ≠ 0 := by positivity
  have h2 := ((h1.const_mul r).div (h1.const_add r) hne).const_sub 1
  refine h2.congr_deriv ?_
  have hra : r * a = l := by rw [hr]; field_simp
  have hb : b = a - r * a := by rw [hra, hl]; ring
  unfold backSol
  rw [hb, ← hra]
  field_simp
  ring

private lemma hasDerivAt_backPrim (ha : 0 < a) (hl0 : 0 < l) (hr : r = l / a) (hx : 0 ≤ x) (s : ℝ) :
    HasDerivAt (backPrim a r l x) (1 - backSol r l x s) s := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have h1 : HasDerivAt (fun s => x * exp (-(l * s))) (x * (exp (-(l * s)) * (-(l * 1)))) s :=
    ((((hasDerivAt_id s).const_mul l).neg).exp).const_mul x
  have hpos : 0 ≤ x * exp (-(l * s)) := by positivity
  have hne : r + x * exp (-(l * s)) ≠ 0 := by positivity
  have h2 := ((h1.const_add r).log hne).const_mul (-(1 / a))
  refine h2.congr_deriv ?_
  unfold backSol
  rw [hr]
  rw [hr] at hne
  field_simp
  ring

private lemma backPrim_le (ha : 0 < a) (hr0 : 0 < r) (hx : 0 ≤ x) (s : ℝ) :
    backPrim a r l x s ≤ -(1 / a) * log r := by
  unfold backPrim
  have h1 : log r ≤ log (r + x * exp (-(l * s))) :=
    log_le_log hr0 (by have : 0 ≤ x * exp (-(l * s)) := by positivity
                       linarith)
  have : 0 < 1 / a := by positivity
  nlinarith

private lemma backPrim_mono (ha : 0 < a) (hl0 : 0 ≤ l) (hr0 : 0 < r) (hx : 0 ≤ x) :
    Monotone (backPrim a r l x) := by
  intro s t hst
  unfold backPrim
  have h0 : exp (-(l * t)) ≤ exp (-(l * s)) := exp_le_exp.2 (by nlinarith)
  have h1 : log (r + x * exp (-(l * t))) ≤ log (r + x * exp (-(l * s))) :=
    log_le_log (by positivity) (by nlinarith)
  have : 0 < 1 / a := by positivity
  nlinarith

end

/-! ### The law of the first amplitude -/

section

/-- `(1 - ε_k)^{m_k} → e^{-c}` if `ε_k → 0` and `m_k ε_k → c`. -/
private lemma tendsto_one_sub_pow {ε : ℕ → ℝ} {m : ℕ → ℕ} {c : ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : Tendsto (fun k => (m k : ℝ) * ε k) atTop (𝓝 c)) :
    Tendsto (fun k => (1 - ε k) ^ m k) atTop (𝓝 (exp (-c))) := by
  have h1 : Tendsto (fun k => exp (-((m k : ℝ) * ε k * (1 - ε k)⁻¹))) atTop (𝓝 (exp (-c))) := by
    have h2 : Tendsto (fun k => (1 - ε k)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub hε).inv₀ (by norm_num)
    have h3 := (h.mul h2).neg
    simp only [sub_zero, inv_one, mul_one] at h3
    exact (continuous_exp.tendsto _).comp h3
  have h2 : Tendsto (fun k => exp (-((m k : ℝ) * ε k))) atTop (𝓝 (exp (-c))) :=
    (continuous_exp.tendsto _).comp h.neg
  have hlt : ∀ᶠ k in atTop, ε k < 1 := hε.eventually_lt_const one_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hlt] with k hk
    have hpos : 0 < 1 - ε k := by linarith
    have h3 : exp (-(ε k * (1 - ε k)⁻¹)) ≤ 1 - ε k := by
      rw [← le_log_iff_exp_le hpos]
      have := one_sub_inv_le_log_of_pos hpos
      have e : -(ε k * (1 - ε k)⁻¹) = 1 - (1 - ε k)⁻¹ := by field_simp; ring
      rw [e]; exact this
    calc exp (-((m k : ℝ) * ε k * (1 - ε k)⁻¹)) = exp (-(ε k * (1 - ε k)⁻¹)) ^ m k := by
          rw [← exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h3 _
  · filter_upwards [hlt] with k hk
    have hpos : 0 < 1 - ε k := by linarith
    calc (1 - ε k) ^ m k ≤ exp (-ε k) ^ m k :=
          pow_le_pow_left₀ hpos.le (one_sub_le_exp_neg _) _
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring

private lemma tendsto_backSol_pow {r l x v : ℝ} (hr : 0 < r) (hl : 0 < l) {T : ℕ → ℝ}
    {m : ℕ → ℕ} (hT : Tendsto T atTop atTop)
    (hm : Tendsto (fun k => (m k : ℝ) * exp (-(l * T k))) atTop (𝓝 v)) :
    Tendsto (fun k => backSol r l x (T k) ^ m k) atTop (𝓝 (exp (-(x * v)))) := by
  have h1 : Tendsto (fun k => exp (-(l * T k))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop hl)
  have h2 : Tendsto (fun k => x * exp (-(l * T k))) atTop (𝓝 0) := by
    simpa using h1.const_mul x
  have h3 : Tendsto (fun k => r + x * exp (-(l * T k))) atTop (𝓝 r) := by
    simpa using h2.const_add r
  refine tendsto_one_sub_pow ?_ ?_
  · have := (h2.const_mul r).div h3 hr.ne'
    rw [mul_zero, zero_div] at this
    exact this
  · have := (hm.mul_const (r * x)).div h3 hr.ne'
    have e : v * (r * x) / r = x * v := by field_simp
    rw [e] at this
    refine this.congr fun k => ?_
    simp only [Pi.div_apply]
    ring

variable (p : Rates) (N : ℕ)

/-- The survival probability `λ_1 / α_1` of the type-one population is positive and at most one. -/
private lemma survivalRatio_mem (h1 : p.β 1 < p.α 1) :
    0 < netRate p 1 / p.α 1 ∧ netRate p 1 / p.α 1 ≤ 1 := by
  have hl := netRate_one_pos p h1
  have ha := alpha_pos_of_netRate_pos p hl
  refine ⟨div_pos hl ha, (div_le_one ha).2 ?_⟩
  have : (0 : ℝ) ≤ p.β 1 := NNReal.coe_nonneg _
  unfold netRate
  linarith

private lemma measurable_backSol_pow (x : ℝ) (k : ℕ) : Measurable fun ω =>
    backSol (netRate p 1 / p.α 1) (netRate p 1) x (timeT p N k ω) ^ cellNum N 1 (chainY N k ω) := by
  have h2 : Measurable fun x : ℝ × ℕ => x.1 ^ x.2 := measurable_from_prod_countable_left fun m => by
    simpa using measurable_id.pow_const m
  have h3 : Measurable (backSol (netRate p 1 / p.α 1) (netRate p 1) x) := by
    unfold backSol; fun_prop
  exact h2.comp ((h3.comp ((measurable_timeT p N k).mono ((past N).le _) le_rfl)).prodMk
    ((measurable_of_countable (cellNum N 1)).comp
      ((measurable_chainY N k).mono ((past N).le _) le_rfl)))

private lemma Good.survival_iff {ω : Steps N} (h : Good p N ω) :
    ω ∈ survivalSet p N ↔ ∀ k, cellNum N 1 (chainY N k ω) ≠ 0 := by
  simp only [survivalSet, Set.mem_ofPred_eq, cellCount_eq]
  constructor
  · intro hs k
    have := hs _ (h.timeT_nonneg k)
    rw [h.path_timeT k] at this
    exact this.ne'
  · intro hs t ht
    obtain ⟨k, h2, h3⟩ := h.exists_index ht
    rw [h.path_eq h2 h3]
    exact Nat.pos_of_ne_zero (hs k)

private lemma cnt_one_initial (hN : 1 ≤ N) : cellNum N 1 (initialState N) = 1 := by
  simp [cellNum, hN, initialState]

section One

variable (h1 : p.β 1 < p.α 1) (hN : 1 ≤ N) {V : Steps N → ℝ} (hVm : Measurable V)
  (hV : ∀ᵐ ω ∂exactMeasure p N, Tendsto (fun k => (cellNum N 1 (chainY N k ω) : ℝ) *
    exp (-(netRate p 1 * timeT p N k ω))) atTop (𝓝 (V ω)))
include h1 hN hV

omit h1 hN in
private lemma ae_V_nonneg : ∀ᵐ ω ∂exactMeasure p N, 0 ≤ V ω := by
  filter_upwards [hV] with ω hω
  exact ge_of_tendsto' hω fun k => by positivity

/-- Conditional Laplace transform of the limit `V_1`. -/
private lemma setLIntegral_laplace {x : ℝ} (hx : 0 ≤ x) (k : ℕ) {A : Set (Steps N)}
    (hA : MeasurableSet[past N k] A) :
    ∫⁻ ω in A, ENNReal.ofReal (exp (-(x * V ω))) ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal (backSol (netRate p 1 / p.α 1) (netRate p 1) x (timeT p N k ω) ^
        cellNum N 1 (chainY N k ω)) ∂exactMeasure p N := by
  have hl := netRate_one_pos p h1
  have ha := alpha_pos_of_netRate_pos p hl
  obtain ⟨hr0, hr1⟩ := survivalRatio_mem p h1
  set r := netRate p 1 / p.α 1 with hr
  have hacc : ∀ j, (fun ω => ENNReal.ofReal (expMart p N 0 (backSol r (netRate p 1) x)
      (backPrim (p.α 1) r (netRate p 1) x) j ω)) =ᵐ[(exactMeasure p N).restrict A]
      fun ω => ENNReal.ofReal (backSol r (netRate p 1) x (timeT p N j ω) ^ cellNum N 1
        (chainY N j ω)) := by
    intro j
    filter_upwards [ae_restrict_of_ae (ae_good p N)] with ω hω
    have : immigration p N 0 (backPrim (p.α 1) r (netRate p 1) x) j ω = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hω.cnt_zero i]; simp
    rw [expMart, this, exp_zero, mul_one]
  have hstep : ∀ j, k ≤ j →
      ∫⁻ ω in A, ENNReal.ofReal
        (backSol r (netRate p 1) x (timeT p N j ω) ^ cellNum N 1 (chainY N j ω))
        ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal
        (backSol r (netRate p 1) x (timeT p N k ω) ^ cellNum N 1 (chainY N k ω))
        ∂exactMeasure p N := by
    intro j hj
    rw [← lintegral_congr_ae (hacc j), ← lintegral_congr_ae (hacc k)]
    exact lintegral_expMart_of_le p N (n := 0) hN
      (fun s => hasDerivAt_backSol (a := p.α 1) (b := p.β 1) ha rfl hl hr hx s)
      (fun s => hasDerivAt_backPrim (a := p.α 1) ha hl hr hx s)
      (backSol_nonneg hr0 hr1 hx) (backSol_le_one hr0 hx) (backPrim_le ha hr0 hx) hj hA
  have hlim : Tendsto (fun j => ∫⁻ ω in A, ENNReal.ofReal
      (backSol r (netRate p 1) x (timeT p N j ω) ^ cellNum N 1
        (chainY N j ω)) ∂exactMeasure p N) atTop
      (𝓝 (∫⁻ ω in A, ENNReal.ofReal (exp (-(x * V ω))) ∂exactMeasure p N)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun j => (measurable_backSol_pow p N x j).ennreal_ofReal) (fun j => ?_) (by simp) ?_
    · refine Eventually.of_forall fun ω => ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (pow_le_one₀ (backSol_nonneg hr0 hr1 hx _) (backSol_le_one hr0 hx _))
    · filter_upwards [ae_restrict_of_ae hV, ae_restrict_of_ae (ae_good p N)] with ω hω hg
      exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_backSol_pow hr0 hl hg.tends hω)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with j hj using (hstep j hj).symm

/-- Conditional probability of `V_1 = 0`. -/
private lemma setLIntegral_zero (k : ℕ) {A : Set (Steps N)} (hA : MeasurableSet[past N k] A) :
    ∫⁻ ω in A, ENNReal.ofReal (if V ω = 0 then 1 else 0) ∂exactMeasure p N =
      ∫⁻ ω in A, ENNReal.ofReal ((1 - netRate p 1 / p.α 1) ^ cellNum N 1 (chainY N k ω))
        ∂exactMeasure p N := by
  have hl := netRate_one_pos p h1
  obtain ⟨hr0, hr1⟩ := survivalRatio_mem p h1
  set r := netRate p 1 / p.α 1 with hr
  have hVm' : AEMeasurable V ((exactMeasure p N).restrict A) := by
    refine (aemeasurable_of_tendsto_metrizable_ae atTop (fun k => ?_) hV).restrict
    have h2 := (measurable_timeT p N k).mono ((past N).le _) le_rfl
    have h3 : Measurable fun ω => (cellNum N 1 (chainY N k ω) : ℝ) :=
      (measurable_of_countable fun y => (cellNum N 1 y : ℝ)).comp
        ((measurable_chainY N k).mono ((past N).le _) le_rfl)
    exact (h3.mul (measurable_exp.comp (h2.const_mul _).neg)).aemeasurable
  have hL : Tendsto (fun j : ℕ => ∫⁻ ω in A, ENNReal.ofReal (exp (-((j : ℝ) * V ω)))
      ∂exactMeasure p N) atTop
      (𝓝 (∫⁻ ω in A, ENNReal.ofReal (if V ω = 0 then 1 else 0) ∂exactMeasure p N)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
      (fun j => (measurable_exp.comp_aemeasurable (hVm'.const_mul _).neg).ennreal_ofReal)
      (fun j => ?_) (by simp) ?_
    · filter_upwards [ae_restrict_of_ae (ae_V_nonneg p N hV)] with ω hω
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (exp_le_one_iff.2 ?_)
      have : 0 ≤ (j : ℝ) * V ω := by positivity
      linarith
    · filter_upwards [ae_restrict_of_ae (ae_V_nonneg p N hV)] with ω hω
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      split_ifs with h0
      · simp [h0]
      · have hpos : 0 < V ω := lt_of_le_of_ne hω (Ne.symm h0)
        exact tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
  have hR : Tendsto (fun j : ℕ => ∫⁻ ω in A, ENNReal.ofReal
      (backSol r (netRate p 1) j (timeT p N k ω) ^ cellNum N 1
        (chainY N k ω)) ∂exactMeasure p N) atTop
      (𝓝 (∫⁻ ω in A, ENNReal.ofReal ((1 - r) ^ cellNum N 1 (chainY N k ω)) ∂exactMeasure p N)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun j => (measurable_backSol_pow p N j k).ennreal_ofReal) (fun j => ?_) (by simp) ?_
    · refine Eventually.of_forall fun ω => ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (backSol_nonneg hr0 hr1 (Nat.cast_nonneg _) _)
        (backSol_le_one hr0 (Nat.cast_nonneg _) _))
    · refine Eventually.of_forall fun ω => ?_
      refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.pow ?_ _)
      set e := exp (-(netRate p 1 * timeT p N k ω))
      have he : 0 < e := exp_pos _
      have h2 : Tendsto (fun j : ℕ => r + (j : ℝ) * e) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const he)
      have h3 : Tendsto (fun j : ℕ => 1 - r * (1 - r / (r + (j : ℝ) * e))) atTop
          (𝓝 (1 - r * (1 - 0))) :=
        ((((tendsto_const_nhds.div_atTop h2).const_sub 1).const_mul r).const_sub 1)
      simp only [sub_zero, mul_one] at h3
      refine h3.congr fun j => ?_
      have : r + (j : ℝ) * e ≠ 0 := by positivity
      change _ = 1 - r * ((j : ℝ) * e) / (r + (j : ℝ) * e)
      field_simp
      ring
  refine tendsto_nhds_unique hL (hR.congr fun j => ?_)
  exact (setLIntegral_laplace p N h1 hN hV (Nat.cast_nonneg j) k hA).symm

include hVm in
/-- On `V_1 = 0` the type-one population dies out. -/
private lemma ae_extinct_of_zero :
    ∀ᵐ ω ∂exactMeasure p N, V ω = 0 → ∃ k, cellNum N 1 (chainY N k ω) = 0 := by
  obtain ⟨hr0, hr1⟩ := survivalRatio_mem p h1
  set r := netRate p 1 / p.α 1 with hr
  set g : Steps N → ℝ := fun ω => if V ω = 0 then 1 else 0 with hg
  have hgm : Measurable g :=
    Measurable.ite (hVm (measurableSet_singleton 0)) measurable_const measurable_const
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => by simp only [hg]; split_ifs <;> norm_num
  have hgi : Integrable g (exactMeasure p N) :=
    (integrable_const (1 : ℝ)).mono' hgm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [norm_eq_abs, abs_of_nonneg (hg0 ω)]; simp only [hg]; split_ifs <;> norm_num)
  have hsup : (⨆ n, (past N n : MeasurableSpace (Steps N))) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun n => (past N).le n) ?_
    refine iSup_le fun j => ?_
    exact (measurable_step N j).comap_le.trans (le_iSup (fun n => (past N n : MeasurableSpace _)) _)
  have hgs : StronglyMeasurable[⨆ n, past N n] g := by
    rw [hsup]; exact hgm.stronglyMeasurable
  have hce : ∀ k, (fun ω => (1 - r) ^ cellNum N 1 (chainY N k ω)) =ᵐ[exactMeasure p N]
      (exactMeasure p N)[g | past N k] := by
    intro k
    have hm : Measurable[past N k] fun ω => (1 - r) ^ cellNum N 1 (chainY N k ω) :=
      (measurable_of_countable fun y => (1 - r) ^ cellNum N 1 y).comp (measurable_chainY N k)
    have hb : ∀ ω, 0 ≤ (1 - r) ^ cellNum N 1 (chainY N k ω) := fun ω => pow_nonneg (by linarith) _
    have hi : Integrable (fun ω => (1 - r) ^ cellNum N 1 (chainY N k ω)) (exactMeasure p N) :=
      (integrable_const (1 : ℝ)).mono' (hm.mono ((past N).le _) le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [norm_eq_abs, abs_of_nonneg (hb ω)]
          exact pow_le_one₀ (by linarith) (by linarith))
    refine ae_eq_condExp_of_forall_setIntegral_eq ((past N).le k) hgi
      (fun s _ _ => hi.integrableOn) (fun s hs _ => ?_) hm.stronglyMeasurable.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hb)
      (hm.mono ((past N).le _) le_rfl).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hgm.aestronglyMeasurable,
      setLIntegral_zero p N h1 hN hV k hs]
  filter_upwards [hgi.tendsto_ae_condExp hgs, ae_all_iff.2 hce] with ω h2 h3 h0
  by_contra hne
  push Not at hne
  have h4 : Tendsto (fun k => (1 - r) ^ cellNum N 1 (chainY N k ω)) atTop (𝓝 1) := by
    have : g ω = 1 := by simp [hg, h0]
    rw [this] at h2
    exact h2.congr fun k => (h3 k).symm
  have h5 : ∀ k, (1 - r) ^ cellNum N 1 (chainY N k ω) ≤ 1 - r := fun k =>
    pow_le_of_le_one (by linarith) (by linarith) (hne k)
  have := le_of_tendsto' h4 h5
  linarith

include hVm in
/-- Up to a null set, the type-one population survives exactly when `V_1` is not zero. -/
private lemma ae_survival_iff : ∀ᵐ ω ∂exactMeasure p N, ω ∈ survivalSet p N ↔ V ω ≠ 0 := by
  filter_upwards [ae_good p N, hV, ae_extinct_of_zero p N h1 hN hVm hV] with ω hg hω h0
  rw [Good.survival_iff p N hg]
  constructor
  · intro hs hz
    obtain ⟨k, hk⟩ := h0 hz
    exact hs k hk
  · intro hz k hk
    refine hz (tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [hg.cnt_one_absorb hN hk hj]
    simp

include hVm in
/-- Conditional on survival, `V_1` is exponential of rate `λ_1 / α_1`. -/
private lemma hasLaw_one : HasLaw V (expMeasure (netRate p 1 / p.α 1))
    ((exactMeasure p N)[|survivalSet p N]) := by
  obtain ⟨hr0, hr1⟩ := survivalRatio_mem p h1
  set r := netRate p 1 / p.α 1 with hr
  set μ := exactMeasure p N with hμ
  have hset : survivalSet p N =ᵐ[μ] {ω | V ω ≠ 0} := by
    filter_upwards [ae_survival_iff p N h1 hN hVm hV] with ω hω
    exact hω
  have hZm : MeasurableSet {ω | V ω = 0} := hVm (measurableSet_singleton 0)
  have hZ : μ {ω | V ω = 0} = ENNReal.ofReal (1 - r) := by
    have h2 := setLIntegral_zero p N h1 hN hV 0 (A := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, chainY_zero, cnt_one_initial N hN, pow_one,
      lintegral_const, measure_univ, mul_one] at h2
    rw [← h2, ← lintegral_indicator_one hZm]
    refine lintegral_congr fun ω => ?_
    by_cases h0 : V ω = 0 <;> simp [Set.indicator, h0]
  have hNZ : μ {ω | V ω ≠ 0} = ENNReal.ofReal r := by
    have h2 : {ω | V ω ≠ 0} = {ω | V ω = 0}ᶜ := rfl
    rw [h2, measure_compl hZm (measure_ne_top _ _), hZ, measure_univ, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by linarith)]
    congr 1; ring
  have hexpi : ∀ m : ℕ, Integrable (fun ω => exp (-((m : ℝ) * V ω))) μ := fun m =>
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (by
      filter_upwards [ae_V_nonneg p N hV] with ω hω
      rw [norm_eq_abs, abs_exp, exp_le_one_iff]
      have : 0 ≤ (m : ℝ) * V ω := by positivity
      linarith)
  have hlap : ∀ m : ℕ, ∫ ω, exp (-((m : ℝ) * V ω)) ∂μ = 1 - r * m / (r + m) := by
    intro m
    have h2 := setLIntegral_laplace p N h1 hN hV (Nat.cast_nonneg m) 0 (A := Set.univ)
      MeasurableSet.univ
    simp only [Measure.restrict_univ, chainY_zero, cnt_one_initial N hN, pow_one,
      timeT_zero, lintegral_const, measure_univ, mul_one] at h2
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (exp_pos _).le)
      (hexpi m).1, h2, ENNReal.toReal_ofReal (backSol_nonneg hr0 hr1 (Nat.cast_nonneg m) 0)]
    simp [backSol]
  have hcond : μ[|survivalSet p N] = (ENNReal.ofReal r)⁻¹ • μ.restrict {ω | V ω ≠ 0} := by
    rw [ProbabilityTheory.cond, measure_congr hset, hNZ, Measure.restrict_congr_set hset]
  have := isProbabilityMeasure_expMeasure hr0
  refine ⟨hVm.aemeasurable, ?_⟩
  have hfin : IsFiniteMeasure (μ[|survivalSet p N]) := inferInstance
  have hfin' : IsFiniteMeasure ((μ[|survivalSet p N]).map V) := inferInstance
  refine ext_of_forall_integral_exp_neg_natCast_mul_eq ?_ ?_ fun m => ?_
  · rw [Measure.map_apply hVm measurableSet_Iio]
    refine cond_absolutelyContinuous ?_
    have h2 := ae_V_nonneg p N hV
    rw [ae_iff] at h2
    refine measure_mono_null (fun ω hω => ?_) h2
    simpa using hω
  · have h2 := (isMittagLeffler_expMeasure (inv_pos.2 hr0)).1
    rw [inv_inv, ae_iff] at h2
    refine measure_mono_null (fun x hx => ?_) h2
    simpa using hx
  · have h2 := (isMittagLeffler_expMeasure (inv_pos.2 hr0)).2 m (Nat.cast_nonneg m)
    rw [inv_inv, mittagLefflerLaplace, rpow_one] at h2
    rw [h2, integral_map hVm.aemeasurable (by fun_prop), hcond, integral_smul_measure]
    have h3 : ∫ ω in {ω | V ω ≠ 0}, exp (-((m : ℝ) * V ω)) ∂μ =
        (1 - r * m / (r + m)) - (1 - r) := by
      have h4 := integral_add_compl hZm (hexpi m)
      have h5 : ∫ ω in {ω | V ω = 0}, exp (-((m : ℝ) * V ω)) ∂μ = 1 - r := by
        have h6 : ∫ ω in {ω | V ω = 0}, exp (-((m : ℝ) * V ω)) ∂μ =
            ∫ _ω in {ω | V ω = 0}, (1 : ℝ) ∂μ :=
          setIntegral_congr_fun hZm fun ω hω => by
            have : V ω = 0 := hω
            simp [this]
        rw [h6]
        simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
          Measure.restrict_apply_univ]
        rw [hZ, ENNReal.toReal_ofReal (by linarith)]
      have h7 : {ω | V ω ≠ 0} = {ω | V ω = 0}ᶜ := rfl
      rw [h7]
      rw [hlap m, h5] at h4
      linarith
    rw [h3, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr0.le, smul_eq_mul]
    have : r + (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end One

end

/-! ### Positivity of the amplitude of a fitter type -/

section

private lemma tendsto_backPrim_sub {a r l : ℝ} (ha : 0 < a) (hr : r = l / a) (hr0 : 0 < r)
    (t t' : ℝ) :
    Tendsto (fun j : ℕ => backPrim a r l j t' - backPrim a r l j t) atTop (𝓝 (r * (t' - t))) := by
  have key : ∀ s, Tendsto (fun j : ℕ => log (r + (j : ℝ) * exp (-(l * s))) - log j) atTop
      (𝓝 (-(l * s))) := by
    intro s
    have h1 : Tendsto (fun j : ℕ => r / (j : ℝ) + exp (-(l * s))) atTop
        (𝓝 (0 + exp (-(l * s)))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const _
    rw [zero_add] at h1
    have h2 := h1.log (exp_pos _).ne'
    rw [log_exp] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [← log_div (by positivity) hj'.ne']
    congr 1
    field_simp
  have h := ((key t').sub (key t)).const_mul (-(1 / a))
  have e : -(1 / a) * (-(l * t') - -(l * t)) = r * (t' - t) := by rw [hr]; field_simp; ring
  rw [e] at h
  refine h.congr fun j => ?_
  unfold backPrim
  ring

variable (p : Rates) (N : ℕ)

/-- If type `n + 2` has positive net rate and `0 < ν_{n + 1}`, then almost surely its population
rescaled by `e^{-λ_{n + 2} T_k}` does not tend to zero when type `n + 1` is eventually present. -/
private lemma ae_limit_ne_zero {n : ℕ} (hn : n + 2 ≤ N) (hν : 0 < p.ν (n + 1))
    (hl : 0 < netRate p (n + 2)) :
    ∀ᵐ ω ∂exactMeasure p N, (∃ K0, ∀ k, K0 ≤ k → 1 ≤ cellNum N (n + 1) (chainY N k ω)) →
      ¬ Tendsto (fun k => (cellNum N (n + 2) (chainY N k ω) : ℝ) *
        exp (-(netRate p (n + 2) * timeT p N k ω))) atTop (𝓝 0) := by
  have ha := alpha_pos_of_netRate_pos p hl
  set l := netRate p (n + 2) with hldef
  set r := l / p.α (n + 2) with hr
  have hr0 : 0 < r := div_pos hl ha
  have hr1 : r ≤ 1 := (div_le_one ha).2 (by
    have : (0 : ℝ) ≤ p.β (n + 2) := NNReal.coe_nonneg _
    simp only [hldef, netRate]; linarith)
  set G : ℕ → ℕ → Steps N → ℝ≥0∞ := fun j k ω =>
    ENNReal.ofReal (expMart p N (n + 1) (backSol r l j) (backPrim (p.α (n + 2)) r l j) k ω) with hG
  have hgm : ∀ x : ℝ, Measurable (backSol r l x) := fun x => by unfold backSol; fun_prop
  have hLm : ∀ x : ℝ, Measurable (backPrim (p.α (n + 2)) r l x) :=
      fun x => by unfold backPrim; fun_prop
  have hGm : ∀ j k, Measurable (G j k) := fun j k =>
    ((measurable_expMart p N (n + 1) (hgm j) (hLm j) k).mono ((past N).le _) le_rfl).ennreal_ofReal
  have hGint : ∀ j k, ∫⁻ ω, G j k ω ∂exactMeasure p N = 1 := by
    intro j k
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h := lintegral_expMart_of_le p N (n := n + 1) hn (g := backSol r l j)
      (L := backPrim (p.α (n + 2)) r l j)
      (fun s => hasDerivAt_backSol (a := p.α (n + 2)) (b := p.β (n + 2)) ha rfl hl hr hj s)
      (fun s => hasDerivAt_backPrim (a := p.α (n + 2)) ha hl hr hj s)
      (backSol_nonneg hr0 hr1 hj) (backSol_le_one hr0 hj) (backPrim_le ha hr0 hj) (Nat.zero_le k)
      (A := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    simp only [hG]
    rw [h]
    have h0 : cellNum N (n + 1 + 1) (initialState N) = 0 := by simp [cellNum, initialState]
    simp [expMart, chainY_zero, h0, immigration]
  set H : ℕ → Steps N → ℝ≥0∞ := fun j ω => liminf (fun k => G j k ω) atTop with hH
  have hHm : ∀ j, Measurable (H j) := fun j => .liminf (hGm j)
  have hHint : ∀ j, ∫⁻ ω, H j ω ∂exactMeasure p N ≤ 1 := fun j => by
    refine (lintegral_liminf_le (hGm j)).trans ?_
    simp [hGint]
  have hfin : ∫⁻ ω, liminf (fun j => H j ω) atTop ∂exactMeasure p N ≤ 1 := by
    refine (lintegral_liminf_le hHm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall hHint)).trans ?_
    simp
  have hlt := ae_lt_top (Measurable.liminf hHm) (ne_top_of_le_ne_top ENNReal.one_ne_top hfin)
  filter_upwards [hlt, ae_good p N] with ω hω hg hK0 hlim
  obtain ⟨K0, hK0⟩ := hK0
  refine hω.ne ?_
  -- lower bound for the inner limit inferior
  have hlow : ∀ j K : ℕ, ENNReal.ofReal
      (exp (immigration p N (n + 1) (backPrim (p.α (n + 2)) r l j) K ω)) ≤
      H j ω := by
    intro j K
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 := tendsto_backSol_pow (x := (j : ℝ)) hr0 hl hg.tends hlim
    have h2 : Tendsto (fun k => ENNReal.ofReal (backSol r l j (timeT p N k ω) ^
        cellNum N (n + 2) (chainY N k ω) *
        exp (immigration p N (n + 1) (backPrim (p.α (n + 2)) r l j) K ω))) atTop
        (𝓝 (ENNReal.ofReal
          (exp (immigration p N (n + 1) (backPrim (p.α (n + 2)) r l j) K ω)))) := by
      have h3 := h1.mul_const (exp (immigration p N (n + 1) (backPrim (p.α (n + 2)) r l j) K ω))
      rw [mul_zero, neg_zero, exp_zero, one_mul] at h3
      exact (ENNReal.continuous_ofReal.tendsto _).comp h3
    rw [← h2.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_)
      (pow_nonneg (backSol_nonneg hr0 hr1 hj _) _)
    unfold immigration
    refine sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun i _ _ => ?_
    exact mul_nonneg (by positivity)
      (sub_nonneg.2 (backPrim_mono ha hl.le hr0 hj (hg.timeT_lt i).le))
  set I : ℕ → ℝ := fun K => ∑ i ∈ range K, p.ν (n + 1) * cellNum N (n + 1) (chainY N i ω) *
    (r * (timeT p N (i + 1) ω - timeT p N i ω)) with hI
  have hlow2 : ∀ K, ENNReal.ofReal (exp (I K)) ≤ liminf (fun j => H j ω) atTop := by
    intro K
    have h1 : Tendsto (fun j : ℕ =>
        immigration p N (n + 1) (backPrim (p.α (n + 2)) r l j) K ω) atTop
        (𝓝 (I K)) := by
      unfold immigration
      exact tendsto_finsetSum _ fun i _ => (tendsto_backPrim_sub ha hr hr0 _ _).const_mul _
    have h2 : Tendsto (fun j : ℕ => ENNReal.ofReal
        (exp (immigration p N (n + 1) (backPrim (p.α (n + 2)) r l j) K ω))) atTop
        (𝓝 (ENNReal.ofReal (exp (I K)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_exp.tendsto _).comp h1)
    rw [← h2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun j => hlow j K)
  have hν' : (0 : ℝ) < p.ν (n + 1) := by exact_mod_cast hν
  have hItop : Tendsto I atTop atTop := by
    have h1 : ∀ K, K0 ≤ K → p.ν (n + 1) * r * (timeT p N K ω - timeT p N K0 ω) ≤ I K := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        rw [sub_self, mul_zero]
        refine sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg hr0.le ?_)
        exact sub_nonneg.2 (hg.timeT_lt i).le
      | succ K hK ih =>
        have h2 : (1 : ℝ) ≤ cellNum N (n + 1) (chainY N K ω) := by exact_mod_cast hK0 K hK
        have h3 : 0 ≤ r * (timeT p N (K + 1) ω - timeT p N K ω) :=
          mul_nonneg hr0.le (sub_nonneg.2 (hg.timeT_lt K).le)
        have h4 : p.ν (n + 1) * (r * (timeT p N (K + 1) ω - timeT p N K ω)) ≤
            p.ν (n + 1) * cellNum N (n + 1) (chainY N K ω) *
              (r * (timeT p N (K + 1) ω - timeT p N K ω)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hν'.le h2) h3
        have h5 : I (K + 1) = I K + p.ν (n + 1) * cellNum N (n + 1) (chainY N K ω) *
              (r * (timeT p N (K + 1) ω - timeT p N K ω)) := by
          simp only [hI, sum_range_succ]
        rw [h5]
        linarith
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop K0).mono h1) ?_
    exact (tendsto_atTop_add_const_right _ _ hg.tends).const_mul_atTop (by positivity)
  have h6 : Tendsto (fun K => ENNReal.ofReal (exp (I K))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_exp_atTop.comp hItop)
  exact top_le_iff.1 (le_of_tendsto' h6 hlow2)

end

/-! ### Limits along the path -/

section

variable {p : Rates} {N : ℕ}

private lemma Good.measurable_fluct {ω : Steps N} (h : Good p N ω) (n : ℕ) :
    Measurable (fluct p N n ω) := by
  set f : (Fin (N + 1) → ℕ) → ℝ := fun y =>
    netRate p (n + 1) * cellNum N (n + 1) y + p.ν n * cellNum N n y with hf
  have hint : ∀ t, IntervalIntegrable (fun s => f (pathX p N ω s)) volume 0 t := by
    intro t
    rcases le_total 0 t with ht | ht
    · exact h.intervalIntegrable f ht
    · refine IntervalIntegrable.symm ?_
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
      refine (integrableOn_const (C := f (initialState N)) (by simp)).congr_fun
        (fun s hs => ?_) measurableSet_Ioo
      simp only [pathX, StochasticCRNRegeneration.path_of_neg hs.2]
  have h1 := (intervalIntegral.continuous_primitive
    (fun a b => (hint a).symm.trans (hint b)) 0).measurable
  exact ((h.measurable_comp fun y => (cellNum N (n + 1) y : ℝ)).sub_const _).sub h1

/-- The integrated linear equation along a path. -/
private lemma Good.duhamel {ω : Steps N} (h : Good p N ω) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    exp (-(netRate p (n + 1) * t)) * (cellNum N (n + 1) (pathX p N ω t) - fluct p N n ω t) =
      cellNum N (n + 1) (initialState N) + ∫ s in (0)..t, exp (-(netRate p (n + 1) * s)) *
        (p.ν n * cellNum N n (pathX p N ω s) + netRate p (n + 1) * fluct p N n ω s) := by
  have h0 : pathX p N ω 0 = initialState N := by
    have := h.path_timeT 0
    rwa [timeT_zero] at this
  rw [← h0]
  exact variation_of_constants (X := fun t => (cellNum N (n + 1) (pathX p N ω t) : ℝ))
    (W := fun t => p.ν n * cellNum N n (pathX p N ω t)) (R := fluct p N n ω)
    (h.measurable_comp fun y => (cellNum N (n + 1) y : ℝ))
    (h.measurable_comp fun y => (p.ν n * cellNum N n y : ℝ))
    (fun t ht => h.intervalIntegrable (fun y => (cellNum N (n + 1) y : ℝ)) ht)
    (fun t ht => h.intervalIntegrable (fun y => (p.ν n * cellNum N n y : ℝ)) ht)
    (fun t ht => h.right_cont (fun y => (cellNum N (n + 1) y : ℝ)) ht)
    (fun t ht => h.right_cont (fun y => (p.ν n * cellNum N n y : ℝ)) ht)
    (fun t _ => rfl) ht

/-- An exponential of smaller rate is negligible. -/
private lemma tendsto_of_exp_bound {R : ℝ → ℝ} {C κ d : ℝ} {m : ℕ} (hκ : κ < d)
    (hR : ∀ t, 0 ≤ t → |R t| ≤ C * exp (κ * t)) :
    Tendsto (fun t => R t / (t ^ m * exp (d * t))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => C * exp (-((d - κ) * t))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hκ))).const_mul C
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with t ht
  have h2 : 1 ≤ t ^ m := one_le_pow₀ ht
  rw [norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t ^ m * exp (d * t)),
    div_le_iff₀ (by positivity)]
  have h3 := hR t (by linarith)
  have hC : 0 ≤ C * exp (κ * t) := (abs_nonneg _).trans h3
  have e : C * exp (-((d - κ) * t)) * (t ^ m * exp (d * t)) = C * exp (κ * t) * t ^ m := by
    have : exp (κ * t) = exp (-((d - κ) * t)) * exp (d * t) := by rw [← exp_add]; ring_nf
    rw [this]; ring
  rw [e]
  exact h3.trans (le_mul_of_one_le_right hC h2)

private lemma source_bound {W R : ℝ → ℝ} {C C' κ d l : ℝ} {m : ℕ} (hκ : κ ≤ d) (hC' : 0 ≤ C')
    (hW : ∀ s, 0 ≤ s → |W s| ≤ C * (1 + s) ^ m * exp (d * s))
    (hR : ∀ t, 0 ≤ t → |R t| ≤ C' * exp (κ * t)) :
    ∀ s, 0 ≤ s → |W s + l * R s| ≤ (C + |l| * C') * (1 + s) ^ m * exp (d * s) := by
  intro s hs
  have h1 : 1 ≤ (1 + s) ^ m := one_le_pow₀ (by linarith)
  have h2 : exp (κ * s) ≤ exp (d * s) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ hs)
  have h3 : |R s| ≤ C' * ((1 + s) ^ m * exp (d * s)) := (hR s hs).trans
    (mul_le_mul_of_nonneg_left (h2.trans (le_mul_of_one_le_left (exp_pos _).le h1)) hC')
  calc |W s + l * R s| ≤ |W s| + |l| * |R s| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C * (1 + s) ^ m * exp (d * s) + |l| * (C' * ((1 + s) ^ m * exp (d * s))) :=
      add_le_add (hW s hs) (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    _ = _ := by ring

section Step

variable {ω : Steps N} (h : Good p N ω) {n : ℕ} {C κ d : ℝ} {m : ℕ} (hC : 0 ≤ C)
  (hR : ∀ t, 0 ≤ t → |fluct p N n ω t| ≤ C * exp (κ * t))
include h

private lemma Good.decomp {t : ℝ} (ht : 0 ≤ t) : (cellNum N (n + 1) (pathX p N ω t) : ℝ) =
    fluct p N n ω t + exp (netRate p (n + 1) * t) * cellNum N (n + 1) (initialState N) +
      exp (netRate p (n + 1) * t) * ∫ s in (0)..t, exp (-(netRate p (n + 1) * s)) *
        (p.ν n * cellNum N n (pathX p N ω s) + netRate p (n + 1) * fluct p N n ω s) := by
  have := h.duhamel n ht
  rw [add_assoc, ← mul_add, ← this, ← mul_assoc, ← exp_add]
  simp

omit h in
include hR in
private lemma source_lim (hκ : κ < d) {v : ℝ}
    (hW : Tendsto (fun t => (cellNum N n (pathX p N ω t) : ℝ) / (t ^ m * exp (d * t))) atTop
      (𝓝 v)) :
    Tendsto (fun t => (p.ν n * cellNum N n (pathX p N ω t) + netRate p (n + 1) * fluct p N n ω t) /
      (t ^ m * exp (d * t))) atTop (𝓝 (p.ν n * v)) := by
  have h1 := (hW.const_mul (p.ν n : ℝ)).add
    ((tendsto_of_exp_bound (m := m) hκ hR).const_mul (netRate p (n + 1)))
  rw [mul_zero, add_zero] at h1
  exact h1.congr fun t => by ring

include hC hR in
private lemma Good.source_le (hκ : κ < d) (hd : 0 ≤ d) {v : ℝ}
    (hW : Tendsto (fun t => (cellNum N n (pathX p N ω t) : ℝ) / (t ^ m * exp (d * t))) atTop
      (𝓝 v)) :
    ∃ B, ∀ s, 0 ≤ s → |p.ν n * cellNum N n (pathX p N ω s) +
      netRate p (n + 1) * fluct p N n ω s| ≤ B * (1 + s) ^ m * exp (d * s) := by
  have h1 : Tendsto (fun t =>
      (p.ν n * cellNum N n (pathX p N ω t) : ℝ) / (t ^ m * exp (d * t))) atTop
      (𝓝 (p.ν n * v)) := (hW.const_mul (p.ν n : ℝ)).congr fun t => by ring
  obtain ⟨B, -, hB⟩ := exists_bound_of_tendsto hd
    (h.local_bound fun y => (p.ν n * cellNum N n y : ℝ)) h1
  exact ⟨_, source_bound hκ.le hC hB hR⟩

private lemma Good.measurable_source : Measurable fun s =>
    (p.ν n * cellNum N n (pathX p N ω s) + netRate p (n + 1) * fluct p N n ω s : ℝ) :=
  (h.measurable_comp fun y => (p.ν n * cellNum N n y : ℝ)).add ((h.measurable_fluct n).const_mul _)

include hC hR in
/-- The limit when type `n + 1` is less fit than the fittest of its predecessors. -/
private lemma Good.step_lt (hn : 1 ≤ n) (hκ : κ < d) (hd : 0 ≤ d) (hl : netRate p (n + 1) < d)
    {v : ℝ}
    (hW : Tendsto (fun t => (cellNum N n (pathX p N ω t) : ℝ) / (t ^ m * exp (d * t))) atTop
      (𝓝 v)) :
    Tendsto (fun t => (cellNum N (n + 1) (pathX p N ω t) : ℝ) / (t ^ m * exp (d * t))) atTop
      (𝓝 (p.ν n * v / (d - netRate p (n + 1)))) := by
  obtain ⟨B, hB⟩ := h.source_le hC hR hκ hd hW
  have h1 := tendsto_conv_of_lt (h.measurable_source) hl hB (source_lim hR hκ hW)
  have h2 := (tendsto_of_exp_bound (m := m) hκ hR).add h1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h0 : cellNum N (n + 1) (initialState N) = 0 := by
    simp [cellNum, initialState, show n ≠ 0 by omega]
  rw [h.decomp ht, h0]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  ring

include hC hR in
/-- The limit when type `n + 1` is as fit as its fittest predecessor. -/
private lemma Good.step_eq (hn : 1 ≤ n) (hκ : κ < d) (hd : 0 ≤ d) (hl : netRate p (n + 1) = d)
    {v : ℝ}
    (hW : Tendsto (fun t => (cellNum N n (pathX p N ω t) : ℝ) / (t ^ m * exp (d * t))) atTop
      (𝓝 v)) :
    Tendsto (fun t => (cellNum N (n + 1) (pathX p N ω t) : ℝ) / (t ^ (m + 1) * exp (d * t))) atTop
      (𝓝 (p.ν n * v / (m + 1))) := by
  obtain ⟨B, hB⟩ := h.source_le hC hR hκ hd hW
  have h1 := tendsto_conv_of_eq (h.measurable_source) hB (source_lim hR hκ hW)
  have h2 := (tendsto_of_exp_bound (m := m + 1) hκ hR).add h1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h0 : cellNum N (n + 1) (initialState N) = 0 := by
    simp [cellNum, initialState, show n ≠ 0 by omega]
  rw [h.decomp ht, h0, hl]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  ring

include hC hR in
/-- The limit exists when type `n + 1` is fitter than its predecessors. -/
private lemma Good.step_gt (hκ : κ < netRate p (n + 1)) {B : ℝ} (hd : d < netRate p (n + 1))
    (hW : ∀ s, 0 ≤ s → |(p.ν n * cellNum N n (pathX p N ω s) : ℝ)| ≤ B * (1 + s) ^ m * exp (d * s))
    (hB : 0 ≤ B) :
    ∃ u, Tendsto (fun t => (cellNum N (n + 1) (pathX p N ω t) : ℝ) / exp
      (netRate p (n + 1) * t)) atTop
      (𝓝 u) := by
  have hW' : ∀ s, 0 ≤ s → |(p.ν n * cellNum N n (pathX p N ω s) : ℝ)| ≤
      B * (1 + s) ^ m * exp (max d κ * s) := fun s hs => (hW s hs).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hs))
      (by positivity))
  obtain ⟨u, hu⟩ := exists_tendsto_of_gt (h.measurable_source) (max_lt hd hκ)
    (source_bound (l := netRate p (n + 1)) (le_max_right d κ) hC hW' hR)
  refine ⟨0 + (cellNum N (n + 1) (initialState N) : ℝ) + u, ?_⟩
  have h2 := ((tendsto_of_exp_bound (m := 0) hκ hR).add_const
    (cellNum N (n + 1) (initialState N) : ℝ)).add hu
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.decomp ht]
  have := (exp_pos (netRate p (n + 1) * t)).ne'
  field_simp

end Step

/-- The rescaled population of type `n`. -/
private noncomputable def rescaled (p : Rates) (N n : ℕ) (ω : Steps N) (t : ℝ) : ℝ :=
  (cellCount p N n ω t : ℝ) / (t ^ (maxCount p n - 1) * exp (runMax p n * t))

/-- Almost surely the fluctuation is `O(e^{3 δ_{n+1} t / 4})`. -/
private lemma ae_fluct_bound (h1 : p.β 1 < p.α 1) {n : ℕ} (hn : n + 1 ≤ N) :
    ∀ᵐ ω ∂exactMeasure p N, ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      |fluct p N n ω t| ≤ C * exp (3 / 4 * runMax p (n + 1) * t) := by
  have hd := runMax_pos p h1 (n + 1)
  filter_upwards [ae_good p N, ae_bdd_martS p N h1 hn (κ := 3 / 4 * runMax p (n + 1))
    (by linarith)] with ω hg hB
  obtain ⟨B, hB0, hB⟩ := hB
  exact ⟨4 * B + 1, by positivity, fun t ht => hg.fluct_bound hn (by positivity) hB ht⟩

private lemma maxCount_one (p : Rates) : maxCount p 1 = 1 := by
  rw [maxCount, runMax_one, Icc_self, filter_singleton, ite_eq_left rfl, card_singleton]

private lemma Good.seq_lim {ω : Steps N} (h : Good p N ω) {n : ℕ} {l u : ℝ}
    (hu : Tendsto (fun t => (cellNum N n (pathX p N ω t) : ℝ) / exp (l * t)) atTop (𝓝 u)) :
    Tendsto (fun k => (cellNum N n (chainY N k ω) : ℝ) * exp (-(l * timeT p N k ω))) atTop
      (𝓝 u) := by
  refine (hu.comp h.tends).congr fun k => ?_
  simp only [Function.comp, h.path_timeT k, exp_neg]
  rfl

/-- The rescaled type-one population converges almost surely. -/
private lemma ae_limit_one (h1 : p.β 1 < p.α 1) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂exactMeasure p N, ∃ u, Tendsto (rescaled p N 1 ω) atTop (𝓝 u) := by
  have hl := netRate_one_pos p h1
  filter_upwards [ae_good p N, ae_fluct_bound h1 (n := 0) hN] with ω hg hC
  obtain ⟨C, hC, hR⟩ := hC
  rw [zero_add, runMax_one] at hR
  have hz : ∀ s, 0 ≤ s → cellNum N 0 (pathX p N ω s) = 0 := fun s hs => by
    obtain ⟨k, h2, h3⟩ := hg.exists_index hs
    rw [hg.path_eq h2 h3, hg.cnt_zero k]
  obtain ⟨u, hu⟩ := hg.step_gt (n := 0) (m := 0) (d := 0) (B := 0) hC hR
    (by rw [zero_add]; linarith) (by rw [zero_add]; exact hl)
    (fun s hs => by rw [hz s hs]; simp) le_rfl
  refine ⟨u, hu.congr fun t => ?_⟩
  simp only [rescaled, maxCount_one, runMax_one, zero_add, cellCount_eq]
  simp

end

/-! ### From one type to the next -/

section

variable {p : Rates} {N : ℕ}

private lemma rescaled_nonneg (n : ℕ) (ω : Steps N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rescaled p N n ω t := by
  unfold rescaled; positivity

/-- The passage from type `n` to type `n + 1`: a positive limit for type `n` gives a positive limit
for type `n + 1`, with the stated relation when `λ_{n+1} ≤ δ_n`. -/
private lemma ae_step (h1 : p.β 1 < p.α 1) {n : ℕ} (hn1 : 1 ≤ n) (hn : n + 1 ≤ N) (hν : 0 < p.ν n) :
    ∀ᵐ ω ∂exactMeasure p N, ∀ v, 0 < v → Tendsto (rescaled p N n ω) atTop (𝓝 v) →
      ∃ u, 0 < u ∧ Tendsto (rescaled p N (n + 1) ω) atTop (𝓝 u) ∧
        (netRate p (n + 1) < runMax p n → u = p.ν n * v / (runMax p n - netRate p (n + 1))) ∧
        (netRate p (n + 1) = runMax p n → u = p.ν n * v / maxCount p n) := by
  have hd := runMax_pos p h1 n
  have hν' : (0 : ℝ) < p.ν n := by exact_mod_cast hν
  have hr1 := maxCount_pos p hn1
  rcases lt_trichotomy (netRate p (n + 1)) (runMax p n) with hlt | heq | hgt
  · filter_upwards [ae_good p N, ae_fluct_bound h1 hn] with ω hg hC v hv hW
    obtain ⟨C, hC, hR⟩ := hC
    have hδ : runMax p (n + 1) = runMax p n := max_eq_left hlt.le
    rw [hδ] at hR
    refine ⟨p.ν n * v / (runMax p n - netRate p (n + 1)),
      div_pos (mul_pos hν' hv) (sub_pos.2 hlt), ?_, fun _ => rfl, fun h => absurd h hlt.ne⟩
    have := hg.step_lt hC hR hn1 (by linarith) hd.le hlt hW
    unfold rescaled
    rw [hδ, maxCount_succ_of_lt p hlt]
    exact this
  · filter_upwards [ae_good p N, ae_fluct_bound h1 hn] with ω hg hC v hv hW
    obtain ⟨C, hC, hR⟩ := hC
    have hδ : runMax p (n + 1) = runMax p n := max_eq_left heq.le
    rw [hδ] at hR
    have hr : ((maxCount p n - 1 : ℕ) : ℝ) + 1 = maxCount p n := by
      rw [Nat.cast_sub hr1]; simp
    have hrpos : (0 : ℝ) < maxCount p n := by exact_mod_cast hr1
    refine ⟨p.ν n * v / maxCount p n, div_pos (mul_pos hν' hv) hrpos, ?_,
      fun h => absurd heq h.ne, fun _ => rfl⟩
    have := hg.step_eq hC hR hn1 (by linarith) hd.le heq hW
    rw [hr] at this
    unfold rescaled
    rw [hδ, maxCount_succ_of_eq p heq, Nat.add_sub_cancel,
      show maxCount p n = maxCount p n - 1 + 1 by omega]
    rw [show maxCount p n - 1 + 1 = maxCount p n by omega] at this ⊢
    exact this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hl : 0 < netRate p (m + 2) := hd.trans hgt
    filter_upwards [ae_good p N, ae_fluct_bound h1 hn, ae_limit_ne_zero p N hn hν hl]
      with ω hg hC hne v hv hW
    obtain ⟨C, hC, hR⟩ := hC
    have hδ : runMax p (m + 1 + 1) = netRate p (m + 1 + 1) := max_eq_right hgt.le
    rw [hδ] at hR
    obtain ⟨B, hB0, hB⟩ := exists_bound_of_tendsto hd.le
      (hg.local_bound fun y => (p.ν (m + 1) * cellNum N (m + 1) y : ℝ))
      ((hW.const_mul (p.ν (m + 1) : ℝ)).congr fun t => by
        simp only [rescaled, cellCount_eq]; rw [mul_div_assoc])
    obtain ⟨u, hu⟩ := hg.step_gt hC hR (by linarith) hgt hB hB0
    have hrat : Tendsto (rescaled p N (m + 1 + 1) ω) atTop (𝓝 u) := by
      refine hu.congr fun t => ?_
      simp only [rescaled, cellCount_eq]
      rw [hδ, maxCount_succ_of_gt p hgt]
      simp
    have hu0 : 0 ≤ u := ge_of_tendsto hrat
      ((eventually_ge_atTop 0).mono fun t ht => rescaled_nonneg _ _ ht)
    refine ⟨u, lt_of_le_of_ne hu0 fun h0 => ?_, hrat, fun h => absurd h hgt.not_gt,
      fun h => absurd h hgt.ne'⟩
    refine hne ?_ (h0 ▸ hg.seq_lim hu)
    have h2 := (Tendsto.eventually_const_lt hv hW).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hg.tends.eventually h2)
    refine ⟨K0, fun k hk => Nat.one_le_iff_ne_zero.2 fun h3 => ?_⟩
    have h4 := (hK0 k hk).1
    simp only [rescaled, cellCount_eq, hg.path_timeT k, h3] at h4
    simp at h4

end

end Helpers

/-- **Almost sure limits of sequential mutant populations.** For rates with `β_1 < α_1`, a number
`N` of tracked types and `ν_i > 0` for `1 ≤ i < N`, under the law `exactMeasure p N` conditioned
on `survivalSet p N` there are real random variables `V n` such that: for `1 ≤ n ≤ N`, almost
surely `0 < V n` and `Z_n(t) / (t^{r_n - 1} e^{δ_n t}) → V n` as `t → ∞`, with
`Z_n(t) = cellCount p N n ω t`; if `N ≥ 1`, then `V 1` is exponential of rate `λ_1 / α_1` (mean
`α_1 / λ_1`); and for `1 ≤ n < N`, almost surely `V (n + 1) = ν_n V n / (δ_n - λ_{n+1})` if
`λ_{n+1} < δ_n`, and `V (n + 1) = ν_n V n / r_n` if `λ_{n+1} = δ_n`.

Source: M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing
populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Proposition 1,
Lemma 2 and Corollary 1; Results, Eqs. (1) and (3). -/
public theorem exists_ae_tendsto_cellCount (p : Rates) (h1 : p.β 1 < p.α 1) (N : ℕ)
    (hν : ∀ i, 1 ≤ i → i < N → 0 < p.ν i) :
    ∃ V : ℕ → Steps N → ℝ,
      (∀ n, 1 ≤ n → n ≤ N → ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
        0 < V n ω ∧ Tendsto (fun t : ℝ => (cellCount p N n ω t : ℝ) /
          (t ^ (maxCount p n - 1) * exp (runMax p n * t))) atTop (𝓝 (V n ω))) ∧
      (1 ≤ N → HasLaw (V 1) (expMeasure (netRate p 1 / p.α 1))
        ((exactMeasure p N)[|survivalSet p N])) ∧
      (∀ n, 1 ≤ n → n < N → netRate p (n + 1) < runMax p n →
        ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
          V (n + 1) ω = p.ν n * V n ω / (runMax p n - netRate p (n + 1))) ∧
      (∀ n, 1 ≤ n → n < N → netRate p (n + 1) = runMax p n →
        ∀ᵐ ω ∂(exactMeasure p N)[|survivalSet p N],
          V (n + 1) ω = p.ν n * V n ω / maxCount p n) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ _ => 0, fun n h2 h3 => by omega, fun h => by omega, fun n h2 h3 => by omega,
      fun n h2 h3 => by omega⟩
  set μ := exactMeasure p N with hμ
  -- a measurable version of the limit for type one
  have hex : ∀ᵐ ω ∂μ, ∃ u, Tendsto (fun k => (cellNum N 1 (chainY N k ω) : ℝ) *
      exp (-(netRate p 1 * timeT p N k ω))) atTop (𝓝 u) := by
    filter_upwards [ae_good p N, ae_limit_one h1 hN] with ω hg hu
    obtain ⟨u, hu⟩ := hu
    refine ⟨u, hg.seq_lim (hu.congr fun t => ?_)⟩
    simp [rescaled, maxCount_one, runMax_one, cellCount_eq]
  obtain ⟨V1, hV1m, hV1⟩ := measurable_limit_of_tendsto_metrizable_ae (fun k => by
    have h2 := (measurable_timeT p N k).mono ((past N).le _) le_rfl
    have h3 : Measurable fun ω => (cellNum N 1 (chainY N k ω) : ℝ) :=
      (measurable_of_countable fun y => (cellNum N 1 y : ℝ)).comp
        ((measurable_chainY N k).mono ((past N).le _) le_rfl)
    exact (h3.mul (measurable_exp.comp (h2.const_mul _).neg)).aemeasurable) hex
  have hsurv := ae_survival_iff p N h1 hN hV1m hV1
  have hset : survivalSet p N =ᵐ[μ] {ω | V1 ω ≠ 0} := by
    filter_upwards [hsurv] with ω hω
    exact hω
  have hSm : MeasurableSet {ω | V1 ω ≠ 0} := (hV1m (measurableSet_singleton 0)).compl
  have transfer : ∀ {P : Steps N → Prop}, (∀ᵐ ω ∂μ, ω ∈ survivalSet p N → P ω) →
      ∀ᵐ ω ∂μ[|survivalSet p N], P ω := by
    intro P hP
    rw [ProbabilityTheory.cond, Measure.restrict_congr_set hset]
    refine Measure.ae_smul_measure ((ae_restrict_iff' hSm).2 ?_) _
    filter_upwards [hP, hsurv] with ω h2 h3 h4
    exact h2 (h3.2 h4)
  set V : ℕ → Steps N → ℝ := fun n ω => limUnder atTop (rescaled p N n ω) with hV
  have hstep : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → n + 1 ≤ N → ∀ v, 0 < v →
      Tendsto (rescaled p N n ω) atTop (𝓝 v) →
      ∃ u, 0 < u ∧ Tendsto (rescaled p N (n + 1) ω) atTop (𝓝 u) ∧
        (netRate p (n + 1) < runMax p n → u = p.ν n * v / (runMax p n - netRate p (n + 1))) ∧
        (netRate p (n + 1) = runMax p n → u = p.ν n * v / maxCount p n) := by
    rw [ae_all_iff]
    intro n
    by_cases h2 : 1 ≤ n ∧ n + 1 ≤ N
    · filter_upwards [ae_step h1 h2.1 h2.2 (hν n h2.1 (by omega))] with ω hω _ _ using hω
    · exact Eventually.of_forall fun ω h3 h4 => absurd ⟨h3, h4⟩ h2
  have hone : ∀ᵐ ω ∂μ, Tendsto (rescaled p N 1 ω) atTop (𝓝 (V1 ω)) := by
    filter_upwards [ae_good p N, ae_limit_one h1 hN, hV1] with ω hg hu h2
    obtain ⟨u, hu⟩ := hu
    have h3 := hg.seq_lim (hu.congr fun t => by
      simp [rescaled, maxCount_one, runMax_one, cellCount_eq] :
      Tendsto (fun t => (cellNum N 1 (pathX p N ω t) : ℝ) / exp (netRate p 1 * t)) atTop (𝓝 u))
    rwa [tendsto_nhds_unique h2 h3]
  have hall : ∀ᵐ ω ∂μ, ω ∈ survivalSet p N → ∀ n, 1 ≤ n → n ≤ N →
      0 < V n ω ∧ Tendsto (rescaled p N n ω) atTop (𝓝 (V n ω)) := by
    filter_upwards [hstep, hone, hsurv] with ω h2 h3 h4 hS n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      have h5 : 0 ≤ V1 ω := ge_of_tendsto h3
        ((eventually_ge_atTop 0).mono fun t ht => rescaled_nonneg _ _ ht)
      have h6 : V 1 ω = V1 ω := h3.limUnder_eq
      rw [h6]
      exact ⟨lt_of_le_of_ne h5 (Ne.symm (h4.1 hS)), h3⟩
    | succ n hn ih =>
      intro hnN
      obtain ⟨h5, h6⟩ := ih (by omega)
      obtain ⟨u, hu0, hu, -, -⟩ := h2 n hn hnN _ h5 h6
      have h7 : V (n + 1) ω = u := hu.limUnder_eq
      rw [h7]
      exact ⟨hu0, hu⟩
  refine ⟨V, fun n hn hnN => transfer ?_, fun _ => ?_, fun n hn hnN hlt => transfer ?_,
    fun n hn hnN heq => transfer ?_⟩
  · filter_upwards [hall] with ω hω hS using hω hS n hn hnN
  · have hlaw := hasLaw_one p N h1 hN hV1m hV1
    refine hlaw.congr ?_
    refine transfer ?_
    filter_upwards [hone] with ω hω _ using hω.limUnder_eq
  · filter_upwards [hall, hstep] with ω h2 h3 hS
    obtain ⟨h5, h6⟩ := h2 hS n hn hnN.le
    obtain ⟨u, -, hu, h7, -⟩ := h3 n hn hnN _ h5 h6
    rw [← h7 hlt]
    exact hu.limUnder_eq
  · filter_upwards [hall, hstep] with ω h2 h3 hS
    obtain ⟨h5, h6⟩ := h2 hS n hn hnN.le
    obtain ⟨u, -, hu, -, h7⟩ := h3 n hn hnN _ h5 h6
    rw [← h7 heq]
    exact hu.limUnder_eq

end WantedExt.Biology.CancerGenomics.SequentialMutantsWanted
