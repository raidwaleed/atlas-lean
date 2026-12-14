/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bias from Truncating or Discarding Negative Heritability Estimates

This module proves the Steinsaltz–Dahl–Wachter (*Genetics* 215, 2020) characterization of the
bias introduced by truncating negative heritability estimates at zero or discarding them when
the raw estimate is normal $\psi + \sigma X$ with $X \sim \mathcal{N}(0, 1)$, $\psi \ge 0$, and
$\sigma > 0$.
-/

@[expose] public section

namespace WantedExt.Biology.HeritabilityBiasWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- **Bias of a normal estimate truncated at zero.** For real `ψ` and `σ`, with `X` standard normal,
`E[max (ψ + σ X) 0] − ψ`. -/
noncomputable def truncationBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, max (ψ + σ * x) 0 ∂gaussianReal 0 1) - ψ

/-- **Bias of a normal estimate conditioned to be nonnegative.** For real `ψ` and `σ`, with `X`
standard normal, the mean of `ψ + σ X` conditioned on the event `0 ≤ ψ + σ X`, minus `ψ`. When that
event has probability zero (`σ = 0` and `ψ < 0`), the conditioned measure is zero and the value is
`-ψ`. -/
noncomputable def discardingBias (ψ σ : ℝ) : ℝ :=
  (∫ x : ℝ, (ψ + σ * x)
    ∂cond (gaussianReal 0 1) {x : ℝ | 0 ≤ ψ + σ * x}) - ψ

section Helpers

private noncomputable abbrev stdNormal : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev stdPDF : ℝ → ℝ := gaussianPDFReal 0 1

private lemma stdPDF_eq (x : ℝ) :
    stdPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [stdPDF, gaussianPDFReal]

private lemma stdPDF_neg (x : ℝ) : stdPDF (-x) = stdPDF x := by
  simp [stdPDF_eq]

private lemma stdPDF_pos (x : ℝ) : 0 < stdPDF x := by
  rw [stdPDF_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma stdPDF_zero : stdPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  simp [stdPDF_eq]

private lemma hasDerivAt_stdPDF (x : ℝ) :
    HasDerivAt stdPDF (-x * stdPDF x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h := (hsq.neg).div_const 2
    convert h using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2))
      ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * (-x))) x :=
    (h1.exp).const_mul _
  convert h2 using 1
  · ext t; exact stdPDF_eq t
  · rw [stdPDF_eq]; ring

private lemma tendsto_stdPDF_atTop : Tendsto stdPDF atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hdiv : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have hneg : Tendsto (fun x : ℝ => -(x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    exact hneg.congr fun x => (neg_div 2 (x ^ 2)).symm
  have h2 : Tendsto stdPDF atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * 0)) := by
    have h := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    exact h.congr fun x => (stdPDF_eq x).symm
  simpa using h2

private lemma integrable_mul_stdPDF : Integrable (fun x : ℝ => x * stdPDF x) volume := by
  have hint : Integrable (fun x : ℝ => x) stdNormal := by
    have hmem := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (p := 1)
    exact (memLp_one_iff_integrable).mp hmem
  rw [stdNormal, gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint
  rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun x => gaussianPDF_lt_top)] at hint
  have hconv : (fun x : ℝ => x * (gaussianPDF 0 1 x).toReal) = fun x : ℝ => x * stdPDF x := by
    ext x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  rwa [hconv] at hint

private lemma integrable_id_stdNormal : Integrable (fun x : ℝ => x) stdNormal :=
  (memLp_one_iff_integrable).mp (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (p := 1))

private lemma integral_stdNormal_eq (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂stdNormal = ∫ x : ℝ, f x * stdPDF x := by
  rw [stdNormal, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [stdPDF, smul_eq_mul, mul_comm]

private lemma setIntegral_stdNormal_eq (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂stdNormal = ∫ x in s, f x * stdPDF x := by
  rw [← integral_indicator hs, ← integral_indicator hs, integral_stdNormal_eq]
  congr 1; ext x; by_cases hx : x ∈ s <;> simp [hx]

private lemma integral_Ioi_mul_stdPDF (t : ℝ) :
    ∫ x in Ioi t, x * stdPDF x = stdPDF t := by
  have hderiv : ∀ x ∈ Ioi t, HasDerivAt (fun y => -stdPDF y) (x * stdPDF x) x := by
    intro x _
    convert (hasDerivAt_stdPDF x).neg using 1
    ring
  have htend : Tendsto (fun y => -stdPDF y) atTop (𝓝 0) := by
    simpa using tendsto_stdPDF_atTop.neg
  have hcont : ContinuousWithinAt (fun y => -stdPDF y) (Ici t) t :=
    (hasDerivAt_stdPDF t).continuousAt.neg.continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    integrable_mul_stdPDF.integrableOn htend
  linarith

private lemma integral_Ici_mul_stdPDF (t : ℝ) :
    ∫ x in Ici t, x * stdPDF x = stdPDF t := by
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_mul_stdPDF t

private lemma stdNormal_map_neg : Measure.map Neg.neg stdNormal = stdNormal := by
  simpa [stdNormal] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))

private lemma stdNormal_Ici_eq_Ioi (t : ℝ) : stdNormal (Ici t) = stdNormal (Ioi t) := by
  change gaussianReal 0 1 (Ici t) = gaussianReal 0 1 (Ioi t)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ioi]
  have hunion : Ici t = {t} ∪ Ioi t := by
    ext x; simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({t} : Set ℝ) (Ioi t) := by simp
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  simp [Measure.restrict_singleton]

private lemma cdf_stdNormal_eq_real (t : ℝ) :
    cdf stdNormal t = stdNormal.real (Iic t) := by
  rw [cdf_eq_real]

private lemma stdNormal_real_Ici (t : ℝ) :
    stdNormal.real (Ici t) = cdf stdNormal (-t) := by
  rw [cdf_stdNormal_eq_real, Measure.real, Measure.real]
  congr 1
  have hpre : Neg.neg ⁻¹' Iic (-t) = Ici t := by
    ext x; simp [Set.mem_Ici]
  rw [← hpre, ← Measure.map_apply measurable_neg measurableSet_Iic, stdNormal_map_neg]

private lemma cdf_stdNormal_add_neg (t : ℝ) :
    cdf stdNormal t + cdf stdNormal (-t) = 1 := by
  rw [cdf_stdNormal_eq_real, ← stdNormal_real_Ici, Measure.real, Measure.real,
    stdNormal_Ici_eq_Ioi]
  have hunion : Iic t ∪ Ioi t = Set.univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic t) (Ioi t) := Iic_disjoint_Ioi le_rfl
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← measure_union hdisj measurableSet_Ioi, hunion, measure_univ]
  simp

private lemma cdf_stdNormal_zero : cdf stdNormal 0 = 1 / 2 := by
  have h := cdf_stdNormal_add_neg 0
  simp only [neg_zero] at h
  linarith

private lemma cdf_stdNormal_pos (t : ℝ) : 0 < cdf stdNormal t := by
  rw [cdf_stdNormal_eq_real, Measure.real]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [stdNormal, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [withDensity_apply _ measurableSet_Iic]
  have hsub : Icc (t - 1) t ⊆ Iic t := fun x hx => hx.2
  have hpos : (0 : ENNReal) < ∫⁻ x in Icc (t - 1) t, gaussianPDF 0 1 x := by
    have hc : ∀ x ∈ Icc (t - 1) t,
        ENNReal.ofReal (stdPDF (max |t - 1| |t|)) ≤ gaussianPDF 0 1 x := by
      intro x hx
      rw [gaussianPDF, stdPDF_eq, gaussianPDFReal]
      apply ENNReal.ofReal_le_ofReal
      simp only [NNReal.coe_one, sub_zero, mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have habs : |x| ≤ max |t - 1| |t| := by
        rw [abs_le]
        exact ⟨by linarith [hx.1, neg_abs_le (t - 1), le_max_left |t - 1| |t|],
          by linarith [hx.2, le_abs_self t, le_max_right |t - 1| |t|]⟩
      have hsq : x ^ 2 ≤ (max |t - 1| |t|) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) habs 2
      linarith
    have hge : ENNReal.ofReal (stdPDF (max |t - 1| |t|)) * volume (Icc (t - 1) t) ≤
        ∫⁻ x in Icc (t - 1) t, gaussianPDF 0 1 x := by
      calc ENNReal.ofReal (stdPDF (max |t - 1| |t|)) * volume (Icc (t - 1) t)
          = ∫⁻ _ in Icc (t - 1) t, ENNReal.ofReal (stdPDF (max |t - 1| |t|)) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Icc (t - 1) t, gaussianPDF 0 1 x :=
            setLIntegral_mono_ae (measurable_gaussianPDF 0 1).aemeasurable
              (ae_of_all _ hc)
    have hvol : volume (Icc (t - 1) t) = 1 := by
      rw [Real.volume_Icc]; norm_num
    rw [hvol, mul_one] at hge
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (stdPDF_pos _)) hge
  exact (lt_of_lt_of_le hpos (lintegral_mono_set hsub)).ne'

private lemma integral_Ioi_stdPDF_eq_cdf_neg (a : ℝ) :
    ∫ x in Ioi a, stdPDF x = cdf stdNormal (-a) := by
  have h1 : ∫ x in Ioi a, (1 : ℝ) ∂stdNormal = ∫ x in Ioi a, stdPDF x := by
    simpa using setIntegral_stdNormal_eq (Ioi a) measurableSet_Ioi (fun _ => (1 : ℝ))
  rw [← h1, setIntegral_const, smul_eq_mul, mul_one, ← stdNormal_real_Ici,
    Measure.real, Measure.real, stdNormal_Ici_eq_Ioi]

/-- Mills-ratio lower bound $\int_a^\infty \varphi(y)\,dy \ge (1/a - 1/a^3)\varphi(a)$ for $a > 0$,
obtained by integrating $\frac{d}{dy}\big(-(y^{-1} - y^{-3})\varphi(y)\big) =
(1 - 3y^{-4})\varphi(y) \le \varphi(y)$ on $(a, \infty)$. -/
private lemma mills_lower_bound {a : ℝ} (ha : 0 < a) :
    (a⁻¹ - a⁻¹ ^ 3) * stdPDF a ≤ cdf stdNormal (-a) := by
  let g : ℝ → ℝ := fun y => -((y⁻¹ - y⁻¹ ^ 3) * stdPDF y)
  have hderiv : ∀ y ∈ Ioi a, HasDerivAt g ((1 - 3 / y ^ 4) * stdPDF y) y := by
    intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (lt_trans ha hy)
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(y ^ 2)⁻¹) y := hasDerivAt_inv hy0
    have hinv3 : HasDerivAt (fun t : ℝ => t⁻¹ ^ 3) (3 * y⁻¹ ^ 2 * -(y ^ 2)⁻¹) y :=
      hinv.pow 3
    have hpoly : HasDerivAt (fun t : ℝ => t⁻¹ - t⁻¹ ^ 3)
        (-(y ^ 2)⁻¹ - 3 * y⁻¹ ^ 2 * -(y ^ 2)⁻¹) y := hinv.sub hinv3
    have hmul := (hpoly.mul (hasDerivAt_stdPDF y)).neg
    convert hmul using 1
    field_simp [hy0]
    ring
  have hcont : ContinuousWithinAt g (Ici a) a := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    have h1 : ContinuousAt (fun t : ℝ => t⁻¹ - t⁻¹ ^ 3) a :=
      (continuousAt_inv₀ ha0).sub ((continuousAt_inv₀ ha0).pow 3)
    exact ((h1.mul (hasDerivAt_stdPDF a).continuousAt).neg).continuousWithinAt
  have htend : Tendsto g atTop (𝓝 0) := by
    have hinv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hpoly : Tendsto (fun y : ℝ => y⁻¹ - y⁻¹ ^ 3) atTop (𝓝 (0 - 0 ^ 3)) :=
      hinv.sub (hinv.pow 3)
    have hmul := (hpoly.mul tendsto_stdPDF_atTop).neg
    simpa [g] using hmul
  have hint_pdf : IntegrableOn stdPDF (Ioi a) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_g' : IntegrableOn (fun y => (1 - 3 / y ^ 4) * stdPDF y) (Ioi a) volume := by
    refine Integrable.mono' (hint_pdf.const_mul (1 + 3 / a ^ 4)) ?_ ?_
    · have hmeas : Measurable (fun y : ℝ => (1 - 3 / y ^ 4) * stdPDF y) :=
        (measurable_const.sub (measurable_const.div (measurable_id.pow_const 4))).mul
          (measurable_gaussianPDFReal 0 1)
      exact hmeas.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
      have hya : a ≤ y := hy.le
      have hpow : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ ha.le hya 4
      have hdiv : 3 / y ^ 4 ≤ 3 / a ^ 4 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 4) hpow
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdPDF_pos y)]
      refine mul_le_mul_of_nonneg_right ?_ (stdPDF_pos y).le
      rw [abs_le]
      have hpos3 : 0 ≤ 3 / y ^ 4 := by positivity
      exact ⟨by linarith, by linarith⟩
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_g' htend
  have hle : ∫ y in Ioi a, (1 - 3 / y ^ 4) * stdPDF y ≤ ∫ y in Ioi a, stdPDF y := by
    refine setIntegral_mono_on hint_g' hint_pdf measurableSet_Ioi fun y hy => ?_
    have hdiv : 0 ≤ 3 / y ^ 4 := by positivity
    nlinarith [stdPDF_pos y]
  rw [hftc, integral_Ioi_stdPDF_eq_cdf_neg] at hle
  simpa [g] using hle

private lemma pos_tail_integral {a : ℝ} (ha : 0 < a) :
    0 < stdPDF a - a * cdf stdNormal (-a) := by
  have heq : stdPDF a - a * cdf stdNormal (-a) = ∫ y in Ioi a, (y - a) * stdPDF y := by
    have hint1 : IntegrableOn (fun y => y * stdPDF y) (Ioi a) volume :=
      integrable_mul_stdPDF.integrableOn
    have hint2 : IntegrableOn (fun y => a * stdPDF y) (Ioi a) volume :=
      (integrable_gaussianPDFReal 0 1).integrableOn.const_mul a
    have hsub : (fun y => (y - a) * stdPDF y) =
        fun y => y * stdPDF y - a * stdPDF y := by ext y; ring
    rw [hsub, integral_sub hint1 hint2, integral_Ioi_mul_stdPDF,
      integral_const_mul, integral_Ioi_stdPDF_eq_cdf_neg]
  rw [heq]
  have hint_pos : IntegrableOn (fun y => (y - a) * stdPDF y) (Ioi a) volume := by
    have hsub : (fun y => (y - a) * stdPDF y) =
        fun y => y * stdPDF y - a * stdPDF y := by ext y; ring
    rw [hsub]
    exact integrable_mul_stdPDF.integrableOn.sub
      ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul a)
  have hsub_set : Icc (a + 1) (a + 2) ⊆ Ioi a := fun y hy => lt_of_lt_of_le (by linarith) hy.1
  have hge1 : ∫ y in Icc (a + 1) (a + 2), (y - a) * stdPDF y ≤
      ∫ y in Ioi a, (y - a) * stdPDF y :=
    setIntegral_mono_set hint_pos
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
        mul_nonneg (sub_nonneg.mpr hy.le) (stdPDF_pos y).le)
      (Eventually.of_forall hsub_set)
  have hlow : ∀ y ∈ Icc (a + 1) (a + 2), stdPDF (a + 2) ≤ (y - a) * stdPDF y := by
    intro y hy
    have h1 : 1 ≤ y - a := by linarith [hy.1]
    have h2 : stdPDF (a + 2) ≤ stdPDF y := by
      rw [stdPDF_eq, stdPDF_eq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hsq : y ^ 2 ≤ (a + 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith [hy.1]) hy.2 2
      linarith
    nlinarith [stdPDF_pos (a + 2)]
  have hge2 : ∫ _ in Icc (a + 1) (a + 2), stdPDF (a + 2) ≤
      ∫ y in Icc (a + 1) (a + 2), (y - a) * stdPDF y :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint_pos.mono_set hsub_set) measurableSet_Icc hlow
  have hval : ∫ _ in Icc (a + 1) (a + 2), stdPDF (a + 2) = stdPDF (a + 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, smul_eq_mul]
    have : (a + 2) - (a + 1) = 1 := by ring
    rw [this]; simp
  linarith [stdPDF_pos (a + 2)]

end Helpers

/-- **Bias from truncating or discarding negative estimates.** Let `ψ ≥ 0` and `σ > 0`, let `X` be
standard normal, and write `a = ψ / σ`, `Φ` for the standard normal CDF and `φ` for its density.
* `truncationBias ψ σ = -ψ Φ(-a) + σ φ(a)`.
* If `ψ > 0`, then `0 < truncationBias ψ σ ≤ σ³ / (√(2π) ψ²) · exp(-ψ² / (2σ²))`.
* If `ψ = 0`, then `truncationBias ψ σ = σ / √(2π)`.
* The selection probability `P(0 ≤ ψ + σ X)` is `Φ(a)`.
* `discardingBias ψ σ = σ φ(a) / Φ(a) = (truncationBias ψ σ + ψ Φ(-a)) / Φ(a)`.
* If `ψ = 0`, then `discardingBias ψ σ = 2σ / √(2π) = 2 · truncationBias ψ σ`.
* If `ψ > 0`, then `truncationBias ψ σ / Φ(a) < discardingBias ψ σ`.

Source: D. Steinsaltz, A. Dahl and K. W. Wachter, "On negative heritability and negative
estimates of heritability", Genetics 215 (2020), 343–357, section "Bias from rejecting
negative heritability estimates", https://doi.org/10.1534/genetics.120.303161. Equation (5) and
the two paragraphs after it give, for an approximately normal estimate, the truncation formula,
its positivity and bound for `ψ > 0`, the selection probability `Φ(ψ / σ)` and the doubling of
the bias at `ψ = 0`. The exact value at zero, the inverse-Mills formula, the identity with
`ψ Φ(-a)` and the strict comparison are derived here. -/
public theorem heritability_bias_truncation_discarding (ψ σ : ℝ)
    (hψ : 0 ≤ ψ) (hσ : 0 < σ) :
    let a := ψ / σ
    let Φ := cdf (gaussianReal 0 1)
    let φ := gaussianPDFReal 0 1
    truncationBias ψ σ = -ψ * Φ (-a) + σ * φ a ∧
      (0 < ψ →
        0 < truncationBias ψ σ ∧
          truncationBias ψ σ ≤
            σ ^ 3 / (Real.sqrt (2 * Real.pi) * ψ ^ 2) *
              Real.exp (-(ψ ^ 2) / (2 * σ ^ 2))) ∧
      (ψ = 0 → truncationBias ψ σ = σ / Real.sqrt (2 * Real.pi)) ∧
      (gaussianReal 0 1).real {x : ℝ | 0 ≤ ψ + σ * x} = Φ a ∧
      discardingBias ψ σ = σ * φ a / Φ a ∧
      discardingBias ψ σ = (truncationBias ψ σ + ψ * Φ (-a)) / Φ a ∧
      (ψ = 0 →
        discardingBias ψ σ = 2 * σ / Real.sqrt (2 * Real.pi) ∧
          discardingBias ψ σ = 2 * truncationBias ψ σ) ∧
      (0 < ψ → truncationBias ψ σ / Φ a < discardingBias ψ σ) := by
  intro a Φ φ
  have hset : {x : ℝ | 0 ≤ ψ + σ * x} = Ici (-a) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, a]
    constructor
    · intro h
      rw [← neg_div, div_le_iff₀ hσ]
      linarith
    · intro h
      rw [← neg_div, div_le_iff₀ hσ] at h
      linarith
  have hsel : stdNormal.real {x : ℝ | 0 ≤ ψ + σ * x} = Φ a := by
    rw [hset, stdNormal_real_Ici, neg_neg]
  have hΦa_pos : 0 < Φ a := cdf_stdNormal_pos a
  have hΦna_pos : 0 < Φ (-a) := cdf_stdNormal_pos (-a)
  have hint_pos_side :
      ∫ x in Ici (-a), (ψ + σ * x) ∂stdNormal = ψ * Φ a + σ * φ a := by
    have hi1 : IntegrableOn (fun _ : ℝ => ψ) (Ici (-a)) stdNormal := integrableOn_const
    have hi2 : IntegrableOn (fun x : ℝ => σ * x) (Ici (-a)) stdNormal :=
      (integrable_id_stdNormal.const_mul σ).integrableOn
    rw [integral_add hi1 hi2, setIntegral_const, smul_eq_mul, stdNormal_real_Ici, neg_neg,
      integral_const_mul, setIntegral_stdNormal_eq (Ici (-a)) measurableSet_Ici,
      integral_Ici_mul_stdPDF, stdPDF_neg]
    ring
  have htrunc : truncationBias ψ σ = -ψ * Φ (-a) + σ * φ a := by
    have hmax : (fun x : ℝ => max (ψ + σ * x) 0) =
        Set.indicator (Ici (-a)) (fun x => ψ + σ * x) := by
      ext x
      by_cases hx : x ∈ Ici (-a)
      · have hge : 0 ≤ ψ + σ * x := by rwa [← hset] at hx
        simp [hx, max_eq_left hge]
      · have hlt : ψ + σ * x < 0 := by
          have : ¬ (0 ≤ ψ + σ * x) := by rwa [← hset] at hx
          linarith
        simp [hx, max_eq_right hlt.le]
    rw [truncationBias, hmax, integral_indicator measurableSet_Ici, hint_pos_side]
    have hsum := cdf_stdNormal_add_neg a
    change Φ a + Φ (-a) = 1 at hsum
    nlinarith
  have htrunc_pos_and_le :
      0 < ψ →
        0 < truncationBias ψ σ ∧
          truncationBias ψ σ ≤
            σ ^ 3 / (Real.sqrt (2 * Real.pi) * ψ ^ 2) *
              Real.exp (-(ψ ^ 2) / (2 * σ ^ 2)) := by
    intro hψ_pos
    have ha_pos : 0 < a := div_pos hψ_pos hσ
    have hψ_eq : ψ = σ * a := by
      dsimp only [a]; field_simp [ne_of_gt hσ]
    have htb : truncationBias ψ σ = σ * (stdPDF a - a * Φ (-a)) := by
      rw [htrunc, hψ_eq]
      change -(σ * a) * Φ (-a) + σ * stdPDF a = σ * (stdPDF a - a * Φ (-a))
      ring
    constructor
    · rw [htb]
      exact mul_pos hσ (pos_tail_integral ha_pos)
    · have hm := mills_lower_bound ha_pos
      have hle1 : stdPDF a - a * Φ (-a) ≤ a⁻¹ ^ 2 * stdPDF a := by
        have h1 : a * ((a⁻¹ - a⁻¹ ^ 3) * stdPDF a) = (1 - a⁻¹ ^ 2) * stdPDF a := by
          field_simp [ne_of_gt ha_pos]
        have h2 : a * ((a⁻¹ - a⁻¹ ^ 3) * stdPDF a) ≤ a * Φ (-a) :=
          mul_le_mul_of_nonneg_left hm ha_pos.le
        linarith
      have hle2 : truncationBias ψ σ ≤ σ * (a⁻¹ ^ 2 * stdPDF a) := by
        rw [htb]
        exact mul_le_mul_of_nonneg_left hle1 hσ.le
      refine le_trans hle2 (le_of_eq ?_)
      rw [stdPDF_eq]
      have harg : -(a ^ 2) / 2 = -(ψ ^ 2) / (2 * σ ^ 2) := by
        dsimp only [a]; field_simp [ne_of_gt hσ]
      rw [harg]
      dsimp only [a]
      have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [ne_of_gt hσ, ne_of_gt hψ_pos, hsqrt]
  have htrunc_zero : ψ = 0 → truncationBias ψ σ = σ / Real.sqrt (2 * Real.pi) := by
    intro h0
    rw [htrunc]
    dsimp only [a]
    rw [h0, zero_div]
    change -0 * Φ (-0) + σ * stdPDF 0 = σ / Real.sqrt (2 * Real.pi)
    rw [stdPDF_zero]
    ring
  have hdisc : discardingBias ψ σ = σ * φ a / Φ a := by
    rw [discardingBias, ProbabilityTheory.cond, integral_smul_measure]
    have hmeas_ne : stdNormal {x : ℝ | 0 ≤ ψ + σ * x} ≠ 0 := by
      intro hzero
      have h0 : stdNormal.real {x : ℝ | 0 ≤ ψ + σ * x} = 0 := by
        rw [Measure.real, hzero]; simp
      linarith
    have hmeas_top : stdNormal {x : ℝ | 0 ≤ ψ + σ * x} ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.toReal_inv, smul_eq_mul, hset, hint_pos_side, ← hset]
    change (stdNormal.real {x : ℝ | 0 ≤ ψ + σ * x})⁻¹ * (ψ * Φ a + σ * φ a) - ψ =
      σ * φ a / Φ a
    rw [hsel]
    field_simp [ne_of_gt hΦa_pos]
    ring
  have hdisc_alt : discardingBias ψ σ = (truncationBias ψ σ + ψ * Φ (-a)) / Φ a := by
    rw [hdisc, htrunc]
    ring
  have hdisc_zero :
      ψ = 0 →
        discardingBias ψ σ = 2 * σ / Real.sqrt (2 * Real.pi) ∧
          discardingBias ψ σ = 2 * truncationBias ψ σ := by
    intro h0
    have ha0 : a = 0 := by dsimp only [a]; rw [h0, zero_div]
    have h1 : discardingBias ψ σ = 2 * σ / Real.sqrt (2 * Real.pi) := by
      rw [hdisc, ha0]
      change σ * stdPDF 0 / cdf stdNormal 0 = 2 * σ / Real.sqrt (2 * Real.pi)
      rw [stdPDF_zero, cdf_stdNormal_zero]
      ring
    refine ⟨h1, ?_⟩
    rw [h1, htrunc_zero h0]
    ring
  have hstrict : 0 < ψ → truncationBias ψ σ / Φ a < discardingBias ψ σ := by
    intro hψ_pos
    rw [hdisc_alt]
    have hpos_term : 0 < ψ * Φ (-a) / Φ a := by positivity
    have hsplit : (truncationBias ψ σ + ψ * Φ (-a)) / Φ a =
        truncationBias ψ σ / Φ a + ψ * Φ (-a) / Φ a := add_div _ _ _
    linarith
  exact ⟨htrunc, htrunc_pos_and_le, htrunc_zero, hsel, hdisc, hdisc_alt, hdisc_zero, hstrict⟩

end WantedExt.Biology.HeritabilityBiasWanted
