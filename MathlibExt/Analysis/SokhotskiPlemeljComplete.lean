/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Distribution.CauchyPrincipalValue
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

open CauchyPrincipalValueWanted PlemeljLimitTemperedDistributionWanted

noncomputable section

/-- Complexification of the symmetric principal-value limit, using the proved real-valued
principal-value theorem on the real and imaginary parts of a Schwartz function. -/
@[expose] public def principalValuePairing (φ : SchwartzMap ℝ ℂ) : ℂ :=
  Complex.ofReal (Classical.choose (cauchyPrincipalValue_exists (φ.postcompCLM Complex.reCLM))) +
    Complex.I *
      Complex.ofReal (Classical.choose (cauchyPrincipalValue_exists (φ.postcompCLM Complex.imCLM)))

/-- For every complex-valued Schwartz function $\varphi$ on $\mathbb R$, the tempered distribution
$u_+$ is defined by $\langle u_+,\varphi\rangle=\lim_{\varepsilon\downarrow0}
\int_{\mathbb R}\varphi(x)/(x+i\varepsilon)\,dx$. -/
@[expose] public def uPlus : TemperedDistribution ℝ ℂ :=
  Classical.choose exists_temperedDistribution_tendsto_inv_add_mul_I.2

/-- For every complex-valued Schwartz function $\varphi$ on $\mathbb R$, the tempered distribution
$u_-$ is defined by $\langle u_-,\varphi\rangle=\lim_{\varepsilon\downarrow0}
\int_{\mathbb R}\varphi(x)/(x-i\varepsilon)\,dx$. -/
@[expose] public def uMinus : TemperedDistribution ℝ ℂ :=
  Classical.choose
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)

section Helpers

private def spDamping (ε : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator fun t : ℝ => Complex.exp ((-2 * π * ε : ℝ) * (t : ℂ))

private lemma spDamping_measurable (ε : ℝ) : Measurable (spDamping ε) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioi

private lemma norm_spDamping_le_one {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : ‖spDamping ε t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · simp only [spDamping, indicator_of_mem (mem_Ioi.mpr ht), Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hε) ht.le
  · simp [spDamping, ht]

private lemma spDamping_memLp {ε : ℝ} (hε : 0 ≤ ε) : MemLp (spDamping ε) ⊤ volume :=
  memLp_top_of_bound (spDamping_measurable ε).aestronglyMeasurable 1
    (ae_of_all _ (norm_spDamping_le_one hε))

private def spHalfLine {ε : ℝ} (hε : 0 ≤ ε) : TemperedDistribution ℝ ℂ :=
  Lp.toTemperedDistribution ((spDamping_memLp hε).toLp _)

private lemma spHalfLine_apply {ε : ℝ} (hε : 0 ≤ ε) (φ : SchwartzMap ℝ ℂ) :
    spHalfLine hε φ = ∫ t, spDamping ε t * φ t := by
  rw [spHalfLine, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(spDamping_memLp hε).coeFn_toLp] with t ht
  simp [ht, mul_comm]

private lemma spDamping_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (spDamping ε) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  apply integrableOn_exp_mul_complex_Ioi
  simp only [Complex.ofReal_re]
  exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hε

private def spFactor : ℂ := 2 * (π : ℂ) * Complex.I

private lemma fourier_spDamping {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    spFactor * 𝓕 (spDamping ε) x = ((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹ := by
  let a : ℂ := (-2 * π * ε : ℝ) - 2 * π * x * Complex.I
  have ha : a.re < 0 := by
    simpa [a, Complex.mul_re] using (show 0 < 2 * π * ε by positivity)
  have htransform : 𝓕 (spDamping ε) x = ∫ t : ℝ in Ioi 0, Complex.exp (a * t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext t
    by_cases ht : 0 < t
    · simp only [spDamping, indicator_of_mem (mem_Ioi.mpr ht), smul_eq_mul, ← Complex.exp_add]
      congr 1
      push_cast [a]
      ring
    · simp [spDamping, ht]
  have hfactor : a = -(spFactor * ((x : ℂ) - (ε : ℂ) * Complex.I)) := by
    dsimp [a, spFactor]
    push_cast
    linear_combination (-2 * (π : ℂ) * ε) * Complex.I_sq
  rw [htransform, integral_exp_mul_complex_Ioi ha, hfactor]
  have hc : spFactor ≠ 0 := by simp [spFactor, Real.pi_ne_zero]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  rw [mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hc, mul_one]

private lemma fourierInv_spDamping {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    -spFactor * 𝓕⁻ (spDamping ε) x = ((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹ := by
  rw [Real.fourierInv_eq_fourier_neg, neg_mul, fourier_spDamping hε, Complex.ofReal_neg,
    ← neg_add', inv_neg, neg_neg]

private lemma sp_minus_pairing {ε : ℝ} (hε : 0 < ε) (φ : SchwartzMap ℝ ℂ) :
    spFactor * (∫ t, spDamping ε t * 𝓕 φ t) = uMinusEps ε φ := by
  have hswap : (∫ x, 𝓕 (spDamping ε) x * φ x) = ∫ t, spDamping ε t * 𝓕 φ t := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
      (spDamping_integrable hε) φ.integrable
  rw [← hswap, ← integral_const_mul]
  simp only [← mul_assoc, fourier_spDamping hε, uMinusEps]

private lemma sp_plus_pairing {ε : ℝ} (hε : 0 < ε) (φ : SchwartzMap ℝ ℂ) :
    -spFactor * (∫ t, spDamping ε t * 𝓕⁻ φ t) = uPlusEps ε φ := by
  have hflip : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by ext; simp
  have hswap : (∫ x, 𝓕⁻ (spDamping ε) x * φ x) = ∫ t, spDamping ε t * 𝓕⁻ φ t := by
    simp only [SchwartzMap.fourierInv_coe]
    simpa [hflip] using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (.mul ℂ ℂ) (L := -(innerₗ ℝ)) Real.continuous_fourierChar continuous_inner.neg
      (spDamping_integrable hε) φ.integrable
  rw [← hswap, ← integral_const_mul]
  simp only [← mul_assoc, fourierInv_spDamping hε, uPlusEps]

private lemma tendsto_uPlus (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => uPlusEps ε φ) (nhdsWithin 0 (Ioi 0)) (nhds (uPlus φ)) :=
  (Classical.choose_spec
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)).1 φ

private lemma tendsto_uMinus (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => uMinusEps ε φ) (nhdsWithin 0 (Ioi 0)) (nhds (uMinus φ)) :=
  (Classical.choose_spec
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)).2 φ

private lemma tendsto_spDamping_Ioi (ψ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * w) : ℂ) * ψ w)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ w in Ioi (0 : ℝ), ψ w)) := by
  have hdom : IntegrableOn (fun w : ℝ => ‖ψ w‖) (Ioi (0 : ℝ)) volume :=
    ψ.integrable.norm.integrableOn
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖ψ w‖) ?_ ?_ hdom ?_
  · exact .of_forall fun ε =>
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul ψ.continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (-2 * π * ε * w) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hε.le) hw.le
    exact mul_le_of_le_one_left (norm_nonneg _) hexp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _hw
    have hcont : Continuous fun ε : ℝ => (Real.exp (-2 * π * ε * w) : ℂ) * ψ w :=
      (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto

private lemma tendsto_spDamping_Iio (ψ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ w in Iio (0 : ℝ), ψ w)) := by
  have hdom : IntegrableOn (fun w : ℝ => ‖ψ w‖) (Iio (0 : ℝ)) volume :=
    ψ.integrable.norm.integrableOn
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖ψ w‖) ?_ ?_ hdom ?_
  · exact .of_forall fun ε =>
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul ψ.continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Iio] with w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp (2 * π * ε * w) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hε.le) hw.le
    exact mul_le_of_le_one_left (norm_nonneg _) hexp
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with w _hw
    have hcont : Continuous fun ε : ℝ => (Real.exp (2 * π * ε * w) : ℂ) * ψ w :=
      (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto

private lemma uPlusEps_fourier_eq {ε : ℝ} (hε : 0 < ε) (ψ : SchwartzMap ℝ ℂ) :
    uPlusEps ε (𝓕 ψ) =
      -(2 * (π : ℂ) * Complex.I) *
        ∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * w) : ℂ) * ψ w := by
  rw [← sp_plus_pairing hε (𝓕 ψ), FourierPair.fourierInv_fourier_eq]
  rw [spFactor]
  congr 1
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  ext w
  by_cases hw : 0 < w
  · simp only [spDamping, indicator_of_mem (mem_Ioi.mpr hw), Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  · simp [spDamping, hw]

private lemma uMinusEps_fourier_eq {ε : ℝ} (hε : 0 < ε) (ψ : SchwartzMap ℝ ℂ) :
    uMinusEps ε (𝓕 ψ) =
      (2 * (π : ℂ) * Complex.I) *
        ∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w := by
  rw [← sp_minus_pairing hε (𝓕 ψ), spFactor]
  congr 1
  have hff : ∀ t : ℝ, (𝓕 (𝓕 ψ)) t = ψ (-t) := fun t => by
    have h1 := congrFun (congrArg DFunLike.coe
      (FourierPair.fourierInv_fourier_eq (F := SchwartzMap ℝ ℂ) ψ)) (-t)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg] at h1
    simpa [SchwartzMap.fourier_coe] using h1
  have h1 : (∫ t : ℝ, spDamping ε t * (𝓕 (𝓕 ψ)) t) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * t) : ℂ) * ψ (-t) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    ext t
    by_cases ht : 0 < t
    · simp only [spDamping, indicator_of_mem (mem_Ioi.mpr ht), hff t, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    · simp [spDamping, ht]
  rw [h1]
  have hneg : (∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w) =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * t) : ℂ) * ψ (-t) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left
      (fun w : ℝ => (Iio (0 : ℝ)).indicator
        (fun w : ℝ => (Real.exp (2 * π * ε * w) : ℂ) * ψ w) w) (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    rw [← hcomp]
    congr 1
    ext t
    by_cases ht : 0 < t
    · have hnt : -t ∈ Iio (0 : ℝ) := mem_Iio.mpr (neg_lt_zero.mpr ht)
      simp only [indicator_of_mem hnt, indicator_of_mem (mem_Ioi.mpr ht)]
      congr 3
      ring
    · have hnt : -t ∉ Iio (0 : ℝ) := by simp only [mem_Iio, neg_lt_zero]; exact ht
      simp [indicator_of_notMem hnt, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
  exact hneg.symm

private lemma fourier_uPlus_apply (ψ : SchwartzMap ℝ ℂ) :
    (𝓕 uPlus) ψ = -(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), ψ w) := by
  have h1 : Tendsto (fun ε : ℝ => uPlusEps ε (𝓕 ψ)) (nhdsWithin 0 (Ioi 0))
      (nhds ((𝓕 uPlus) ψ)) := tendsto_uPlus (𝓕 ψ)
  have h2 : Tendsto (fun ε : ℝ => uPlusEps ε (𝓕 ψ)) (nhdsWithin 0 (Ioi 0))
      (nhds (-(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), ψ w))) := by
    refine ((tendsto_spDamping_Ioi ψ).const_mul (-(2 * (π : ℂ) * Complex.I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (uPlusEps_fourier_eq hε ψ).symm
  exact tendsto_nhds_unique h1 h2

private lemma fourier_uMinus_apply (ψ : SchwartzMap ℝ ℂ) :
    (𝓕 uMinus) ψ = (2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), ψ w) := by
  have h1 : Tendsto (fun ε : ℝ => uMinusEps ε (𝓕 ψ)) (nhdsWithin 0 (Ioi 0))
      (nhds ((𝓕 uMinus) ψ)) := tendsto_uMinus (𝓕 ψ)
  have h2 : Tendsto (fun ε : ℝ => uMinusEps ε (𝓕 ψ)) (nhdsWithin 0 (Ioi 0))
      (nhds ((2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), ψ w))) := by
    refine ((tendsto_spDamping_Iio ψ).const_mul (2 * (π : ℂ) * Complex.I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (uMinusEps_fourier_eq hε ψ).symm
  exact tendsto_nhds_unique h1 h2

private lemma integral_Ioi_add_Iio (ψ : SchwartzMap ℝ ℂ) :
    (∫ w in Ioi (0 : ℝ), ψ w) + (∫ w in Iio (0 : ℝ), ψ w) = ∫ w : ℝ, ψ w := by
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr (le_of_lt h1) h2
  rw [add_comm, ← setIntegral_union hdisj measurableSet_Ioi
    ψ.integrable.integrableOn ψ.integrable.integrableOn, hunion]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
  have hmeas : volume ({0} : Set ℝ) = 0 := Real.volume_singleton
  have hcompl : (({0} : Set ℝ)ᶜ)ᶜ = {0} := compl_compl _
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hmeas
  simp only [mem_ofPred_eq, not_imp] at hx
  exact hcompl ▸ hx.1

private lemma uPlus_sub_uMinus :
    uPlus - uMinus = (-(2 * (π : ℂ) * Complex.I)) • TemperedDistribution.delta (0 : ℝ) := by
  ext φ
  have hinv : (uPlus - uMinus) φ = (𝓕 (uPlus - uMinus)) (𝓕⁻ φ) := by
    change (uPlus - uMinus) φ = (uPlus - uMinus) (𝓕 (𝓕⁻ φ))
    rw [FourierInvPair.fourier_fourierInv_eq]
  have hdelta_inv :
      ((-(2 * (π : ℂ) * Complex.I)) • TemperedDistribution.delta (0 : ℝ)) φ =
        (𝓕 ((-(2 * (π : ℂ) * Complex.I)) • TemperedDistribution.delta (0 : ℝ))) (𝓕⁻ φ) := by
    change _ = ((-(2 * (π : ℂ) * Complex.I)) • TemperedDistribution.delta (0 : ℝ)) (𝓕 (𝓕⁻ φ))
    rw [FourierInvPair.fourier_fourierInv_eq]
  rw [hinv, hdelta_inv]
  have hlhs : (𝓕 (uPlus - uMinus)) (𝓕⁻ φ) =
      -(2 * (π : ℂ) * Complex.I) * ∫ w : ℝ, (𝓕⁻ φ) w := by
    change (𝓕 uPlus) (𝓕⁻ φ) - (𝓕 uMinus) (𝓕⁻ φ) = _
    rw [fourier_uPlus_apply, fourier_uMinus_apply]
    calc -(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), (𝓕⁻ φ) w) -
          (2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), (𝓕⁻ φ) w)
        = -(2 * (π : ℂ) * Complex.I) *
            ((∫ w in Ioi (0 : ℝ), (𝓕⁻ φ) w) + (∫ w in Iio (0 : ℝ), (𝓕⁻ φ) w)) := by ring
      _ = -(2 * (π : ℂ) * Complex.I) * ∫ w : ℝ, (𝓕⁻ φ) w := by rw [integral_Ioi_add_Iio]
  have hrhs : (𝓕 ((-(2 * (π : ℂ) * Complex.I)) • TemperedDistribution.delta (0 : ℝ))) (𝓕⁻ φ) =
      -(2 * (π : ℂ) * Complex.I) * ∫ w : ℝ, (𝓕⁻ φ) w := by
    change -(2 * (π : ℂ) * Complex.I) * (𝓕 (𝓕⁻ φ)) 0 = _
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp
  rw [hlhs, hrhs]

private lemma tendsto_principalValuePairing (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds (principalValuePairing φ)) := by
  have hre := Classical.choose_spec (cauchyPrincipalValue_exists (φ.postcompCLM Complex.reCLM))
  have him := Classical.choose_spec (cauchyPrincipalValue_exists (φ.postcompCLM Complex.imCLM))
  have hcomb : Tendsto (fun ε : ℝ =>
      Complex.ofReal (∫ x in {x : ℝ | ε ≤ |x|}, (φ.postcompCLM Complex.reCLM) x / x) +
      Complex.I * Complex.ofReal (∫ x in {x : ℝ | ε ≤ |x|}, (φ.postcompCLM Complex.imCLM) x / x))
      (nhdsWithin 0 (Ioi 0)) (nhds (principalValuePairing φ)) := by
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).const_mul Complex.I)
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hint : IntegrableOn (fun x : ℝ => φ x / (x : ℂ)) {x : ℝ | ε ≤ |x|} volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ => φ x / (x : ℂ))
        (volume.restrict {x : ℝ | ε ≤ |x|}) :=
      (φ.continuous.measurable.div Complex.continuous_ofReal.measurable).aestronglyMeasurable
    refine (φ.integrable.norm.const_mul ε⁻¹).integrableOn.mono' hmeas ?_
    filter_upwards [ae_restrict_mem (isClosed_le continuous_const continuous_abs).measurableSet]
      with x hx
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hx) (norm_nonneg _)
  have hre_int : (∫ x in {x : ℝ | ε ≤ |x|}, (φ.postcompCLM Complex.reCLM) x / x) =
      (∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
    refine setIntegral_congr_fun (isClosed_le continuous_const continuous_abs).measurableSet ?_
    intro x _
    simp [Complex.div_ofReal_re]
  have him_int : (∫ x in {x : ℝ | ε ≤ |x|}, (φ.postcompCLM Complex.imCLM) x / x) =
      (∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)).im := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
    refine setIntegral_congr_fun (isClosed_le continuous_const continuous_abs).measurableSet ?_
    intro x _
    simp [Complex.div_ofReal_im]
  rw [hre_int, him_int, mul_comm Complex.I, Complex.re_add_im]

private lemma average_uPlus_uMinus_eq_pv (φ : SchwartzMap ℝ ℂ) :
    ((1 / 2 : ℂ) • (uPlus + uMinus)) φ = principalValuePairing φ := by
  have h1 : Tendsto (fun ε : ℝ => (1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ))
      (nhdsWithin 0 (Ioi 0)) (nhds (((1 / 2 : ℂ) • (uPlus + uMinus)) φ)) := by
    exact ((tendsto_uPlus φ).add (tendsto_uMinus φ)).const_mul (1 / 2 : ℂ)
  have h2 : Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds (principalValuePairing φ)) :=
    tendsto_principalValuePairing φ
  suffices hdiff : Tendsto (fun ε : ℝ =>
      (1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ) -
        ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) by
    have hsub := h1.sub h2
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub hdiff)
  -- Global Lipschitz bound ‖φ x - φ 0‖ ≤ M * |x| from Schwartz derivative bound
  obtain ⟨M, hM_nonneg, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖φ x - φ 0‖ ≤ M * |x| := by
    obtain ⟨C, hC⟩ := φ.decay' 0 1
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    have hbound : ∀ t ∈ convexHull ℝ ({0, x} : Set ℝ), ‖deriv φ t‖ ≤ max C 0 := fun t _ => by
      have h1 := hC t
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv] at h1
      exact h1.trans (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ)
      (s := convexHull ℝ ({0, x} : Set ℝ)) (x := 0) (y := x)
      (fun t _ => φ.differentiableAt) hbound (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    simpa [Real.norm_eq_abs, sub_zero] using hmv
  -- Bound the difference by (2 + π) * M * ε for every ε > 0
  have hbound_eps : ∀ ε : ℝ, 0 < ε →
      ‖(1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ) -
        ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)‖ ≤ (2 + π) * M * ε := by
    intro ε hε
    have hcont_ker : Continuous (fun x : ℝ => x / (x ^ 2 + ε ^ 2)) :=
      continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun x => by positivity)
    have hker_int : Integrable (fun x : ℝ =>
        ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) volume := by
      have hmeas : AEStronglyMeasurable (fun x : ℝ =>
          ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) volume :=
        ((Complex.continuous_ofReal.comp hcont_ker).mul φ.continuous).aestronglyMeasurable
      refine (φ.integrable.norm.const_mul (1 / (2 * ε))).mono' hmeas (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hden : 0 < x ^ 2 + ε ^ 2 := by positivity
      have h2 : |x| / (x ^ 2 + ε ^ 2) ≤ 1 / (2 * ε) := by
        rw [div_le_div_iff₀ hden (by positivity), one_mul]
        nlinarith [sq_nonneg (|x| - ε), sq_abs x]
      rw [abs_div, abs_of_pos hden]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hplus_int : Integrable (fun x : ℝ =>
        (((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) * φ x) volume := by
      have hcont : Continuous fun x : ℝ => (((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) * φ x := by
        refine (Continuous.inv₀ (by fun_prop) fun x => ?_).mul φ.continuous
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        linarith
      refine (φ.integrable.norm.const_mul ε⁻¹).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_inv]
      have hge : ε ≤ ‖(x : ℂ) + (ε : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) + (ε : ℂ) * Complex.I)
        simpa [abs_of_pos hε] using this
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hge) (norm_nonneg _)
    have hminus_int : Integrable (fun x : ℝ =>
        (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) * φ x) volume := by
      have hcont : Continuous fun x : ℝ => (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) * φ x := by
        refine (Continuous.inv₀ (by fun_prop) fun x => ?_).mul φ.continuous
        intro h0
        have him := congrArg Complex.im h0
        simp at him
        linarith
      refine (φ.integrable.norm.const_mul ε⁻¹).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, norm_inv]
      have hge : ε ≤ ‖(x : ℂ) - (ε : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) - (ε : ℂ) * Complex.I)
        simpa [abs_of_pos hε] using this
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hge) (norm_nonneg _)
    have havg : (1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ) =
        ∫ x : ℝ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x := by
      rw [uPlusEps, uMinusEps, ← integral_add hplus_int hminus_int, ← integral_const_mul]
      congr 1
      ext x
      have hp : (x : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hm : (x : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
      have hd : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show x ^ 2 + ε ^ 2 ≠ 0 by positivity)
      have halg : (1 / 2 : ℂ) * (((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹ +
          ((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) = ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) := by
        push_cast
        field_simp [hp, hm, hd]
        linear_combination 2 * (x : ℂ) * (ε : ℂ) ^ 2 * Complex.I_sq
      linear_combination (φ x) * halg
    rw [havg]
    let S : Set ℝ := {x : ℝ | ε ≤ |x|}
    have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
    have hsplit : (∫ x : ℝ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) =
        (∫ x in S, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) +
        (∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) :=
      (integral_add_compl hS hker_int).symm
    have hpv_int : IntegrableOn (fun x : ℝ => φ x / (x : ℂ)) S volume := by
      have hmeas : AEStronglyMeasurable (fun x : ℝ => φ x / (x : ℂ)) (volume.restrict S) :=
        (φ.continuous.measurable.div Complex.continuous_ofReal.measurable).aestronglyMeasurable
      refine (φ.integrable.norm.const_mul ε⁻¹).integrableOn.mono' hmeas ?_
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hx) (norm_nonneg _)
    -- Rewrite the difference as (outer integral) + (inner integral)
    have houter_eq : (∫ x in S, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) -
        (∫ x in S, φ x / (x : ℂ)) =
        ∫ x in S, ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0) := by
      rw [← integral_sub hker_int.integrableOn hpv_int]
      have hodd_int : IntegrableOn
          (fun x : ℝ => ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0) S volume := by
        have hdom : IntegrableOn (fun x : ℝ => (ε / (x ^ 2 + ε ^ 2)) * ‖φ 0‖) S volume := by
          have h1 : Integrable (fun x : ℝ => (ε ^ 2 + x ^ 2)⁻¹) volume := by
            have := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hε.ne')
            have hconst := this.const_mul (ε ^ 2)⁻¹
            refine hconst.congr (ae_of_all _ fun x => ?_)
            have hne : ε ^ 2 ≠ 0 := by positivity
            field_simp [hne]
          have h2 : Integrable (fun x : ℝ => (ε / (x ^ 2 + ε ^ 2)) * ‖φ 0‖) volume := by
            refine (h1.const_mul (ε * ‖φ 0‖)).congr (ae_of_all _ fun x => ?_)
            ring
          exact h2.integrableOn
        have hmeas_odd : Measurable (fun x : ℝ => -(ε ^ 2 / (x * (x ^ 2 + ε ^ 2)))) :=
          (measurable_const.div (measurable_id.mul
            ((measurable_id.pow_const 2).add measurable_const))).neg
        have hmeas : AEStronglyMeasurable
            (fun x : ℝ => ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0)
            (volume.restrict S) :=
          ((Complex.continuous_ofReal.measurable.comp hmeas_odd).mul
            measurable_const).aestronglyMeasurable
        refine hdom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem hS] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
          abs_of_pos (show 0 < ε ^ 2 by positivity),
          abs_of_pos (show 0 < x ^ 2 + ε ^ 2 by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hx' : ε ≤ |x| := hx
        have hx_pos : 0 < |x| := hε.trans_le hx'
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : 0 < x ^ 2 + ε ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hx' (mul_nonneg hε.le hsq.le)]
      have hodd_zero : (∫ x in S, ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0) = 0 := by
        rw [← integral_indicator hS]
        have hneg : (∫ x : ℝ, S.indicator
            (fun x : ℝ => ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0) x) =
            -(∫ x : ℝ, S.indicator
              (fun x : ℝ => ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0) x) := by
          have hcomp := Measure.integral_comp_mul_left
            (S.indicator fun x : ℝ => ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0) (-1 : ℝ)
          simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
          conv_lhs => rw [← hcomp]
          rw [← integral_neg]
          congr 1; ext x
          by_cases hx : x ∈ S
          · have hnx : -x ∈ S := by simpa [S] using hx
            simp only [indicator_of_mem hnx, indicator_of_mem hx, neg_sq, neg_mul, div_neg,
              neg_neg]
            push_cast; ring
          · have hnx : -x ∉ S := by simpa [S] using hx
            simp [indicator_of_notMem hnx, indicator_of_notMem hx]
        linear_combination (1 / 2 : ℂ) * hneg
      have hsub_pt : ∀ x ∈ S,
          ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x - φ x / (x : ℂ) =
            ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0) +
            ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * φ 0 := fun x hx => by
        have hx0 : (x : ℂ) ≠ 0 := by
          exact_mod_cast (show x ≠ 0 from fun h => by simp [S, h] at hx; linarith)
        have hd : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
          exact_mod_cast (show x ^ 2 + ε ^ 2 ≠ 0 by positivity)
        push_cast
        field_simp [hx0, hd]
        ring
      have htot_int : IntegrableOn
          (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x - φ x / (x : ℂ)) S volume :=
        hker_int.integrableOn.sub hpv_int
      have hpart_int : IntegrableOn
          (fun x : ℝ => ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0)) S volume := by
        refine (htot_int.sub hodd_int).congr_fun (fun x hx => ?_) hS
        dsimp only [Pi.sub_apply]
        rw [hsub_pt x hx, add_sub_cancel_right]
      rw [setIntegral_congr_fun hS hsub_pt, integral_add hpart_int hodd_int, hodd_zero, add_zero]
    have hinner_eq : (∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) =
        ∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0) := by
      have hSc_sub : Sᶜ ⊆ Icc (-ε) ε := fun x hx => by
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_le] at hx
        exact abs_le.mp hx.le
      have hodd_int : IntegrableOn
          (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) Sᶜ volume := by
        have hcont : Continuous (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) :=
          (Complex.continuous_ofReal.comp hcont_ker).mul continuous_const
        exact (hcont.integrableOn_Icc (a := -ε) (b := ε)).mono_set hSc_sub
      have hodd_zero : (∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) = 0 := by
        rw [← integral_indicator hS.compl]
        have hneg : (∫ x : ℝ, Sᶜ.indicator
            (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) x) =
            -(∫ x : ℝ, Sᶜ.indicator
              (fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) x) := by
          have hcomp := Measure.integral_comp_mul_left
            (Sᶜ.indicator fun x : ℝ => ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) (-1 : ℝ)
          simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
          conv_lhs => rw [← hcomp]
          rw [← integral_neg]
          congr 1; ext x
          by_cases hx : x ∈ Sᶜ
          · have hnx : -x ∈ Sᶜ := by simpa [S] using hx
            simp only [indicator_of_mem hnx, indicator_of_mem hx]
            push_cast; ring
          · have hnx : -x ∉ Sᶜ := by simpa [S] using hx
            simp [indicator_of_notMem hnx, indicator_of_notMem hx]
        linear_combination (1 / 2 : ℂ) * hneg
      have hsub : (∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0)) =
          (∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) -
          (∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ 0) := by
        rw [← integral_sub hker_int.integrableOn hodd_int]
        congr 1; ext x; ring
      rw [hsub, hodd_zero, sub_zero]
    -- Bound outer integral by π * M * ε
    have houter_bound : ‖∫ x in S, ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        (φ x - φ 0)‖ ≤ π * M * ε := by
      have hdom : Integrable (fun x : ℝ => M * ε ^ 2 / (x ^ 2 + ε ^ 2)) volume := by
        have h1 := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hε.ne')
        refine (h1.const_mul M).congr (ae_of_all _ fun x => ?_)
        have hne : ε ≠ 0 := hε.ne'
        field_simp [hne]; ring
      have hdom_val : (∫ x : ℝ, M * ε ^ 2 / (x ^ 2 + ε ^ 2)) = π * M * ε := by
        have h1 : (fun x : ℝ => M * ε ^ 2 / (x ^ 2 + ε ^ 2)) =
            fun x : ℝ => M * (1 + (ε⁻¹ * x) ^ 2)⁻¹ := by
          ext x
          have hne : ε ≠ 0 := hε.ne'
          field_simp [hne]; ring
        rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun u => (1 + u ^ 2)⁻¹),
          integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hε, smul_eq_mul]
        ring
      calc ‖∫ x in S, ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0)‖
          ≤ ∫ x in S, ‖((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in S, M * ε ^ 2 / (x ^ 2 + ε ^ 2) := by
            refine setIntegral_mono_on ?_ hdom.integrableOn hS fun x hx => ?_
            · refine hdom.integrableOn.mono' ?_ ?_
              · have hmeas_odd : Measurable (fun x : ℝ => -(ε ^ 2 / (x * (x ^ 2 + ε ^ 2)))) :=
                  (measurable_const.div (measurable_id.mul
                    ((measurable_id.pow_const 2).add measurable_const))).neg
                exact (((Complex.continuous_ofReal.measurable.comp hmeas_odd).mul
                  (φ.continuous.sub continuous_const).measurable).norm).aestronglyMeasurable
              · filter_upwards [ae_restrict_mem hS] with y hy
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
                  abs_of_pos (show 0 < ε ^ 2 by positivity),
                  abs_of_pos (show 0 < y ^ 2 + ε ^ 2 by positivity)]
                have hy_pos : 0 < |y| := hε.trans_le hy
                calc ε ^ 2 / (|y| * (y ^ 2 + ε ^ 2)) * ‖φ y - φ 0‖
                    ≤ ε ^ 2 / (|y| * (y ^ 2 + ε ^ 2)) * (M * |y|) :=
                      mul_le_mul_of_nonneg_left (hM y) (by positivity)
                  _ = M * ε ^ 2 / (y ^ 2 + ε ^ 2) := by
                      have hne : |y| ≠ 0 := hy_pos.ne'
                      field_simp [hne]
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
                abs_of_pos (show 0 < ε ^ 2 by positivity),
                abs_of_pos (show 0 < x ^ 2 + ε ^ 2 by positivity)]
              have hx_pos : 0 < |x| := hε.trans_le hx
              calc ε ^ 2 / (|x| * (x ^ 2 + ε ^ 2)) * ‖φ x - φ 0‖
                  ≤ ε ^ 2 / (|x| * (x ^ 2 + ε ^ 2)) * (M * |x|) :=
                    mul_le_mul_of_nonneg_left (hM x) (by positivity)
                _ = M * ε ^ 2 / (x ^ 2 + ε ^ 2) := by
                    have hne : |x| ≠ 0 := hx_pos.ne'
                    field_simp [hne]
        _ ≤ ∫ x : ℝ, M * ε ^ 2 / (x ^ 2 + ε ^ 2) :=
            setIntegral_le_integral hdom (ae_of_all _ fun x => by positivity)
        _ = π * M * ε := hdom_val
    -- Bound inner integral by 2 * M * ε
    have hinner_bound : ‖∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0)‖ ≤
        2 * M * ε := by
      have hSc_eq : Sᶜ = Ioo (-ε) ε := by
        ext x; simp [S, abs_lt]
      rw [hSc_eq]
      have hpt : ∀ x ∈ Ioo (-ε) ε,
          ‖((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0)‖ ≤ M := fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (show 0 < x ^ 2 + ε ^ 2 by positivity)]
        calc |x| / (x ^ 2 + ε ^ 2) * ‖φ x - φ 0‖
            ≤ |x| / (x ^ 2 + ε ^ 2) * (M * |x|) :=
              mul_le_mul_of_nonneg_left (hM x) (by positivity)
          _ = M * (x ^ 2 / (x ^ 2 + ε ^ 2)) := by
              have hsq : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
              calc |x| / (x ^ 2 + ε ^ 2) * (M * |x|)
                  = M * (|x| * |x| / (x ^ 2 + ε ^ 2)) := by ring
                _ = M * (x ^ 2 / (x ^ 2 + ε ^ 2)) := by rw [hsq]
          _ ≤ M * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hM_nonneg
              rw [div_le_one (by positivity)]
              linarith [sq_nonneg ε]
          _ = M := mul_one M
      have hvol : volume.real (Ioo (-ε) ε) = 2 * ε := by
        rw [Real.volume_real_Ioo_of_le (by linarith)]
        ring
      calc ‖∫ x in Ioo (-ε) ε, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0)‖
          ≤ M * volume.real (Ioo (-ε) ε) :=
            norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Ioo]) hpt
        _ = 2 * M * ε := by rw [hvol]; ring
    rw [hsplit]
    have hrearr :
        ((∫ x in S, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) +
          ∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) -
          ∫ x in S, φ x / (x : ℂ) =
        ((∫ x in S, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x) -
          ∫ x in S, φ x / (x : ℂ)) +
        ∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * φ x := by ring
    rw [hrearr, houter_eq, hinner_eq]
    calc ‖(∫ x in S, ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0)) +
          ∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0)‖
        ≤ ‖∫ x in S, ((-(ε ^ 2 / (x * (x ^ 2 + ε ^ 2))) : ℝ) : ℂ) * (φ x - φ 0)‖ +
          ‖∫ x in Sᶜ, ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * (φ x - φ 0)‖ := norm_add_le _ _
      _ ≤ π * M * ε + 2 * M * ε := add_le_add houter_bound hinner_bound
      _ = (2 + π) * M * ε := by ring
  refine squeeze_zero_norm' ?_ (by
    have hcont : Continuous (fun ε : ℝ => (2 + π) * M * ε) := continuous_const.mul continuous_id
    simpa using (hcont.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound_eps ε hε

private lemma dsupport_fourier_uPlus :
    Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uPlus) φ) = Ici (0 : ℝ) := by
  apply subset_antisymm
  · intro x hx
    by_contra hx0
    have hx_neg : x < 0 := not_le.mp hx0
    have hvan : Distribution.IsVanishingOn (fun φ : SchwartzMap ℝ ℂ => (𝓕 uPlus) φ) (Iio 0) := by
      intro φ hφ
      dsimp only
      rw [fourier_uPlus_apply]
      have hzero : ∫ w in Ioi (0 : ℝ), φ w = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
        by_contra hne
        have hw_mem : w ∈ tsupport φ := subset_tsupport φ hne
        have : w < 0 := hφ hw_mem
        linarith [mem_Ioi.mp hw]
      rw [hzero, mul_zero]
    exact (hvan.disjoint_dsupport isOpen_Iio).notMem_of_mem_left (mem_Iio.mpr hx_neg) hx
  · rw [← closure_Ioi (a := (0 : ℝ))]
    refine closure_minimal ?_ Distribution.isClosed_dsupport
    intro x hx
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    intro s hxs hs
    have hopen : IsOpen (s ∩ Ioi (0 : ℝ)) := hs.inter isOpen_Ioi
    obtain ⟨u, hu_supp, hu_comp, hu_cd, hu_nonneg, hu_one⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hopen.mem_nhds ⟨hxs, hx⟩)
    let φ : SchwartzMap ℝ ℂ :=
      (hu_comp.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_cd)
    have hφ_supp : tsupport φ ⊆ s :=
      (tsupport_comp_subset (g := Complex.ofRealCLM) rfl u).trans
        (hu_supp.trans inter_subset_left)
    refine ⟨φ, hφ_supp, ?_⟩
    rw [fourier_uPlus_apply]
    have hfac : -(2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    refine mul_ne_zero hfac ?_
    have hint_real : (∫ w in Ioi (0 : ℝ), φ w) = Complex.ofReal (∫ w in Ioi (0 : ℝ), u w) := by
      change (∫ w in Ioi (0 : ℝ), Complex.ofRealCLM (u w)) =
        Complex.ofRealCLM (∫ w in Ioi (0 : ℝ), u w)
      exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (hu_cd.continuous.integrable_of_hasCompactSupport hu_comp).integrableOn
    rw [hint_real]
    have hpos : 0 < ∫ w in Ioi (0 : ℝ), u w := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => (hu_nonneg ⟨y, rfl⟩).1)
        (hu_cd.continuous.integrable_of_hasCompactSupport hu_comp).integrableOn]
      have hopen_supp : IsOpen (Function.support u ∩ Ioi (0 : ℝ)) :=
        (isOpen_ne_fun hu_cd.continuous continuous_const).inter isOpen_Ioi
      have hne_supp : (Function.support u ∩ Ioi (0 : ℝ)).Nonempty :=
        ⟨x, by simp [Function.mem_support, hu_one], hx⟩
      rw [Measure.restrict_apply' measurableSet_Ioi]
      exact hopen_supp.measure_pos volume hne_supp
    exact_mod_cast hpos.ne'

private lemma dsupport_fourier_uMinus :
    Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uMinus) φ) = Iic (0 : ℝ) := by
  apply subset_antisymm
  · intro x hx
    by_contra hx0
    have hx_pos : 0 < x := not_le.mp hx0
    have hvan : Distribution.IsVanishingOn (fun φ : SchwartzMap ℝ ℂ => (𝓕 uMinus) φ) (Ioi 0) := by
      intro φ hφ
      dsimp only
      rw [fourier_uMinus_apply]
      have hzero : ∫ w in Iio (0 : ℝ), φ w = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
        by_contra hne
        have hw_mem : w ∈ tsupport φ := subset_tsupport φ hne
        have : 0 < w := hφ hw_mem
        linarith [mem_Iio.mp hw]
      rw [hzero, mul_zero]
    exact (hvan.disjoint_dsupport isOpen_Ioi).notMem_of_mem_left (mem_Ioi.mpr hx_pos) hx
  · rw [← closure_Iio (a := (0 : ℝ))]
    refine closure_minimal ?_ Distribution.isClosed_dsupport
    intro x hx
    rw [Distribution.mem_dsupport_iff_forall_exists_ne]
    intro s hxs hs
    have hopen : IsOpen (s ∩ Iio (0 : ℝ)) := hs.inter isOpen_Iio
    obtain ⟨u, hu_supp, hu_comp, hu_cd, hu_nonneg, hu_one⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hopen.mem_nhds ⟨hxs, hx⟩)
    let φ : SchwartzMap ℝ ℂ :=
      (hu_comp.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_cd)
    have hφ_supp : tsupport φ ⊆ s :=
      (tsupport_comp_subset (g := Complex.ofRealCLM) rfl u).trans
        (hu_supp.trans inter_subset_left)
    refine ⟨φ, hφ_supp, ?_⟩
    rw [fourier_uMinus_apply]
    have hfac : (2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    refine mul_ne_zero hfac ?_
    have hint_real : (∫ w in Iio (0 : ℝ), φ w) = Complex.ofReal (∫ w in Iio (0 : ℝ), u w) := by
      change (∫ w in Iio (0 : ℝ), Complex.ofRealCLM (u w)) =
        Complex.ofRealCLM (∫ w in Iio (0 : ℝ), u w)
      exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
        (hu_cd.continuous.integrable_of_hasCompactSupport hu_comp).integrableOn
    rw [hint_real]
    have hpos : 0 < ∫ w in Iio (0 : ℝ), u w := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => (hu_nonneg ⟨y, rfl⟩).1)
        (hu_cd.continuous.integrable_of_hasCompactSupport hu_comp).integrableOn]
      have hopen_supp : IsOpen (Function.support u ∩ Iio (0 : ℝ)) :=
        (isOpen_ne_fun hu_cd.continuous continuous_const).inter isOpen_Iio
      have hne_supp : (Function.support u ∩ Iio (0 : ℝ)).Nonempty :=
        ⟨x, by simp [Function.mem_support, hu_one], hx⟩
      rw [Measure.restrict_apply' measurableSet_Iio]
      exact hopen_supp.measure_pos volume hne_supp
    exact_mod_cast hpos.ne'

private lemma integral_sign_eq_Ioi_sub_Iio (ψ : SchwartzMap ℝ ℂ) :
    (∫ w : ℝ, (Real.sign w : ℂ) * ψ w) =
      (∫ w in Ioi (0 : ℝ), ψ w) - (∫ w in Iio (0 : ℝ), ψ w) := by
  have hint : Integrable (fun w : ℝ => (Real.sign w : ℂ) * ψ w) volume := by
    have hmeas : AEStronglyMeasurable (fun w : ℝ => (Real.sign w : ℂ) * ψ w) volume := by
      have hs : Measurable Real.sign := by
        have : Real.sign = (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) +
            (Iio (0 : ℝ)).indicator (fun _ => (-1 : ℝ)) := by
          ext w
          rcases lt_trichotomy w 0 with hw | rfl | hw
          · simp [Real.sign_of_neg hw, not_lt.mpr hw.le, hw]
          · simp [Real.sign_zero]
          · simp [Real.sign_of_pos hw, not_lt.mpr hw.le, hw]
        rw [this]
        exact (measurable_const.indicator measurableSet_Ioi).add
          (measurable_const.indicator measurableSet_Iio)
      exact ((Complex.continuous_ofReal.measurable.comp hs).mul
        ψ.continuous.measurable).aestronglyMeasurable
    refine ψ.integrable.norm.mono' hmeas (ae_of_all _ fun w => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : |Real.sign w| ≤ 1 := by
      rcases lt_trichotomy w 0 with hw | rfl | hw
      · simp [Real.sign_of_neg hw]
      · simp [Real.sign_zero]
      · simp [Real.sign_of_pos hw]
    exact mul_le_of_le_one_left (norm_nonneg _) hle
  have hunion : Iio (0 : ℝ) ∪ Ioi (0 : ℝ) = ({0} : Set ℝ)ᶜ := by
    ext x; simp
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr (le_of_lt h1) h2
  have h1 : (∫ w : ℝ, (Real.sign w : ℂ) * ψ w) =
      ∫ w in ({0} : Set ℝ)ᶜ, (Real.sign w : ℂ) * ψ w := by
    symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := (0 : ℝ)))
    simp only [mem_ofPred_eq, not_imp, mem_compl_iff, not_not] at hx
    exact hx.1
  rw [h1, ← hunion, setIntegral_union hdisj measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have hpos : (∫ w in Ioi (0 : ℝ), (Real.sign w : ℂ) * ψ w) = ∫ w in Ioi (0 : ℝ), ψ w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    simp [Real.sign_of_pos (mem_Ioi.mp hw)]
  have hneg : (∫ w in Iio (0 : ℝ), (Real.sign w : ℂ) * ψ w) = -(∫ w in Iio (0 : ℝ), ψ w) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iio fun w hw => ?_
    simp [Real.sign_of_neg (mem_Iio.mp hw)]
  rw [hpos, hneg]
  ring

end Helpers

/-- **Sokhotski–Plemelj identity and one-sided Fourier transforms.** The boundary distributions
`uPlus = (x + i0)⁻¹` and `uMinus = (x - i0)⁻¹` act on complex-valued Schwartz functions by
`pv(1/x) ∓ iπδ₀`, where the principal value is the limit of symmetric truncations. Their jump
is `-2πiδ₀`. For positive `ε`, the Fourier transforms of the regularized kernels are the
positive and negative half-line densities `-2πi exp(-2πεw)` and `2πi exp(2πεw)`, respectively.
The boundary transforms are `-2πi H(w)` and `2πi H(-w)`, with exact distributional supports
`[0, ∞)` and `(-∞, 0]`, and the principal-value transform is `-iπ sign(w)`.

Here `H = 1_(0,∞)`. Half-line densities are specified by their Lebesgue pairings against every
Schwartz test, so their value at zero does not affect the distributions. Mathlib's Fourier
transform uses `exp(-2πixw)`, related to the source's `exp(-ixξ)` by `ξ = 2πw`; hence the damping
contains `2π`. The distribution pairing is bilinear, with `𝓕 u ψ = u (𝓕 ψ)` and no conjugation.

Source: Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution
Theory and Fourier Analysis*, 2nd ed., Springer, 2003, Theorem 3.1.11 and Example 7.1.17,
https://doi.org/10.1007/978-3-642-61497-2. -/
public theorem sokhotskiPlemelj_and_fourier :
    ∃ pv : TemperedDistribution ℝ ℂ,
      (∀ φ : SchwartzMap ℝ ℂ,
        pv φ = principalValuePairing φ ∧
        Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds (pv φ)) ∧
        Tendsto (fun ε : ℝ => uPlusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uPlus φ)) ∧
        Tendsto (fun ε : ℝ => uMinusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uMinus φ))) ∧
      uPlus = pv - ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uMinus = pv + ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uPlus - uMinus = (-(2 * (π : ℂ) * Complex.I)) •
        TemperedDistribution.delta (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uPlus) ψ = -(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), ψ w)) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uMinus) ψ = (2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), ψ w)) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uPlus) φ) = Ici (0 : ℝ) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uMinus) φ) = Iic (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 pv) ψ = -((π : ℂ) * Complex.I) *
          (∫ w : ℝ, (Real.sign w : ℂ) * ψ w)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ uPlusε uMinusε : TemperedDistribution ℝ ℂ,
          (∀ φ : SchwartzMap ℝ ℂ, uPlusε φ = uPlusEps ε φ) ∧
          (∀ φ : SchwartzMap ℝ ℂ, uMinusε φ = uMinusEps ε φ) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uPlusε) ψ = -(2 * (π : ℂ) * Complex.I) *
              (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * w) : ℂ) * ψ w)) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uMinusε) ψ = (2 * (π : ℂ) * Complex.I) *
              (∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w))) := by
  let pv : TemperedDistribution ℝ ℂ := (1 / 2 : ℂ) • (uPlus + uMinus)
  refine ⟨pv, ?_, ?_, ?_, uPlus_sub_uMinus, fourier_uPlus_apply, fourier_uMinus_apply,
    dsupport_fourier_uPlus, dsupport_fourier_uMinus, ?_, ?_⟩
  · intro φ
    have hpv : pv φ = principalValuePairing φ := average_uPlus_uMinus_eq_pv φ
    refine ⟨hpv, ?_, tendsto_uPlus φ, tendsto_uMinus φ⟩
    rw [hpv]
    exact tendsto_principalValuePairing φ
  · ext φ
    have hj := congrArg (fun u : TemperedDistribution ℝ ℂ => u φ) uPlus_sub_uMinus
    change uPlus φ - uMinus φ = -(2 * (π : ℂ) * Complex.I) * TemperedDistribution.delta (0 : ℝ) φ
      at hj
    change uPlus φ = (1 / 2 : ℂ) * (uPlus φ + uMinus φ) -
      ((π : ℂ) * Complex.I) * TemperedDistribution.delta (0 : ℝ) φ
    linear_combination (1 / 2 : ℂ) * hj
  · ext φ
    have hj := congrArg (fun u : TemperedDistribution ℝ ℂ => u φ) uPlus_sub_uMinus
    change uPlus φ - uMinus φ = -(2 * (π : ℂ) * Complex.I) * TemperedDistribution.delta (0 : ℝ) φ
      at hj
    change uMinus φ = (1 / 2 : ℂ) * (uPlus φ + uMinus φ) +
      ((π : ℂ) * Complex.I) * TemperedDistribution.delta (0 : ℝ) φ
    linear_combination -(1 / 2 : ℂ) * hj
  · intro ψ
    change (1 / 2 : ℂ) * ((𝓕 uPlus) ψ + (𝓕 uMinus) ψ) = _
    rw [fourier_uPlus_apply, fourier_uMinus_apply, integral_sign_eq_Ioi_sub_Iio]
    ring
  · intro ε hε
    refine ⟨-spFactor • 𝓕⁻ (spHalfLine hε.le), spFactor • 𝓕 (spHalfLine hε.le), ?_, ?_, ?_, ?_⟩
    · intro φ
      change -spFactor * spHalfLine hε.le (𝓕⁻ φ) = _
      rw [spHalfLine_apply, sp_plus_pairing hε]
    · intro φ
      change spFactor * spHalfLine hε.le (𝓕 φ) = _
      rw [spHalfLine_apply, sp_minus_pairing hε]
    · intro ψ
      change -spFactor * spHalfLine hε.le (𝓕⁻ (𝓕 ψ)) = _
      rw [spHalfLine_apply, sp_plus_pairing hε (𝓕 ψ), uPlusEps_fourier_eq hε ψ]
    · intro ψ
      change spFactor * spHalfLine hε.le (𝓕 (𝓕 ψ)) = _
      rw [spHalfLine_apply, sp_minus_pairing hε (𝓕 ψ), uMinusEps_fourier_eq hε ψ]

end

end MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted
