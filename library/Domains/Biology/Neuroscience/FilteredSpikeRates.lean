/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.SynapticKernel
public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
**Window averages of filtered spikes.** For decay times $L>S>0$, the two-exponential
synaptic kernel has unit mass. For a Poisson spike train of intensity $\phi(u)\,du$ on $[a,b]$,
cutting the filtered train off at $b$ loses the tail $T(b-u)$ of the response to a spike at $u$:
$\bar\phi-\mathbb E[\bar s]=(b-a)^{-1}\int_a^b\phi(u)T(b-u)\,du$.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). We derive the expectation from the finite-intensity Poisson law.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.FilteredSpikeRates

open MeasureTheory Set Real Filter
open WantedExt.Biology.SynapticKernel (biexpKernel synaptic_biexponential_alpha)
open MathlibExt.Probability.PoissonPointProcess (poissonPointProcess)
open scoped Topology ENNReal

/-- **Causal synaptic kernel.** The kernel is
$\kappa(w)=(e^{-w/L}-e^{-w/S})/(L-S)$ for $w\ge0$, and zero for $w<0$.
Replacing $w$ by $\max(w,0)$ in both exponentials implements the cutoff continuously.

Source: [J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with
segregated dendrites* (Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
noncomputable def kernel (L S w : ℝ) : ℝ :=
  biexpKernel 1 S L (max w 0)

private lemma kernel_formula (L S w : ℝ) : kernel L S w =
    (exp (-max w 0 / L) - exp (-max w 0 / S)) / (L - S) := by
  simp [kernel, biexpKernel, div_eq_mul_inv, mul_comm]

/-- **Unobserved kernel mass.** After a lag $w\ge0$, the remaining fraction is
$T(w)=(Le^{-w/L}-Se^{-w/S})/(L-S)$, derived here for the two-exponential kernel.

Source: [J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with
segregated dendrites* (Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
noncomputable def tailMass (L S w : ℝ) : ℝ :=
  (L * exp (-w / L) - S * exp (-w / S)) / (L - S)

private lemma ordered_exp {L S w : ℝ} (hS : 0 < S) (hL : S < L) (hw : 0 ≤ w) :
    exp (-w / S) ≤ exp (-w / L) := by
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ hS (hS.trans hL)]
  exact mul_le_mul_of_nonpos_left hL.le (neg_nonpos.mpr hw)

/-- **Positivity of the kernel.** If $L>S>0$, then $\kappa(w)\ge0$ at every real lag.

Source: [J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with
segregated dendrites* (Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem kernel_nonneg {L S : ℝ} (hS : 0 < S) (hL : S < L) (w : ℝ) : 0 ≤ kernel L S w := by
  obtain ⟨_, _, _, _, hzero, _, hpos, _⟩ :=
    synaptic_biexponential_alpha.1 S L 1 hS (hS.trans hL) zero_lt_one hL.ne
  rcases le_or_gt w 0 with hw | hw
  · simp [kernel, max_eq_right hw, hzero]
  · simpa [kernel, max_eq_left hw.le] using (hpos w hw).le

private lemma kernel_cont (L S : ℝ) : Continuous (kernel L S) := by
  unfold kernel biexpKernel
  fun_prop

private lemma tail_cont (L S : ℝ) : Continuous (tailMass L S) := by
  unfold tailMass
  fun_prop

private lemma tail_pos {L S w : ℝ} (hS : 0 < S) (hL : S < L) (hw : 0 ≤ w) :
    0 < tailMass L S w := by
  apply div_pos (sub_pos.mpr ?_) (sub_pos.mpr hL)
  exact (mul_lt_mul_of_pos_right hL (exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left (ordered_exp hS hL hw) (hS.trans hL).le)

private lemma decay_integral {τ : ℝ} (hτ : 0 < τ) (w : ℝ) :
    (∫ x in 0..w, exp (-x / τ)) = τ * (1 - exp (-w / τ)) := by
  have heq (x : ℝ) : -x / τ = -τ⁻¹ * x := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr (inv_ne_zero hτ.ne')),
    integral_exp]
  simp [smul_eq_mul]
  ring

/-- **Unit synaptic mass.** For $L>S>0$, the causal kernel satisfies
$\int_0^\infty\kappa(w)\,dw=1$.

Source: [J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with
segregated dendrites* (Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem kernel_integral {L S : ℝ} (hS : 0 < S) (hL : S < L) :
    ∫ w in Ioi 0, kernel L S w = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hmass, _⟩ :=
    synaptic_biexponential_alpha.1 S L 1 hS (hS.trans hL) zero_lt_one hL.ne
  rw [← integral_Ici_eq_integral_Ioi]
  exact (setIntegral_congr_fun measurableSet_Ici fun w hw ↦
    congrArg (biexpKernel 1 S L) (max_eq_left hw)).trans hmass

/-- **Mass captured by a finite window.** For $L>S>0$ and $w\ge0$,
$\int_0^w\kappa(s)\,ds=1-(Le^{-w/L}-Se^{-w/S})/(L-S)$.

Source: derived here for the kernel of [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
theorem kernel_integral_window {L S w : ℝ} (hS : 0 < S) (hL : S < L) (hw : 0 ≤ w) :
    (∫ x in 0..w, kernel L S x) = 1 - tailMass L S w := by
  calc
    _ = ∫ x in 0..w, (exp (-x / L) - exp (-x / S)) / (L - S) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hw]
      exact fun x hx ↦ by simp [kernel_formula, max_eq_left hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
        decay_integral (hS.trans hL), decay_integral hS, tailMass]
      · field_simp [sub_ne_zero.mpr hL.ne']
        ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) ..

/-- **Integrated tail mass.** For $L>S>0$, integrating $T$ from zero to $w$ gives
$[L^2(1-e^{-w/L})-S^2(1-e^{-w/S})]/(L-S)$.

Source: derived here for the kernel of [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
theorem tailMass_integral {L S : ℝ} (hS : 0 < S) (hL : S < L) (w : ℝ) :
    (∫ x in 0..w, tailMass L S x) =
      (L ^ 2 * (1 - exp (-w / L)) - S ^ 2 * (1 - exp (-w / S))) / (L - S) := by
  unfold tailMass
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    decay_integral (hS.trans hL), decay_integral hS]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) ..

private lemma tail_integral_le {L S w : ℝ} (hS : 0 < S) (hL : S < L) (hw : 0 ≤ w) :
    (∫ x in 0..w, tailMass L S x) ≤ L + S := by
  rw [tailMass_integral hS hL, div_le_iff₀ (sub_pos.mpr hL)]
  have hbound : S ^ 2 * exp (-w / S) ≤ L ^ 2 * exp (-w / L) :=
    mul_le_mul (sq_le_sq₀ hS.le (hS.trans hL).le |>.mpr hL.le) (ordered_exp hS hL hw)
      (exp_pos _).le (sq_nonneg _)
  linarith only [hbound]

/-- **Expected filtered rate.** With no spikes before $a$, Campbell's first-moment formula
specifies the expectation at time $t\ge a$ as $s(t)=\int_a^t\kappa(t-u)\phi(u)\,du$.
No probabilistic independence assumption is needed after this first moment is specified.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
noncomputable def filtered (L S a : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in a..t, kernel L S (t - u) * φ u

private lemma kernel_zero {L S w : ℝ} (hw : w ≤ 0) : kernel L S w = 0 := by
  simp [kernel_formula, max_eq_right hw]

private lemma zero_integral {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (E := ℝ) (μ := volume)]
  apply intervalIntegral.integral_congr
  rwa [uIcc_of_le hab]

private lemma kernel_upper {L S : ℝ} (hS : 0 < S) (hL : S < L) (w : ℝ) :
    kernel L S w ≤ 1 / (L - S) := by
  rw [kernel_formula]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hL.le)
  have he := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (le_max_right w 0)) (hS.trans hL).le)
  linarith [exp_pos (-max w 0 / S)]

private lemma rate_integ {φ : ℝ → ℝ} {M : ℝ} (hm : Measurable φ)
    (hv : ∀ u, φ u ∈ Icc 0 M) (a b : ℝ) : IntervalIntegrable φ volume a b := by
  rw [intervalIntegrable_iff, uIoc]
  apply Integrable.of_bound hm.aestronglyMeasurable M
  exact Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hv u).1] using
    (hv u).2

private lemma extend_filtered {L S a b t M : ℝ} {φ : ℝ → ℝ} (hm : Measurable φ)
    (hv : ∀ u, φ u ∈ Icc 0 M) (ht : t ≤ b) :
    filtered L S a φ t = ∫ u in a..b, kernel L S (t - u) * φ u := by
  have hi (c d : ℝ) : IntervalIntegrable (fun u ↦ kernel L S (t - u) * φ u) volume c d :=
    (rate_integ hm hv c d).continuousOn_mul
      ((kernel_cont L S).comp (continuous_const.sub continuous_id)).continuousOn
  have hz : (∫ u in t..b, kernel L S (t - u) * φ u) = 0 :=
    zero_integral ht fun u hu ↦ by rw [kernel_zero (sub_nonpos.mpr hu.1), zero_mul]
  simpa [filtered, hz] using intervalIntegral.integral_add_adjacent_intervals (hi a t) (hi t b)

private lemma shifted_kernel_integral {L S a b u : ℝ} (hS : 0 < S) (hL : S < L)
    (hu : u ∈ Icc a b) : (∫ t in a..b, kernel L S (t - u)) = 1 - tailMass L S (b - u) := by
  rw [intervalIntegral.integral_comp_sub_right]
  have hz : (∫ w in (a - u)..0, kernel L S w) = 0 :=
    zero_integral (sub_nonpos.mpr hu.1) fun w hw ↦ kernel_zero hw.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((kernel_cont L S).intervalIntegrable (a - u) 0)
    ((kernel_cont L S).intervalIntegrable 0 (b - u))
  rwa [hz, zero_add, kernel_integral_window hS hL (sub_nonneg.mpr hu.2), eq_comm] at hadd

private lemma filtered_integral {L S a b M : ℝ} {φ : ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hab : a ≤ b) (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    (∫ t in a..b, filtered L S a φ t) = ∫ u in a..b, (1 - tailMass L S (b - u)) * φ u := by
  have hi : Integrable (fun z : ℝ × ℝ ↦ kernel L S (z.1 - z.2) * φ z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    refine Integrable.of_bound ?_ (1 / (L - S) * M) ?_
    · exact (((kernel_cont L S).measurable.comp (measurable_fst.sub measurable_snd)).mul
        (hm.comp measurable_snd)).aestronglyMeasurable
    · refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg hS hL _) (hv _).1)]
      exact mul_le_mul (kernel_upper hS hL _) (hv _).2 (hv _).1 (by positivity)
  calc
    _ = ∫ t in a..b, ∫ u in a..b, kernel L S (t - u) * φ u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact fun t ht ↦ extend_filtered hm hv ht.2
    _ = ∫ u in a..b, ∫ t in a..b, kernel L S (t - u) * φ u := by
      simp only [intervalIntegral.integral_of_le hab]
      exact integral_integral_swap (f := fun t u ↦ kernel L S (t - u) * φ u) hi
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro u hu
      dsimp only
      rw [intervalIntegral.integral_mul_const, shifted_kernel_integral hS hL hu]

/-- **Exact boundary defect.** For $b>a$, $L>S>0$ and a measurable $0\le\phi\le M$, the
mean rate minus the expected filtered mean is exactly
$(b-a)^{-1}\int_a^b\phi(u)(Le^{-(b-u)/L}-Se^{-(b-u)/S})/(L-S)\,du$.
Only values on $[a,b]$ are used; a bounded measurable rate there can be extended by zero.

Source: derived here for the first moment attributed by the ATLAS roadmap to
[J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with segregated
dendrites* (Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem boundary_defect {L S a b M : ℝ} {φ : ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hab : a < b) (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    (⨍ u in a..b, φ u) - (⨍ t in a..b, filtered L S a φ t) =
      (∫ u in a..b, φ u * tailMass L S (b - u)) / (b - a) := by
  have hi := rate_integ hm hv a b
  have ht : Continuous (fun u ↦ 1 - tailMass L S (b - u)) :=
    continuous_const.sub ((tail_cont L S).comp (continuous_const.sub continuous_id))
  rw [interval_average_eq_div, interval_average_eq_div, filtered_integral hS hL hab.le hm hv,
    ← sub_div, ← intervalIntegral.integral_sub hi (hi.continuousOn_mul ht.continuousOn)]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  ring

/-- **Finite-window bound for filtered spikes.** For fixed decay times $L>S>0$, $b>a$ and
measurable $0\le\phi\le M$, the expected filtered mean never exceeds the mean rate, and
$0\le\langle\phi\rangle-\langle s\rangle\le M(L+S)/(b-a)$. No lower bound on window length
relative to either decay time is required.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified); the explicit constant is derived here. -/
theorem filtered_mean_bounds {L S a b M : ℝ} {φ : ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hab : a < b) (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    (⨍ t in a..b, filtered L S a φ t) ≤ (⨍ u in a..b, φ u) ∧
      (⨍ u in a..b, φ u) - (⨍ t in a..b, filtered L S a φ t) ≤ M * (L + S) / (b - a) := by
  rw [← sub_nonneg, boundary_defect hS hL hab hm hv]
  have hc : Continuous (fun u ↦ tailMass L S (b - u)) :=
    (tail_cont L S).comp (continuous_const.sub continuous_id)
  constructor
  · apply div_nonneg _ (sub_nonneg.mpr hab.le)
    exact intervalIntegral.integral_nonneg hab.le fun u hu ↦
      mul_nonneg (hv u).1 (tail_pos hS hL (sub_nonneg.mpr hu.2)).le
  · apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    calc
      _ ≤ ∫ u in a..b, M * tailMass L S (b - u) :=
        intervalIntegral.integral_mono_on hab.le ((rate_integ hm hv a b).mul_continuousOn
          hc.continuousOn) ((continuous_const.mul hc).intervalIntegrable ..) fun u hu ↦
            mul_le_mul_of_nonneg_right (hv u).2 (tail_pos hS hL (sub_nonneg.mpr hu.2)).le
      _ ≤ M * (L + S) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left, sub_self]
        exact mul_le_mul_of_nonneg_left (tail_integral_le hS hL (sub_nonneg.mpr hab.le))
          ((hv a).1.trans (hv a).2)

/-- **Vanishing boundary defect.** Along any family of windows with $b_i-a_i\to+\infty$,
even with changing measurable rates $0\le\phi_i\le M$, the mean rate minus the expected
filtered mean satisfies $\lim_{\Delta t\to\infty}(\bar\phi-\mathbb E[\bar s])=0$
for fixed $L>S>0$, a common bound $M$ and $\Delta t=b_i-a_i$.

Source: derived here for the asymptotic comparison attributed by the ATLAS roadmap to
[J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with segregated
dendrites* (Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem boundary_defect_tendsto {ι : Type*} {l : Filter ι} {L S M : ℝ}
    {a b : ι → ℝ} {φ : ι → ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hw : Tendsto (fun i ↦ b i - a i) l atTop) (hm : ∀ i, Measurable (φ i))
    (hv : ∀ i u, φ i u ∈ Icc 0 M) : Tendsto (fun i ↦ (⨍ u in a i..b i, φ i u) -
      (⨍ t in a i..b i, filtered L S (a i) (φ i) t)) l (𝓝 0) := by
  have hb := (hw.eventually (eventually_gt_atTop 0)).mono fun i hi ↦
    filtered_mean_bounds hS hL (sub_pos.mp hi) (hm i) (hv i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hw.const_div_atTop _)
    (hb.mono fun i hi ↦ sub_nonneg.mpr hi.1) (hb.mono fun i hi ↦ hi.2)

/-- **Intensity of the windowed spike train.** For a measurable rate $0\le\phi\le M$,
$\mu(B)=\int_{B\cap(a,b]}\phi(u)\,du$ defines a finite measure. The discarded left endpoint
has zero Lebesgue mass, so this is also the intensity on $[a,b]$.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
noncomputable def spikeIntensity (a b : ℝ) (φ : ℝ → ℝ) {M : ℝ} (hm : Measurable φ)
    (hv : ∀ u, φ u ∈ Icc 0 M) : FiniteMeasure ℝ :=
  ⟨(volume.restrict (Ioc a b)).withDensity (fun u ↦ ENNReal.ofReal (φ u)),
    isFiniteMeasure_withDensity (Integrable.lintegral_lt_top (Integrable.of_bound
      hm.aestronglyMeasurable M (Eventually.of_forall fun u ↦
        (abs_of_nonneg (hv u).1).trans_le (hv u).2))).ne⟩

/-- **Window response of one spike train.** For the counting measure $\eta$ of the spikes,
$\bar s(\eta)=(b-a)^{-1}\int_a^b\int\kappa(t-u)\,\eta(du)\,dt$ is the average of the
actual filtered train, before taking its expectation.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
noncomputable def spikeMean (L S a b : ℝ) (η : Measure ℝ) : ℝ :=
  ⨍ t in a..b, ∫ u, kernel L S (t - u) ∂η

private lemma intensity_response {a b t L S M : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b) (ht : t ≤ b)
    (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    (∫ u, kernel L S (t - u) ∂(spikeIntensity a b φ hm hv : Measure ℝ)) =
      filtered L S a φ t := by
  rw [extend_filtered hm hv ht, intervalIntegral.integral_of_le hab]
  change (∫ u, kernel L S (t - u) ∂(volume.restrict (Ioc a b)).withDensity
    (fun u ↦ ENNReal.ofReal (φ u))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by
    simp [ENNReal.toReal_ofReal (hv u).1, mul_comm])

private lemma kernel_abs_bound {L S : ℝ} (hS : 0 < S) (hL : S < L) (w : ℝ) :
    |kernel L S w| ≤ 1 / (L - S) := by
  rw [abs_of_nonneg (kernel_nonneg hS hL w)]
  exact kernel_upper hS hL w

/-- **Campbell expectation at one time.** For a Poisson spike train of intensity
$\phi(u)\,du$ on $[a,b]$ and $a\le t\le b$,
$\mathbb E[\int \kappa(t-u)\,\eta(du)]=\int_a^t\kappa(t-u)\phi(u)\,du$.
The expectation is derived from the Poisson law, not assumed.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
theorem expected_filtered {L S a b t M : ℝ} {φ : ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (ht : t ∈ Icc a b) (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    (∫ η, ∫ u, kernel L S (t - u) ∂η ∂poissonPointProcess (spikeIntensity a b φ hm hv)) =
      filtered L S a φ t := by
  exact (MathlibExt.Probability.PoissonPointProcess.integral_integral
    (spikeIntensity a b φ hm hv : Measure ℝ) (f := fun u ↦ kernel L S (t - u))
    (((kernel_cont L S).comp (continuous_const.sub continuous_id)).measurable)
    (fun u ↦ kernel_abs_bound hS hL (t - u))).trans
      (intensity_response (ht.1.trans ht.2) ht.2 hm hv)

private lemma poisson_ae_finite (μ : FiniteMeasure ℝ) :
    ∀ᵐ (η : Measure ℝ) ∂poissonPointProcess (μ : Measure ℝ), IsFiniteMeasure η := by
  have h := MathlibExt.Probability.PoissonPointProcess.lintegral_lintegral (μ : Measure ℝ)
    (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [lintegral_one] at h
  exact (ae_lt_top (Measure.measurable_coe MeasurableSet.univ) (h ▸ measure_ne_top _ _)).mono
    fun η hη ↦ ⟨hη⟩

private lemma campbell_time {L S : ℝ} (hS : 0 < S) (hL : S < L)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (μ : FiniteMeasure ℝ) :
    Integrable (fun η : Measure ℝ ↦ ∫ t, ∫ u, kernel L S (t - u) ∂η ∂ν) (poissonPointProcess μ) ∧
      (∫ η, ∫ t, ∫ u, kernel L S (t - u) ∂η ∂ν ∂poissonPointProcess μ) =
        ∫ t, ∫ u, kernel L S (t - u) ∂(μ : Measure ℝ) ∂ν := by
  have hk : StronglyMeasurable (fun z : ℝ × ℝ ↦ kernel L S (z.1 - z.2)) :=
    ((kernel_cont L S).comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  have hg := (hk.integral_prod_left' (μ := ν)).measurable
  have hb (u : ℝ) : |∫ t, kernel L S (t - u) ∂ν| ≤ 1 / (L - S) * ν.real univ := by
    exact norm_integral_le_of_norm_le_const (μ := ν) (f := fun t ↦ kernel L S (t - u))
      (Eventually.of_forall fun t ↦ kernel_abs_bound hS hL (t - u))
  have hswap (η : Measure ℝ) [IsFiniteMeasure η] :
      (∫ t, ∫ u, kernel L S (t - u) ∂η ∂ν) = ∫ u, ∫ t, kernel L S (t - u) ∂ν ∂η :=
    integral_integral_swap (Integrable.of_bound hk.aestronglyMeasurable (1 / (L - S))
      (Eventually.of_forall fun z ↦ kernel_abs_bound hS hL (z.1 - z.2)))
  have he : (fun η : Measure ℝ ↦ ∫ t, ∫ u, kernel L S (t - u) ∂η ∂ν) =ᵐ[poissonPointProcess μ]
      fun η ↦ ∫ u, ∫ t, kernel L S (t - u) ∂ν ∂η :=
    (poisson_ae_finite μ).mono fun η hi ↦ @hswap η hi
  exact ⟨(MathlibExt.Probability.PoissonPointProcess.integrable_integral _ hg hb).congr he.symm,
    (integral_congr_ae he).trans ((MathlibExt.Probability.PoissonPointProcess.integral_integral _
      hg hb).trans (hswap μ).symm)⟩

/-- **Expected window average of the Poisson train.** For a measurable $0\le\phi\le M$,
$L>S>0$ and $a<b$, the random window mean is integrable under the Poisson law with intensity
$\phi(u)\,du$ on $[a,b]$, and its expectation is
$\mathbb E[\bar s]=(b-a)^{-1}\int_a^b\int_a^t\kappa(t-u)\phi(u)\,du\,dt$.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Lemma 1)][guerguiev2017dendrites]
(not read; unverified). -/
theorem expected_spikeMean {L S a b M : ℝ} {φ : ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hab : a < b) (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    Integrable (spikeMean L S a b) (poissonPointProcess (spikeIntensity a b φ hm hv)) ∧
      (∫ η, spikeMean L S a b η ∂poissonPointProcess (spikeIntensity a b φ hm hv)) =
        ⨍ t in a..b, filtered L S a φ t := by
  obtain ⟨hi, he⟩ := campbell_time hS hL (volume.restrict (Ioc a b)) (spikeIntensity a b φ hm hv)
  have hfun : spikeMean L S a b = fun η : Measure ℝ ↦
      (∫ t in Ioc a b, ∫ u, kernel L S (t - u) ∂η) / (b - a) := by
    funext η
    rw [spikeMean, interval_average_eq_div, intervalIntegral.integral_of_le hab.le]
  rw [hfun]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, he, interval_average_eq_div, intervalIntegral.integral_of_le hab.le]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ intensity_response hab.le ht.2 hm hv

/-- **Boundary loss under the inhomogeneous Poisson law.** For a measurable $0\le\phi\le M$ on
$[a,b]$, with $b>a$ and $L>S>0$, the train with intensity $\phi(u)\,du$ satisfies
$\bar\phi-\mathbb E[\bar s]=(b-a)^{-1}\int_a^b\phi(u)T(b-u)\,du$, where
$T(w)=(Le^{-w/L}-Se^{-w/S})/(L-S)$. In particular $\mathbb E[\bar s]\le\bar\phi$ and
$\bar\phi-\mathbb E[\bar s]\le M(L+S)/(b-a)$ for every positive window length.

Source: derived here for the model attributed by the ATLAS roadmap to [J. Guerguiev,
T. P. Lillicrap and B. A. Richards, *Towards deep learning with segregated dendrites*
(Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem poisson_boundary_defect {L S a b M : ℝ} {φ : ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hab : a < b) (hm : Measurable φ) (hv : ∀ u, φ u ∈ Icc 0 M) :
    (⨍ u in a..b, φ u) - (∫ η, spikeMean L S a b η ∂poissonPointProcess
      (spikeIntensity a b φ hm hv)) = (∫ u in a..b, φ u * tailMass L S (b - u)) / (b - a) ∧
      (∫ η, spikeMean L S a b η ∂poissonPointProcess (spikeIntensity a b φ hm hv)) ≤
        (⨍ u in a..b, φ u) ∧
      (⨍ u in a..b, φ u) - (∫ η, spikeMean L S a b η ∂poissonPointProcess
        (spikeIntensity a b φ hm hv)) ≤ M * (L + S) / (b - a) := by
  rw [(expected_spikeMean hS hL hab hm hv).2]
  exact ⟨boundary_defect hS hL hab hm hv, filtered_mean_bounds hS hL hab hm hv⟩

/-- **Large-window limit for the expected Poisson response.** With fixed $L>S>0$ and a common
bound $0\le\phi_i\le M$ on the measurable intensities, the expected discrepancy satisfies
$\lim_{\Delta t_i\to\infty}(\bar\phi_i-\mathbb E[\bar s_i])=0$, where $\Delta t_i=b_i-a_i$.

Source: derived here for the model attributed by the ATLAS roadmap to [J. Guerguiev,
T. P. Lillicrap and B. A. Richards, *Towards deep learning with segregated dendrites*
(Lemma 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem poisson_boundary_defect_tendsto {ι : Type*} {l : Filter ι} {L S M : ℝ}
    {a b : ι → ℝ} {φ : ι → ℝ → ℝ} (hS : 0 < S) (hL : S < L)
    (hw : Tendsto (fun i ↦ b i - a i) l atTop) (hm : ∀ i, Measurable (φ i))
    (hv : ∀ i u, φ i u ∈ Icc 0 M) : Tendsto (fun i ↦ (⨍ u in a i..b i, φ i u) -
      ∫ η, spikeMean L S (a i) (b i) η ∂poissonPointProcess
        (spikeIntensity (a i) (b i) (φ i) (hm i) (hv i))) l (𝓝 0) := by
  apply (boundary_defect_tendsto hS hL hw hm hv).congr'
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with i hi
  exact congrArg ((⨍ u in a i..b i, φ i u) - ·)
    (expected_spikeMean hS hL (sub_pos.mp hi) (hm i) (hv i)).2.symm

-- Each unfolding equation has exactly the interpretation of its defining formula.
attribute [inherit_doc kernel] kernel.eq_1
attribute [inherit_doc tailMass] tailMass.eq_1
attribute [inherit_doc filtered] filtered.eq_1
attribute [inherit_doc spikeMean] spikeMean.eq_1

end Domains.Biology.Neuroscience.FilteredSpikeRates
