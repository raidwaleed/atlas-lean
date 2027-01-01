/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.SynapticSampling
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The tempered reward posterior is the stationary law of synaptic sampling

The synaptic-sampling dynamics is the martingale problem `IsSamplingDynamics`. For a structural
prior and a value function whose product is positive, integrable and `C²`, positive constant
speed, positive temperature, and integrable tempered posterior `q ^ (1 / T)` (automatic at `T = 1`),
`reward_unique_stationary` shows that the tempered reward posterior is an invariant probability
law of every transition kernel and the unique probability law invariant under all `κ t`.

The proof uses only the weak stationary equation `∫ (l f - 𝓛 f) dν = l ∫ f w` for `C²` compactly
supported `f`, where `w` is the tempered density, `𝓛 f = Δf + ∇ log w · ∇f` and `l ≥ 0`.

* An invariant law solves it with `l = 0`. The exponential resolvent of `w` solves it with `l = 1`.
* A finite solution has a density, by smoothing along a family of radial averages.
* If `u` is the density of a probability solution, testing the mollified equation with
  `χ² w / (w + u)` gives an energy bound forcing `w / (w + u)` constant a.e., so `u = w` a.e.
* Hence invariant laws are unique, the resolvent of `w` is `w`, and then `w` is invariant.
-/

@[expose] public section

namespace WantedExt.Biology.RewardPosteriorWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SynapticSamplingWanted
open scoped ENNReal NNReal ProbabilityTheory

/-- The set of functional synapses of a parameter vector $\theta \in \mathbb{R}^K$: the indices $i$
with $\theta_i > 0$. -/
def functionalSynapses {K : ℕ} (θ : Parameters K) : Set (Fin K) :=
  {i | 0 < θ i}

/-- The binary goal likelihood $p_N(v_b \mid \theta)$ of a value function $V$ with scale $Z_V$: it
is $V(\theta) / Z_V$ at the goal `true` and $1 - V(\theta) / Z_V$ at `false`. -/
noncomputable def rewardLikelihood {K : ℕ} (V : Parameters K → ℝ) (ZV : ℝ)
    (goal : Bool) (θ : Parameters K) : ℝ :=
  if goal then V θ / ZV else 1 - V θ / ZV

/-- The joint density $p_S(\theta)\, p_N(v_b \mid \theta)$ of a structural prior $p_S$ and the
binary goal likelihood of $V$ with scale $Z_V$. -/
noncomputable def rewardJoint {K : ℕ} (prior V : Parameters K → ℝ) (ZV : ℝ)
    (goal : Bool) (θ : Parameters K) : ℝ :=
  prior θ * rewardLikelihood V ZV goal θ

/-- The reward posterior $q(\theta) = p_S(\theta) V(\theta) / \int p_S(\eta) V(\eta)\, d\eta$ of a
structural prior $p_S$ and a value function $V$, for Lebesgue measure on $\mathbb{R}^K$. -/
noncomputable def rewardPosterior {K : ℕ} (prior V : Parameters K → ℝ) :
    Parameters K → ℝ :=
  posterior (fun (_ : Unit) θ => prior θ * V θ) ()

end WantedExt.Biology.RewardPosteriorWanted

end

namespace Domains.Biology.RewardPosterior

open MeasureTheory ProbabilityTheory Filter Set Function
open WantedExt.Biology.SynapticSamplingWanted WantedExt.Biology.RewardPosteriorWanted
open scoped Topology ENNReal NNReal

/-! ### Partial derivatives, convolutions and integration by parts -/

section

open scoped ContDiff Convolution

/-- The partial derivative of `f` in the `i`-th coordinate (`0` where `f` is not differentiable). -/
private noncomputable def pd {K : ℕ} (i : Fin K) (f : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The convolution of two real functions on `ℝ^K` for Lebesgue measure. -/
private noncomputable def cv {K : ℕ} (f g : (Fin K → ℝ) → ℝ) : (Fin K → ℝ) → ℝ :=
  f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

variable {K : ℕ}

private theorem pd_contDiff {n m : ℕ∞ω} (i : Fin K) {f : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ n f)
    (h : m + 1 ≤ n) : ContDiff ℝ m (pd i f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

private theorem pd_continuous (i : Fin K) {f : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (pd i f) := (pd_contDiff (m := 0) i hf (by simp)).continuous

private theorem pd_compact (i : Fin K) {f : (Fin K → ℝ) → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (pd i f) := hf.fderiv_apply ℝ _

private theorem pd_mul (i : Fin K) {f g : (Fin K → ℝ) → ℝ} {x : Fin K → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp
  ring

private theorem pd_div (i : Fin K) {f g : (Fin K → ℝ) → ℝ} {x : Fin K → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    pd i (fun y => f y / g y) x = (pd i f x * g x - f x * pd i g x) / g x ^ 2 := by
  unfold pd
  have h1 := (hasDerivAt_inv h0).comp_hasFDerivAt x hg.hasFDerivAt
  have h := (hf.hasFDerivAt.mul h1).fderiv
  simp only [div_eq_mul_inv]
  refine (congrArg (fun L => L (Pi.single i 1)) h).trans ?_
  simp
  field_simp
  ring

private theorem cv_apply (f g : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) :
    cv f g x = ∫ y, f (x - y) * g y := by
  simp [cv, convolution_eq_swap]

private theorem cv_contDiff {n : ℕ∞} {f g : (Fin K → ℝ) → ℝ} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ n f) (hg : LocallyIntegrable g) : ContDiff ℝ n (cv f g) :=
  hc.contDiff_convolution_left _ hf hg

private theorem pd_cv (i : Fin K) {f g : (Fin K → ℝ) → ℝ} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (hg : LocallyIntegrable g) (x : Fin K → ℝ) :
    pd i (cv f g) x = cv (pd i f) g x := by
  unfold pd cv
  simp +singlePass only [← convolution_flip]
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ).flip hg hf x).fderiv]
  exact convolution_precompR_apply _ hg (hc.fderiv ℝ) (hf.continuous_fderiv one_ne_zero) _ _

private theorem ibp (i : Fin K) {f g : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : ∫ x, f x * pd i g x = - ∫ x, pd i f x * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  · exact ((pd_continuous i hf).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul (pd_continuous i hg)).integrable_of_hasCompactSupport
      (pd_compact i hc).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left

end

/-! ### A cutoff profile that is minus a radial gradient -/

section

variable {K : ℕ}

private theorem hasDerivAt_max_sq (s : ℝ) : HasDerivAt (fun s : ℝ => (max s 0) ^ 2)
    (2 * max s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · have : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [max_eq_right (Set.mem_Iio.1 hy).le]
    rw [max_eq_right h.le]
    simpa using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq this
  · subst h
    have : (fun s : ℝ => (max s 0) ^ 2) =O[𝓝 0] fun x : ℝ => ‖x - 0‖ ^ 2 := by
      refine Asymptotics.isBigO_of_le _ fun x => ?_
      simp only [sub_zero, norm_pow, Real.norm_eq_abs]
      gcongr
      rcases le_total x 0 with h | h <;> simp [h, le_abs_self]
    simpa using (this.hasFDerivAt (by norm_num)).hasDerivAt
  · have : (fun s : ℝ => (max s 0) ^ 2) =ᶠ[𝓝 s] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [max_eq_left (Set.mem_Ioi.1 hy).le]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 s).congr_of_eventuallyEq this

/-- The cutoff profile `max (1 - ∑ zᵢ²) 0`. -/
private noncomputable def eta (z : Fin K → ℝ) : ℝ := max (1 - ∑ i, z i ^ 2) 0

/-- The potential `(max (1 - ∑ zᵢ²) 0)² / 4`, whose `i`-th partial derivative is
`-(zᵢ * eta z)`. -/
private noncomputable def pot (z : Fin K → ℝ) : ℝ := (max (1 - ∑ i, z i ^ 2) 0) ^ 2 / 4

private theorem eta_continuous : Continuous (eta (K := K)) := by unfold eta; fun_prop

private theorem pot_continuous : Continuous (pot (K := K)) := by unfold pot; fun_prop

private theorem eta_nonneg (z : Fin K → ℝ) : 0 ≤ eta z := le_max_right _ _

private theorem eta_zero_of (z : Fin K → ℝ) (hz : z ∉ Metric.closedBall 0 1) : eta z = 0 := by
  unfold eta
  apply max_eq_right
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have : ∃ i, 1 < |z i| := by
    by_contra! h
    exact absurd ((pi_norm_le_iff_of_nonneg zero_le_one).2 h) (not_le.2 hz)
  obtain ⟨i, hi⟩ := this
  have h1 : z i ^ 2 ≤ ∑ i, z i ^ 2 :=
    Finset.single_le_sum (f := fun i => z i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : 1 < z i ^ 2 := by rw [← sq_abs]; nlinarith
  linarith

private theorem eta_compact : HasCompactSupport (eta (K := K)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) eta_zero_of

private theorem pot_eq (z : Fin K → ℝ) : pot z = eta z ^ 2 / 4 := rfl

private theorem pot_compact : HasCompactSupport (pot (K := K)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by
    rw [pot_eq, eta_zero_of z hz]; norm_num

private theorem sum_hasFDerivAt (z : Fin K → ℝ) :
    HasFDerivAt (fun z : Fin K → ℝ => 1 - ∑ i, z i ^ 2)
      (-(∑ i, (2 * z i) • (ContinuousLinearMap.proj i : (Fin K → ℝ) →L[ℝ] ℝ))) z := by
  refine HasFDerivAt.const_sub ?_ _
  refine HasFDerivAt.fun_sum fun i _ => ?_
  have h0 : HasFDerivAt (fun y : Fin K → ℝ => y i)
      (ContinuousLinearMap.proj i : (Fin K → ℝ) →L[ℝ] ℝ) z := hasFDerivAt_apply i z
  have h3 := (hasDerivAt_pow 2 (z i)).comp_hasFDerivAt z h0
  norm_num at h3
  exact h3

private theorem max_div_hasDerivAt (s : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0) ^ 2 / 4) (2 * max s 0 / 4) s :=
  (hasDerivAt_max_sq s).div_const 4

private theorem pot_hasFDerivAt (z : Fin K → ℝ) :
    HasFDerivAt pot ((2 * eta z / 4) • (-(∑ i, (2 * z i) •
      (ContinuousLinearMap.proj i : (Fin K → ℝ) →L[ℝ] ℝ)))) z :=
  HasDerivAt.comp_hasFDerivAt (h₂ := fun s : ℝ => (max s 0) ^ 2 / 4)
    (f := fun z : Fin K → ℝ => 1 - ∑ i, z i ^ 2) z (max_div_hasDerivAt _) (sum_hasFDerivAt z)

private theorem pd_pot (i : Fin K) (z : Fin K → ℝ) : pd i pot z = - (z i * eta z) := by
  unfold pd
  rw [(pot_hasFDerivAt z).fderiv]
  simp [Pi.single_apply]
  ring

private theorem pot_contDiff : ContDiff ℝ 1 (pot (K := K)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (pot_hasFDerivAt z).differentiableAt, ?_⟩
  have : fderiv ℝ (pot (K := K)) = fun z => (2 * eta z / 4) • (-(∑ i, (2 * z i) •
      (ContinuousLinearMap.proj i : (Fin K → ℝ) →L[ℝ] ℝ))) := by
    ext1 z; exact (pot_hasFDerivAt z).fderiv
  rw [this]
  have := eta_continuous (K := K)
  fun_prop

private theorem eta_integral_pos : 0 < ∫ z : Fin K → ℝ, eta z := by
  refine eta_continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero eta_compact eta_nonneg
    (x := 0) ?_
  simp [eta]

end

/-! ### Averages of translates -/

section

variable {K : ℕ}

/-- The average `∫ φ (x - t z) g z dz` of translates of `φ` with weight `g`. -/
private noncomputable def av (φ g : (Fin K → ℝ) → ℝ) (t : ℝ) (x : Fin K → ℝ) : ℝ :=
  ∫ z, φ (x - t • z) * g z

private theorem av_eq_cv (φ g : (Fin K → ℝ) → ℝ) {t : ℝ} (ht : 0 < t) :
    av φ g t = fun x => (t ^ K)⁻¹ * cv φ (fun y => g (t⁻¹ • y)) x := by
  ext x
  rw [cv_apply]
  have := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Fin K → ℝ => φ (x - y) * g (t⁻¹ • y)) t (hR := ht.le)
  simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, smul_eq_mul, Module.finrank_fin_fun]
    at this
  exact this

private theorem av_contDiff {n : ℕ∞} {φ g : (Fin K → ℝ) → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ n φ) (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ n (av φ g t) := by
  rw [av_eq_cv φ g ht]
  exact contDiff_const.mul (cv_contDiff hc hφ (by
    have : Continuous fun y : Fin K → ℝ => g (t⁻¹ • y) := by fun_prop
    exact this.locallyIntegrable))

private theorem pd_const_mul (i : Fin K) (c : ℝ) {f : (Fin K → ℝ) → ℝ} {x : Fin K → ℝ}
    (hf : DifferentiableAt ℝ f x) : pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd
  rw [fderiv_const_mul hf]
  simp

private theorem pd_av (i : Fin K) {φ g : (Fin K → ℝ) → ℝ} (hc : HasCompactSupport φ)
    (hφ : ContDiff ℝ 1 φ) (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    pd i (av φ g t) = av (pd i φ) g t := by
  have hg' : LocallyIntegrable fun y : Fin K → ℝ => g (t⁻¹ • y) := by
    have : Continuous fun y : Fin K → ℝ => g (t⁻¹ • y) := by fun_prop
    exact this.locallyIntegrable
  rw [av_eq_cv φ g ht, av_eq_cv (pd i φ) g ht]
  ext x
  have hd : Differentiable ℝ (cv φ fun y => g (t⁻¹ • y)) :=
    (cv_contDiff (n := 1) hc hφ hg').differentiable (by simp)
  rw [pd_const_mul i _ (hd x), pd_cv i hc hφ hg']

private theorem pd_shift (i : Fin K) {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (t : ℝ)
    (x z : Fin K → ℝ) : pd i (fun z => φ (x - t • z)) z = -t * pd i φ (x - t • z) := by
  have h1 : HasFDerivAt (fun z : Fin K → ℝ => x - t • z)
      (-(t • ContinuousLinearMap.id ℝ (Fin K → ℝ))) z :=
    ((hasFDerivAt_id z).const_smul t).const_sub x
  have h2 := ((hφ.differentiable one_ne_zero (x - t • z)).hasFDerivAt).comp z h1
  unfold pd
  refine (congrArg (fun L => L (Pi.single i 1)) h2.fderiv).trans ?_
  simp

private theorem av_ibp (i : Fin K) {φ g : (Fin K → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (t : ℝ) (x : Fin K → ℝ) :
    t * av (pd i φ) g t x = av φ (pd i g) t x := by
  unfold av
  have h1 : ContDiff ℝ 1 fun z : Fin K → ℝ => φ (x - t • z) := by fun_prop
  rw [ibp i h1 hg hgc, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [pd_shift i hφ]
  ring

private theorem av_bound_one {φ g : (Fin K → ℝ) → ℝ} (hφ : ∀ x, |φ x| ≤ 1) (hg : Continuous g)
    (hgc : HasCompactSupport g) (t : ℝ) (x : Fin K → ℝ) : |av φ g t x| ≤ ∫ z, |g z| := by
  unfold av
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.abs.integrable_of_hasCompactSupport hgc.abs)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hφ _)

private theorem av_bound_two {φ g : (Fin K → ℝ) → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {B : ℝ} (hB : ∀ x, |g x| ≤ B) {t : ℝ} (ht : 0 < t)
    (x : Fin K → ℝ) : |av φ g t x| ≤ B * ((t ^ K)⁻¹ * ∫ z, φ z) := by
  unfold av
  have h1 : ∫ z, φ (x - t • z) = (t ^ K)⁻¹ * ∫ z, φ z := by
    have := Measure.integral_comp_smul_of_nonneg volume
      (fun y : Fin K → ℝ => φ (x - y)) t (hR := ht.le)
    rw [this, integral_sub_left_eq_self (fun y => φ y) volume x]
    simp
  have h2 : Integrable fun z => φ (x - t • z) := by
    have h3 : Integrable fun y => φ (x - y) :=
      (hφ.integrable_of_hasCompactSupport hφc).comp_sub_left x
    exact h3.comp_smul ht.ne'
  rw [← h1, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h2.const_mul B) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB z) (hφ0 _)

end

/-! ### The weak stationary equation -/

section

variable {K : ℕ}

/-- The weak stationary equation `∫ (l f - ∑ᵢ (bᵢ ∂ᵢf + ∂ᵢ∂ᵢf)) dν = l ∫ f w`, for all compactly
supported `C²` functions `f`. -/
private def WeakSol (ν : Measure (Fin K → ℝ)) (l : ℝ) (b : Fin K → (Fin K → ℝ) → ℝ)
    (w : (Fin K → ℝ) → ℝ) : Prop :=
  ∀ f : (Fin K → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    ∫ x, (l * f x - ∑ i, (b i x * pd i f x + pd i (pd i f) x)) ∂ν = l * ∫ x, f x * w x

private theorem cut_integral {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] {l : ℝ}
    {b : Fin K → (Fin K → ℝ) → ℝ} {w : (Fin K → ℝ) → ℝ} (H : WeakSol ν l b w)
    (hb : ∀ i, Continuous (b i)) {χ V : (Fin K → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) (hV : ContDiff ℝ 2 V) :
    ∫ x, χ x * ∑ i, pd i (pd i V) x ∂ν =
      ∫ x, (l * (χ x * V x) - ∑ i, b i x * (pd i χ x * V x + χ x * pd i V x)
        - ∑ i, (pd i (pd i χ) x * V x + 2 * (pd i χ x * pd i V x))) ∂ν
        - l * ∫ x, χ x * V x * w x := by
  have hd : ∀ {f : (Fin K → ℝ) → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ f := fun h =>
    h.differentiable (by norm_num)
  have hpd : ∀ (i : Fin K) {f : (Fin K → ℝ) → ℝ}, ContDiff ℝ 2 f → ContDiff ℝ 1 (pd i f) :=
    fun i _ h => pd_contDiff i h (by norm_num)
  have hd1 : ∀ (i : Fin K) {f : (Fin K → ℝ) → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ (pd i f) :=
    fun i _ h => (hpd i h).differentiable one_ne_zero
  have hc2 : ∀ (i : Fin K) {f : (Fin K → ℝ) → ℝ}, ContDiff ℝ 2 f → Continuous (pd i (pd i f)) :=
    fun i _ h => pd_continuous i (hpd i h)
  have e1 : ∀ i, pd i (fun y => χ y * V y) = fun x => pd i χ x * V x + χ x * pd i V x :=
    fun i => funext fun x => pd_mul i (hd hχ x) (hd hV x)
  have e2 : ∀ i x, pd i (pd i (fun y => χ y * V y)) x =
      pd i (pd i χ) x * V x + 2 * (pd i χ x * pd i V x) + χ x * pd i (pd i V) x := by
    intro i x
    rw [e1 i]
    have : pd i (fun x => pd i χ x * V x + χ x * pd i V x) x =
        pd i (fun x => pd i χ x * V x) x + pd i (fun x => χ x * pd i V x) x := by
      have h3 := fderiv_fun_add (f := fun x => pd i χ x * V x) (g := fun x => χ x * pd i V x)
        (((hd1 i hχ).mul (hd hV)) x) (((hd hχ).mul (hd1 i hV)) x)
      exact congrArg (fun L => L (Pi.single i 1)) h3
    rw [this, pd_mul i (hd1 i hχ x) (hd hV x), pd_mul i (hd hχ x) (hd1 i hV x)]
    ring
  have h := H (fun y => χ y * V y) (hχ.mul hV) hχc.mul_right
  have hcχ := hχ.continuous
  have hcV := hV.continuous
  have hc1χ := fun i => (hpd i hχ).continuous
  have hc1V := fun i => (hpd i hV).continuous
  have hc2χ := fun i => hc2 i hχ
  have hc2V := fun i => hc2 i hV
  have hI1 : Integrable (fun x => χ x * ∑ i, pd i (pd i V) x) ν := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) hχc.mul_right
  have hI2 : Integrable (fun x => l * (χ x * V x) -
      ∑ i, (b i x * pd i (fun y => χ y * V y) x + pd i (pd i (fun y => χ y * V y)) x)) ν := by
    simp only [e2]
    simp only [e1]
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (K := tsupport χ) hχc fun x hx => ?_
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h1 : ∀ i, pd i χ x = 0 := fun i => by
      unfold pd
      rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
    have h2 : ∀ i, pd i (pd i χ) x = 0 := fun i => by
      have : x ∉ tsupport (pd i χ) := fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)
      unfold pd at this ⊢
      rw [fderiv_of_notMem_tsupport ℝ this]; rfl
    simp [h0, h1, h2]
  have e3 : ∀ x, l * (χ x * V x) - ∑ i, b i x * (pd i χ x * V x + χ x * pd i V x)
        - ∑ i, (pd i (pd i χ) x * V x + 2 * (pd i χ x * pd i V x)) =
      χ x * ∑ i, pd i (pd i V) x + (l * (χ x * V x) -
      ∑ i, (b i x * pd i (fun y => χ y * V y) x + pd i (pd i (fun y => χ y * V y)) x)) := by
    intro x
    simp only [e2]
    simp only [e1, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  simp only [e3]
  rw [integral_add hI1 hI2, h]
  ring

private theorem exists_bound {f : (Fin K → ℝ) → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

private theorem exists_bound_fin {ι : Type*} [Finite ι] {f : ι → (Fin K → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    ∃ C, 0 ≤ C ∧ ∀ i x, |f i x| ≤ C := by
  have := Fintype.ofFinite ι
  choose C h0 hC using fun i => exists_bound (hf i) (hc i)
  exact ⟨∑ i, C i, Finset.sum_nonneg fun i _ => h0 i, fun i x => (hC i x).trans
    (Finset.single_le_sum (f := C) (fun j _ => h0 j) (Finset.mem_univ i))⟩

private theorem cut_bound {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] {l : ℝ}
    {b : Fin K → (Fin K → ℝ) → ℝ} {w : (Fin K → ℝ) → ℝ} (H : WeakSol ν l b w)
    (hb : ∀ i, Continuous (b i)) (hw : Integrable w) {χ : (Fin K → ℝ) → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) :
    ∃ C, 0 ≤ C ∧ ∀ (V : (Fin K → ℝ) → ℝ) (N : ℝ), ContDiff ℝ 2 V → (∀ x, |V x| ≤ N) →
      (∀ i x, |pd i V x| ≤ N) → |∫ x, χ x * ∑ i, pd i (pd i V) x ∂ν| ≤ C * N := by
  have hpd : ∀ i, ContDiff ℝ 1 (pd i χ) := fun i => pd_contDiff i hχ (by norm_num)
  obtain ⟨M0, hM0, h0⟩ := exists_bound hχ.continuous hχc
  obtain ⟨M1, hM1, h1⟩ := exists_bound_fin (fun i => (hpd i).continuous)
    (fun i => pd_compact i hχc)
  obtain ⟨M2, hM2, h2⟩ := exists_bound_fin (fun i => pd_continuous i (hpd i))
    (fun i => pd_compact i (pd_compact i hχc))
  obtain ⟨M3, hM3, h3⟩ := exists_bound_fin (f := fun i x => b i x * χ x)
    (fun i => (hb i).mul hχ.continuous) (fun i => hχc.mul_left)
  obtain ⟨M4, hM4, h4⟩ := exists_bound_fin (f := fun i x => b i x * pd i χ x)
    (fun i => (hb i).mul (hpd i).continuous) (fun i => (pd_compact i hχc).mul_left)
  refine ⟨(|l| * M0 + K * (M4 + M3) + K * (M2 + 2 * M1)) * ν.real univ +
    |l| * (M0 * ∫ x, |w x|), by positivity, fun V N hV hV0 hV1 => ?_⟩
  have hN : 0 ≤ N := (abs_nonneg _).trans (hV0 0)
  rw [cut_integral H hb hχ hχc hV]
  refine (abs_sub _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_right_comm, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · rw [add_mul]
      refine add_le_add ?_ ?_
      · rw [abs_mul, abs_mul, mul_assoc]
        gcongr
        · exact h0 x
        · exact hV0 x
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ i ∈ (Finset.univ : Finset (Fin K)),
            |b i x * (pd i χ x * V x + χ x * pd i V x)| ≤ (M4 + M3) * N := by
          intro i _
          have : b i x * (pd i χ x * V x + χ x * pd i V x) =
            (b i x * pd i χ x) * V x + (b i x * χ x) * pd i V x := by ring
          rw [this, add_mul]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul (h4 i x) (hV0 x) (abs_nonneg _) hM4
          · rw [abs_mul]
            exact mul_le_mul (h3 i x) (hV1 i x) (abs_nonneg _) hM3
        refine (Finset.sum_le_sum this).trans ?_
        simp [mul_assoc]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ i ∈ (Finset.univ : Finset (Fin K)),
          |pd i (pd i χ) x * V x + 2 * (pd i χ x * pd i V x)| ≤ (M2 + 2 * M1) * N := by
        intro i _
        rw [add_mul, mul_assoc]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul (h2 i x) (hV0 x) (abs_nonneg _) hM2
        · rw [abs_mul, abs_mul, abs_two]
          gcongr
          · exact h1 i x
          · exact hV1 i x
      refine (Finset.sum_le_sum this).trans ?_
      simp [mul_assoc]
  · rw [abs_mul, mul_assoc]
    gcongr
    have : M0 * (∫ x, |w x|) * N = ∫ x, M0 * N * |w x| := by
      rw [integral_const_mul]; ring
    rw [this, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hw.abs.const_mul _) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    · exact h0 x
    · exact hV0 x

end

/-! ### The interpolating flow -/

section

variable {K : ℕ}

private theorem shift_hasDerivAt {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x z : Fin K → ℝ)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x - t • z)) (∑ i, pd i φ (x - t • z) * (-(z i))) t := by
  have h1 : HasDerivAt (fun t : ℝ => x - t • z) (-z) t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_sub x
  have h2 : HasDerivAt (fun t : ℝ => φ (x - t • z)) (fderiv ℝ φ (x - t • z) (-z)) t :=
    ((hφ.differentiable one_ne_zero (x - t • z)).hasFDerivAt).comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  refine (LinearMap.pi_apply_eq_sum_univ (fderiv ℝ φ (x - t • z)).toLinearMap (-z)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pd, Pi.neg_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
  rw [mul_comm]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

section flow

variable (ν : Measure (Fin K → ℝ)) (χ φ : (Fin K → ℝ) → ℝ)

/-- The integral of `χ` against `ν` after averaging `φ` at scale `t` with weight `eta`; at `t = 0`
it is `∫ χ φ dν` times the integral of `eta`. -/
private noncomputable def flow (t : ℝ) : ℝ :=
  ∫ p : (Fin K → ℝ) × (Fin K → ℝ), χ p.1 * φ (p.1 - t • p.2) * eta p.2 ∂(ν.prod volume)

private theorem pot_int (i : Fin K) : Integrable fun z : Fin K → ℝ => |pd i pot z| :=
  (pd_continuous i pot_contDiff).abs.integrable_of_hasCompactSupport (pd_compact i pot_compact).abs

private theorem flow_eq [IsFiniteMeasure ν] (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    flow ν χ φ t = ∫ x, χ x * av φ eta t x ∂ν := by
  obtain ⟨M, hM, h1⟩ := exists_bound hχ hχc
  obtain ⟨M', hM', h2⟩ := exists_bound hφ hφc
  have he := eta_continuous (K := K)
  have hint : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      χ p.1 * φ (p.1 - t • p.2) * eta p.2) (ν.prod volume) := by
    have h3 : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => (M * M') * eta p.2)
        (ν.prod volume) :=
      (integrable_const (M * M')).mul_prod (eta_continuous.integrable_of_hasCompactSupport
        eta_compact)
    refine h3.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (eta_nonneg _)]
    have := eta_nonneg p.2
    gcongr
    · exact h1 _
    · exact h2 _
  unfold flow av
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [mul_assoc, integral_const_mul]

private theorem flow_hasDerivAt [IsFiniteMeasure ν] (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (flow ν χ φ) (∫ x, χ x * ∑ i, av (pd i φ) (pd i pot) t x ∂ν) t := by
  obtain ⟨M, hM, h1⟩ := exists_bound hχ hχc
  obtain ⟨M', hM', h2⟩ := exists_bound hφ.continuous hφc
  obtain ⟨M1, hM1, h3⟩ := exists_bound_fin (fun i => pd_continuous i hφ)
    (fun i => pd_compact i hφc)
  have he := eta_continuous (K := K)
  have hφ' := hφ.continuous
  have hp := fun i : Fin K => pd_continuous i (pot_contDiff (K := K))
  have hpφ := fun i : Fin K => pd_continuous i hφ
  let D : ℝ → (Fin K → ℝ) × (Fin K → ℝ) → ℝ := fun t p =>
    χ p.1 * ∑ i, pd i φ (p.1 - t • p.2) * pd i pot p.2
  let B : (Fin K → ℝ) × (Fin K → ℝ) → ℝ := fun p => M * ∑ i, M1 * |pd i pot p.2|
  have hB : Integrable B (ν.prod volume) :=
    (integrable_const M).mul_prod (integrable_finsetSum _ fun i _ => (pot_int i).const_mul M1)
  have hDB : ∀ t p, ‖D t p‖ ≤ B p := by
    intro t p
    simp only [D, B, Real.norm_eq_abs, abs_mul]
    gcongr
    · exact h1 _
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      gcongr
      exact h3 i _
  have hint : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
      χ p.1 * φ (p.1 - t • p.2) * eta p.2) (ν.prod volume) := by
    have h3 : Integrable (fun p : (Fin K → ℝ) × (Fin K → ℝ) => (M * M') * eta p.2)
        (ν.prod volume) :=
      (integrable_const (M * M')).mul_prod (eta_continuous.integrable_of_hasCompactSupport
        eta_compact)
    refine h3.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (eta_nonneg _)]
    have := eta_nonneg p.2
    gcongr
    · exact h1 _
    · exact h2 _
  have hD : ∀ t, AEStronglyMeasurable (D t) (ν.prod volume) := fun t => by
    have : Continuous (D t) := by fun_prop
    exact this.aestronglyMeasurable
  have hmain : HasDerivAt (flow ν χ φ) (∫ p, D t p ∂(ν.prod volume)) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.prod volume)
    (F := fun t (p : (Fin K → ℝ) × (Fin K → ℝ)) => χ p.1 * φ (p.1 - t • p.2) * eta p.2)
    (F' := D) (bound := B) (x₀ := t) (s := univ) univ_mem
    (Eventually.of_forall fun t => by
      have : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) =>
        χ p.1 * φ (p.1 - t • p.2) * eta p.2 := by fun_prop
      exact this.aestronglyMeasurable) hint (hD t)
    (ae_of_all _ fun p s _ => hDB s p) hB (ae_of_all _ fun p s _ => by
      have h := ((shift_hasDerivAt hφ p.1 p.2 s).const_mul (χ p.1)).mul_const (eta p.2)
      convert h using 1
      simp only [D, pd_pot, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)).2
  refine hmain.congr_deriv ?_
  rw [integral_prod _ (hB.mono' (hD t) (ae_of_all _ (hDB t)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [D, integral_const_mul]
  congr 1
  rw [integral_finsetSum]
  · rfl
  · intro i _
    have hc : Continuous fun z => pd i φ (x - t • z) * pd i pot z := by fun_prop
    exact hc.integrable_of_hasCompactSupport (pd_compact i pot_compact).mul_left

end flow

private theorem flow_deriv_eq {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) {t : ℝ} (ht : 0 < t) (x : Fin K → ℝ) :
    ∑ i, av (pd i φ) (pd i pot) t x = ∑ i, pd i (pd i fun y => t * av φ pot t y) x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpφ : ContDiff ℝ 1 (pd i φ) := pd_contDiff i hφ (by norm_num)
  have h1 : pd i (fun y => t * av φ pot t y) = fun y => t * av (pd i φ) pot t y := by
    ext y
    rw [pd_const_mul i t ((av_contDiff (n := 1) hφc hφ1 pot_continuous ht).differentiable
      (by simp) y), pd_av i hφc hφ1 pot_continuous ht]
  rw [h1, pd_const_mul i t ((av_contDiff (n := 1) (pd_compact i hφc) hpφ pot_continuous
    ht).differentiable (by simp) x), pd_av i (pd_compact i hφc) hpφ pot_continuous ht,
    av_ibp i hpφ pot_contDiff pot_compact]

end

/-! ### Weak solutions have a density -/

section

variable {K : ℕ}

private theorem ac_estimate {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] {l : ℝ}
    {b : Fin K → (Fin K → ℝ) → ℝ} {w : (Fin K → ℝ) → ℝ} (H : WeakSol ν l b w)
    (hb : ∀ i, Continuous (b i)) (hw : Integrable w) {χ : (Fin K → ℝ) → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) :
    ∃ C, 0 ≤ C ∧ ∀ φ : (Fin K → ℝ) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) → ∀ δ, 0 < δ → δ ≤ 1 → ∫ x, φ x ≤ δ ^ (K + 1) →
        |(∫ x, χ x * φ x ∂ν) * ∫ z : Fin K → ℝ, eta z| ≤ C * δ := by
  obtain ⟨Cc, hCc, hcut⟩ := cut_bound H hb hw hχ hχc
  obtain ⟨P0, hP0, h0⟩ := exists_bound (pot_continuous (K := K)) pot_compact
  obtain ⟨P1, hP1, h1⟩ := exists_bound_fin (fun i => pd_continuous i (pot_contDiff (K := K)))
    (fun i => pd_compact i pot_compact)
  obtain ⟨Pe, hPe, he⟩ := exists_bound (eta_continuous (K := K)) eta_compact
  obtain ⟨M, hM, hMχ⟩ := exists_bound hχ.continuous hχc
  let B1 : ℝ := (∫ z : Fin K → ℝ, |pot z|) + ∑ i, ∫ z : Fin K → ℝ, |pd i pot z|
  have hq0 : 0 ≤ ∫ z : Fin K → ℝ, |pot z| := integral_nonneg fun z => abs_nonneg _
  have hq1 : ∀ i : Fin K, 0 ≤ ∫ z : Fin K → ℝ, |pd i pot z| :=
    fun i => integral_nonneg fun z => abs_nonneg _
  have hB1 : 0 ≤ B1 := add_nonneg hq0 (Finset.sum_nonneg fun i _ => hq1 i)
  refine ⟨M * Pe * ν.real univ + Cc * (P0 + P1) + Cc * B1, by positivity, ?_⟩
  intro φ hφ hφc hφ0 hφ1 δ hδ hδ1 hint
  have hφa : ∀ x, |φ x| ≤ 1 := fun x => by rw [abs_of_nonneg (hφ0 x)]; exact hφ1 x
  have hφC1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hder := flow_hasDerivAt ν χ φ hχ.continuous hχc hφC1 hφc
  -- derivative bounds
  have hVd : ∀ t, 0 < t → ContDiff ℝ 2 fun y => t * av φ pot t y := fun t ht =>
    contDiff_const.mul (av_contDiff (n := 2) hφc hφ pot_continuous ht)
  have hpV : ∀ t, 0 < t → ∀ i, pd i (fun y => t * av φ pot t y) = av φ (pd i pot) t := by
    intro t ht i
    ext y
    rw [pd_const_mul i t ((av_contDiff (n := 1) hφc hφC1 pot_continuous ht).differentiable
      (by simp) y), pd_av i hφc hφC1 pot_continuous ht, av_ibp i hφC1 pot_contDiff pot_compact]
  have hd1 : ∀ t, 0 < t → t ≤ 1 →
      |∫ x, χ x * ∑ i, av (pd i φ) (pd i pot) t x ∂ν| ≤ Cc * B1 := by
    intro t ht ht1
    simp only [flow_deriv_eq hφ hφc ht]
    refine hcut _ _ (hVd t ht) (fun x => ?_) (fun i x => ?_)
    · rw [abs_mul, abs_of_pos ht]
      have := av_bound_one hφa pot_continuous pot_compact t x
      have h2 : ∫ z : Fin K → ℝ, |pot z| ≤ B1 :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hq1 i)
      calc t * |av φ pot t x| ≤ 1 * |av φ pot t x| := by gcongr
        _ ≤ B1 := by rw [one_mul]; exact this.trans h2
    · rw [hpV t ht i]
      refine (av_bound_one hφa (pd_continuous i pot_contDiff) (pd_compact i pot_compact)
        t x).trans ?_
      exact le_add_of_nonneg_of_le hq0
        (Finset.single_le_sum (f := fun i => ∫ z : Fin K → ℝ, |pd i pot z|)
          (fun j _ => hq1 j) (Finset.mem_univ i))
  have hφi : 0 ≤ ∫ x, φ x := integral_nonneg hφ0
  have hscale : ∀ t, δ ≤ t → (t ^ K)⁻¹ * ∫ x, φ x ≤ δ := by
    intro t ht
    have h2 : 0 < δ ^ K := pow_pos hδ K
    calc (t ^ K)⁻¹ * ∫ x, φ x ≤ (δ ^ K)⁻¹ * δ ^ (K + 1) := by gcongr
      _ = δ := by rw [pow_succ]; field_simp
  have hd2 : ∀ t, δ ≤ t → t ≤ 1 →
      |∫ x, χ x * ∑ i, av (pd i φ) (pd i pot) t x ∂ν| ≤ Cc * ((P0 + P1) * δ) := by
    intro t ht ht1
    have ht0 : 0 < t := hδ.trans_le ht
    simp only [flow_deriv_eq hφ hφc ht0]
    refine hcut _ _ (hVd t ht0) (fun x => ?_) (fun i x => ?_)
    · rw [abs_mul, abs_of_pos ht0]
      have h2 := av_bound_two hφ0 hφ.continuous hφc h0 ht0 x
      calc t * |av φ pot t x| ≤ 1 * |av φ pot t x| := by gcongr
        _ ≤ P0 * ((t ^ K)⁻¹ * ∫ x, φ x) := by rw [one_mul]; exact h2
        _ ≤ (P0 + P1) * δ := by
          have := hscale t ht
          gcongr
          linarith
    · rw [hpV t ht0 i]
      refine (av_bound_two hφ0 hφ.continuous hφc (h1 i) ht0 x).trans ?_
      have := hscale t ht
      gcongr
      linarith
  have hG1 : |flow ν χ φ 1| ≤ M * Pe * ν.real univ * δ := by
    rw [flow_eq ν χ φ hχ.continuous hχc hφ.continuous hφc 1, ← Real.norm_eq_abs]
    have h2 : ∀ x, ‖χ x * av φ eta 1 x‖ ≤ M * (Pe * δ) := by
      intro x
      rw [Real.norm_eq_abs, abs_mul]
      have h3 := av_bound_two hφ0 hφ.continuous hφc he one_pos x
      have h4 := hscale 1 hδ1
      gcongr
      · exact hMχ x
      · exact h3.trans (by gcongr)
    refine (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ h2)).trans (le_of_eq ?_)
    ring
  have hG2 : |flow ν χ φ 1 - flow ν χ φ δ| ≤ Cc * (P0 + P1) * δ := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := flow ν χ φ) (a := δ) (b := 1)
      (C := Cc * ((P0 + P1) * δ)) (fun x _ => (hder x).hasDerivWithinAt)
      (fun x hx => hd2 x hx.1 hx.2.le) 1 ⟨hδ1, le_rfl⟩
    refine this.trans ?_
    have h9 : 0 ≤ Cc * ((P0 + P1) * δ) := by positivity
    nlinarith
  have hG3 : ∀ s, 0 < s → s ≤ δ → |flow ν χ φ δ - flow ν χ φ s| ≤ Cc * B1 * δ := by
    intro s hs hsδ
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := flow ν χ φ) (a := s) (b := δ)
      (C := Cc * B1) (fun x _ => (hder x).hasDerivWithinAt)
      (fun x hx => hd1 x (hs.trans_le hx.1) (hx.2.le.trans hδ1)) δ ⟨hsδ, le_rfl⟩
    refine this.trans ?_
    gcongr
    linarith
  have hG4 : ∀ s, 0 < s → s ≤ δ → |flow ν χ φ s| ≤
      (M * Pe * ν.real univ + Cc * (P0 + P1) + Cc * B1) * δ := by
    intro s hs hsδ
    have e1 := hG3 s hs hsδ
    rw [abs_le] at e1 hG1 hG2 ⊢
    constructor <;> nlinarith
  have hlim : Tendsto (fun s => |flow ν χ φ s|) (𝓝[>] 0) (𝓝 |flow ν χ φ 0|) :=
    ((hder 0).continuousAt.abs.tendsto).mono_left nhdsWithin_le_nhds
  have h5 : |flow ν χ φ 0| ≤ (M * Pe * ν.real univ + Cc * (P0 + P1) + Cc * B1) * δ := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hδ] with s hs
    exact hG4 s hs.1 hs.2
  rw [flow_eq ν χ φ hχ.continuous hχc hφ.continuous hφc 0] at h5
  have h6 : ∀ x, av φ eta 0 x = φ x * ∫ z : Fin K → ℝ, eta z := fun x => by
    simp [av, integral_const_mul]
  simp only [h6, ← mul_assoc, integral_mul_const] at h5
  exact h5

/-- A finite measure that solves the weak stationary equation with continuous drift `b` and
integrable `w` has a Lebesgue density. -/
private theorem ac_of_weakSol {ν : Measure (Fin K → ℝ)} [IsFiniteMeasure ν] {l : ℝ}
    {b : Fin K → (Fin K → ℝ) → ℝ} {w : (Fin K → ℝ) → ℝ} (H : WeakSol ν l b w)
    (hb : ∀ i, Continuous (b i)) (hw : Integrable w) : ν ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  rw [hs.measure_eq_iSup_isCompact]
  simp only [ENNReal.iSup_eq_zero]
  intro C hCs hC
  have hC0 : volume C = 0 := measure_mono_null hCs hs0
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : Fin K → ℝ)
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    (Metric.isOpen_ball (x := (0 : Fin K → ℝ)) (ε := R)) hC.isClosed hR
  have hχc : HasCompactSupport χ := by
    unfold HasCompactSupport tsupport
    rw [hχs]
    exact Metric.isBounded_ball.isCompact_closure
  obtain ⟨A, hA, hest⟩ := ac_estimate H hb hw hχ hχc
  have hpos := eta_integral_pos (K := K)
  set κ : ℝ := ∫ z : Fin K → ℝ, eta z with hκ
  have key : ∀ δ, 0 < δ → δ ≤ 1 → ν.real C * κ ≤ A * δ := by
    intro δ hδ hδ1
    have hδ' : (0 : ℝ≥0∞) < ENNReal.ofReal (δ ^ (K + 1)) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨U, hCU, hU, hUv⟩ := C.exists_isOpen_lt_of_lt _ (hC0 ▸ hδ')
    obtain ⟨φ, hφ, hφr, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
      (hU.inter (Metric.isOpen_ball (x := (0 : Fin K → ℝ)) (ε := R))) hC.isClosed
      (subset_inter hCU hR)
    have hφc : HasCompactSupport φ := by
      unfold HasCompactSupport tsupport
      rw [hφs]
      exact (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => (hφr (mem_range_self x)).1
    have hφ1' : ∀ x, φ x ≤ 1 := fun x => (hφr (mem_range_self x)).2
    have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχr (mem_range_self x)).1
    have hI : ∫ x, φ x ≤ δ ^ (K + 1) := by
      have h1 : ∫ x, φ x ≤ ∫ x, U.indicator (1 : (Fin K → ℝ) → ℝ) x := by
        refine integral_mono (hφ.continuous.integrable_of_hasCompactSupport hφc)
          ((integrable_indicator_iff hU.measurableSet).2
            (integrableOn_const (C := (1 : ℝ)) (hUv.trans ENNReal.ofReal_lt_top).ne)) ?_
        intro x
        by_cases hx : x ∈ U
        · simp [hx, hφ1' x]
        · have : φ x = 0 := by
            by_contra h
            have h2 : x ∈ support φ := h
            rw [hφs] at h2
            exact hx h2.1
          simp [hx, this]
      refine h1.trans ?_
      rw [integral_indicator_one hU.measurableSet]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hUv.le
    have h2 := hest φ hφ hφc hφ0 hφ1' δ hδ hδ1 hI
    refine le_trans ?_ ((le_abs_self _).trans h2)
    refine mul_le_mul_of_nonneg_right ?_ hpos.le
    rw [← integral_indicator_one hC.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hC.measurableSet)
      ((hχ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hχc.mul_right) ?_
    intro x
    by_cases hx : x ∈ C
    · simp [hx, (hχ1 x).1 hx, (hφ1 x).1 hx]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      exact mul_nonneg (hχ0 x) (hφ0 x)
  have h0 : ν.real C * κ ≤ 0 := by
    have hlim : Tendsto (fun δ : ℝ => A * δ) (𝓝[>] 0) (𝓝 (A * 0)) :=
      (tendsto_id.const_mul A).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
    exact key δ hδ.1 hδ.2
  have h1 : ν.real C = 0 := le_antisymm (by nlinarith [measureReal_nonneg (μ := ν) (s := C)])
    measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h1

end

/-! ### The pointwise energy inequality -/

section

private theorem energy_alg {w U g r χ χi ε : ℝ} (hw : 0 < w) (hU : 0 ≤ U) (hε : 0 ≤ ε)
    (hr : χ ≠ 0 → |r| ≤ ε * U) :
    1 / 2 * (w * χ ^ 2 * g ^ 2) ≤
      -(((w + U) * g - r) * (2 * χ * χi * (w / (w + U)) - χ ^ 2 * (w / (w + U)) * g)) +
        w * (4 * χi ^ 2 + ε * (χ ^ 2 + χi ^ 2) + ε ^ 2 * χ ^ 2) := by
  have hs : 0 < w + U := by linarith
  by_cases h : χ = 0
  · subst h
    have : 0 ≤ w * (4 * χi ^ 2 + ε * (0 ^ 2 + χi ^ 2) + ε ^ 2 * 0 ^ 2) := by positivity
    simpa using this
  have hr := hr h
  set q := r * (w / (w + U)) with hq
  have hqb : |q| ≤ ε * w := by
    rw [hq, abs_mul, abs_of_pos (div_pos hw hs)]
    calc |r| * (w / (w + U)) ≤ ε * U * (w / (w + U)) := by gcongr
      _ = ε * w * (U / (w + U)) := by ring
      _ ≤ ε * w * 1 := by
        gcongr
        rw [div_le_one hs]; linarith
      _ = ε * w := mul_one _
  have e1 : -(((w + U) * g - r) * (2 * χ * χi * (w / (w + U)) - χ ^ 2 * (w / (w + U)) * g)) =
      w * χ ^ 2 * g ^ 2 - 2 * w * χ * χi * g + q * (2 * χ * χi - χ ^ 2 * g) := by
    rw [hq]
    field_simp
    ring
  rw [e1]
  have h1 : -(ε * w * (2 * |χ * χi| + χ ^ 2 * |g|)) ≤ q * (2 * χ * χi - χ ^ 2 * g) := by
    refine (abs_le.1 ?_).1
    rw [abs_mul]
    refine mul_le_mul hqb ?_ (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (χ ^ 2), abs_of_nonneg (sq_nonneg χ), mul_assoc 2, abs_mul 2, abs_two]
  have h2 : 2 * |χ * χi| ≤ χ ^ 2 + χi ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|χ| - |χi|), sq_abs χ, sq_abs χi]
  have h3 : ε * |g| ≤ g ^ 2 / 4 + ε ^ 2 := by nlinarith [sq_nonneg (|g| / 2 - ε), sq_abs g]
  have h4 : 2 * χ * χi * g ≤ χ ^ 2 * g ^ 2 / 4 + 4 * χi ^ 2 := by
    nlinarith [sq_nonneg (χ * g / 2 - 2 * χi)]
  have h5 : ε * w * (2 * |χ * χi| + χ ^ 2 * |g|) ≤
      w * (ε * (χ ^ 2 + χi ^ 2) + χ ^ 2 * (g ^ 2 / 4 + ε ^ 2)) := by
    have := mul_le_mul_of_nonneg_left h2 hε
    have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg χ)
    have h7 := mul_le_mul_of_nonneg_left (add_le_add this h6) hw.le
    linarith
  have h8 := mul_le_mul_of_nonneg_left h4 hw.le
  linarith

end

/-! ### The mollified equation -/

section

variable {K : ℕ}

private theorem locInt_mul {b u : (Fin K → ℝ) → ℝ} (hb : Continuous b) (hu : LocallyIntegrable u) :
    LocallyIntegrable fun x => b x * u x := by
  rw [locallyIntegrable_iff] at hu ⊢
  exact fun k hk => (hu k hk).continuousOn_mul hb.continuousOn hk

/-- The weak stationary equation for the measure with Lebesgue density `u`. -/
private def DensSol (u : (Fin K → ℝ) → ℝ) (l : ℝ) (b : Fin K → (Fin K → ℝ) → ℝ)
    (w : (Fin K → ℝ) → ℝ) : Prop :=
  ∀ f : (Fin K → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
    ∫ x, (l * f x - ∑ i, (b i x * pd i f x + pd i (pd i f) x)) * u x = l * ∫ x, f x * w x

private theorem pd_reflect (i : Fin K) {m : (Fin K → ℝ) → ℝ} (hm : ContDiff ℝ 1 m)
    (x : Fin K → ℝ) : pd i (fun y => m (x - y)) = fun y => -pd i m (x - y) := by
  ext y
  have := pd_shift i hm 1 x y
  simpa using this

private theorem pd_neg (i : Fin K) (m : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) :
    pd i (fun y => -m y) x = -pd i m x := by
  unfold pd
  rw [fderiv_fun_neg]
  rfl

private theorem cc_reflect {m : (Fin K → ℝ) → ℝ} (hmc : HasCompactSupport m) (x : Fin K → ℝ) :
    HasCompactSupport fun y => m (x - y) :=
  hmc.comp_homeomorph (Homeomorph.subLeft x)

private theorem int_reflect {m g : (Fin K → ℝ) → ℝ} (hm : Continuous m) (hmc : HasCompactSupport m)
    (hg : LocallyIntegrable g) (x : Fin K → ℝ) : Integrable fun y => m (x - y) * g y := by
  have h1 : Continuous fun y => m (x - y) := by fun_prop
  have h := hg.integrable_smul_left_of_hasCompactSupport (g := fun y => m (x - y)) h1
    (cc_reflect hmc x)
  simpa only [smul_eq_mul] using h

private theorem moll_eq {u w : (Fin K → ℝ) → ℝ} {l : ℝ} {b : Fin K → (Fin K → ℝ) → ℝ}
    (H : DensSol u l b w) (hb : ∀ i, Continuous (b i)) (hu : LocallyIntegrable u)
    {m : (Fin K → ℝ) → ℝ} (hm : ContDiff ℝ 2 m) (hmc : HasCompactSupport m) (x : Fin K → ℝ) :
    l * (cv m u x - cv m w x) + ∑ i, pd i (cv m fun y => b i y * u y) x
      - ∑ i, pd i (pd i (cv m u)) x = 0 := by
  have hm1 : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  have hpm : ∀ i, ContDiff ℝ 1 (pd i m) := fun i => pd_contDiff i hm (by norm_num)
  have h := H (fun y => m (x - y)) (by fun_prop) (cc_reflect hmc x)
  have e1 : ∀ i, pd i (fun y => m (x - y)) = fun y => -pd i m (x - y) := fun i =>
    pd_reflect i hm1 x
  have e2 : ∀ i y, pd i (pd i fun y => m (x - y)) y = pd i (pd i m) (x - y) := by
    intro i y
    rw [e1 i, pd_neg, pd_reflect i (hpm i) x, neg_neg]
  have e3 : ∀ i, pd i (cv m fun y => b i y * u y) x = ∫ y, pd i m (x - y) * (b i y * u y) := by
    intro i
    rw [pd_cv i hmc hm1 (locInt_mul (hb i) hu), cv_apply]
  have e4 : ∀ i, pd i (pd i (cv m u)) x = ∫ y, pd i (pd i m) (x - y) * u y := by
    intro i
    have : pd i (cv m u) = cv (pd i m) u := funext fun y => pd_cv i hmc hm1 hu y
    rw [this, pd_cv i (pd_compact i hmc) (hpm i) hu, cv_apply]
  simp only [e3, e4, cv_apply m]
  simp only [e2] at h
  simp only [e1] at h
  have i1 := int_reflect hm.continuous hmc hu x
  have i2 : ∀ i, Integrable fun y => pd i m (x - y) * (b i y * u y) := fun i =>
    int_reflect (hpm i).continuous (pd_compact i hmc) (locInt_mul (hb i) hu) x
  have i3 : ∀ i, Integrable fun y => pd i (pd i m) (x - y) * u y := fun i =>
    int_reflect (pd_continuous i (hpm i)) (pd_compact i (pd_compact i hmc)) hu x
  have e5 : ∀ y, (l * m (x - y) - ∑ i, (b i y * -pd i m (x - y) + pd i (pd i m) (x - y))) * u y =
      l * (m (x - y) * u y) + ∑ i, pd i m (x - y) * (b i y * u y)
        - ∑ i, pd i (pd i m) (x - y) * u y := by
    intro y
    simp only [sub_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    have : ∑ i, b i y * -pd i m (x - y) * u y = -∑ i, pd i m (x - y) * (b i y * u y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  simp only [e5] at h
  have hs1 : Integrable fun y => ∑ i, pd i m (x - y) * (b i y * u y) :=
    integrable_finsetSum _ fun i _ => i2 i
  have hs2 : Integrable fun y => ∑ i, pd i (pd i m) (x - y) * u y :=
    integrable_finsetSum _ fun i _ => i3 i
  have h1 := integral_sub ((i1.const_mul l).add hs1) hs2
  have h2 := integral_add (i1.const_mul l) hs1
  simp only [Pi.add_apply] at h1
  rw [h1, h2, integral_const_mul, integral_finsetSum _ fun i _ => i2 i,
    integral_finsetSum _ fun i _ => i3 i] at h
  linarith

private theorem tested_eq {u w : (Fin K → ℝ) → ℝ} {l : ℝ} {b : Fin K → (Fin K → ℝ) → ℝ}
    (H : DensSol u l b w) (hb : ∀ i, Continuous (b i)) (hu : LocallyIntegrable u)
    (hw : LocallyIntegrable w)
    {m : (Fin K → ℝ) → ℝ} (hm : ContDiff ℝ 2 m) (hmc : HasCompactSupport m)
    {F : (Fin K → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, (l * (cv m u x - cv m w x) * F x +
      ∑ i, (pd i (cv m u) x - cv m (fun y => b i y * u y) x) * pd i F x) = 0 := by
  have hm1 : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  have hU : ContDiff ℝ 2 (cv m u) := cv_contDiff (n := 2) hmc hm hu
  have hW : ContDiff ℝ 2 (cv m w) := cv_contDiff (n := 2) hmc hm hw
  have hB : ∀ i, ContDiff ℝ 1 (cv m fun y => b i y * u y) := fun i =>
    cv_contDiff (n := 1) hmc hm1 (locInt_mul (hb i) hu)
  have hpU : ∀ i, ContDiff ℝ 1 (pd i (cv m u)) := fun i => pd_contDiff i hU (by norm_num)
  let g : Fin K → (Fin K → ℝ) → ℝ := fun i x => pd i (cv m u) x - cv m (fun y => b i y * u y) x
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i => (hpU i).sub (hB i)
  have hpg : ∀ i x, pd i (g i) x =
      pd i (pd i (cv m u)) x - pd i (cv m fun y => b i y * u y) x := by
    intro i x
    have h3 := fderiv_fun_sub (f := pd i (cv m u)) (g := cv m fun y => b i y * u y)
      ((hpU i).differentiable one_ne_zero x) ((hB i).differentiable one_ne_zero x)
    exact congrArg (fun L => L (Pi.single i 1)) h3
  have i1 : Integrable fun x => l * (cv m u x - cv m w x) * F x := by
    have h1 := hU.continuous
    have h2 := hW.continuous
    have h3 := hF.continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hFc.mul_left
  have i2 : ∀ i, Integrable fun x => g i x * pd i F x := fun i =>
    ((hg i).continuous.mul (pd_continuous i hF)).integrable_of_hasCompactSupport
      (pd_compact i hFc).mul_left
  have i3 : ∀ i, Integrable fun x => pd i (g i) x * F x := fun i =>
    ((pd_continuous i (hg i)).mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left
  change ∫ x, (l * (cv m u x - cv m w x) * F x + ∑ i, g i x * pd i F x) = 0
  rw [integral_add i1 (integrable_finsetSum _ fun i _ => i2 i),
    integral_finsetSum _ fun i _ => i2 i]
  simp only [ibp _ (hg _) hF hFc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i3 i, ← sub_eq_add_neg,
    ← integral_sub i1 (integrable_finsetSum _ fun i _ => i3 i)]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  have h := moll_eq H hb hu hm hmc x
  simp only [hpg, Pi.zero_apply]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  linear_combination (F x) * h

end

/-! ### The energy estimate -/

section

variable {K : ℕ}

/-- Formula for the `i`-th partial derivative of `log (1 + U / w)` when `w > 0`, `U ≥ 0`, and
`w`, `U` are differentiable. -/
private noncomputable def gg (w U : (Fin K → ℝ) → ℝ) (i : Fin K) (x : Fin K → ℝ) : ℝ :=
  (pd i U x - pd i w x / w x * U x) / (w x + U x)

private theorem diff_one {f : (Fin K → ℝ) → ℝ} (h : ContDiff ℝ 1 f) : Differentiable ℝ f :=
  h.differentiable one_ne_zero

private theorem gg_continuous {w U : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hU : ContDiff ℝ 1 U)
    (hw0 : ∀ x, 0 < w x) (hs : ∀ x, 0 < w x + U x) (i : Fin K) : Continuous (gg w U i) :=
  ((pd_continuous i hU).sub (((pd_continuous i hw).div hw.continuous fun x =>
    (hw0 x).ne').mul hU.continuous)).div (hw.continuous.add hU.continuous) fun x => (hs x).ne'

private theorem pd_psi {w U : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hU : ContDiff ℝ 1 U)
    (i : Fin K) (x : Fin K → ℝ) (h0 : 0 < w x) (hs : 0 < w x + U x) :
    pd i (fun x => w x / (w x + U x)) x = -(w x / (w x + U x) * gg w U i x) := by
  have h1 : pd i (fun y => w y + U y) x = pd i w x + pd i U x :=
    congrArg (fun L => L (Pi.single i 1)) (fderiv_fun_add (diff_one hw x) (diff_one hU x))
  have h2 := pd_div (g := fun y => w y + U y) i (diff_one hw x)
    ((diff_one hw x).add (diff_one hU x)) hs.ne'
  rw [h2, h1, gg]
  have h4 := hs.ne'
  have h5 := h0.ne'
  field_simp
  ring

private theorem psi_contDiff {w U : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hU : ContDiff ℝ 1 U)
    (hs : ∀ x, 0 < w x + U x) : ContDiff ℝ 1 fun x => w x / (w x + U x) :=
  hw.div (hw.add hU) fun x => (hs x).ne'

private theorem pd_cutpsi {w U χ : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hU : ContDiff ℝ 1 U)
    (hχ : ContDiff ℝ 1 χ) (hw0 : ∀ x, 0 < w x) (hs : ∀ x, 0 < w x + U x)
    (i : Fin K) (x : Fin K → ℝ) :
    pd i (fun x => χ x * χ x * (w x / (w x + U x))) x =
      2 * χ x * pd i χ x * (w x / (w x + U x)) -
        χ x ^ 2 * (w x / (w x + U x)) * gg w U i x := by
  have h1 := pd_mul (f := fun x => χ x * χ x) (g := fun x => w x / (w x + U x)) i
    ((diff_one hχ x).mul (diff_one hχ x)) (diff_one (psi_contDiff hw hU hs) x)
  rw [h1, pd_psi hw hU i x (hw0 x) (hs x), pd_mul i (diff_one hχ x) (diff_one hχ x)]
  ring

private theorem cut_integrable {χ h : (Fin K → ℝ) → ℝ} (hχc : HasCompactSupport χ)
    (hh : Continuous h)
    (h0 : ∀ x, χ x = 0 → (∀ i, pd i χ x = 0) → h x = 0) : Integrable h := by
  refine hh.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := tsupport χ) hχc fun x hx => ?_
  refine h0 x (image_eq_zero_of_notMem_tsupport hx) fun i => ?_
  unfold pd
  rw [fderiv_of_notMem_tsupport ℝ hx]; rfl

private theorem energy_point {w U χ : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 1 w) (hU : ContDiff ℝ 1 U)
    (hχ : ContDiff ℝ 1 χ) (hw0 : ∀ x, 0 < w x) (hU0 : ∀ x, 0 ≤ U x)
    (R : Fin K → (Fin K → ℝ) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ i x, χ x ≠ 0 → |R i x - pd i w x / w x * U x| ≤ ε * U x) (x : Fin K → ℝ) :
    ∑ i, 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) ≤
      -(∑ i, (pd i U x - R i x) * pd i (fun x => χ x * χ x * (w x / (w x + U x))) x) +
        ∑ i, w x * (4 * pd i χ x ^ 2 + ε * (χ x ^ 2 + pd i χ x ^ 2) + ε ^ 2 * χ x ^ 2) := by
  have hs : ∀ x, 0 < w x + U x := fun x => add_pos_of_pos_of_nonneg (hw0 x) (hU0 x)
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h7 := energy_alg (w := w x) (U := U x) (g := gg w U i x)
    (r := R i x - pd i w x / w x * U x) (χ := χ x) (χi := pd i χ x) (hw0 x) (hU0 x) hε (hr i x)
  have h8 : (w x + U x) * gg w U i x - (R i x - pd i w x / w x * U x) = pd i U x - R i x := by
    have : (w x + U x) * gg w U i x = pd i U x - pd i w x / w x * U x :=
      mul_div_cancel₀ _ (hs x).ne'
    rw [this]; ring
  rw [h8] at h7
  rw [pd_cutpsi hw hU hχ hw0 hs]
  exact h7

private theorem energy_int {w U W χ : (Fin K → ℝ) → ℝ} {l : ℝ} (hw : ContDiff ℝ 1 w)
    (hU : ContDiff ℝ 1 U) (hW : Continuous W)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hw0 : ∀ x, 0 < w x) (hU0 : ∀ x, 0 ≤ U x)
    (R : Fin K → (Fin K → ℝ) → ℝ) (hR : ∀ i, Continuous (R i)) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ i x, χ x ≠ 0 → |R i x - pd i w x / w x * U x| ≤ ε * U x)
    (ht : ∀ F : (Fin K → ℝ) → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      ∫ x, (l * (U x - W x) * F x + ∑ i, (pd i U x - R i x) * pd i F x) = 0) :
    ∫ x, ∑ i, 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) ≤
      l * (∫ x, (U x - W x) * (χ x * χ x * (w x / (w x + U x)))) +
        ∫ x, ∑ i, w x * (4 * pd i χ x ^ 2 + ε * (χ x ^ 2 + pd i χ x ^ 2) + ε ^ 2 * χ x ^ 2) := by
  have hs : ∀ x, 0 < w x + U x := fun x => add_pos_of_pos_of_nonneg (hw0 x) (hU0 x)
  let F : (Fin K → ℝ) → ℝ := fun x => χ x * χ x * (w x / (w x + U x))
  have hF : ContDiff ℝ 1 F := (hχ.mul hχ).mul (psi_contDiff hw hU hs)
  have hFc : HasCompactSupport F :=
    (hχc.mul_right (f' := χ)).mul_right (f' := fun x => w x / (w x + U x))
  have cχ := hχ.continuous
  have cU := hU.continuous
  have cw := hw.continuous
  have cF := hF.continuous
  have cpχ := fun i => pd_continuous i hχ
  have cpF := fun i => pd_continuous i hF
  have cpU := fun i => pd_continuous i hU
  have cg := gg_continuous hw hU hw0 hs
  have i1 : Integrable fun x => l * (U x - W x) * F x + ∑ i, (pd i U x - R i x) * pd i F x := by
    refine cut_integrable hχc (by fun_prop) fun x h1 _ => ?_
    have h4 : ∀ i, pd i F x = 0 := fun i => by
      rw [show F = fun x => χ x * χ x * (w x / (w x + U x)) from rfl,
        pd_cutpsi hw hU hχ hw0 hs]
      simp [h1]
    simp [h4, F, h1]
  have i2 : Integrable fun x => (U x - W x) * F x :=
    cut_integrable hχc ((cU.sub hW).mul cF) fun x h1 _ => by simp [F, h1]
  have i3 : Integrable fun x => ∑ i, w x * (4 * pd i χ x ^ 2 + ε * (χ x ^ 2 + pd i χ x ^ 2) +
      ε ^ 2 * χ x ^ 2) :=
    cut_integrable hχc (by fun_prop) fun x h1 h2 => by simp [h1, h2]
  have i4 : Integrable fun x => ∑ i, 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) :=
    cut_integrable hχc (by fun_prop) fun x h1 _ => by simp [h1]
  have h5 : ∫ x, ∑ i, 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) ≤
      ∫ x, ((l * ((U x - W x) * F x) + ∑ i, w x * (4 * pd i χ x ^ 2 +
        ε * (χ x ^ 2 + pd i χ x ^ 2) + ε ^ 2 * χ x ^ 2)) -
        (l * (U x - W x) * F x + ∑ i, (pd i U x - R i x) * pd i F x)) := by
    refine integral_mono i4 (((i2.const_mul l).add i3).sub i1) fun x => ?_
    have h6 := energy_point hw hU hχ hw0 hU0 R hε hr x
    simp only
    linarith
  refine h5.trans (le_of_eq ?_)
  have h7 := integral_sub ((i2.const_mul l).add i3) i1
  have h8 := integral_add (i2.const_mul l) i3
  simp only [Pi.add_apply] at h7
  rw [h7, ht F hF hFc, sub_zero, h8, integral_const_mul]

private theorem test_bound {w U χ f : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 1 w)
    (hU : ContDiff ℝ 1 U) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hw0 : ∀ x, 0 < w x) (hU0 : ∀ x, 0 ≤ U x) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfχ : ∀ x, f x ≠ 0 → χ x = 1) (j : Fin K) {s : ℝ} (hs' : 0 < s) :
    |∫ x, w x / (w x + U x) * pd j f x| ≤ s * (∫ x, f x ^ 2 / w x) +
      1 / (2 * s) * ∫ x, ∑ i, 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) := by
  have hs : ∀ x, 0 < w x + U x := fun x => add_pos_of_pos_of_nonneg (hw0 x) (hU0 x)
  have cχ := hχ.continuous
  have cw := hw.continuous
  have cf := hf.continuous
  have cg := gg_continuous hw hU hw0 hs
  rw [ibp j (psi_contDiff hw hU hs) hf hfc, abs_neg, ← Real.norm_eq_abs]
  have i5 : Integrable fun x => f x ^ 2 / w x :=
    ((cf.pow 2).div cw fun x => (hw0 x).ne').integrable_of_hasCompactSupport
      (hfc.mono fun x hx h1 => hx (by simp [h1]))
  have i6 : Integrable fun x => ∑ i, 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) :=
    cut_integrable hχc (by fun_prop) fun x h1 _ => by simp [h1]
  refine (norm_integral_le_of_norm_le ((i5.const_mul s).add (i6.const_mul (1 / (2 * s))))
    (ae_of_all _ fun x => ?_)).trans (le_of_eq ?_)
  · simp only [Pi.add_apply]
    rw [pd_psi hw hU j x (hw0 x) (hs x)]
    have hw' := hw0 x
    have hψ1 : |w x / (w x + U x)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hw0 x).le (hs x).le)]
      exact (div_le_one (hs x)).2 (by linarith [hU0 x])
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin K)),
        0 ≤ 1 / 2 * (w x * χ x ^ 2 * gg w U i x ^ 2) := fun i _ => by positivity
    by_cases h0 : f x = 0
    · have h1 := Finset.sum_nonneg hnn
      simp only [h0, mul_zero, norm_zero]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) h1)
    · have h1 := Finset.single_le_sum hnn (Finset.mem_univ j)
      rw [hfχ x h0] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (2 * s) by positivity)
      refine le_trans ?_ (add_le_add le_rfl h2)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
      have h3 := mul_le_mul_of_nonneg_right hψ1
        (mul_nonneg (abs_nonneg (gg w U j x)) (abs_nonneg (f x)))
      have h4 : s * (f x ^ 2 / w x) + 1 / (2 * s) * (1 / 2 * (w x * 1 ^ 2 * gg w U j x ^ 2)) -
          |gg w U j x| * |f x| = (2 * s * |f x| - w x * |gg w U j x|) ^ 2 / (4 * s * w x) := by
        rw [← sq_abs (f x), ← sq_abs (gg w U j x)]
        field_simp
        ring
      have h5 : 0 ≤ (2 * s * |f x| - w x * |gg w U j x|) ^ 2 / (4 * s * w x) := by positivity
      linarith
  · have h6 := integral_add (i5.const_mul s) (i6.const_mul (1 / (2 * s)))
    refine h6.trans ?_
    rw [integral_const_mul, integral_const_mul]

end

/-! ### The energy estimate for a mollified solution -/

section

variable {K : ℕ}

private theorem energy {u w : (Fin K → ℝ) → ℝ} {l : ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ x, 0 < w x)
    (H : DensSol u l (fun i x => pd i w x / w x) w) (hu : LocallyIntegrable u)
    {m : (Fin K → ℝ) → ℝ} (hm : ContDiff ℝ 2 m) (hmc : HasCompactSupport m)
    (hU0 : ∀ x, 0 ≤ cv m u x) {χ : (Fin K → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ i x, χ x ≠ 0 → |cv m (fun y => pd i w y / w y * u y) x - pd i w x / w x * cv m u x| ≤
      ε * cv m u x)
    {f : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfχ : ∀ x, f x ≠ 0 → χ x = 1) (j : Fin K) {s : ℝ} (hs : 0 < s) :
    |∫ x, w x / (w x + cv m u x) * pd j f x| ≤ s * (∫ x, f x ^ 2 / w x) + 1 / (2 * s) *
      (l * (∫ x, (cv m u x - cv m w x) * (χ x * χ x * (w x / (w x + cv m u x)))) +
        ∫ x, ∑ i, w x * (4 * pd i χ x ^ 2 + ε * (χ x ^ 2 + pd i χ x ^ 2) + ε ^ 2 * χ x ^ 2)) := by
  have hb : ∀ i : Fin K, Continuous fun x => pd i w x / w x := fun i =>
    (pd_continuous i (hw.of_le (by norm_num))).div hw.continuous fun x => (hw0 x).ne'
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hwl := hw.continuous.locallyIntegrable (μ := volume)
  have hm1 : ContDiff ℝ 1 m := hm.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 (cv m u) := cv_contDiff (n := 1) hmc hm1 hu
  have hW : ContDiff ℝ 1 (cv m w) := cv_contDiff (n := 1) hmc hm1 hwl
  have hR : ∀ i : Fin K, ContDiff ℝ 1 (cv m fun y => pd i w y / w y * u y) := fun i =>
    cv_contDiff (n := 1) hmc hm1 (locInt_mul (hb i) hu)
  have hE := energy_int hw1 hU1 hW.continuous hχ hχc hw0 hU0
    (fun i => cv m fun y => pd i w y / w y * u y) (fun i => (hR i).continuous) hε hr
    (fun F hF hFc => tested_eq H hb hu hwl hm hmc hF hFc)
  refine (test_bound hw1 hU1 hχ hχc hw0 hU0 hf hfc hfχ j hs).trans ?_
  gcongr

end

/-! ### Shrinking mollifiers -/

section

variable {K : ℕ}

private theorem cv_int_bump (φ : ContDiffBump (0 : Fin K → ℝ)) {g : (Fin K → ℝ) → ℝ}
    (hg : LocallyIntegrable g) (x : Fin K → ℝ) :
    Integrable fun y => φ.normed volume (x - y) * g y := by
  have h1 : Continuous fun y => φ.normed volume (x - y) :=
    φ.continuous_normed.comp (continuous_const.sub continuous_id)
  have h := hg.integrable_smul_left_of_hasCompactSupport
    (g := fun y => φ.normed volume (x - y)) h1
    (φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x))
  simpa only [smul_eq_mul] using h

private theorem cv_bump_le (φ : ContDiffBump (0 : Fin K → ℝ)) {g h : (Fin K → ℝ) → ℝ} {c : ℝ}
    (hg : LocallyIntegrable g) (x : Fin K → ℝ)
    (hgh : ∀ y, ‖x - y‖ < φ.rOut → |h y| ≤ c * g y) :
    |cv (φ.normed volume) h x| ≤ c * cv (φ.normed volume) g x := by
  rw [cv_apply, cv_apply, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((cv_int_bump φ hg x).const_mul c) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed _)]
  by_cases hy : φ.normed volume (x - y) = 0
  · simp [hy]
  · have h1 : x - y ∈ support (φ.normed volume) := hy
    rw [φ.support_normed_eq] at h1
    have h2 := hgh y (by simpa using h1)
    have h3 := mul_le_mul_of_nonneg_left h2 (φ.nonneg_normed (μ := volume) (x - y))
    linarith

private theorem cv_bump_const (φ : ContDiffBump (0 : Fin K → ℝ)) (c : ℝ) (x : Fin K → ℝ) :
    cv (φ.normed volume) (fun _ => c) x = c := by
  rw [cv_apply, integral_mul_const, integral_sub_left_eq_self (fun y => φ.normed volume y)
    volume x, φ.integral_normed, one_mul]

private theorem comm_bound {b : (Fin K → ℝ) → ℝ} (hb : ContDiff ℝ 1 b) (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ (φ : ContDiffBump (0 : Fin K → ℝ)) (u : (Fin K → ℝ) → ℝ),
      φ.rOut ≤ 1 → LocallyIntegrable u → (∀ y, 0 ≤ u y) → ∀ x ∈ Metric.closedBall 0 R,
        |cv (φ.normed volume) (fun y => b y * u y) x - b x * cv (φ.normed volume) u x| ≤
          L * φ.rOut * cv (φ.normed volume) u x := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Fin K → ℝ) (R + 1)).exists_bound_of_continuousOn
    (hb.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L 0, le_max_right _ _, fun φ u hφ hu hu0 x hx => ?_⟩
  have hbu : LocallyIntegrable fun y => b y * u y := by
    rw [locallyIntegrable_iff] at hu ⊢
    exact fun k hk => (hu k hk).continuousOn_mul hb.continuous.continuousOn hk
  have e1 : cv (φ.normed volume) (fun y => b y * u y) x - b x * cv (φ.normed volume) u x =
      cv (φ.normed volume) (fun y => (b y - b x) * u y) x := by
    rw [cv_apply, cv_apply, cv_apply, ← integral_const_mul,
      ← integral_sub (cv_int_bump φ hbu x) ((cv_int_bump φ hu x).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  rw [e1]
  refine cv_bump_le φ hu x fun y hy => ?_
  rw [abs_mul, abs_of_nonneg (hu0 y)]
  refine mul_le_mul_of_nonneg_right ?_ (hu0 y)
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have hx1 : x ∈ Metric.closedBall (0 : Fin K → ℝ) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  have hy1 : y ∈ Metric.closedBall (0 : Fin K → ℝ) (R + 1) := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    have : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have := norm_sub_le x (x - y)
      simpa using this
    linarith
  have h1 := (convex_closedBall (0 : Fin K → ℝ) (R + 1)).norm_image_sub_le_of_norm_fderiv_le
    (f := b) (C := max L 0) (𝕜 := ℝ) (fun z _ => hb.differentiable one_ne_zero z)
    (fun z hz => (hL z hz).trans (le_max_left _ _)) hx1 hy1
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  rw [norm_sub_rev]
  exact hy.le

/-- Smooth bumps at the origin with radii `1 / (n + 2)` and `2 / (n + 2)`. -/
private noncomputable def bp (K : ℕ) (n : ℕ) : ContDiffBump (0 : Fin K → ℝ) where
  rIn := 1 / (n + 2)
  rOut := 2 / (n + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private theorem bp_le (n : ℕ) : (bp K n).rOut ≤ 1 := by
  change (2 : ℝ) / (n + 2) ≤ 1
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private theorem bp_tendsto : Tendsto (fun n => (bp K n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (2 : ℝ) / (n + 2)) atTop (𝓝 0)
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

private theorem bp_ae {g : (Fin K → ℝ) → ℝ} (hg : LocallyIntegrable g) :
    ∀ᵐ x, Tendsto (fun n => cv ((bp K n).normed volume) g x) atTop (𝓝 (g x)) := by
  refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) bp_tendsto
    (Eventually.of_forall fun n => le_of_eq ?_) hg
  change (2 : ℝ) / (n + 2) = 2 * (1 / (n + 2))
  ring

end

/-! ### The energy estimate for the density -/

section

variable {K : ℕ}

/-- The energy bound for the density `u`, after the mollification scale tends to zero. -/
private theorem limit_grad {u w : (Fin K → ℝ) → ℝ} {l : ℝ} (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ x, 0 < w x)
    (H : DensSol u l (fun i x => pd i w x / w x) w) (hu : LocallyIntegrable u)
    (hu0 : ∀ x, 0 ≤ u x) {χ : (Fin K → ℝ) → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ)
    {f : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfχ : ∀ x, f x ≠ 0 → χ x = 1) (j : Fin K) {s : ℝ} (hs : 0 < s) :
    |∫ x, w x / (w x + u x) * pd j f x| ≤ s * (∫ x, f x ^ 2 / w x) + 1 / (2 * s) *
      (l * (∫ x, (u x - w x) * (χ x * χ x * (w x / (w x + u x)))) +
        ∫ x, ∑ i, w x * (4 * pd i χ x ^ 2)) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hbC : ∀ i : Fin K, ContDiff ℝ 1 fun x => pd i w x / w x := fun i =>
    (pd_contDiff i hw (by norm_num)).div hw1 fun x => (hw0 x).ne'
  obtain ⟨R, hR⟩ := hχc.isBounded.subset_closedBall (0 : Fin K → ℝ)
  have hχR : ∀ x, χ x ≠ 0 → x ∈ Metric.closedBall (0 : Fin K → ℝ) R := fun x hx =>
    hR (subset_tsupport χ hx)
  choose L hL0 hL using fun i => comm_bound (hbC i) R
  let L' := ∑ i, L i
  have hL' : 0 ≤ L' := Finset.sum_nonneg fun i _ => hL0 i
  let m : ℕ → (Fin K → ℝ) → ℝ := fun n => (bp K n).normed volume
  let U : ℕ → (Fin K → ℝ) → ℝ := fun n => cv (m n) u
  let W : ℕ → (Fin K → ℝ) → ℝ := fun n => cv (m n) w
  let ε : ℕ → ℝ := fun n => L' * (bp K n).rOut
  have hm : ∀ n, ContDiff ℝ 2 (m n) := fun n => (bp K n).contDiff_normed
  have hmc : ∀ n, HasCompactSupport (m n) := fun n => (bp K n).hasCompactSupport_normed
  have hU0 : ∀ n x, 0 ≤ U n x := fun n x => by
    simp only [U, cv_apply]
    exact integral_nonneg fun y => mul_nonneg ((bp K n).nonneg_normed _) (hu0 y)
  have hε0 : ∀ n, 0 ≤ ε n := fun n => mul_nonneg hL' (bp K n).rOut_pos.le
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := (bp_tendsto (K := K)).const_mul L'
    rwa [mul_zero] at this
  have key := fun n => energy hw hw0 H hu (hm n) (hmc n) (hU0 n) hχ hχc (hε0 n)
    (fun i x hx => by
      refine (hL i (bp K n) u (bp_le n) hu hu0 x (hχR x hx)).trans ?_
      have h1 : L i ≤ L' := Finset.single_le_sum (fun i _ => hL0 i) (Finset.mem_univ i)
      have h2 := hU0 n x
      have h3 := (bp K n).rOut_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h3) h2)
    hf hfc hfχ j hs
  have hUt : ∀ᵐ x, Tendsto (fun n => U n x) atTop (𝓝 (u x)) := bp_ae hu
  have hWt : ∀ᵐ x, Tendsto (fun n => W n x) atTop (𝓝 (w x)) :=
    bp_ae hw.continuous.locallyIntegrable
  have hpos : ∀ n x, 0 < w x + U n x := fun n x => add_pos_of_pos_of_nonneg (hw0 x) (hU0 n x)
  have hpos' : ∀ x, 0 < w x + u x := fun x => add_pos_of_pos_of_nonneg (hw0 x) (hu0 x)
  have hUc : ∀ n, Continuous (U n) := fun n =>
    (cv_contDiff (n := 0) (hmc n) ((hm n).of_le (by norm_num)) hu).continuous
  have hWc : ∀ n, Continuous (W n) := fun n =>
    (cv_contDiff (n := 0) (hmc n) ((hm n).of_le (by norm_num))
      hw.continuous.locallyIntegrable).continuous
  have hψc : ∀ n, Continuous fun x => w x / (w x + U n x) := fun n =>
    hw.continuous.div (hw.continuous.add (hUc n)) fun x => (hpos n x).ne'
  have hψ0 : ∀ n x, 0 ≤ w x / (w x + U n x) := fun n x => div_nonneg (hw0 x).le (hpos n x).le
  have hψ1 : ∀ n x, w x / (w x + U n x) ≤ 1 := fun n x =>
    (div_le_one (hpos n x)).2 (by linarith [hU0 n x])
  have cχ := hχ.continuous
  have cw := hw.continuous
  have cpχ := fun i => pd_continuous i hχ
  -- left side
  have lim1 : Tendsto (fun n => ∫ x, w x / (w x + U n x) * pd j f x) atTop
      (𝓝 (∫ x, w x / (w x + u x) * pd j f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |pd j f x|)
      (fun n => ((hψc n).mul (pd_continuous j hf)).aestronglyMeasurable)
      ((pd_continuous j hf).abs.integrable_of_hasCompactSupport (pd_compact j hfc).abs)
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 n x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 n x)
    · filter_upwards [hUt] with x hx
      exact (tendsto_const_nhds.div (tendsto_const_nhds.add hx) (hpos' x).ne').mul_const _
  -- first term on the right
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin K → ℝ) (R + 1)).exists_bound_of_continuousOn
    cw.continuousOn
  have hWb : ∀ n x, χ x ≠ 0 → |W n x| ≤ M := by
    intro n x hx
    have h1 := cv_bump_le (bp K n) (g := fun _ => (1 : ℝ)) (h := w) (c := M)
      (locallyIntegrable_const _) x (fun y hy => ?_)
    · rwa [cv_bump_const, mul_one] at h1
    · rw [mul_one]
      refine hM y ?_
      have h2 : ‖x‖ ≤ R := by simpa using hχR x hx
      have h3 := norm_sub_le x (x - y)
      have h4 := bp_le (K := K) n
      simp only [sub_sub_cancel] at h3
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
  have lim2 : Tendsto (fun n => ∫ x, (U n x - W n x) * (χ x * χ x * (w x / (w x + U n x)))) atTop
      (𝓝 (∫ x, (u x - w x) * (χ x * χ x * (w x / (w x + u x))))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (w x + M) * (χ x * χ x))
      (fun n => (((hUc n).sub (hWc n)).mul ((cχ.mul cχ).mul (hψc n))).aestronglyMeasurable)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (hχc.mul_right (f' := χ)).mul_left)
      (fun n => ae_of_all _ fun x => ?_) ?_
    · by_cases hx : χ x = 0
      · simp [hx]
      · have h1 : (U n x - W n x) * (χ x * χ x * (w x / (w x + U n x))) =
          (U n x * (w x / (w x + U n x)) - W n x * (w x / (w x + U n x))) * (χ x * χ x) := by ring
        rw [h1, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_self_nonneg (χ x))]
        refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_))
          (mul_self_nonneg _)
        · rw [abs_of_nonneg (mul_nonneg (hU0 n x) (hψ0 n x)), ← mul_div_assoc,
            div_le_iff₀ (hpos n x)]
          nlinarith [hw0 x, hU0 n x]
        · rw [abs_mul, abs_of_nonneg (hψ0 n x)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hψ1 n x)).trans (hWb n x hx)
    · filter_upwards [hUt, hWt] with x hx hx'
      exact (hx.sub hx').mul ((tendsto_const_nhds.div (tendsto_const_nhds.add hx)
        (hpos' x).ne').const_mul _)
  -- second term on the right
  have hcs : ∀ {h : (Fin K → ℝ) → ℝ}, Continuous h → (∀ x, χ x = 0 →
      (∀ i, pd i χ x = 0) → h x = 0) →
      Integrable h := by
    intro h hh h0
    refine hh.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := tsupport χ) hχc fun x hx => ?_
    refine h0 x (image_eq_zero_of_notMem_tsupport hx) fun i => ?_
    unfold pd
    rw [fderiv_of_notMem_tsupport ℝ hx]; rfl
  have lim3 : Tendsto (fun n => ∫ x, ∑ i, w x * (4 * pd i χ x ^ 2 +
      ε n * (χ x ^ 2 + pd i χ x ^ 2) + ε n ^ 2 * χ x ^ 2)) atTop
      (𝓝 (∫ x, ∑ i, w x * (4 * pd i χ x ^ 2))) := by
    have i1 : Integrable fun x => ∑ i, w x * (4 * pd i χ x ^ 2) :=
      hcs (by fun_prop) fun x h1 h2 => by simp [h2]
    have i2 : Integrable fun x => ∑ i, w x * (χ x ^ 2 + pd i χ x ^ 2) :=
      hcs (by fun_prop) fun x h1 h2 => by simp [h1, h2]
    have i3 : Integrable fun x => ∑ _i : Fin K, w x * χ x ^ 2 :=
      hcs (by fun_prop) fun x h1 h2 => by simp [h1]
    have e1 : ∀ n, ∫ x, ∑ i, w x * (4 * pd i χ x ^ 2 +
        ε n * (χ x ^ 2 + pd i χ x ^ 2) + ε n ^ 2 * χ x ^ 2) =
        (∫ x, ∑ i, w x * (4 * pd i χ x ^ 2)) + ε n * (∫ x, ∑ i, w x * (χ x ^ 2 + pd i χ x ^ 2))
          + ε n ^ 2 * ∫ x, ∑ _i : Fin K, w x * χ x ^ 2 := by
      intro n
      rw [← integral_const_mul, ← integral_const_mul]
      have h1 := integral_add (i1.add (i2.const_mul (ε n))) (i3.const_mul (ε n ^ 2))
      have h2 := integral_add i1 (i2.const_mul (ε n))
      refine Eq.trans ?_ (h1.trans (congrArg (· + _) h2))
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e1]
    have h1 := ((hεt.mul_const (∫ x, ∑ i, w x * (χ x ^ 2 + pd i χ x ^ 2))).const_add
      (∫ x, ∑ i, w x * (4 * pd i χ x ^ 2))).add
        ((hεt.pow 2).mul_const (∫ x, ∑ _i : Fin K, w x * χ x ^ 2))
    simpa using h1
  exact le_of_tendsto_of_tendsto' lim1.abs
    ((((lim2.const_mul l).add lim3).const_mul (1 / (2 * s))).const_add _) key

end

/-! ### The density ratio has zero weak gradient -/

section

variable {K : ℕ}

private theorem pd_scale (i : Fin K) {φ : (Fin K → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (c : ℝ)
    (x : Fin K → ℝ) : pd i (fun x => φ (c • x)) x = c * pd i φ (c • x) := by
  have h1 : HasFDerivAt (fun x : Fin K → ℝ => c • x)
      (c • ContinuousLinearMap.id ℝ (Fin K → ℝ)) x := (hasFDerivAt_id x).const_smul c
  have h2 := ((hφ.differentiable one_ne_zero (c • x)).hasFDerivAt).comp x h1
  unfold pd
  refine (congrArg (fun L => L (Pi.single i 1)) h2.fderiv).trans ?_
  simp

private theorem mass_term {u w : (Fin K → ℝ) → ℝ} (hw0 : ∀ x, 0 < w x) (hwi : Integrable w)
    (hui : Integrable u) (hu0 : ∀ x, 0 ≤ u x) (hmass : ∫ x, u x = ∫ x, w x)
    (hint : Integrable fun x => (u x - w x) * (w x / (w x + u x))) :
    ∫ x, (u x - w x) * (w x / (w x + u x)) ≤ 0 := by
  have h1 : ∫ x, (u x - w x) * (w x / (w x + u x)) ≤ ∫ x, 1 / 2 * (u x - w x) := by
    refine integral_mono hint ((hui.sub hwi).const_mul (1 / 2)) fun x => ?_
    have hs : 0 < w x + u x := add_pos_of_pos_of_nonneg (hw0 x) (hu0 x)
    have h2 : 1 / 2 * (u x - w x) - (u x - w x) * (w x / (w x + u x)) =
        (u x - w x) ^ 2 / (2 * (w x + u x)) := by
      field_simp
      ring
    have h3 : 0 ≤ (u x - w x) ^ 2 / (2 * (w x + u x)) := by positivity
    simp only
    linarith
  rw [integral_const_mul, integral_sub hui hwi, hmass, sub_self, mul_zero] at h1
  exact h1

/-- Let `w` be positive, integrable and `C²`, and let `l ≥ 0`. If `u` is nonnegative and
integrable, solves the weak equation with drift `∇w / w` and has the mass of `w`, then
`w / (w + u)` has zero weak gradient. -/
private theorem grad_zero {u w : (Fin K → ℝ) → ℝ} {l : ℝ} (hl : 0 ≤ l) (hw : ContDiff ℝ 2 w)
    (hw0 : ∀ x, 0 < w x) (hwi : Integrable w)
    (H : DensSol u l (fun i x => pd i w x / w x) w) (hui : Integrable u)
    (hu0 : ∀ x, 0 ≤ u x) (hmass : ∫ x, u x = ∫ x, w x)
    {f : (Fin K → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (j : Fin K) :
    ∫ x, w x / (w x + u x) * pd j f x = 0 := by
  let β : ContDiffBump (0 : Fin K → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ 1 β := β.contDiff
  let c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hct : Tendsto c atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [c, one_div] using this
  let χ : ℕ → (Fin K → ℝ) → ℝ := fun n x => β (c n • x)
  have hχ : ∀ n, ContDiff ℝ 1 (χ n) := fun n => hβ.comp (contDiff_const_smul (c n))
  have hχc : ∀ n, HasCompactSupport (χ n) := fun n =>
    β.hasCompactSupport.comp_smul (hc0 n).ne'
  have hχ0 : ∀ n x, 0 ≤ χ n x := fun n x => β.nonneg
  have hχ1 : ∀ n x, χ n x ≤ 1 := fun n x => β.le_one
  obtain ⟨M, hM, hMβ⟩ := exists_bound_fin (fun i => pd_continuous i hβ)
    (fun i => pd_compact i β.hasCompactSupport)
  have hpχ : ∀ n i x, |pd i (χ n) x| ≤ c n * M := by
    intro n i x
    rw [pd_scale i hβ (c n) x, abs_mul, abs_of_pos (hc0 n)]
    exact mul_le_mul_of_nonneg_left (hMβ i _) (hc0 n).le
  have hs0 : ∀ x, 0 < w x + u x := fun x => add_pos_of_pos_of_nonneg (hw0 x) (hu0 x)
  have hψ0 : ∀ x, 0 ≤ w x / (w x + u x) := fun x => div_nonneg (hw0 x).le (hs0 x).le
  have hψ1 : ∀ x, w x / (w x + u x) ≤ 1 := fun x =>
    (div_le_one (hs0 x)).2 (by linarith [hu0 x])
  have hψm : AEStronglyMeasurable (fun x => w x / (w x + u x)) :=
    (hw.continuous.aemeasurable.div (hw.continuous.aemeasurable.add
      hui.aemeasurable)).aestronglyMeasurable
  have hJi : Integrable fun x => (u x - w x) * (w x / (w x + u x)) :=
    (hui.sub hwi).mul_bdd (c := 1) hψm (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 x)]; exact hψ1 x)
  have hJ := mass_term hw0 hwi hui hu0 hmass hJi
  -- the two limits
  have lim1 : Tendsto (fun n => ∫ x, (u x - w x) * (χ n x * χ n x * (w x / (w x + u x)))) atTop
      (𝓝 (∫ x, (u x - w x) * (w x / (w x + u x)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |(u x - w x) * (w x / (w x + u x))|) (fun n => ?_) hJi.abs
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (hui.sub hwi).aestronglyMeasurable.mul
        ((((hχ n).continuous.mul (hχ n).continuous).aestronglyMeasurable).mul hψm)
    · have h1 : (u x - w x) * (χ n x * χ n x * (w x / (w x + u x))) =
          (χ n x * χ n x) * ((u x - w x) * (w x / (w x + u x))) := by ring
      rw [h1, norm_mul, Real.norm_eq_abs ((u x - w x) * _), Real.norm_eq_abs,
        abs_of_nonneg (mul_self_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hχ0 n x, hχ1 n x])
    · have h1 : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
        have h2 : Tendsto (fun n => β (c n • x)) atTop (𝓝 (β ((0 : ℝ) • x))) :=
          (hβ.continuous.tendsto _).comp (hct.smul_const x)
        rwa [zero_smul, β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)] at h2
      have h3 := ((h1.mul h1).mul_const (w x / (w x + u x))).const_mul (u x - w x)
      simpa using h3
  have hQ : ∀ n, ∫ x, ∑ i, w x * (4 * pd i (χ n) x ^ 2) ≤
      (K * (4 * (c n * M) ^ 2)) * ∫ x, w x := by
    intro n
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (hwi.const_mul _)
      (ae_of_all _ fun x => ?_)
    · exact Finset.sum_nonneg fun i _ => by have := hw0 x; positivity
    · have h1 : ∀ i ∈ (Finset.univ : Finset (Fin K)),
          w x * (4 * pd i (χ n) x ^ 2) ≤ w x * (4 * (c n * M) ^ 2) := by
        intro i _
        have h2 := hpχ n i x
        have h3 : pd i (χ n) x ^ 2 ≤ (c n * M) ^ 2 := by
          rw [← sq_abs]; gcongr
        have := hw0 x
        gcongr
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      simp
      ring
  have lim2 : Tendsto (fun n => (K * (4 * (c n * M) ^ 2)) * ∫ x, w x) atTop (𝓝 0) := by
    have := ((((hct.mul_const M).pow 2).const_mul 4).const_mul (K : ℝ)).mul_const (∫ x, w x)
    simpa using this
  -- pass to the limit in the energy bound
  have key : ∀ s, 0 < s → |∫ x, w x / (w x + u x) * pd j f x| ≤ s * ∫ x, f x ^ 2 / w x := by
    intro s hs
    obtain ⟨R, hR⟩ := hfc.isBounded.subset_closedBall (0 : Fin K → ℝ)
    have hlim := ((((lim1.const_mul l).add lim2).const_mul (1 / (2 * s))).const_add
      (s * ∫ x, f x ^ 2 / w x))
    refine (ge_of_tendsto hlim ?_).trans ?_
    · filter_upwards [eventually_ge_atTop ⌈R⌉₊] with n hn
      refine (limit_grad hw hw0 H hui.locallyIntegrable hu0 (hχ n) (hχc n) hf hfc
        (fun x hx => ?_) j hs).trans ?_
      · refine β.one_of_mem_closedBall ?_
        have h1 : ‖x‖ ≤ R := by simpa using hR (subset_tsupport f hx)
        have h2 : R ≤ n := Nat.ceil_le.1 hn
        change c n • x ∈ Metric.closedBall 0 1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 n)]
        calc c n * ‖x‖ ≤ c n * (n + 1) := by gcongr; linarith
          _ = 1 := inv_mul_cancel₀ (by positivity)
      · have := hQ n
        gcongr
    · have h1 : l * (∫ x, (u x - w x) * (w x / (w x + u x))) + 0 ≤ 0 := by
        rw [add_zero]; exact mul_nonpos_of_nonneg_of_nonpos hl hJ
      have h2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 / (2 * s) by positivity) h1
      linarith
  have hlim : Tendsto (fun s : ℝ => s * ∫ x, f x ^ 2 / w x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s * ∫ x, f x ^ 2 / w x) (𝓝 0) (𝓝 (0 * ∫ x, f x ^ 2 / w x)) :=
      tendsto_id.mul_const _
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : |∫ x, w x / (w x + u x) * pd j f x| ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact key s hs
  exact abs_nonpos_iff.1 h0

end

/-! ### Zero weak gradient implies constancy -/

section

variable {K : ℕ}

private theorem fderiv_zero_of_pd {f : (Fin K → ℝ) → ℝ} {x : Fin K → ℝ} (h : ∀ i, pd i f x = 0) :
    fderiv ℝ f x = 0 := by
  have h1 := LinearMap.pi_ext (f := (fderiv ℝ f x).toLinearMap) (g := 0) fun i c => by
    have h2 : (Pi.single i c : Fin K → ℝ) = c • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have h3 : fderiv ℝ f x (Pi.single i 1) = 0 := h i
    simp [h2, h3]
  ext v
  exact congrArg (fun L => L v) h1

/-- A locally integrable function with zero weak gradient is almost everywhere constant. -/
private theorem const_of_weak_grad {ψ : (Fin K → ℝ) → ℝ} (hψ : LocallyIntegrable ψ)
    (h : ∀ (j : Fin K) (f : (Fin K → ℝ) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∫ x, ψ x * pd j f x = 0) : ∃ c, ∀ᵐ x, ψ x = c := by
  let m : ℕ → (Fin K → ℝ) → ℝ := fun n => (bp K n).normed volume
  have hm : ∀ n, ContDiff ℝ 1 (m n) := fun n => (bp K n).contDiff_normed
  have hmc : ∀ n, HasCompactSupport (m n) := fun n => (bp K n).hasCompactSupport_normed
  have h1 : ∀ n x, cv (m n) ψ x = cv (m n) ψ 0 := by
    intro n x
    have hd : Differentiable ℝ (cv (m n) ψ) :=
      (cv_contDiff (n := 1) (hmc n) (hm n) hψ).differentiable (by simp)
    refine is_const_of_fderiv_eq_zero hd (fun y => fderiv_zero_of_pd fun i => ?_) x 0
    rw [pd_cv i (hmc n) (hm n) hψ, cv_apply]
    have h2 := h i (fun z => m n (y - z)) ((hm n).comp (contDiff_const.sub contDiff_id))
      ((hmc n).comp_homeomorph (Homeomorph.subLeft y))
    have h3 : pd i (fun z => m n (y - z)) = fun z => -pd i (m n) (y - z) := by
      ext z
      simpa using pd_shift i (hm n) 1 y z
    rw [h3] at h2
    rw [← neg_eq_zero, ← integral_neg, ← h2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring
  have h2 := bp_ae hψ
  obtain ⟨x0, hx0⟩ := h2.exists
  refine ⟨ψ x0, ?_⟩
  filter_upwards [h2] with x hx
  refine tendsto_nhds_unique hx (hx0.congr fun n => ?_)
  rw [h1 n x, h1 n x0]

end

/-! ### Uniqueness of the stationary density -/

section

variable {K : ℕ}

private theorem integral_dens {w : (Fin K → ℝ) → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (h : (Fin K → ℝ) → ℝ) :
    ∫ x, h x ∂(volume.withDensity fun x => ENNReal.ofReal (w x)) = ∫ x, h x * w x := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hw0 x).le, mul_comm]

private theorem dens_prob {w : (Fin K → ℝ) → ℝ} (hw0 : ∀ x, 0 < w x) (hwi : Integrable w)
    (hw1 : ∫ x, w x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (w x)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ fun x => (hw0 x).le), hw1]
  simp

/-- Let `w` be positive, integrable and `C²` with integral `1`, and let `l ≥ 0`. The only
probability measure that solves the weak stationary equation with drift `∇w / w` has density
`w`. -/
private theorem weakSol_unique {ν : Measure (Fin K → ℝ)} [IsProbabilityMeasure ν] {l : ℝ}
    (hl : 0 ≤ l)
    {w : (Fin K → ℝ) → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ x, 0 < w x) (hwi : Integrable w)
    (hw1 : ∫ x, w x = 1) (H : WeakSol ν l (fun i x => pd i w x / w x) w) :
    ν = volume.withDensity fun x => ENNReal.ofReal (w x) := by
  have hb : ∀ i : Fin K, Continuous fun x => pd i w x / w x := fun i =>
    (pd_continuous i (hw.of_le (by norm_num))).div hw.continuous fun x => (hw0 x).ne'
  have hac : ν ≪ volume := ac_of_weakSol H hb hwi
  let u : (Fin K → ℝ) → ℝ := fun x => (ν.rnDeriv volume x).toReal
  have hu0 : ∀ x, 0 ≤ u x := fun x => ENNReal.toReal_nonneg
  have hui : Integrable u := Measure.integrable_toReal_rnDeriv
  have hu1 : ∫ x, u x = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac]
    simp
  have hD : DensSol u l (fun i x => pd i w x / w x) w := by
    intro f hf hfc
    rw [← H f hf hfc, ← integral_rnDeriv_smul hac]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul, u]
    ring
  have hs0 : ∀ x, 0 < w x + u x := fun x => add_pos_of_pos_of_nonneg (hw0 x) (hu0 x)
  have hψi : LocallyIntegrable fun x => w x / (w x + u x) := by
    have hm : AEStronglyMeasurable (fun x => w x / (w x + u x)) :=
      (hw.continuous.aemeasurable.div (hw.continuous.aemeasurable.add
        hui.aemeasurable)).aestronglyMeasurable
    refine (locallyIntegrable_const (1 : ℝ)).mono hm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw0 x).le (hs0 x).le), norm_one]
    exact (div_le_one (hs0 x)).2 (by linarith [hu0 x])
  obtain ⟨c, hc⟩ := const_of_weak_grad hψi fun j f hf hfc =>
    grad_zero hl hw hw0 hwi hD hui hu0 (hu1.trans hw1.symm) hf hfc j
  obtain ⟨x0, hx0⟩ := hc.exists
  have hc0 : 0 < c := by rw [← hx0]; exact div_pos (hw0 x0) (hs0 x0)
  have h1 : ∀ᵐ x, u x = (1 / c - 1) * w x := by
    filter_upwards [hc] with x hx
    rw [div_eq_iff (hs0 x).ne'] at hx
    field_simp
    linarith
  have h2 : 1 / c - 1 = 1 := by
    have h3 := integral_congr_ae h1
    rw [hu1, integral_const_mul, hw1, mul_one] at h3
    exact h3.symm
  rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
  refine withDensity_congr_ae ?_
  filter_upwards [h1, Measure.rnDeriv_lt_top ν volume] with x hx hx'
  rw [h2, one_mul] at hx
  rw [← hx, ENNReal.ofReal_toReal hx'.ne]

end

/-! ### The one-point laws of a martingale-problem solution -/

section

variable {E Ω : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] [mΩ : MeasurableSpace Ω]

omit [TopologicalSpace.PseudoMetrizableSpace E] in
private theorem law_continuous (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω)
    (g : E → ℝ) (hg : Continuous g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Continuous fun t => ∫ ω, g (X t ω) ∂P := by
  refine continuous_of_dominated (bound := fun _ => C) (fun t => ?_) (fun t => ?_)
    (integrable_const _) ?_
  · exact (hg.measurable.comp (hXm t)).aestronglyMeasurable
  · exact ae_of_all _ fun ω => hC _
  · filter_upwards [hXc] with ω hω
    exact hg.comp hω

omit [TopologicalSpace.PseudoMetrizableSpace E] in
private theorem dynkin (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E) (θ : E)
    (hXm : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = θ) (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
    (Cf Cg : ℝ) (hCf : ∀ x, |f x| ≤ Cf) (hCg : ∀ x, |g x| ≤ Cg) (t : ℝ≥0)
    (hM : ∫ ω, (f (X t ω) - f (X 0 ω) - ∫ u in (0 : ℝ)..t, g (X u.toNNReal ω)) ∂P = 0) :
    ∫ ω, f (X t ω) ∂P = f θ + ∫ u in (0 : ℝ)..t, ∫ ω, g (X u.toNNReal ω) ∂P := by
  classical
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hXc)
  let Y : ℝ≥0 → Ω → E := fun s ω => if ω ∈ N then θ else X s ω
  have hYm : ∀ s, Measurable (Y s) := fun s => Measurable.ite hNm measurable_const (hXm s)
  have hYc : ∀ ω, Continuous fun s => Y s ω := by
    intro ω
    by_cases h : ω ∈ N
    · simp only [Y, h, ite_true]; exact continuous_const
    · simp only [Y, h, ite_false]
      by_contra h'
      exact h (hNsub h')
  have hXY : ∀ᵐ ω ∂P, ∀ s, X s ω = Y s ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω s
    simp [Y, hω]
  have hgY : Measurable (uncurry fun (u : ℝ) ω => g (Y u.toNNReal ω)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => hg.comp ((hYc ω).comp continuous_real_toNNReal))
      (fun u => hg.measurable.comp (hYm _))
  have hint : Integrable (uncurry fun (ω : Ω) (u : ℝ) => g (Y u.toNNReal ω))
      (P.prod (volume.restrict (Ioc (0 : ℝ) t))) := by
    refine Integrable.of_bound (hgY.comp measurable_swap).aestronglyMeasurable Cg ?_
    exact ae_of_all _ fun p => hCg _
  have hif : ∀ s, Integrable (fun ω => f (X s ω)) P := fun s =>
    Integrable.of_bound (hf.measurable.comp (hXm s)).aestronglyMeasurable Cf
      (ae_of_all _ fun ω => hCf _)
  have hin : Integrable (fun ω => ∫ u in (0 : ℝ)..t, g (X u.toNNReal ω)) P := by
    refine hint.integral_prod_left.congr ?_
    filter_upwards [hXY] with ω hω
    simp only [uncurry, intervalIntegral.integral_of_le t.coe_nonneg, hω]
  have hswap : ∫ ω, (∫ u in (0 : ℝ)..t, g (X u.toNNReal ω)) ∂P =
      ∫ u in (0 : ℝ)..t, ∫ ω, g (X u.toNNReal ω) ∂P := by
    calc _ = ∫ ω, (∫ u in Ioc (0 : ℝ) t, g (Y u.toNNReal ω)) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hXY] with ω hω
          simp only [intervalIntegral.integral_of_le t.coe_nonneg, hω]
      _ = ∫ u in Ioc (0 : ℝ) t, ∫ ω, g (Y u.toNNReal ω) ∂P := integral_integral_swap hint
      _ = _ := by
          rw [intervalIntegral.integral_of_le t.coe_nonneg]
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          refine integral_congr_ae ?_
          filter_upwards [hXY] with ω hω
          simp only [hω]
  have e1 := integral_sub (f := fun ω => f (X t ω) - f (X 0 ω)) ((hif t).sub (hif 0)) hin
  rw [e1, integral_sub (hif t) (hif 0), hswap] at hM
  have h0 : ∫ ω, f (X 0 ω) ∂P = f θ := by
    rw [integral_congr_ae (g := fun _ => f θ) (by filter_upwards [hX0] with ω hω; rw [hω])]
    simp
  linarith

end

/-! ### Averaged transition kernels and their resolvent -/

section

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integral_bindK {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (κ : Kernel α β) (f : β → ℝ) (hf : Integrable f (μ.bind κ)) :
    ∫ y, f y ∂(μ.bind κ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf]
  simp [Kernel.const_apply]

private theorem integrable_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {h : α → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) : Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

private theorem abs_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ]
    {h : α → ℝ} {C : ℝ} (hC : ∀ x, |h x| ≤ C) : |∫ x, h x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := h) (C := C) (ae_of_all _ hC)
  simpa using this

omit [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E] in
private theorem avg_measurable (κ : Kernel E E) [IsMarkovKernel κ] {h : E → ℝ} (hm : Measurable h) :
    Measurable fun θ => ∫ y, h y ∂κ θ :=
  (hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable

omit [TopologicalSpace.PseudoMetrizableSpace E] in
private theorem avg_continuous (μ : Measure E) [IsProbabilityMeasure μ] (κ : ℝ≥0 → Kernel E E)
    (hκ : ∀ t, IsMarkovKernel (κ t)) (h : E → ℝ) (hh : Continuous h) (C : ℝ)
    (hC : ∀ x, |h x| ≤ C) (hc : ∀ θ, Continuous fun t => ∫ y, h y ∂κ t θ) :
    Continuous fun t => ∫ θ, ∫ y, h y ∂κ t θ ∂μ := by
  refine continuous_of_dominated (bound := fun _ => C) (fun t => ?_) (fun t => ?_)
    (integrable_const _) (ae_of_all _ hc)
  · exact (avg_measurable (κ t) hh.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun θ => abs_integral_le _ hC

omit [TopologicalSpace.PseudoMetrizableSpace E] in
private theorem avg_dynkin (μ : Measure E) [IsProbabilityMeasure μ] (κ : ℝ≥0 → Kernel E E)
    (hκ : ∀ t, IsMarkovKernel (κ t)) (f g : E → ℝ) (hf : Continuous f) (hg : Continuous g)
    (Cf Cg : ℝ) (hCf : ∀ x, |f x| ≤ Cf) (hCg : ∀ x, |g x| ≤ Cg)
    (hc : ∀ θ, Continuous fun t => ∫ y, g y ∂κ t θ)
    (dyn : ∀ θ (t : ℝ≥0), ∫ y, f y ∂κ t θ =
      f θ + ∫ u in (0 : ℝ)..t, ∫ y, g y ∂κ u.toNNReal θ) (t : ℝ≥0) :
    ∫ θ, ∫ y, f y ∂κ t θ ∂μ =
      ∫ θ, f θ ∂μ + ∫ u in (0 : ℝ)..t, ∫ θ, ∫ y, g y ∂κ u.toNNReal θ ∂μ := by
  have hm : Measurable (uncurry fun (u : ℝ) θ => ∫ y, g y ∂κ u.toNNReal θ) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun θ => ?_) (fun u => ?_)
    · exact (hc θ).comp continuous_real_toNNReal
    · exact avg_measurable (κ u.toNNReal) hg.measurable
  let G : E → ℝ → ℝ := fun θ u => ∫ y, g y ∂κ u.toNNReal θ
  have hm2 : Measurable (uncurry G) := by
    have h := hm.comp (measurable_swap (α := E) (β := ℝ))
    exact h
  have hbd : ∀ p, ‖uncurry G p‖ ≤ Cg := by
    rintro ⟨θ, u⟩
    exact abs_integral_le (κ u.toNNReal θ) hCg
  have hint : Integrable (uncurry G) (μ.prod (volume.restrict (Ioc (0 : ℝ) t))) :=
    Integrable.of_bound hm2.aestronglyMeasurable Cg (ae_of_all _ hbd)
  simp only [dyn]
  have hi2 : Integrable (fun θ => ∫ u in (0 : ℝ)..t, ∫ y, g y ∂κ u.toNNReal θ) μ := by
    refine hint.integral_prod_left.congr (ae_of_all _ fun θ => ?_)
    exact (intervalIntegral.integral_of_le t.coe_nonneg).symm
  have e1 : ∫ θ, (∫ u in (0 : ℝ)..t, ∫ y, g y ∂κ u.toNNReal θ) ∂μ =
      ∫ u in (0 : ℝ)..t, ∫ θ, ∫ y, g y ∂κ u.toNNReal θ ∂μ := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    exact integral_integral_swap (f := fun (θ : E) (u : ℝ) => ∫ y, g y ∂κ u.toNNReal θ) hint
  rw [← e1]
  exact integral_add (integrable_bdd μ hf.measurable hCf) hi2

/-- The measure on `(0, ∞)` with density `(c * exp (-c t))⁺` (`ENNReal.ofReal`), which is the
exponential law of rate `c` when `c > 0`. -/
private noncomputable def expo (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (c * Real.exp (-(c * t)))

private theorem integral_expo (c : ℝ) (hc : 0 < c) (F : ℝ → ℝ) :
    ∫ t, F t ∂expo c = ∫ t in Ioi (0 : ℝ), c * Real.exp (-(c * t)) * F t := by
  unfold expo
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

private theorem integrableOn_exp (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => c * Real.exp (-(c * t))) (Ioi 0) := by
  have := (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul c
  simp only [neg_mul] at this
  exact this

private theorem integral_exp_one (c : ℝ) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), c * Real.exp (-(c * t)) = 1 := by
  have := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  rw [integral_const_mul]
  simp only [neg_mul] at this
  rw [this]
  simp
  field_simp

private theorem expo_prob (c : ℝ) (hc : 0 < c) : IsProbabilityMeasure (expo c) := by
  constructor
  unfold expo
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp c hc)
      (ae_of_all _ fun t => by positivity), integral_exp_one c hc]
  simp

/-- The exponential resolvent of a probability measure, as a probability measure. -/
private theorem exists_resolvent (μ : Measure E) [IsProbabilityMeasure μ] (κ : ℝ≥0 → Kernel E E)
    (hκ : ∀ t, IsMarkovKernel (κ t))
    (hc : ∀ θ (h : E → ℝ), Continuous h → (∃ C, ∀ x, |h x| ≤ C) →
      Continuous fun t => ∫ y, h y ∂κ t θ) (c : ℝ) (hc0 : 0 < c) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ∀ (h : E → ℝ) (C : ℝ), Measurable h →
      (∀ x, |h x| ≤ C) → ∫ x, h x ∂ν =
        ∫ t in Ioi (0 : ℝ), c * Real.exp (-(c * t)) * ∫ θ, ∫ y, h y ∂κ t.toNNReal θ ∂μ := by
  have hp : ∀ t : ℝ, IsProbabilityMeasure (μ.bind (κ t.toNNReal)) := fun t => inferInstance
  let M : ℝ → ProbabilityMeasure E := fun t => ⟨μ.bind (κ t.toNNReal), hp t⟩
  have hM : Continuous M := by
    rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
    intro f
    have hb : ∀ x, |f x| ≤ ‖f‖ := fun x => f.norm_coe_le_norm x
    have h1 := (avg_continuous μ κ hκ f f.continuous _ hb
      (fun θ => hc θ f f.continuous ⟨_, hb⟩)).comp continuous_real_toNNReal
    refine h1.congr fun t => ?_
    exact (integral_bindK μ (κ t.toNNReal) f
      (integrable_bdd _ f.continuous.measurable hb)).symm
  have hmeas : Measurable fun t : ℝ => (μ.bind (κ t.toNNReal)) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := {s : Set E | IsOpen s}) BorelSpace.measurable_eq isPiSystem_isOpen fun s hs => ?_
    have : LowerSemicontinuous fun t : ℝ => (μ.bind (κ t.toNNReal)) s := by
      rw [lowerSemicontinuous_iff_le_liminf]
      intro t
      exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hM.tendsto t) hs
    exact this.measurable
  let R : Kernel ℝ E := ⟨fun t => μ.bind (κ t.toNNReal), hmeas⟩
  have hR : IsMarkovKernel R := ⟨hp⟩
  have := expo_prob c hc0
  refine ⟨(expo c).bind R, inferInstance, fun h C hm hC => ?_⟩
  rw [integral_bindK _ _ _ (integrable_bdd _ hm hC), integral_expo c hc0]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  congr 1
  exact integral_bindK μ (κ t.toNNReal) h (integrable_bdd _ hm hC)

end

/-! ### The resolvent identity -/

section

private theorem resolvent_eq (y0 : ℝ) (Y G : ℝ → ℝ) (hG : Continuous G) (c : ℝ) (hc : 0 < c)
    (C D : ℝ) (hC : ∀ t, |G t| ≤ C) (hD : ∀ t, 0 ≤ t → |Y t| ≤ D)
    (hY : ∀ t, 0 ≤ t → Y t = y0 + ∫ u in (0 : ℝ)..t, G u) :
    ∫ t in Ioi (0 : ℝ), c * Real.exp (-(c * t)) * (Y t - G t / c) = y0 := by
  let Z : ℝ → ℝ := fun t => y0 + ∫ u in (0 : ℝ)..t, G u
  have hZ : ∀ t, HasDerivAt Z (G t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).const_add y0
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ t).continuousAt
  have he : ∀ t, HasDerivAt (fun t => Real.exp (-(c * t))) (-c * Real.exp (-(c * t))) t := by
    intro t
    have h0 : HasDerivAt (fun t => -(c * t)) (-c) t := by
      have := (hasDerivAt_id' t).const_mul (-c)
      simpa only [neg_mul, mul_one] using this
    convert h0.exp using 1
    ring
  have h1 : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -(Real.exp (-(c * t)) * Z t))
      (c * Real.exp (-(c * t)) * (Z t - G t / c)) t := by
    intro t _
    convert ((he t).mul (hZ t)).neg using 1
    field_simp
    ring
  have hb : ∀ t, 0 ≤ t → |Z t| ≤ D := fun t ht => by
    have h7 : Z t = Y t := (hY t ht).symm
    rw [h7]; exact hD t ht
  have h2 : IntegrableOn (fun t => c * Real.exp (-(c * t)) * (Z t - G t / c)) (Ioi 0) := by
    refine Integrable.mul_bdd (c := D + C / c) (integrableOn_exp c hc)
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (abs_sub _ _).trans (add_le_add (hb t (le_of_lt ht)) ?_)
    rw [abs_div, abs_of_pos hc]
    gcongr
    exact hC t
  have h3 : Tendsto (fun t => -(Real.exp (-(c * t)) * Z t)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ => Real.exp (-(c * t)) * D) atTop (𝓝 (0 * D)) := by
      refine Tendsto.mul_const _ ?_
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    rw [zero_mul] at h4
    refine squeeze_zero_norm' ?_ h4
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    exact hb t ht
  have h5 := integral_Ioi_of_hasDerivAt_of_tendsto' h1 h2 h3
  rw [setIntegral_congr_fun (g := fun t => c * Real.exp (-(c * t)) * (Z t - G t / c))
    measurableSet_Ioi (fun t ht => by simp only [Z, hY t (le_of_lt ht)]), h5]
  simp [Z]

end

/-! ### Exponential forward averages -/

section

/-- A bounded continuous function equal to its exponential forward average on `[0, ∞)` is
constant on `[0, ∞)`. -/
private theorem const_of_avg (y : ℝ → ℝ) (hy : Continuous y) (C : ℝ) (hC : ∀ t, |y t| ≤ C) (c : ℝ)
    (hc : 0 < c) (h : ∀ t, 0 ≤ t →
      y t = ∫ s in Ioi (0 : ℝ), c * Real.exp (-(c * s)) * y (s + t)) (t : ℝ) (ht : 0 ≤ t) :
    y t = y 0 := by
  let w : ℝ → ℝ := fun s => c * Real.exp (-(c * s)) * y s
  have hw : Continuous w := by fun_prop
  have hwi : IntegrableOn w (Ioi 0) :=
    Integrable.mul_bdd (c := C) (integrableOn_exp c hc) (by fun_prop) (ae_of_all _ hC)
  let Z : ℝ → ℝ := fun t => Real.exp (c * t) * ((∫ s in Ioi (0 : ℝ), w s) - ∫ s in (0 : ℝ)..t, w s)
  have hyZ : ∀ t, 0 ≤ t → y t = Z t := by
    intro t ht
    have e1 : ∫ s in Ioi (0 : ℝ), c * Real.exp (-(c * s)) * y (s + t) =
        Real.exp (c * t) * ∫ s in Ioi t, w s := by
      have := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
        (measurableEmbedding_addRight t) w (Ioi t)
      rw [preimage_add_const_Ioi, sub_self] at this
      rw [← this, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [w]
      rw [show -(c * s) = c * t + -(c * (s + t)) by ring, Real.exp_add]
      ring
    have e2 : ∫ s in Ioi (0 : ℝ), w s = (∫ s in (0 : ℝ)..t, w s) + ∫ s in Ioi t, w s := by
      rw [intervalIntegral.integral_of_le ht, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hwi.mono_set Ioc_subset_Ioi_self)
        (hwi.mono_set (Ioi_subset_Ioi ht)), Ioc_union_Ioi_eq_Ioi ht]
    rw [h t ht, e1]
    simp only [Z]
    rw [e2]
    ring
  have hZ' : ∀ t, HasDerivAt Z (c * Z t - c * y t) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
      have h0 : HasDerivAt (fun t => c * t) c t := by
        have := (hasDerivAt_id' t).const_mul c
        simpa only [mul_one] using this
      convert h0.exp using 1
      ring
    have h2 : HasDerivAt (fun t => (∫ s in Ioi (0 : ℝ), w s) - ∫ s in (0 : ℝ)..t, w s) (-w t) t :=
      (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
        (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).const_sub _
    convert h1.mul h2 using 1
    simp only [Z, w]
    have : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (c * y t) * this
  rw [hyZ t ht, hyZ 0 le_rfl]
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun x _ => (hZ' x).continuousAt.continuousWithinAt) (fun x hx => ?_) t ⟨ht, le_rfl⟩
  have := (hZ' x).hasDerivWithinAt (s := Ici x)
  rwa [← hyZ x hx.1, sub_self] at this

end

/-! ### Invariance from resolvent invariance -/

section

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- A probability measure equal to its exponential resolvent is invariant at every time. -/
private theorem invariant_of_resolvent (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : ℝ≥0 → Kernel E E)
    (hκ : ∀ t, IsMarkovKernel (κ t)) (h0 : κ 0 = Kernel.id)
    (hcomp : ∀ s t, κ (s + t) = κ t ∘ₖ κ s)
    (hc : ∀ θ (h : E → ℝ), Continuous h → (∃ C, ∀ x, |h x| ≤ C) →
      Continuous fun t => ∫ y, h y ∂κ t θ) (c : ℝ) (hc0 : 0 < c)
    (hres : ∀ (h : E → ℝ) (C : ℝ), Measurable h → (∀ x, |h x| ≤ C) → ∫ x, h x ∂μ =
        ∫ t in Ioi (0 : ℝ), c * Real.exp (-(c * t)) * ∫ θ, ∫ y, h y ∂κ t.toNNReal θ ∂μ)
    (t : ℝ≥0) : μ.bind (κ t) = μ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hb : ∀ x, |f x| ≤ ‖f‖ := fun x => f.norm_coe_le_norm x
  rw [integral_bindK _ _ _ (integrable_bdd _ f.continuous.measurable hb)]
  have key := const_of_avg (fun t : ℝ => ∫ θ, ∫ y, f y ∂κ t.toNNReal θ ∂μ)
    ((avg_continuous μ κ hκ f f.continuous _ hb
      (fun θ => hc θ f f.continuous ⟨_, hb⟩)).comp continuous_real_toNNReal) ‖f‖
    (fun t => abs_integral_le _ fun θ => abs_integral_le _ hb) c hc0 ?_ t t.coe_nonneg
  · simp only [Real.toNNReal_coe, Real.toNNReal_zero] at key
    rw [key, h0]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp [Kernel.id_apply, integral_dirac' _ _ f.continuous.stronglyMeasurable]
  · intro r hr
    rw [hres (fun θ => ∫ y, f y ∂κ r.toNNReal θ) ‖f‖ (avg_measurable _ f.continuous.measurable)
      (fun θ => abs_integral_le _ hb)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    rw [Real.toNNReal_add (le_of_lt hs) hr, hcomp]
    exact (Kernel.integral_comp (integrable_bdd _ f.continuous.measurable hb)).symm

end

/-! ### The sampling dynamics -/

section

variable {K : ℕ} {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω]
  {prior : Parameters K → ℝ} {likelihood : 𝒳 → Parameters K → ℝ} {x : 𝒳} {bs : ℝ → ℝ} {T : ℝ}
  {P : Parameters K → Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Parameters K}
  {κ : ℝ≥0 → Kernel (Parameters K) (Parameters K)}

private theorem samp_measurable (S : IsSamplingDynamics prior likelihood x bs T P F X κ) (t : ℝ≥0) :
    Measurable (X t) := ((S.adapted t).mono (F.le t)).measurable

private theorem samp_integral (S : IsSamplingDynamics prior likelihood x bs T P F X κ)
    {h : Parameters K → ℝ} (hh : Continuous h) (θ : Parameters K) (t : ℝ≥0) :
    ∫ y, h y ∂κ t θ = ∫ ω, h (X t ω) ∂P θ := by
  rw [← S.law θ t, integral_map (samp_measurable S t).aemeasurable
    hh.aestronglyMeasurable]

private theorem samp_continuous (S : IsSamplingDynamics prior likelihood x bs T P F X κ)
    (θ : Parameters K) (h : Parameters K → ℝ) (hh : Continuous h) (hb : ∃ C, ∀ x, |h x| ≤ C) :
    Continuous fun t => ∫ y, h y ∂κ t θ := by
  obtain ⟨C, hC⟩ := hb
  have := S.probability θ
  simp only [samp_integral S hh]
  exact law_continuous (P θ) X (samp_measurable S) (S.continuous θ) h hh C hC

private theorem samp_dynkin (S : IsSamplingDynamics prior likelihood x bs T P F X κ)
    {f : Parameters K → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hg : Continuous (samplingGenerator prior likelihood x bs T f)) (Cg : ℝ)
    (hCg : ∀ y, |samplingGenerator prior likelihood x bs T f y| ≤ Cg)
    (θ : Parameters K) (t : ℝ≥0) :
    ∫ y, f y ∂κ t θ = f θ +
      ∫ u in (0 : ℝ)..t, ∫ y, samplingGenerator prior likelihood x bs T f y ∂κ u.toNNReal θ := by
  have := S.probability θ
  obtain ⟨Cf, _, hCf⟩ := exists_bound hf.continuous hfc
  simp only [samp_integral S hf.continuous, samp_integral S hg]
  refine dynkin (P θ) X θ (samp_measurable S) (S.continuous θ) (S.initial θ) f _ hf.continuous hg
    Cf Cg hCf hCg t ?_
  have hM := S.martingale θ f hf hfc
  have h1 := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ t from t.2) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h1
  rw [← h1]
  simp

/-- If the generator is `c (Δ + ∇ log w · ∇)` with `c > 0` and `w` a positive `C²` probability
density, the law with density `w` is invariant, and is the only invariant probability law. -/
private theorem samp_main (S : IsSamplingDynamics prior likelihood x bs T P F X κ)
    {w : Parameters K → ℝ} (hw : ContDiff ℝ 2 w) (hw0 : ∀ y, 0 < w y) (hwi : Integrable w)
    (hw1 : ∫ y, w y = 1) {c : ℝ} (hc : 0 < c)
    (hgen : ∀ f : Parameters K → ℝ, ContDiff ℝ 2 f → ∀ y,
      samplingGenerator prior likelihood x bs T f y =
        c * ∑ i, (pd i w y / w y * pd i f y + pd i (pd i f) y)) :
    (∀ t, (κ t).Invariant (volume.withDensity fun y => ENNReal.ofReal (w y))) ∧
    ∀ μ : Measure (Parameters K), IsProbabilityMeasure μ → (∀ t, (κ t).Invariant μ) →
      μ = volume.withDensity fun y => ENNReal.ofReal (w y) := by
  have hκ := S.markovKernel
  have hcont := samp_continuous S
  have hb : ∀ i : Fin K, Continuous fun y => pd i w y / w y := fun i =>
    (pd_continuous i (hw.of_le (by norm_num))).div hw.continuous fun x => (hw0 x).ne'
  -- the generator on test functions
  have hgc : ∀ f : Parameters K → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Continuous (samplingGenerator prior likelihood x bs T f) ∧
      ∃ C, ∀ y, |samplingGenerator prior likelihood x bs T f y| ≤ C := by
    intro f hf hfc
    have h1 : samplingGenerator prior likelihood x bs T f =
        fun y => c * ∑ i, (pd i w y / w y * pd i f y + pd i (pd i f) y) := funext (hgen f hf)
    have h2 := fun i => pd_continuous i (hf.of_le (by norm_num) : ContDiff ℝ 1 f)
    have h3 := fun i => pd_continuous i (pd_contDiff i hf (by norm_num) : ContDiff ℝ 1 (pd i f))
    rw [h1]
    have h4 : Continuous fun y => c * ∑ i, (pd i w y / w y * pd i f y + pd i (pd i f) y) :=
      continuous_const.mul (continuous_finsetSum Finset.univ
        (f := fun i y => pd i w y / w y * pd i f y + pd i (pd i f) y)
        fun i _ => ((hb i).mul (h2 i)).add (h3 i))
    refine ⟨h4, ?_⟩
    have h5 : HasCompactSupport
        fun y => c * ∑ i, (pd i w y / w y * pd i f y + pd i (pd i f) y) := by
      refine HasCompactSupport.intro (K := tsupport f) hfc fun y hy => ?_
      have h6 : ∀ i, pd i f y = 0 := fun i => by
        unfold pd
        rw [fderiv_of_notMem_tsupport ℝ hy]; rfl
      have h7 : ∀ i, pd i (pd i f) y = 0 := fun i => by
        have : y ∉ tsupport (pd i f) := fun h => hy (tsupport_fderiv_apply_subset ℝ _ h)
        unfold pd at this ⊢
        rw [fderiv_of_notMem_tsupport ℝ this]; rfl
      simp [h6, h7]
    obtain ⟨C, _, hC⟩ := exists_bound h4 h5
    exact ⟨C, hC⟩
  have hdyn : ∀ (μ : Measure (Parameters K)) [IsProbabilityMeasure μ] (f : Parameters K → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ t : ℝ≥0, ∫ θ, ∫ y, f y ∂κ t θ ∂μ =
        ∫ θ, f θ ∂μ + ∫ u in (0 : ℝ)..t, ∫ θ, ∫ y,
          samplingGenerator prior likelihood x bs T f y ∂κ u.toNNReal θ ∂μ := by
    intro μ _ f hf hfc t
    obtain ⟨hg, Cg, hCg⟩ := hgc f hf hfc
    obtain ⟨Cf, _, hCf⟩ := exists_bound hf.continuous hfc
    exact avg_dynkin μ κ hκ f _ hf.continuous hg Cf Cg hCf hCg
      (fun θ => hcont θ _ hg ⟨Cg, hCg⟩) (samp_dynkin S hf hfc hg Cg hCg) t
  constructor
  · -- invariance through the resolvent
    set μw := volume.withDensity fun y => ENNReal.ofReal (w y) with hμw
    have hp : IsProbabilityMeasure μw := dens_prob hw0 hwi hw1
    obtain ⟨ν, hν, hνI⟩ := exists_resolvent μw κ hκ hcont c hc
    have hweak : WeakSol ν 1 (fun i y => pd i w y / w y) w := by
      intro f hf hfc
      obtain ⟨hg, Cg, hCg⟩ := hgc f hf hfc
      obtain ⟨Cf, _, hCf⟩ := exists_bound hf.continuous hfc
      set g := samplingGenerator prior likelihood x bs T f with hgdef
      have e1 : ∀ y, 1 * f y - ∑ i, (pd i w y / w y * pd i f y + pd i (pd i f) y) =
          f y - g y / c := by
        intro y
        rw [hgdef, hgen f hf y, mul_div_cancel_left₀ _ hc.ne', one_mul]
      simp only [e1]
      have hfg : ∀ y, |f y - g y / c| ≤ Cf + Cg / c := fun y => by
        refine (abs_sub _ _).trans (add_le_add (hCf y) ?_)
        rw [abs_div, abs_of_pos hc]
        gcongr
        exact hCg y
      have h0 := hνI (fun y => f y - g y / c) _ (hf.continuous.sub (hg.div_const c)).measurable hfg
      rw [h0, one_mul, ← integral_dens hw.continuous hw0 f]
      have h1 := resolvent_eq (∫ θ, f θ ∂μw) (fun t => ∫ θ, ∫ y, f y ∂κ t.toNNReal θ ∂μw)
        (fun t => ∫ θ, ∫ y, g y ∂κ t.toNNReal θ ∂μw)
        ((avg_continuous μw κ hκ g hg Cg hCg fun θ => hcont θ g hg ⟨Cg, hCg⟩).comp
          continuous_real_toNNReal) c hc Cg Cf
        (fun t => abs_integral_le _ fun θ => abs_integral_le _ hCg)
        (fun t _ => abs_integral_le _ fun θ => abs_integral_le _ hCf)
        (fun t ht => by
          have := hdyn μw f hf hfc t.toNNReal
          rwa [Real.coe_toNNReal t ht] at this)
      refine Eq.trans ?_ h1
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only
      congr 1
      have h2 : ∀ θ, ∫ y, (f y - g y / c) ∂κ t.toNNReal θ =
          (∫ y, f y ∂κ t.toNNReal θ) - (∫ y, g y ∂κ t.toNNReal θ) / c := by
        intro θ
        rw [integral_sub (integrable_bdd _ hf.continuous.measurable hCf)
          ((integrable_bdd _ hg.measurable hCg).div_const c), integral_div]
      simp only [h2]
      rw [integral_sub (integrable_bdd _ (avg_measurable _ hf.continuous.measurable)
          fun θ => abs_integral_le _ hCf)
        ((integrable_bdd _ (avg_measurable _ hg.measurable)
          fun θ => abs_integral_le _ hCg).div_const c), integral_div]
    have hνw : ν = μw := weakSol_unique zero_le_one hw hw0 hwi hw1 hweak
    rw [hνw] at hνI
    intro t
    exact invariant_of_resolvent μw κ hκ S.zero S.comp hcont c hc hνI t
  · intro μ hμ hinv
    refine weakSol_unique le_rfl hw hw0 hwi hw1 fun f hf hfc => ?_
    obtain ⟨hg, Cg, hCg⟩ := hgc f hf hfc
    obtain ⟨Cf, _, hCf⟩ := exists_bound hf.continuous hfc
    have h1 := hdyn μ f hf hfc 1
    have h2 : ∀ (h : Parameters K → ℝ) (C : ℝ), Continuous h → (∀ y, |h y| ≤ C) → ∀ t,
        ∫ θ, ∫ y, h y ∂κ t θ ∂μ = ∫ θ, h θ ∂μ := by
      intro h C hh hC t
      have hbd : μ.bind (κ t) = μ := hinv t
      rw [← integral_bindK μ (κ t) h (integrable_bdd _ hh.measurable hC), hbd]
    rw [h2 f Cf hf.continuous hCf] at h1
    simp only [h2 _ Cg hg hCg] at h1
    simp only [NNReal.coe_one, intervalIntegral.integral_const, sub_zero, one_smul] at h1
    have h3 : ∫ y, samplingGenerator prior likelihood x bs T f y ∂μ = 0 := by linarith
    simp only [hgen f hf] at h3
    rw [integral_const_mul] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left hc.ne'
    simp only [zero_mul, zero_sub]
    rw [integral_neg, h4, neg_zero]

end

/-! ### Logarithmic drifts and tempered densities -/

section

variable {K : ℕ}

private theorem lineDeriv_eq_pd (i : Fin K) {f : (Fin K → ℝ) → ℝ} {y : Fin K → ℝ}
    (hf : DifferentiableAt ℝ f y) : lineDeriv ℝ f y (Pi.single i 1) = pd i f y :=
  hf.lineDeriv_eq_fderiv

private theorem lineDeriv_log_div {g : (Fin K → ℝ) → ℝ} (hg : ∀ y, 0 < g y) {c : ℝ} (hc : 0 < c)
    (y v : Fin K → ℝ) : lineDeriv ℝ (fun η => Real.log (g η / c)) y v =
      lineDeriv ℝ (fun η => Real.log (g η)) y v := by
  have h1 : (fun η => Real.log (g η / c)) = fun η => Real.log (g η) - Real.log c :=
    funext fun η => Real.log_div (hg η).ne' hc.ne'
  rw [h1]
  simp [lineDeriv, deriv_sub_const]

private theorem drift_const {𝒳 : Type*} (prior : Parameters K → ℝ) (lk : 𝒳 → Parameters K → ℝ)
    (x : 𝒳)
    (β T : ℝ) (θ : Parameters K) (i : Fin K) :
    samplingDrift prior lk x (fun _ => β) T θ i =
      β * (lineDeriv ℝ (fun η => Real.log (prior η)) θ (Pi.single i 1) +
        lineDeriv ℝ (fun η => Real.log (lk x η)) θ (Pi.single i 1)) := by
  simp only [samplingDrift, deriv_const, mul_zero, add_zero]
  ring

private theorem drift_unit (prior : Parameters K → ℝ) (β T : ℝ) (θ : Parameters K) (i : Fin K) :
    samplingDrift prior (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T θ i =
      β * lineDeriv ℝ (fun η => Real.log (prior η)) θ (Pi.single i 1) := by
  rw [drift_const]
  simp [lineDeriv]

private theorem samp_transfer {𝒳 𝒴 Ω : Type*} [mΩ : MeasurableSpace Ω] {p₁ p₂ : Parameters K → ℝ}
    {l₁ : 𝒳 → Parameters K → ℝ} {l₂ : 𝒴 → Parameters K → ℝ} {x : 𝒳} {y : 𝒴} {b : ℝ → ℝ} {T : ℝ}
    {P : Parameters K → Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → Parameters K}
    {κ : ℝ≥0 → Kernel (Parameters K) (Parameters K)}
    (S : IsSamplingDynamics p₁ l₁ x b T P F X κ)
    (h : ∀ θ i, samplingDrift p₂ l₂ y b T θ i = samplingDrift p₁ l₁ x b T θ i) :
    IsSamplingDynamics p₂ l₂ y b T P F X κ := by
  have h1 : ∀ f, samplingGenerator p₂ l₂ y b T f = samplingGenerator p₁ l₁ x b T f := by
    intro f
    ext θ
    simp only [samplingGenerator, h]
  exact
    { markovKernel := S.markovKernel
      zero := S.zero
      comp := S.comp
      probability := S.probability
      adapted := S.adapted
      continuous := S.continuous
      initial := S.initial
      law := S.law
      markov := S.markov
      martingale := by
        intro θ f hf hfc
        rw [h1 f]
        exact S.martingale θ f hf hfc }

private theorem lineDeriv_log (i : Fin K) {q : (Fin K → ℝ) → ℝ} {y : Fin K → ℝ}
    (hq : DifferentiableAt ℝ q y) (hq0 : q y ≠ 0) :
    lineDeriv ℝ (fun η => Real.log (q η)) y (Pi.single i 1) = pd i q y / q y := by
  rw [lineDeriv_eq_pd i (hq.log hq0)]
  unfold pd
  rw [fderiv.log hq hq0]
  simp [div_eq_inv_mul]

private theorem pd_tempered (i : Fin K) {q : (Fin K → ℝ) → ℝ} (hq : Differentiable ℝ q)
    (hq0 : ∀ y, 0 < q y) (T : ℝ) {Z : ℝ} (hZ : 0 < Z) (y : Fin K → ℝ) :
    pd i (fun y => q y ^ (1 / T) / Z) y / (q y ^ (1 / T) / Z) = 1 / T * (pd i q y / q y) := by
  have h1 := ((hq y).hasFDerivAt.rpow_const (p := 1 / T) (Or.inl (hq0 y).ne')).mul_const Z⁻¹
  have h2 : pd i (fun y => q y ^ (1 / T) / Z) y =
      Z⁻¹ * (1 / T * q y ^ (1 / T - 1) * pd i q y) := by
    unfold pd
    simp only [div_eq_mul_inv _ Z]
    refine (congrArg (fun L => L (Pi.single i 1)) h1.fderiv).trans ?_
    simp
  rw [h2, Real.rpow_sub_one (hq0 y).ne']
  have h3 : 0 < q y ^ (1 / T) := Real.rpow_pos_of_pos (hq0 y) _
  have h4 := (hq0 y).ne'
  field_simp

private theorem generator_eq {q : Parameters K → ℝ} (hq : ContDiff ℝ 2 q) (hq0 : ∀ y, 0 < q y)
    {β T Z : ℝ} (hT : 0 < T) (hZ : 0 < Z) {f : Parameters K → ℝ} (hf : ContDiff ℝ 2 f)
    (y : Parameters K) :
    samplingGenerator q (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T f y =
      T * β * ∑ i, (pd i (fun y => q y ^ (1 / T) / Z) y / (q y ^ (1 / T) / Z) * pd i f y +
        pd i (pd i f) y) := by
  have hq1 : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h1 : ∀ i, (fun η => lineDeriv ℝ f η (Pi.single i 1)) = pd i f := fun i =>
    funext fun η => lineDeriv_eq_pd i (hf1 η)
  have h2 : ∀ i, Differentiable ℝ (pd i f) := fun i =>
    (pd_contDiff (m := 1) i hf (by norm_num)).differentiable one_ne_zero
  simp only [samplingGenerator, drift_unit]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 i, lineDeriv_eq_pd i (h2 i y), lineDeriv_eq_pd i (hf1 y),
    lineDeriv_log i (hq1 y) (hq0 y).ne', pd_tempered i hq1 hq0 T hZ y]
  field_simp

private theorem integral_pos_of_pos {f : (Fin K → ℝ) → ℝ} (hf : ∀ y, 0 < f y) (hfi : Integrable f) :
    0 < ∫ y, f y := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (hf y).le) hfi]
  have : support f = univ := eq_univ_of_forall fun y => (hf y).ne'
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne _)

end

end Domains.Biology.RewardPosterior

namespace WantedExt.Biology.RewardPosteriorWanted

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SynapticSamplingWanted Domains.Biology.RewardPosterior
open scoped ENNReal NNReal ProbabilityTheory

/-- **Tempered reward posterior is the stationary law of synaptic sampling.**
For parameters $\theta \in \mathbb{R}^K$, let $\rho_\theta$ be a probability law on reward
trajectories $\omega$, with reward $r_\omega(\tau)$ at time $\tau$, and let $\tau_e > 0$ be the
discount time constant. Assume that for each $\theta$ and $\rho_\theta$-almost every $\omega$ the
function $\tau \mapsto e^{-\tau/\tau_e}\, r_\omega(\tau)$ is integrable on $(0, \infty)$, that the
discounted return $R(\omega) = \int_0^\infty e^{-\tau/\tau_e}\, r_\omega(\tau)\, d\tau$ is
$\rho_\theta$-integrable, and that the expected discounted reward
$V(\theta) = \int R\, d\rho_\theta$ is positive. Let the structural prior $p_S$ be integrable with
$\int p_S = 1$, and let $Z_V > 0$ with $V(\theta) \le Z_V$ for all $\theta$. Then the binary goal
likelihood $p_N(1 \mid \theta) = V(\theta)/Z_V$ lies in $(0, 1]$ and
$p_N(0 \mid \theta) = 1 - V(\theta)/Z_V$ lies in $[0, 1]$, with sum $1$.

Assume further that $p_S V$ is strictly positive, integrable and $C^2$, and that the learning rate
$\beta$ and the temperature $T$ are positive. Then $\int p_S V > 0$, and the posterior
$q(\theta) = p_S(\theta) V(\theta) / \int p_S(\eta) V(\eta)\, d\eta$ is the posterior of the joint
density $p_S(\theta)\, p_N(1 \mid \theta)$ at the goal $1$ (the scale $Z_V$ cancels) and is
integrable with integral $1$. Provided $q^{1/T}$ is integrable, which is automatic at $T = 1$, the
normalizer $Z = \int q^{1/T}$ is positive, and any conservative continuous-path Markov realization
of the diffusion with drift $\beta\, \partial_i \log q$ and diagonal covariance $2 \beta T$ has the
tempered posterior law, with density $q^{1/T} / Z$, as an invariant probability law of every
transition kernel and as its only invariant probability law. At $T = 1$, $Z = 1$ and the tempered
density is $q$.

The dynamics is the martingale problem `IsSamplingDynamics` with prior $q$, unit likelihood and
constant speed $b \equiv \beta$; its drift is $\beta\, \partial_i \log (p_S V)$, and it is also that
martingale problem for the joint density $p_S V / Z_V$ with unit likelihood. When $p_S$ and $V$ are
differentiable, it is that martingale problem for the prior $p_S$ and the likelihood $p_N$ at the
goal $1$, with drift $\beta (\partial_i \log p_S + \partial_i \log V)$. Parameter and time integrals
use Lebesgue measure, and the time integral is over $(0, \infty)$.

Source: D. Kappel, R. Legenstein, S. Habenschuss, M. Hsieh and W. Maass, "A dynamic connectome
supports the emergence of stable computational function of neural circuits through reward-based
learning", eNeuro 5 (2018), ENEURO.0301-17.2018, Materials and Methods, equations (6)–(11),
Theorem 1 and Eq. (15), https://doi.org/10.1523/ENEURO.0301-17.2018, PMCID: PMC5913731.

Source: C. W. Gardiner, Handbook of Stochastic Methods, third edition, Springer (2004), Section 3.7.
-/
public theorem reward_unique_stationary {K : ℕ} {Ω ΩR : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace ΩR]
    (ρ : Parameters K → Measure ΩR) (r : ΩR → ℝ → ℝ)
    (hρ : ∀ θ, IsProbabilityMeasure (ρ θ))
    (τe : ℝ) (hτe : 0 < τe)
    (hdiscounted : ∀ θ, ∀ᵐ ω ∂ρ θ,
      IntegrableOn (fun τ => Real.exp (-τ / τe) * r ω τ) (Set.Ioi (0 : ℝ)))
    (hreturn : ∀ θ, Integrable
      (fun ω => ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / τe) * r ω τ) (ρ θ))
    (prior V : Parameters K → ℝ)
    (hV : ∀ θ, V θ =
      ∫ ω, (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ / τe) * r ω τ) ∂ρ θ)
    (hVPos : ∀ θ, 0 < V θ)
    (hpriorIntegrable : Integrable prior) (hpriorIntegral : ∫ θ, prior θ = 1)
    (hproductPos : ∀ θ, 0 < prior θ * V θ)
    (hproductIntegrable : Integrable (fun θ => prior θ * V θ))
    (hproductSmooth : ContDiff ℝ 2 (fun θ => prior θ * V θ))
    (ZV : ℝ) (hZV : 0 < ZV) (hVBound : ∀ θ, V θ ≤ ZV)
    (β T : ℝ) (hβ : 0 < β) (hT : 0 < T)
    (hZ : T = 1 ∨ Integrable (fun θ => (rewardPosterior prior V θ) ^ (1 / T)))
    (P : Parameters K → Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → Parameters K) (κ : ℝ≥0 → Kernel (Parameters K) (Parameters K))
    (hdynamics : IsSamplingDynamics (rewardPosterior prior V)
      (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T P F X κ) :
    (∀ θ, 0 < rewardLikelihood V ZV true θ ∧
      rewardLikelihood V ZV true θ ≤ 1 ∧
      0 ≤ rewardLikelihood V ZV false θ ∧
      rewardLikelihood V ZV false θ ≤ 1 ∧
      rewardLikelihood V ZV true θ + rewardLikelihood V ZV false θ = 1) ∧
    (0 < ∫ θ, prior θ * V θ) ∧
    (posterior (rewardJoint prior V ZV) true = rewardPosterior prior V) ∧
    (Integrable (rewardPosterior prior V) ∧ (∫ θ, rewardPosterior prior V θ = 1)) ∧
    (Integrable (fun θ => (rewardPosterior prior V θ) ^ (1 / T)) ∧
      0 < normalizer (rewardPosterior prior V) T) ∧
    (IsSamplingDynamics (fun θ => rewardJoint prior V ZV true θ)
      (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T P F X κ ∧
      ∀ θ i, samplingDrift (rewardPosterior prior V)
        (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T θ i =
        β * lineDeriv ℝ (fun η => Real.log (prior η * V η)) θ (Pi.single i 1)) ∧
    (Differentiable ℝ prior → Differentiable ℝ V →
      IsSamplingDynamics prior (rewardLikelihood V ZV) true (fun _ => β) T P F X κ ∧
      ∀ θ i, samplingDrift prior (rewardLikelihood V ZV) true (fun _ => β) T θ i =
        β * (lineDeriv ℝ (fun η => Real.log (prior η)) θ (Pi.single i 1) +
          lineDeriv ℝ (fun η => Real.log (V η)) θ (Pi.single i 1))) ∧
    IsProbabilityMeasure (temperedLaw (rewardPosterior prior V) T) ∧
    (∀ t, (κ t).Invariant (temperedLaw (rewardPosterior prior V) T)) ∧
    (∀ μ : Measure (Parameters K), IsProbabilityMeasure μ →
      (∀ t, (κ t).Invariant μ) → μ = temperedLaw (rewardPosterior prior V) T) ∧
    (T = 1 → normalizer (rewardPosterior prior V) T = 1 ∧
      temperedDensity (rewardPosterior prior V) T = rewardPosterior prior V ∧
      temperedLaw (rewardPosterior prior V) T =
        volume.withDensity (fun θ => ENNReal.ofReal (rewardPosterior prior V θ))) := by
  have _unused := And.intro hρ (And.intro hτe (And.intro hdiscounted (And.intro hreturn
    (And.intro hV (And.intro hpriorIntegrable hpriorIntegral)))))
  have hpr0 : ∀ θ, 0 < prior θ := fun θ => pos_of_mul_pos_left (hproductPos θ) (hVPos θ).le
  have hI : 0 < ∫ θ, prior θ * V θ := integral_pos_of_pos hproductPos hproductIntegrable
  set I := ∫ θ, prior θ * V θ with hIdef
  have hqdef : rewardPosterior prior V = fun θ => prior θ * V θ / I := rfl
  have hq0 : ∀ θ, 0 < rewardPosterior prior V θ := fun θ => div_pos (hproductPos θ) hI
  have hqC : ContDiff ℝ 2 (rewardPosterior prior V) := hproductSmooth.div_const I
  have hqi : Integrable (rewardPosterior prior V) := hproductIntegrable.div_const I
  have hq1 : ∫ θ, rewardPosterior prior V θ = 1 := by
    rw [hqdef, integral_div]
    exact div_self hI.ne'
  have hjoint : ∀ θ, rewardJoint prior V ZV true θ = prior θ * V θ / ZV := fun θ => by
    simp [rewardJoint, rewardLikelihood, mul_div_assoc]
  have hqTi : Integrable (fun θ => (rewardPosterior prior V θ) ^ (1 / T)) := by
    rcases hZ with h | h
    · simpa [h] using hqi
    · exact h
  have hqT0 : ∀ θ, 0 < (rewardPosterior prior V θ) ^ (1 / T) := fun θ =>
    Real.rpow_pos_of_pos (hq0 θ) _
  have hN : 0 < normalizer (rewardPosterior prior V) T := integral_pos_of_pos hqT0 hqTi
  have hw0 : ∀ θ, 0 < temperedDensity (rewardPosterior prior V) T θ := fun θ =>
    div_pos (hqT0 θ) hN
  have hwi : Integrable (temperedDensity (rewardPosterior prior V) T) := hqTi.div_const _
  have hw1 : ∫ θ, temperedDensity (rewardPosterior prior V) T θ = 1 := by
    have h1 : ∫ θ, temperedDensity (rewardPosterior prior V) T θ =
        (∫ θ, (rewardPosterior prior V θ) ^ (1 / T)) / normalizer (rewardPosterior prior V) T :=
      integral_div _ _
    rw [h1]
    exact div_self hN.ne'
  have hwC : ContDiff ℝ 2 (temperedDensity (rewardPosterior prior V) T) :=
    (hqC.rpow_const_of_ne fun θ => (hq0 θ).ne').div_const _
  have hdriftq : ∀ θ i, samplingDrift (rewardPosterior prior V)
      (fun (_ : Unit) (_ : Parameters K) => 1) () (fun _ => β) T θ i =
      β * lineDeriv ℝ (fun η => Real.log (prior η * V η)) θ (Pi.single i 1) := fun θ i => by
    rw [drift_unit, hqdef, lineDeriv_log_div hproductPos hI]
  have hmain := samp_main hdynamics hwC hw0 hwi hw1 (mul_pos hT hβ)
    (fun f hf y => generator_eq hqC hq0 hT hN hf y)
  refine ⟨fun θ => ?_, hI, ?_, ⟨hqi, hq1⟩, ⟨hqTi, hN⟩, ⟨?_, hdriftq⟩, fun hprd hVd => ?_,
    dens_prob hw0 hwi hw1, hmain.1, hmain.2, fun hT1 => ?_⟩
  · have h1 : 0 < V θ / ZV := div_pos (hVPos θ) hZV
    have h2 : V θ / ZV ≤ 1 := (div_le_one hZV).2 (hVBound θ)
    simp only [rewardLikelihood, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨h1, h2, by linarith, by linarith, by ring⟩
  · ext θ
    change rewardJoint prior V ZV true θ / ∫ η, rewardJoint prior V ZV true η =
      prior θ * V θ / I
    simp only [hjoint, integral_div]
    rw [← hIdef]
    field_simp
  · refine samp_transfer hdynamics fun θ i => ?_
    rw [hdriftq, drift_unit]
    simp only [hjoint]
    rw [lineDeriv_log_div hproductPos hZV]
  · have hdr : ∀ θ i, samplingDrift prior (rewardLikelihood V ZV) true (fun _ => β) T θ i =
        β * (lineDeriv ℝ (fun η => Real.log (prior η)) θ (Pi.single i 1) +
          lineDeriv ℝ (fun η => Real.log (V η)) θ (Pi.single i 1)) := fun θ i => by
      rw [drift_const]
      have h1 : (fun η => Real.log (rewardLikelihood V ZV true η)) =
          fun η => Real.log (V η / ZV) := by simp [rewardLikelihood]
      rw [h1, lineDeriv_log_div hVPos hZV]
    refine ⟨samp_transfer hdynamics fun θ i => ?_, hdr⟩
    rw [hdr, hdriftq, lineDeriv_log i (hprd θ) (hpr0 θ).ne',
      lineDeriv_log i (hVd θ) (hVPos θ).ne',
      lineDeriv_log (q := fun η => prior η * V η) i ((hprd θ).mul (hVd θ))
        (hproductPos θ).ne', pd_mul i (hprd θ) (hVd θ)]
    have h1 := (hpr0 θ).ne'
    have h2 := (hVPos θ).ne'
    field_simp
  · subst hT1
    have h1 : normalizer (rewardPosterior prior V) 1 = 1 := by
      simp only [normalizer, div_one, Real.rpow_one, hq1]
    have h2 : temperedDensity (rewardPosterior prior V) 1 = rewardPosterior prior V := by
      ext θ
      simp only [temperedDensity, h1, div_one, Real.rpow_one]
    exact ⟨h1, h2, by rw [temperedLaw, h2]⟩

end WantedExt.Biology.RewardPosteriorWanted
