/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import MathlibExt.Probability.TotalVariationDistance
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import Mathlib.Probability.HasLaw
import MathlibExt.Complexity.LipschitzGaussianSmoothingError
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.Probability.Distributions.GaussianShift
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Total variation and transport costs for early stopping

We use `Cslib.MachineLearning.ScoreDiffusion.ouMarginal`, the event convention of
`MathlibExt.Probability.TotalVariationDistance.totalVariationDist`, and the extended
nonnegative distances of `MathlibExt.MeasureTheory.OptimalTransport.Wasserstein.wasserstein`.

The cost uses `MathlibExt.Complexity.integral_norm_sq_stdGaussian`. The positive-time argument
uses `ProbabilityTheory.stdGaussian_map_const_add_smul` and
`MetaMathlibExt.multivariateGaussian_eq_withDensity`.

## References

* [The Mathlib Community, *Mathlib* (integral_prod_bilin, integral_id_stdGaussian,
  IndepFun.hasLaw_prod and Real.add_one_le_exp)][mathlib-v4-36-0]
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
open Real (exp sqrt)
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

namespace Cslib.MachineLearning.ScoreDiffusion

local notation "V" n:max => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

/-- The joint law of the initial point and the forward Ornstein–Uhlenbeck update, using
independent standard Gaussian noise. -/
@[expose] public noncomputable def ouCoupling (q : Measure (V d)) [IsProbabilityMeasure q]
    (t : ℝ) : ProbabilityMeasure (V d × V d) :=
  ⟨(q.prod (stdGaussian (V d))).map fun p =>
    (p.1, exp (-t) • p.1 + sqrt (1 - exp (-2 * t)) • p.2), by infer_instance⟩

private lemma ou_displacement (q : Measure (V d)) [IsProbabilityMeasure q]
    (hq : MemLp id 2 q) (t : ℝ) (ht : 0 ≤ t) :
    let π := (ouCoupling q t : Measure (V d × V d))
    Integrable (fun p => ‖p.1 - p.2‖ ^ 2) π ∧
      (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π) =
        (1 - exp (-t)) ^ 2 * (∫ x, ‖x‖ ^ 2 ∂q) + (1 - exp (-2 * t)) * d := by
  let γ := stdGaussian (V d)
  let a := 1 - exp (-t)
  let b := sqrt (1 - exp (-2 * t))
  let F (p : V d × V d) := (p.1, exp (-t) • p.1 + b • p.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hz : MemLp id 2 γ := IsGaussian.memLp_two_id
  have hx : Integrable id q := hq.integrable (by norm_num)
  have hi : Integrable id γ := IsGaussian.integrable_id
  have hxx : Integrable (fun x => ‖x‖ ^ 2) q := hq.integrable_norm_pow two_ne_zero
  have hzz : Integrable (fun z => ‖z‖ ^ 2) γ := hz.integrable_norm_pow two_ne_zero
  have h₁ : HasLaw Prod.fst q (q.prod γ) := measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd γ (q.prod γ) := measurePreserving_snd.hasLaw
  have he (p : V d × V d) : ‖(F p).1 - (F p).2‖ ^ 2 =
      a ^ 2 * ‖p.1‖ ^ 2 - (2 * a * b) * ⟪p.1, p.2⟫ + b ^ 2 * ‖p.2‖ ^ 2 := by
    have hu : (F p).1 - (F p).2 = a • p.1 - b • p.2 := by
      simp only [F, a, sub_smul, one_smul, sub_add_eq_sub_sub]
    rw [hu, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  let B := innerSL ℝ (E := V d)
  have hcross : Integrable (fun p => ⟪p.1, p.2⟫) (q.prod γ) :=
    hx.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hi
  have hzero : (∫ p, ⟪p.1, p.2⟫ ∂q.prod γ) = 0 := by
    calc
      _ = B (∫ x, x ∂q) (∫ z, z ∂stdGaussian (V d)) := integral_prod_bilin B hx hi
      _ = 0 := by rw [integral_id_stdGaussian, map_zero]
  have hu : Integrable (fun p => a ^ 2 * ‖p.1‖ ^ 2) (q.prod γ) :=
    (h₁.integrable_comp hxx).const_mul (a ^ 2)
  have hv := hcross.const_mul (2 * a * b)
  have hw : Integrable (fun p => b ^ 2 * ‖p.2‖ ^ 2) (q.prod γ) :=
    (h₂.integrable_comp hzz).const_mul (b ^ 2)
  have huv : Integrable (fun p => a ^ 2 * ‖p.1‖ ^ 2 - (2 * a * b) * ⟪p.1, p.2⟫)
      (q.prod γ) := hu.sub hv
  have hm : Measurable (fun p : V d × V d => ‖p.1 - p.2‖ ^ 2) := by fun_prop
  change Integrable _ ((q.prod γ).map F) ∧ (∫ p, ‖p.1 - p.2‖ ^ 2 ∂(q.prod γ).map F) = _
  rw [integrable_map_measure hm.aestronglyMeasurable hF.aemeasurable,
    integral_map hF.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def, he]
  refine ⟨huv.add hw, ?_⟩
  rw [integral_add huv hw, integral_sub hu hv, integral_const_mul, integral_const_mul,
    integral_const_mul, hzero, mul_zero, sub_zero]
  have hdata := h₁.integral_comp hxx.aestronglyMeasurable
  have hnoise := h₂.integral_comp hzz.aestronglyMeasurable
  simp only [Function.comp_def] at hdata hnoise
  rw [hdata, hnoise, MathlibExt.Complexity.integral_norm_sq_stdGaussian]
  have hb : b ^ 2 = 1 - exp (-2 * t) :=
    Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  rw [hb]

private lemma tv_of_null {Ω : Type*} [MeasurableSpace Ω] (q p ν : Measure Ω)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] (N : Set Ω) (hN : MeasurableSet N)
    (hn : ν N = 0) (hq : q N = 1) (hp : p ≪ ν) : totalVariationDist q p = 1 := by
  refine le_antisymm totalVariationDist_le_one ?_
  have h := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (μ := q) (ν := p) hN
  simpa [measureReal_def, hq, hp hn] using h

private lemma smoothing_ac (q : Measure (V d)) (t : ℝ) (ht : 0 < t) :
    ouMarginal q t ≪ volume := by
  let σ := sqrt (1 - exp (-2 * t))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hS : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  let F (p : V d × V d) := exp (-t) • p.1 + σ • p.2
  have hF : Measurable F := by unfold F; fun_prop
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hb
  change ((q.prod (stdGaussian (V d))).map F) B = 0
  rw [Measure.map_apply hF hB, Measure.prod_apply (hF hB)]
  suffices ∀ x : V d, stdGaussian (V d) (Prod.mk x ⁻¹' (F ⁻¹' B)) = 0 by
    simp only [this, lintegral_zero]
  intro x
  let g (z : V d) := exp (-t) • x + σ • z
  change stdGaussian (V d) (g ⁻¹' B) = 0
  rw [← Measure.map_apply (show Measurable g by unfold g; fun_prop) hB]
  have h : (stdGaussian (V d)).map g ≪ volume := by
    unfold g
    rw [stdGaussian_map_const_add_smul, MetaMathlibExt.multivariateGaussian_eq_withDensity _ hS]
    exact withDensity_absolutelyContinuous _ _
  exact h hb

/-- **Singular data versus a density.** In dimension `d ≥ 1`, if a Borel probability `q` gives
mass one to a Lebesgue-null Borel set `N`, its event-supremum total variation distance to every
absolutely continuous probability `p` is one. The null-set argument does not need `_hd`.

Source: V. De Bortoli, [*Convergence of denoising diffusion models under the manifold
hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning
Research (2022), Section 3 (not read; unverified), for the early-stopping question.
The total variation statement is derived here. -/
public theorem totalVariationDist_of_null_support (d : ℕ) (_hd : 1 ≤ d) (q : Measure (V d))
    [IsProbabilityMeasure q] (N : Set (V d)) (hN : MeasurableSet N) (hn : volume N = 0)
    (hq : q N = 1) (p : Measure (V d)) [IsProbabilityMeasure p] (hp : p ≪ volume) :
    totalVariationDist q p = 1 :=
  tv_of_null q p volume N hN hn hq hp

/-- **Positive-time smoothing.** For any Borel probability `q` in dimension `d ≥ 1`, the forward
Ornstein–Uhlenbeck law at every `t > 0` is absolutely continuous with respect to volume.
No bound on the support is required. The density argument does not use `_hd` or the probability
normalization `_hq`.

Source: V. De Bortoli, [*Convergence of denoising diffusion models under the manifold
hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning
Research (2022), Section 3 (not read; unverified), for the early-stopping question. -/
public theorem ouMarginal_absolutelyContinuous (d : ℕ) (_hd : 1 ≤ d) (q : Measure (V d))
    [_hq : IsProbabilityMeasure q] (t : ℝ) (ht : 0 < t) : ouMarginal q t ≪ volume :=
  smoothing_ac q t ht

/-- **The total variation gap at positive time.** Let `d ≥ 1` and let `q` give mass one to a
Lebesgue-null Borel set. For independent `X` with law `q` and standard Gaussian `Z`, the forward
update at `t > 0` has an absolutely continuous law at total variation distance one from `q`.

Source: V. De Bortoli, [*Convergence of denoising diffusion models under the manifold
hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning
Research (2022), Section 3 (not read; unverified), for the early-stopping question.
The total variation statement is derived here. -/
public theorem positive_smoothing (d : ℕ) (hd : 1 ≤ d) (q : Measure (V d))
    [IsProbabilityMeasure q] (N : Set (V d)) (hN : MeasurableSet N) (hn : volume N = 0)
    (hq : q N = 1) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → V d) (hX : HasLaw X q μ) (hZ : HasLaw Z (stdGaussian (V d)) μ)
    (hi : IndepFun X Z μ) (t : ℝ) (ht : 0 < t) :
    HasLaw (fun ω => exp (-t) • X ω + sqrt (1 - exp (-2 * t)) • Z ω) (ouMarginal q t) μ ∧
      ouMarginal q t ≪ volume ∧ totalVariationDist q (ouMarginal q t) = 1 := by
  have hac := ouMarginal_absolutelyContinuous d hd q t ht
  refine ⟨?_, hac, totalVariationDist_of_null_support d hd q N hN hn hq _ hac⟩
  let F (p : V d × V d) := exp (-t) • p.1 + sqrt (1 - exp (-2 * t)) • p.2
  exact (hasLaw_map (X := F) (P := q.prod (stdGaussian (V d))) (by unfold F; fun_prop)).fun_comp
    (hi.hasLaw_prod hX hZ)

private lemma ouCoupling_isCoupling (q : Measure (V d)) [IsProbabilityMeasure q] (t : ℝ) :
    IsCoupling (⟨q, inferInstance⟩ : ProbabilityMeasure (V d))
      (⟨ouMarginal q t, inferInstance⟩ : ProbabilityMeasure (V d)) (ouCoupling q t) := by
  let F (p : V d × V d) := exp (-t) • p.1 + sqrt (1 - exp (-2 * t)) • p.2
  have hF : Measurable F := by unfold F; fun_prop
  let ν := q.prod (stdGaussian (V d))
  exact ⟨((Measure.fst_map_prodMk (μ := ν) measurable_fst hF).trans
    measurePreserving_fst.map_eq).symm, (Measure.snd_map_prodMk (μ := ν) measurable_fst hF).symm⟩

/-- **Cost of the forward Gaussian coupling.** Let `d ≥ 1`, `R ≥ 0` and let `q` be a probability
carried by the closed ball of radius `R` about zero. For independent `X` of law `q` and standard
Gaussian `Z`, at `t ≥ 0` the pair `(X, Xₜ)` couples `q` to the forward marginal. Its exact squared
cost is the sum of the squared drift cost and the noise variance times `d`. Neither singularity
nor optimality is assumed. The identity only needs a finite second moment, not `_hd` or `_hR`.

Source: V. De Bortoli, [*Convergence of denoising diffusion models under the manifold
hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning
Research (2022), Section 3 (not read; unverified), for the early-stopping question.
The coupling calculation is derived here. -/
public theorem ou_coupling_cost (d : ℕ) (_hd : 1 ≤ d) (R : ℝ) (_hR : 0 ≤ R)
    (q : Measure (V d)) [IsProbabilityMeasure q] (hq : q {x | ‖x‖ ≤ R} = 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Z : Ω → V d) (hX : HasLaw X q μ) (hZ : HasLaw Z (stdGaussian (V d)) μ)
    (hi : IndepFun X Z μ) (t : ℝ) (ht : 0 ≤ t) :
    let Xt := fun ω => exp (-t) • X ω + sqrt (1 - exp (-2 * t)) • Z ω
    HasLaw (fun ω => (X ω, Xt ω)) (ouCoupling q t : Measure (V d × V d)) μ ∧
      IsCoupling (⟨q, inferInstance⟩ : ProbabilityMeasure (V d))
        (⟨ouMarginal q t, inferInstance⟩ : ProbabilityMeasure (V d)) (ouCoupling q t) ∧
      (∫ ω, ‖X ω - Xt ω‖ ^ 2 ∂μ) =
        (1 - exp (-t)) ^ 2 * (∫ ω, ‖X ω‖ ^ 2 ∂μ) + (1 - exp (-2 * t)) * d := by
  let F (p : V d × V d) := (p.1, exp (-t) • p.1 + sqrt (1 - exp (-2 * t)) • p.2)
  have hF : HasLaw F (ouCoupling q t : Measure (V d × V d)) (q.prod (stdGaussian (V d))) :=
    hasLaw_map (X := F) (by unfold F; fun_prop)
  have hj := hF.fun_comp (hi.hasLaw_prod hX hZ)
  have hb : ∀ᵐ x ∂q, ‖x‖ ≤ R :=
    (mem_ae_iff_prob_eq_one (measurableSet_le measurable_norm measurable_const)).mpr hq
  have hq2 : MemLp id 2 q := MemLp.of_bound aestronglyMeasurable_id R hb
  obtain ⟨hint, hcost⟩ := ou_displacement q hq2 t ht
  refine ⟨hj, ouCoupling_isCoupling q t, (hj.integral_comp hint.aestronglyMeasurable).trans ?_⟩
  rw [hcost]
  exact congrArg (fun m => (1 - exp (-t)) ^ 2 * m + (1 - exp (-2 * t)) * d)
    (hX.integral_comp (f := fun x => ‖x‖ ^ 2) (by fun_prop)).symm

private lemma ou_distance_bounds (R : ℝ) (q : Measure (V d)) [IsProbabilityMeasure q]
    (hq2 : MemLp id 2 q) (hm : (∫ x, ‖x‖ ^ 2 ∂q) ≤ R ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    let P : ProbabilityMeasure (V d) := ⟨q, inferInstance⟩
    let Q : ProbabilityMeasure (V d) := ⟨ouMarginal q t, inferInstance⟩
    let B := sqrt ((1 - exp (-t)) ^ 2 * R ^ 2 + (1 - exp (-2 * t)) * d)
    wasserstein 1 P Q ≤ wasserstein 2 P Q ∧ wasserstein 2 P Q ≤ ENNReal.ofReal B ∧
      B ≤ sqrt (t ^ 2 * R ^ 2 + 2 * t * d) := by
  refine ⟨wasserstein_mono (by norm_num) (by norm_num) _ _, ?_, ?_⟩
  · obtain ⟨hint, hcost⟩ := ou_displacement q hq2 t ht
    have hnonneg : 0 ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂(ouCoupling q t : Measure (V d × V d)) :=
      integral_nonneg fun _ => sq_nonneg _
    refine (wasserstein_le_of_isCoupling (p := 2) (by norm_num)
      (ouCoupling_isCoupling q t)).trans ?_
    simp only [ENNReal.rpow_two, edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num), ← Real.sqrt_eq_rpow, hcost]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
      (add_le_add_left (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) _))
  · apply Real.sqrt_le_sqrt
    have h₁ : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    have h₂ : 1 - exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h₃ : 1 - exp (-2 * t) ≤ 2 * t := by linarith [Real.add_one_le_exp (-2 * t)]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁ h₂ 2) (sq_nonneg R))
      (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg d))

/-- **Wasserstein bounds for early stopping.** In dimension `d ≥ 1`, for a probability `q`
carried by the closed ball of radius `R ≥ 0` and `t ≥ 0`, the order-one distance to the forward
law is at most the order-two distance. The latter is bounded by the square root of the coupling
cost with the data moment replaced by `R²`, then by `√(t² R² + 2 t d)`. No singularity or
optimality is needed. The cost and distance comparisons also hold without `_hd`.

Source: V. De Bortoli, [*Convergence of denoising diffusion models under the manifold
hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning
Research (2022), Section 3 (not read; unverified), for the early-stopping question.
The bounds are derived here. -/
public theorem wasserstein_ou (d : ℕ) (_hd : 1 ≤ d) (R : ℝ) (hR : 0 ≤ R)
    (q : Measure (V d)) [IsProbabilityMeasure q] (hq : q {x | ‖x‖ ≤ R} = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    let P : ProbabilityMeasure (V d) := ⟨q, inferInstance⟩
    let Q : ProbabilityMeasure (V d) := ⟨ouMarginal q t, inferInstance⟩
    let B := sqrt ((1 - exp (-t)) ^ 2 * R ^ 2 + (1 - exp (-2 * t)) * d)
    wasserstein 1 P Q ≤ wasserstein 2 P Q ∧ wasserstein 2 P Q ≤ ENNReal.ofReal B ∧
      B ≤ sqrt (t ^ 2 * R ^ 2 + 2 * t * d) := by
  have hb : ∀ᵐ x ∂q, ‖x‖ ≤ R :=
    (mem_ae_iff_prob_eq_one (measurableSet_le measurable_norm measurable_const)).mpr hq
  have hq2 : MemLp id 2 q := MemLp.of_bound aestronglyMeasurable_id R hb
  refine ou_distance_bounds R q hq2 ?_ t ht
  have hi : Integrable (fun x => ‖x‖ ^ 2) q := hq2.integrable_norm_pow two_ne_zero
  have ha : ∀ᵐ x ∂q, ‖x‖ ^ 2 ≤ R ^ 2 := hb.mono fun x hx => by
    simpa only [sq_le_sq, abs_norm, abs_of_nonneg hR] using hx
  simpa using integral_mono_ae hi (integrable_const (R ^ 2)) ha

/-- **Zero stopping time.** For a probability carried by a ball of radius `R ≥ 0` in dimension
`d ≥ 1`, the time-zero law is `q` and all four terms of `wasserstein_ou` vanish.
`ouMarginal_zero` identifies the two laws.

Source: V. De Bortoli, [*Convergence of denoising diffusion models under the manifold
hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning
Research (2022), Section 3 (not read; unverified), for the early-stopping question. -/
public theorem ou_zero_time (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 ≤ R)
    (q : Measure (V d)) [IsProbabilityMeasure q] (hq : q {x | ‖x‖ ≤ R} = 1) :
    let P : ProbabilityMeasure (V d) := ⟨q, inferInstance⟩
    let Q : ProbabilityMeasure (V d) := ⟨ouMarginal q 0, inferInstance⟩
    ouMarginal q 0 = q ∧ wasserstein 1 P Q = 0 ∧ wasserstein 2 P Q = 0 ∧
      sqrt ((1 - exp (-0)) ^ 2 * R ^ 2 + (1 - exp (-2 * 0)) * d) = 0 ∧
      sqrt (0 ^ 2 * R ^ 2 + 2 * 0 * d) = 0 := by
  obtain ⟨h₁, h₂, _⟩ := wasserstein_ou d hd R hR q hq 0 le_rfl
  simp only [neg_zero, mul_zero, Real.exp_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero, Real.sqrt_zero, ENNReal.ofReal_zero] at h₂
  exact ⟨ouMarginal_zero q, le_antisymm (h₁.trans h₂) bot_le, le_antisymm h₂ bot_le,
    by simp, by simp⟩

end Cslib.MachineLearning.ScoreDiffusion
