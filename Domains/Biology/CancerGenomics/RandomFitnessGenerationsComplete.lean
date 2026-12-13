/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RandomFitnessGenerations
public import Domains.Biology.CancerGenomics.RandomFitnessGenerationsMeanFromAsymptotics
public import MathlibExt.Probability.StableDistribution
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import MathlibExt.Probability.ProkhorovSequential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Limit theorems for mutant generations under bounded random fitness increments

Complete proofs of Theorems 2 and 3 of Durrett, Foo, Leder, Mayberry and Michor (2010) for the
model of `Domains.Biology.CancerGenomics.RandomFitnessGenerations`: type-$0$ cells number
$V_0 e^{\lambda_0 t}$ with $\lambda_0 = a_0 - d_0 > 0$, type-$0$ cells produce type-$1$ mutants
at rate $u_1$, and each mutation adds an independent fitness increment with measurable density
$g$ on $[0, b]$ satisfying $0 \le g \le G$, left-continuity at $b$, and $g(b) > 0$.

* `firstGeneration_laplace_limit` (Theorem 2): the Laplace transform of
  $S(t) Z_1(t) = t^{1 + b/\lambda_0} e^{-(\lambda_0 + b) t} Z_1(t)$ converges to
  $\exp(-V_0 u_1 \theta^\alpha c_1(\lambda_0, b))$ with $\alpha = \lambda_0 / (\lambda_0 + b)$,
  the rescaled size converges weakly to a probability law $V_1$ on $[0, \infty)$ with that
  Laplace transform, $V_1$ is stable of index $\alpha$, and $P(V_1 > v) \asymp v^{-\alpha}$.
* `firstGeneration_poisson_limit` (Theorem 3): the expected number of first-generation clones
  whose rescaled size exceeds $z > 0$ tends to $A_1(\lambda_0, b) u_1 V_0 z^{-\alpha}$, and
  every weak limit $V_1$ of $S(t) Z_1(t)$ has the Laplace transform of the sum of points of a
  Poisson process on $(0, \infty)$ with mean measure `poissonMeanMeasure`.

## References

* R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, *Evolutionary dynamics of tumor
  progression with random fitness values*, Theoretical Population Biology 78 (2010), 54–66,
  <https://doi.org/10.1016/j.tpb.2010.05.001>; arXiv:1003.1927 (numbering of the preprint):
  Section 1.1 (Theorems 2–4 and Eq. (1.1)) and Section 3 (proofs of Theorems 2 and 3).
-/

@[expose] public section

open Real MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal NNReal
open Domains.Biology.CancerGenomics.RandomFitnessGenerations
open MathlibExt.Probability.StableDistribution
open MathlibExt.Probability.LinearBirthDeath

namespace WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted

/-! ### Section 1: Compound Poisson law and Laplace transform -/

private lemma convPow_univ {η : Measure ℕ} [IsFiniteMeasure η] (k : ℕ) :
    (η.convPow k) univ = (η univ) ^ k := by
  induction k with
  | zero => simp [Measure.convPow_zero]
  | succ k ih =>
    have : IsFiniteMeasure (η.convPow k) := by
      refine ⟨?_⟩
      rw [ih]
      exact ENNReal.pow_lt_top (measure_lt_top η univ)
    rw [Measure.convPow_succ, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]

private lemma isFiniteMeasure_convPow {η : Measure ℕ} [IsFiniteMeasure η] (k : ℕ) :
    IsFiniteMeasure (η.convPow k) := by
  refine ⟨?_⟩
  rw [convPow_univ]
  exact ENNReal.pow_lt_top (measure_lt_top η univ)

private lemma isProbabilityMeasure_compoundPoissonLaw {η : Measure ℕ} [IsFiniteMeasure η] :
    IsProbabilityMeasure (compoundPoissonLaw η) := by
  refine ⟨?_⟩
  rw [compoundPoissonLaw, Measure.sum_apply _ MeasurableSet.univ]
  have hm : η univ = ENNReal.ofReal (η.real univ) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top η univ)]
  simp only [smul_apply, smul_eq_mul, convPow_univ, hm]
  have hsum : HasSum (fun n : ℕ => exp (-η.real univ) / (n.factorial : ℝ) * (η.real univ) ^ n) 1 :=
    by
    have h0 : HasSum (fun n : ℕ => (η.real univ) ^ n / (n.factorial : ℝ)) (exp (η.real univ)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (η.real univ)
    have h := h0.mul_left (exp (-η.real univ))
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    refine h.congr_fun fun n => ?_
    ring
  rw [← ENNReal.ofReal_one, ← hsum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable]
  congr 1
  funext n
  rw [← ENNReal.ofReal_pow (measureReal_nonneg (μ := η) (s := univ)),
    ← ENNReal.ofReal_mul (by positivity)]

private lemma integral_exp_neg_convPow {η : Measure ℕ} [IsFiniteMeasure η]
    {r : ℝ} (k : ℕ) :
    ∫ n : ℕ, exp (-(r * n)) ∂(η.convPow k) = (∫ n : ℕ, exp (-(r * n)) ∂η) ^ k := by
  induction k with
  | zero => simp [Measure.convPow_zero]
  | succ k ih =>
    have : IsFiniteMeasure (η.convPow k) := isFiniteMeasure_convPow k
    rw [Measure.convPow_succ, Measure.conv,
      integral_map (by fun_prop) (by fun_prop)]
    have hsplit : (fun p : ℕ × ℕ => exp (-(r * ((p.1 + p.2 : ℕ) : ℝ)))) =
        fun p : ℕ × ℕ => exp (-(r * p.1)) * exp (-(r * p.2)) := by
      funext p
      push_cast
      rw [← exp_add]
      congr 1
      ring
    rw [hsplit, MeasureTheory.integral_prod_mul (f := fun n : ℕ => exp (-(r * n)))
      (g := fun n : ℕ => exp (-(r * n))), ih, pow_succ]

private lemma integrable_exp_neg_nat (μ : Measure ℕ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun n : ℕ => exp (-(r * n))) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private lemma integral_exp_neg_compoundPoissonLaw {η : Measure ℕ} [IsFiniteMeasure η]
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ n : ℕ, exp (-(r * n)) ∂(compoundPoissonLaw η) =
      exp (-∫ n : ℕ, (1 - exp (-(r * n))) ∂η) := by
  have : IsProbabilityMeasure (compoundPoissonLaw η) := isProbabilityMeasure_compoundPoissonLaw
  have hint : Integrable (fun n : ℕ => exp (-(r * n))) (compoundPoissonLaw η) :=
    integrable_exp_neg_nat _ hr
  rw [compoundPoissonLaw] at hint ⊢
  rw [integral_sum_measure hint]
  have hterm : ∀ k : ℕ, ∫ n : ℕ, exp (-(r * n)) ∂(ENNReal.ofReal (exp (-η.real univ) /
      (k.factorial : ℝ)) • η.convPow k) =
      exp (-η.real univ) * ((∫ n : ℕ, exp (-(r * n)) ∂η) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_exp_neg_convPow k]
    ring
  simp_rw [hterm]
  have hseries0 : HasSum (fun k : ℕ => (∫ n : ℕ, exp (-(r * n)) ∂η) ^ k / (k.factorial : ℝ))
      (exp (∫ n : ℕ, exp (-(r * n)) ∂η)) := by
    simpa [Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (∫ n : ℕ, exp (-(r * n)) ∂η)
  have hseries' := hseries0.mul_left (exp (-η.real univ))
  rw [hseries'.tsum_eq, ← exp_add]
  congr 1
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_exp_neg_nat η hr),
    integral_const, smul_eq_mul, mul_one]
  ring

/-! ### Section 2: Beta and Gamma integral identities -/

private lemma integrableOn_Ioi_zero_comp_mul_left {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun x => f (c * x)) (Ioi 0) := by
  have h1 : Integrable ((Ioi (0 : ℝ)).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioi).2 hf
  have h2 := h1.comp_mul_left' hc.ne'
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine h2.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : 0 < x
  · simp [Set.indicator, hx, mul_pos hc hx]
  · simp [Set.indicator, hx, show ¬ (0 < c * x) by nlinarith]

private lemma integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), exp (-(c * x)) = c⁻¹ := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => exp (-u)) 0 hc
  rw [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at h
  exact h

private lemma integral_rpow_div_one_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ v in Ioi (0 : ℝ), v ^ (-α) / (1 + v) = Gamma α * Gamma (1 - α) := by
  have hG1 : Gamma α = ∫ x in Ioi (0 : ℝ), exp (-x) * x ^ (α - 1) := Real.Gamma_eq_integral hα0
  have hG2 : Gamma (1 - α) = ∫ y in Ioi (0 : ℝ), exp (-y) * y ^ (-α) := by
    have := Real.Gamma_eq_integral (show 0 < 1 - α by linarith)
    simpa [sub_sub_cancel_left] using this
  have hG1_enn : ENNReal.ofReal (Gamma α) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (exp (-x) * x ^ (α - 1)) := by
    rw [hG1, ofReal_integral_eq_lintegral_ofReal (Real.GammaIntegral_convergent hα0)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hx) _)
  have hG2_enn : ENNReal.ofReal (Gamma (1 - α)) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (exp (-y) * y ^ (-α)) := by
    have hconv : IntegrableOn (fun y : ℝ => exp (-y) * y ^ (-α)) (Ioi 0) := by
      have := Real.GammaIntegral_convergent (show 0 < 1 - α by linarith)
      simpa [sub_sub_cancel_left] using this
    rw [hG2, ofReal_integral_eq_lintegral_ofReal hconv]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hy) _)
  have hsub_enn : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (exp (-x) * x ^ (α - 1)) * ENNReal.ofReal (Gamma (1 - α)) =
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(x * (1 + v))) * v ^ (-α)) := by
    intro x hx
    have hx' : 0 < x := hx
    have hch := integral_comp_mul_left_Ioi' (fun y : ℝ => exp (-y) * y ^ (-α)) 0 hx'
    rw [mul_zero, ← hG2, smul_eq_mul] at hch
    have hconv : IntegrableOn (fun v : ℝ => exp (-(x * v)) * (x * v) ^ (-α)) (Ioi 0) := by
      have h1 : IntegrableOn (fun y : ℝ => exp (-y) * y ^ (-α)) (Ioi 0) := by
        have := Real.GammaIntegral_convergent (show 0 < 1 - α by linarith)
        simpa [sub_sub_cancel_left] using this
      have h2 := integrableOn_Ioi_zero_comp_mul_left hx' h1
      exact h2
    have hconv2 : IntegrableOn (fun v : ℝ => exp (-(x * (1 + v))) * v ^ (-α)) (Ioi 0) := by
      have h1 : IntegrableOn (fun v : ℝ => exp (-x) * x ^ (α - 1) * x *
          (exp (-(x * v)) * (x * v) ^ (-α))) (Ioi 0) :=
        hconv.const_mul (exp (-x) * x ^ (α - 1) * x)
      refine IntegrableOn.congr_fun h1 (fun v hv => ?_) measurableSet_Ioi
      have hv' : 0 < v := hv
      rw [Real.mul_rpow hx'.le hv'.le]
      have hxpow : x ^ (α - 1) * x * x ^ (-α) = 1 := by
        rw [← Real.rpow_add_one hx'.ne', ← Real.rpow_add hx']
        have : α - 1 + 1 + -α = 0 := by ring
        rw [this, Real.rpow_zero]
      have hexp : exp (-x) * exp (-(x * v)) = exp (-(x * (1 + v))) := by
        rw [← exp_add]; congr 1; ring
      calc exp (-x) * x ^ (α - 1) * x * (exp (-(x * v)) * (x ^ (-α) * v ^ (-α)))
          = (x ^ (α - 1) * x * x ^ (-α)) * (exp (-x) * exp (-(x * v))) * v ^ (-α) := by ring
        _ = exp (-(x * (1 + v))) * v ^ (-α) := by rw [hxpow, hexp, one_mul]
    rw [← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (rpow_nonneg hx'.le _)),
      ← hch, ← mul_assoc, ← integral_const_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hconv2]
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv' : 0 < v := hv
      rw [Real.mul_rpow hx'.le hv'.le]
      have hxpow : x ^ (α - 1) * x * x ^ (-α) = 1 := by
        rw [← Real.rpow_add_one hx'.ne', ← Real.rpow_add hx']
        have : α - 1 + 1 + -α = 0 := by ring
        rw [this, Real.rpow_zero]
      have hexp : exp (-x) * exp (-(x * v)) = exp (-(x * (1 + v))) := by
        rw [← exp_add]; congr 1; ring
      calc exp (-x) * x ^ (α - 1) * x * (exp (-(x * v)) * (x ^ (-α) * v ^ (-α)))
          = (x ^ (α - 1) * x * x ^ (-α)) * (exp (-x) * exp (-(x * v))) * v ^ (-α) := by ring
        _ = exp (-(x * (1 + v))) * v ^ (-α) := by rw [hxpow, hexp, one_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hv) _)
  have hlint : ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-α) / (1 + v)) =
      ENNReal.ofReal (Gamma α * Gamma (1 - α)) := by
    rw [ENNReal.ofReal_mul (Real.Gamma_nonneg_of_nonneg hα0.le), hG1_enn,
      ← lintegral_mul_const _ (by fun_prop),
      setLIntegral_congr_fun measurableSet_Ioi hsub_enn,
      lintegral_lintegral_swap (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv' : 0 < v := hv
    have h1v : 0 < 1 + v := by linarith
    have hint : IntegrableOn (fun x : ℝ => exp (-(x * (1 + v))) * v ^ (-α)) (Ioi 0) := by
      have h1 := integrableOn_Ioi_zero_comp_mul_left h1v (integrableOn_exp_neg_Ioi (0 : ℝ))
      refine IntegrableOn.congr_fun (h1.mul_const (v ^ (-α))) (fun x _ => ?_) measurableSet_Ioi
      rw [mul_comm x (1 + v)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      rw [integral_mul_const]
      have hexp : ∫ x in Ioi (0 : ℝ), exp (-(x * (1 + v))) = (1 + v)⁻¹ := by
        simpa [mul_comm] using integral_exp_neg_mul_Ioi_zero h1v
      rw [hexp, div_eq_mul_inv, mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      exact mul_nonneg (exp_pos _).le (rpow_nonneg hv'.le _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun v : ℝ => v ^ (-α) / (1 + v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have : 0 < v := hv
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable), hlint,
    ENNReal.toReal_ofReal (mul_nonneg (Real.Gamma_nonneg_of_nonneg hα0.le)
      (Real.Gamma_nonneg_of_nonneg (by linarith)))]

private lemma integral_poissonMeanMeasure_one_sub_exp {A α θ : ℝ} (hA : 0 ≤ A) (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : 0 ≤ θ) :
    ∫ z, (1 - exp (-(θ * z))) ∂(poissonMeanMeasure A α) = A * θ ^ α * Gamma (1 - α) := by
  rcases hθ.eq_or_lt with rfl | hθpos
  · simp [Real.zero_rpow hα0.ne']
  · rw [poissonMeanMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hsmul : ∀ z ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal (α * A * z ^ (-(α + 1)))).toReal • (1 - exp (-(θ * z))) =
          (1 - exp (-(θ * z))) * (α * A * z ^ (-(α + 1))) := by
      intro z hz
      have hz' : 0 < z := hz
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hsmul]
    have hftc_enn : ∀ z ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - exp (-(θ * z))) * (α * A * z ^ (-(α + 1)))) =
          ∫⁻ y in Ioi (0 : ℝ),
            (Ioc (0 : ℝ) z).indicator (fun y => ENNReal.ofReal (θ * exp (-(θ * y)) *
              (α * A * z ^ (-(α + 1))))) y := by
      intro z hz
      have h1 : 1 - exp (-(θ * z)) = ∫ y in Ioc (0 : ℝ) z, θ * exp (-(θ * y)) := by
        rw [← intervalIntegral.integral_of_le hz.le]
        have hd : ∀ y ∈ uIcc (0 : ℝ) z,
            HasDerivAt (fun u => -exp (-(θ * u))) (θ * exp (-(θ * y))) y := by
          intro y _
          have h' : HasDerivAt (fun u => -(θ * u)) (-θ) y := by
            have := (hasDerivAt_id y).const_mul (-θ)
            simpa [neg_mul] using this
          convert h'.exp.neg using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp; ring
      have hint_y : IntegrableOn (fun y => θ * exp (-(θ * y)) * (α * A * z ^ (-(α + 1))))
          (Ioc 0 z) :=
        ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      have hnn_y : ∀ᵐ y ∂volume.restrict (Ioc (0 : ℝ) z),
          0 ≤ θ * exp (-(θ * y)) * (α * A * z ^ (-(α + 1))) :=
        Eventually.of_forall fun y => by
          have : 0 < z := hz
          positivity
      rw [h1, ← integral_mul_const, ofReal_integral_eq_lintegral_ofReal hint_y hnn_y,
        lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Ioc_inter_Ioi, max_self]
    have hlint : ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 - exp (-(θ * z))) * (α * A * z ^ (-(α + 1)))) =
          ENNReal.ofReal (A * θ ^ α * Gamma (1 - α)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi hftc_enn]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          (Ioc (0 : ℝ) p.1).indicator (fun y => ENNReal.ofReal (θ * exp (-(θ * y)) *
            (α * A * p.1 ^ (-(α + 1))))) p.2) := by
        have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        have heq : (fun p : ℝ × ℝ => (Ioc (0 : ℝ) p.1).indicator
            (fun y => ENNReal.ofReal (θ * exp (-(θ * y)) * (α * A * p.1 ^ (-(α + 1))))) p.2) =
            {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}.indicator
              (fun p => ENNReal.ofReal (θ * exp (-(θ * p.2)) * (α * A * p.1 ^ (-(α + 1))))) := by
          funext p
          by_cases hp : 0 < p.2 ∧ p.2 ≤ p.1 <;> simp [Set.indicator, hp]
        rw [heq]
        exact Measurable.indicator (by fun_prop) hset
      rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      have hinner : ∀ y ∈ Ioi (0 : ℝ),
          ∫⁻ z in Ioi (0 : ℝ), (Ioc (0 : ℝ) z).indicator
              (fun y => ENNReal.ofReal (θ * exp (-(θ * y)) * (α * A * z ^ (-(α + 1))))) y =
            ENNReal.ofReal (θ * exp (-(θ * y)) * (A * y ^ (-α))) := by
        intro y hy
        have hy' : 0 < y := hy
        have hcongr : ∀ z ∈ Ioi (0 : ℝ),
            (Ioc (0 : ℝ) z).indicator (fun y => ENNReal.ofReal (θ * exp (-(θ * y)) *
              (α * A * z ^ (-(α + 1))))) y =
              (Ici y).indicator (fun z => ENNReal.ofReal (θ * exp (-(θ * y)) *
                (α * A * z ^ (-(α + 1))))) z := by
          intro z _
          by_cases hzy : y ≤ z <;> simp [Set.indicator, hy', hzy]
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
          lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
        have hinter : Ici y ∩ Ioi (0 : ℝ) = Ici y :=
          inter_eq_left.2 fun z hz => lt_of_lt_of_le hy' hz
        rw [hinter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
        have hlt : -(α + 1) < -1 := by linarith
        have hint_z : IntegrableOn (fun z : ℝ => θ * exp (-(θ * y)) * (α * A * z ^ (-(α + 1))))
            (Ioi y) :=
          ((integrableOn_Ioi_rpow_of_lt hlt hy').const_mul (α * A)).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hint_z]
        · congr 1
          rw [integral_const_mul, integral_const_mul, integral_Ioi_rpow_of_lt hlt hy']
          have hsub1 : -(α + 1) + 1 = -α := by ring
          rw [hsub1]
          field_simp
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          have : 0 < z := hy'.trans hz
          positivity
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      have hint_y : IntegrableOn (fun y : ℝ => θ * exp (-(θ * y)) * (A * y ^ (-α))) (Ioi 0) := by
        have h1 : IntegrableOn (fun u : ℝ => exp (-u) * u ^ (-α)) (Ioi 0) := by
          have := Real.GammaIntegral_convergent (show 0 < 1 - α by linarith)
          simpa [sub_sub_cancel_left] using this
        have h2 := integrableOn_Ioi_zero_comp_mul_left hθpos h1
        refine IntegrableOn.congr_fun (h2.const_mul (θ * A * θ ^ α))
          (fun y hy => ?_) measurableSet_Ioi
        have hy' : 0 < y := hy
        rw [Real.mul_rpow hθpos.le hy'.le]
        have hθpow : θ ^ α * θ ^ (-α) = 1 := by
          rw [← Real.rpow_add hθpos, add_neg_cancel, Real.rpow_zero]
        calc θ * A * θ ^ α * (exp (-(θ * y)) * (θ ^ (-α) * y ^ (-α)))
            = (θ ^ α * θ ^ (-α)) * (θ * exp (-(θ * y)) * (A * y ^ (-α))) := by ring
          _ = θ * exp (-(θ * y)) * (A * y ^ (-α)) := by rw [hθpow, one_mul]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y]
      · congr 1
        have hch := integral_comp_mul_left_Ioi' (fun u : ℝ => exp (-u) * u ^ (-α)) 0 hθpos
        rw [mul_zero, smul_eq_mul] at hch
        have hG : Gamma (1 - α) = ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (-α) := by
          have := Real.Gamma_eq_integral (show 0 < 1 - α by linarith)
          simpa [sub_sub_cancel_left] using this
        have hmul : ∫ y in Ioi (0 : ℝ), θ * exp (-(θ * y)) * (A * y ^ (-α)) =
            A * θ ^ α * (θ * ∫ y in Ioi (0 : ℝ), exp (-(θ * y)) * (θ * y) ^ (-α)) := by
          rw [← integral_const_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
          have hy' : 0 < y := hy
          rw [Real.mul_rpow hθpos.le hy'.le]
          have hθpow : θ ^ α * θ ^ (-α) = 1 := by
            rw [← Real.rpow_add hθpos, add_neg_cancel, Real.rpow_zero]
          calc θ * exp (-(θ * y)) * (A * y ^ (-α))
              = A * (θ ^ α * θ ^ (-α)) * (θ * (exp (-(θ * y)) * y ^ (-α))) := by
                rw [hθpow]; ring
            _ = A * θ ^ α * (θ * (exp (-(θ * y)) * (θ ^ (-α) * y ^ (-α)))) := by ring
        rw [hmul, hch, hG]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have : 0 < y := hy
        positivity
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun z : ℝ =>
        (1 - exp (-(θ * z))) * (α * A * z ^ (-(α + 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' : 0 < z := hz
      have h1 : 0 ≤ 1 - exp (-(θ * z)) := sub_nonneg.2 (exp_le_one_iff.2 (by nlinarith))
      positivity
    rw [integral_eq_lintegral_of_nonneg_ae hnn
        (Measurable.aestronglyMeasurable (by fun_prop)), hlint,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hA (rpow_nonneg hθpos.le _))
        (Real.Gamma_nonneg_of_nonneg (by linarith)))]

/-! ### Section 5: Laplace uniqueness, weak convergence, stability, and tails -/

private lemma eq_of_laplace_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hlap : ∀ θ : ℝ, 0 ≤ θ → ∫ x, exp (-(θ * x)) ∂μ = ∫ x, exp (-(θ * x)) ∂ν) :
    μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hf_supp : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, M ≤ x → f x = 0 := by
    obtain ⟨R, hR⟩ := (f.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ))
    refine ⟨max R 0 + 1, by positivity, fun x hx => ?_⟩
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_abs_self x, le_max_left R 0]
  obtain ⟨M, hM, hMzero⟩ := hf_supp
  -- Define continuous h on [0, 1] with h (exp (-x)) = f x for x ≥ 0
  let hfun : ℝ → ℝ := fun u => if u ≤ 0 then 0 else f (-Real.log u)
  have hh_cont : ContinuousOn hfun (Icc 0 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      have hzero_near : ∀ᶠ v in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), hfun v = 0 := by
        have hmem : Iio (exp (-M)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (exp_pos _)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with v hv hvIcc
        dsimp only [hfun]
        split_ifs with hv0
        · rfl
        · push Not at hv0
          apply hMzero
          have hlog : Real.log v < -M := by
            rw [← Real.log_exp (-M)]
            exact Real.log_lt_log hv0 hv
          linarith
      exact ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const hzero_near
        (by simp [hfun])
    · have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have heq : ∀ᶠ v in 𝓝 u, hfun v = f (-Real.log v) := by
        filter_upwards [Ioi_mem_nhds hupos] with v hv
        simp [hfun, not_le.2 hv]
      have hc : ContinuousAt (fun v => f (-Real.log v)) u :=
        f.continuous.continuousAt.comp ((Real.continuousAt_log hupos.ne').neg)
      exact (hc.congr (heq.mono fun _ h => h.symm)).continuousWithinAt
  let hC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun u => hfun u.1, hh_cont.comp_continuous continuous_subtype_val
    (fun u => u.2)⟩
  have hpoly_eq : ∀ p : Polynomial ℝ,
      ∫ x, p.eval (exp (-x)) ∂μ = ∫ x, p.eval (exp (-x)) ∂ν := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have hint_p : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ (Iio 0) = 0 →
          Integrable (fun x => p.eval (exp (-x))) ρ := by
        intro ρ _ hρ
        have hbdd : ∃ C, ∀ u ∈ Icc (0 : ℝ) 1, ‖p.eval u‖ ≤ C :=
          (isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn)
        obtain ⟨C, hC⟩ := hbdd
        refine Integrable.mono' (integrable_const C) (by fun_prop) ?_
        have hae : ∀ᵐ x ∂ρ, 0 ≤ x := by
          rw [ae_iff]; convert hρ using 2; ext x; simp [not_le]
        filter_upwards [hae] with x hx
        exact hC (exp (-x)) ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩
      have hint_q : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ (Iio 0) = 0 →
          Integrable (fun x => q.eval (exp (-x))) ρ := by
        intro ρ _ hρ
        have hbdd : ∃ C, ∀ u ∈ Icc (0 : ℝ) 1, ‖q.eval u‖ ≤ C :=
          (isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn)
        obtain ⟨C, hC⟩ := hbdd
        refine Integrable.mono' (integrable_const C) (by fun_prop) ?_
        have hae : ∀ᵐ x ∂ρ, 0 ≤ x := by
          rw [ae_iff]; convert hρ using 2; ext x; simp [not_le]
        filter_upwards [hae] with x hx
        exact hC (exp (-x)) ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩
      simp only [Polynomial.eval_add]
      rw [integral_add (hint_p μ hμ) (hint_q μ hμ), integral_add (hint_p ν hν) (hint_q ν hν),
        hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      have heq : (fun x : ℝ => a * exp (-x) ^ n) = fun x => a * exp (-((n : ℝ) * x)) := by
        funext x; rw [← exp_nat_mul]; congr 2; ring
      rw [heq, integral_const_mul, integral_const_mul, hlap n (Nat.cast_nonneg n)]
  have hdiff : ∀ ε : ℝ, 0 < ε → |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 hC ε hε
    have hbound : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ (Iio 0) = 0 →
        |∫ x, f x ∂ρ - ∫ x, p.eval (exp (-x)) ∂ρ| ≤ ε := by
      intro ρ _ hρ
      have hae : ∀ᵐ x ∂ρ, 0 ≤ x := by
        rw [ae_iff]; convert hρ using 2; ext x; simp [not_le]
      have hint_f : Integrable (fun x => f x) ρ := f.toBoundedContinuousFunction.integrable ρ
      have hint_p : Integrable (fun x => p.eval (exp (-x))) ρ := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn p.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) (by fun_prop) ?_
        filter_upwards [hae] with x hx
        exact hC (exp (-x)) ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩
      rw [← integral_sub hint_f hint_p]
      calc |∫ x, (f x - p.eval (exp (-x))) ∂ρ|
          ≤ ∫ x, |f x - p.eval (exp (-x))| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, ε ∂ρ := by
            refine integral_mono_ae (hint_f.sub hint_p).abs (integrable_const ε) ?_
            filter_upwards [hae] with x hx
            have hmem : exp (-x) ∈ Icc (0 : ℝ) 1 := ⟨(exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩
            have hclose : ‖(p.toContinuousMapOn (Icc 0 1) - hC) ⟨exp (-x), hmem⟩‖ ≤ ε :=
              (ContinuousMap.norm_coe_le_norm _ ⟨exp (-x), hmem⟩).trans hp.le
            have hfval : hC ⟨exp (-x), hmem⟩ = f x := by
              simp [hC, hfun, not_le.2 (exp_pos (-x)), Real.log_exp]
            simp only [ContinuousMap.coe_sub, Pi.sub_apply, Polynomial.toContinuousMapOn_apply,
              hfval, Real.norm_eq_abs] at hclose
            rwa [abs_sub_comm] at hclose
        _ = ε := by simp
    have h1 := hbound μ hμ
    have h2 := hbound ν hν
    rw [hpoly_eq p] at h1
    have htri : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
        |∫ x, f x ∂μ - ∫ x, p.eval (exp (-x)) ∂ν| +
          |∫ x, f x ∂ν - ∫ x, p.eval (exp (-x)) ∂ν| := by
      have : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
          (∫ x, f x ∂μ - ∫ x, p.eval (exp (-x)) ∂ν) -
            (∫ x, f x ∂ν - ∫ x, p.eval (exp (-x)) ∂ν) := by ring
      rw [this]
      exact abs_sub _ _
    linarith
  by_contra hne
  have hpos : 0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν| := abs_pos.2 (sub_ne_zero.2 hne)
  linarith [hdiff (|∫ x, f x ∂μ - ∫ x, f x ∂ν| / 4) (by positivity)]

/-- Bounded continuous function `x ↦ exp (-(θ * max x 0))` for `θ ≥ 0`. -/
private noncomputable def laplaceBCF {θ : ℝ} (hθ : 0 ≤ θ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => exp (-(θ * max x 0)), by fun_prop⟩ 1
    (fun x y => by
      rw [Real.dist_eq]
      simp only [ContinuousMap.coe_mk]
      have hx : 0 ≤ exp (-(θ * max x 0)) := (exp_pos _).le
      have hx1 : exp (-(θ * max x 0)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [le_max_right x 0])
      have hy : 0 ≤ exp (-(θ * max y 0)) := (exp_pos _).le
      have hy1 : exp (-(θ * max y 0)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [le_max_right y 0])
      rw [abs_le]
      constructor <;> linarith)

private lemma integral_laplaceBCF_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, laplaceBCF hθ x ∂μ = ∫ x, exp (-(θ * x)) ∂μ := by
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; convert hμ using 2; ext x; simp [not_le]
  filter_upwards [hae] with x hx
  simp [laplaceBCF, max_eq_left hx]

private lemma measure_Iio_zero_of_weak_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : ι → Measure ℝ} {V : Measure ℝ} [IsProbabilityMeasure V]
    (hν0 : ∀ᶠ i in l, ν i (Iio 0) = 0)
    (hweak : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ x, φ x ∂(ν i)) l (𝓝 (∫ x, φ x ∂V))) :
    V (Iio 0) = 0 := by
  have hIic : ∀ n : ℕ, V (Iic (-(1 / ((n : ℝ) + 1)))) = 0 := by
    intro n
    set c : ℝ := 1 / ((n : ℝ) + 1)
    have hc : 0 < c := by positivity
    let ψ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x => max 0 (min 1 (-x / c)), by fun_prop⟩ 1
      (fun x y => by
        rw [Real.dist_eq]
        simp only [ContinuousMap.coe_mk]
        have hx0 : 0 ≤ max (0 : ℝ) (min 1 (-x / c)) := le_max_left _ _
        have hx1 : max (0 : ℝ) (min 1 (-x / c)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hy0 : 0 ≤ max (0 : ℝ) (min 1 (-y / c)) := le_max_left _ _
        have hy1 : max (0 : ℝ) (min 1 (-y / c)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rw [abs_le]; constructor <;> linarith)
    have hzero : ∀ᶠ i in l, ∫ x, ψ x ∂(ν i) = 0 := by
      filter_upwards [hν0] with i hi
      have hae : ∀ᵐ x ∂(ν i), 0 ≤ x := by
        rw [ae_iff]; convert hi using 2; ext x; simp [not_le]
      have hψ0 : ∀ᵐ x ∂(ν i), ψ x = 0 := by
        filter_upwards [hae] with x hx
        have hneg : -x / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
        simp [ψ, min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
      rw [integral_congr_ae hψ0, integral_zero]
    have hVψ : ∫ x, ψ x ∂V = 0 :=
      tendsto_nhds_unique (hweak ψ) (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    have hle : V.real (Iic (-c)) ≤ ∫ x, ψ x ∂V := by
      have h1 : V.real (Iic (-c)) = ∫ x, (Iic (-c)).indicator (fun _ => (1 : ℝ)) x ∂V := by
        rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
      rw [h1]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (ψ.integrable V) fun x => ?_
      by_cases hx : x ∈ Iic (-c)
      · rw [indicator_of_mem hx]
        have h1' : 1 ≤ -x / c := by
          rw [le_div_iff₀ hc]; have := Set.mem_Iic.1 hx; linarith
        simp [ψ, min_eq_left h1']
      · rw [indicator_of_notMem hx]
        exact le_max_left _ _
    have hreal0 : V.real (Iic (-c)) = 0 := le_antisymm (hle.trans hVψ.le) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top V _)).1 hreal0
  have hunion : Iio (0 : ℝ) = ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (-1 / x)
      refine ⟨n, ?_⟩
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul : -1 / x < (n : ℝ) + 1 := by linarith
      have hxneg : 0 < -x := by linarith
      rw [div_lt_iff_of_neg hx] at hmul
      rw [le_neg, div_le_iff₀ hnpos]
      nlinarith
    · rintro ⟨n, hn⟩
      have hnpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion, measure_iUnion_null hIic]

private lemma markov_tail_of_laplace {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Iio 0) = 0) {M : ℝ} (hM : 0 < M) :
    (1 - exp (-1)) * μ.real (Ioi M) ≤ 1 - ∫ x, exp (-(M⁻¹ * x)) ∂μ := by
  have h1 : 1 - ∫ x, exp (-(M⁻¹ * x)) ∂μ = ∫ x, (1 - exp (-(M⁻¹ * x))) ∂μ := by
    rw [integral_sub (integrable_const (1 : ℝ))]
    · simp
    · have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
        rw [ae_iff]; convert hμ using 2; ext x; simp [not_le]
      refine ((laplaceBCF (inv_nonneg.2 hM.le)).integrable μ).congr ?_
      filter_upwards [hae] with x hx
      simp [laplaceBCF, max_eq_left hx]
  rw [h1]
  have h2 : (1 - exp (-1)) * μ.real (Ioi M) =
      ∫ x, (Ioi M).indicator (fun _ => 1 - exp (-1)) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  rw [h2]
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]; convert hμ using 2; ext x; simp [not_le]
  have hint_exp : Integrable (fun x => exp (-(M⁻¹ * x))) μ := by
    refine ((laplaceBCF (inv_nonneg.2 hM.le)).integrable μ).congr ?_
    filter_upwards [hae] with x hx
    simp [laplaceBCF, max_eq_left hx]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const (1 : ℝ)).sub hint_exp) ?_
  filter_upwards [hae] with x hx
  by_cases hxM : M < x
  · rw [indicator_of_mem hxM]
    have hle : exp (-(M⁻¹ * x)) ≤ exp (-1) := by
      apply exp_le_exp.2
      have : 1 ≤ M⁻¹ * x := by rw [inv_mul_eq_div, one_le_div hM]; exact hxM.le
      linarith
    linarith
  · rw [indicator_of_notMem hxM]
    have : exp (-(M⁻¹ * x)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (inv_nonneg.2 hM.le) hx))
    linarith

private lemma exists_weak_limit_of_laplace_tendsto {ν : ℝ → Measure ℝ}
    {C α : ℝ} (hα0 : 0 < α)
    (hprob : ∀ᶠ t in atTop, IsProbabilityMeasure (ν t))
    (hsupp : ∀ᶠ t in atTop, ν t (Iio 0) = 0)
    (hlap : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun t => ∫ x, exp (-(θ * x)) ∂(ν t)) atTop (𝓝 (exp (-(C * θ ^ α))))) :
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-(C * θ ^ α))) ∧
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t => ∫ x, φ x ∂(ν t)) atTop (𝓝 (∫ v, φ v ∂V))) := by
  -- Helper: any sequence t_n → ∞ gives a tight sequence of probability measures
  have htight_seq : ∀ (t : ℕ → ℝ), Tendsto t atTop atTop →
      (∀ n, IsProbabilityMeasure (ν (t n))) → (∀ n, ν (t n) (Iio 0) = 0) →
      IsTightMeasureSet {ν (t n) | n} := by
    intro t ht hpn hs0
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases hεtop : ε = ∞
    · exact ⟨Icc 0 1, isCompact_Icc, fun μ _ => by simp [hεtop]⟩
    have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
    have hc0 : 0 < 1 - exp (-1) := sub_pos.2 (exp_lt_one_iff.2 (by norm_num))
    -- Pick M₀ large enough that (1 - exp(-C M₀^{-α})) / (1 - e^{-1}) < ε.toReal / 2
    have hlimM : Tendsto (fun M : ℝ => (1 - exp (-(C * M⁻¹ ^ α))) / (1 - exp (-1))) atTop (𝓝 0) :=
      by
      have h1 : Tendsto (fun M : ℝ => M⁻¹ ^ α) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hα0.ne'] using
          (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp tendsto_inv_atTop_zero
      have h2 : Tendsto (fun M : ℝ => exp (-(C * M⁻¹ ^ α))) atTop (𝓝 1) := by
        have harg : Tendsto (fun M : ℝ => -(C * M⁻¹ ^ α)) atTop (𝓝 0) := by
          simpa using (h1.const_mul C).neg
        have hcomp : Tendsto (fun M : ℝ => exp (-(C * M⁻¹ ^ α))) atTop (𝓝 (exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp harg
        rwa [Real.exp_zero] at hcomp
      have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).div_const (1 - exp (-1))
      simpa using h3
    obtain ⟨M₀, hM₀pos, hM₀⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧
        (1 - exp (-(C * M₀⁻¹ ^ α))) / (1 - exp (-1)) < ε.toReal / 2 := by
      have hev :=
        (hlimM.eventually (Iio_mem_nhds (half_pos hεpos))).and (eventually_gt_atTop (0 : ℝ))
      obtain ⟨M₀, h1, h2⟩ := hev.exists
      exact ⟨M₀, h2, h1⟩
    -- Eventually in n, ν(t n) (Ioi M₀) ≤ ε
    have hevN : ∀ᶠ n : ℕ in atTop, (ν (t n)).real (Ioi M₀) ≤ ε.toReal := by
      have hl := (hlap M₀⁻¹ (inv_nonneg.2 hM₀pos.le)).comp ht
      have hlt : 1 - (1 - exp (-1)) * ε.toReal < exp (-(C * M₀⁻¹ ^ α)) := by
        have hmul : 1 - exp (-(C * M₀⁻¹ ^ α)) < ε.toReal / 2 * (1 - exp (-1)) :=
          (div_lt_iff₀ hc0).1 hM₀
        nlinarith
      filter_upwards [hl.eventually (Ioi_mem_nhds hlt)] with n hn
      dsimp only [Function.comp_apply] at hn
      have := hpn n
      have hmk := markov_tail_of_laplace (hs0 n) hM₀pos
      have : (1 - exp (-1)) * (ν (t n)).real (Ioi M₀) ≤ (1 - exp (-1)) * ε.toReal := by linarith
      exact le_of_mul_le_mul_left this hc0
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevN
    -- For each k < N, find M_k such that ν(t k) (Ioi M_k) ≤ ε.toReal
    have hfin : ∀ k : Fin N, ∃ M : ℝ, 0 < M ∧ (ν (t k)).real (Ioi M) ≤ ε.toReal := by
      intro k
      have := hpn k
      have hlim_k : Tendsto (fun M : ℕ => ν (t k) (Ioi (M : ℝ))) atTop (𝓝 0) := by
        have hant : Antitone (fun M : ℕ => Ioi (M : ℝ)) := fun a b hab =>
          Ioi_subset_Ioi (by exact_mod_cast hab)
        have hinter : ⋂ M : ℕ, Ioi (M : ℝ) = (∅ : Set ℝ) := by
          ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
          exact exists_nat_ge x
        have h := tendsto_measure_iInter_atTop (μ := ν (t k))
          (fun M => measurableSet_Ioi.nullMeasurableSet)
          hant ⟨0, measure_ne_top (ν (t k)) _⟩
        rwa [hinter, measure_empty] at h
      obtain ⟨M, hM⟩ := (hlim_k.eventually (Iio_mem_nhds hε)).exists
      refine ⟨(M : ℝ) + 1, by positivity, ?_⟩
      have hle : ν (t k) (Ioi ((M : ℝ) + 1)) ≤ ε :=
        (measure_mono (Ioi_subset_Ioi (by linarith))).trans hM.le
      exact ENNReal.toReal_mono hεtop hle
    choose Mk hMkpos hMk using hfin
    let Mmax : ℝ := Finset.univ.fold max M₀ Mk
    have hM0_le : M₀ ≤ Mmax := by
      have : ∀ (s : Finset (Fin N)), M₀ ≤ s.fold max M₀ Mk := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
      exact this Finset.univ
    have hMk_le : ∀ k : Fin N, Mk k ≤ Mmax := by
      intro k
      have : ∀ (s : Finset (Fin N)), k ∈ s → Mk k ≤ s.fold max M₀ Mk := by
        intro s hs; induction s using Finset.induction_on with
        | empty => simp at hs
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]
          rcases Finset.mem_insert.1 hs with rfl | hs'
          · exact le_max_left _ _
          · exact (ih hs').trans (le_max_right _ _)
      exact this Finset.univ (Finset.mem_univ k)
    refine ⟨Icc 0 Mmax, isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := hpn n
    have hcompl : (Icc 0 Mmax)ᶜ = Iio 0 ∪ Ioi Mmax := by
      ext x
      simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
    rw [hcompl]
    calc ν (t n) (Iio 0 ∪ Ioi Mmax)
        ≤ ν (t n) (Iio 0) + ν (t n) (Ioi Mmax) := measure_union_le _ _
      _ = ν (t n) (Ioi Mmax) := by rw [hs0 n, zero_add]
      _ ≤ ε := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (ν (t n)) (Ioi Mmax)),
          ← ENNReal.ofReal_toReal hεtop]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hn : N ≤ n
        · exact (measureReal_mono (Ioi_subset_Ioi hM0_le)).trans (hN n hn)
        · push Not at hn
          exact (measureReal_mono (Ioi_subset_Ioi (hMk_le ⟨n, hn⟩))).trans (hMk ⟨n, hn⟩)
  -- Construct V from any sequence t_n = T + n
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hprob.and hsupp)
  let t0 : ℕ → ℝ := fun n => T + n
  have ht0 : Tendsto t0 atTop atTop :=
    tendsto_atTop_add_const_left _ T tendsto_natCast_atTop_atTop
  let μ0 : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨ν (t0 n), (hT (t0 n) (by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) n])).1⟩
  have htight0 : IsTightMeasureSet {((μ0 n : ProbabilityMeasure ℝ) : Measure ℝ) | n} :=
    htight_seq t0 ht0
      (fun n => (hT (t0 n) (by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) n])).1)
      (fun n => (hT (t0 n) (by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) n])).2)
  obtain ⟨g, hg, Vp, hVlim⟩ :=
    (MathlibExt.Probability.ProkhorovSequential.prokhorov_sequential μ0).1 htight0 id strictMono_id
  let V : Measure ℝ := (Vp : Measure ℝ)
  have : IsProbabilityMeasure V := Vp.prop
  have hVweak_sub : ∀ φ : ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ x, φ x ∂(ν (t0 (g n)))) atTop (𝓝 (∫ v, φ v ∂V)) := by
    intro φ
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hVlim) φ
  have hVsupp : V (Iio 0) = 0 :=
    measure_Iio_zero_of_weak_limit
      (Eventually.of_forall fun n =>
        (hT (t0 (g n)) (by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) (g n)])).2)
      hVweak_sub
  have hVlap : ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-(C * θ ^ α)) := by
    intro θ hθ
    rw [← integral_laplaceBCF_of_Iio_zero hVsupp hθ]
    have h1 := hVweak_sub (laplaceBCF hθ)
    have h2 : Tendsto (fun n => ∫ x, laplaceBCF hθ x ∂(ν (t0 (g n)))) atTop
        (𝓝 (exp (-(C * θ ^ α)))) := by
      refine ((hlap θ hθ).comp (ht0.comp hg.tendsto_atTop)).congr fun n => ?_
      exact (integral_laplaceBCF_of_Iio_zero
        (hT (t0 (g n)) (by dsimp [t0]; linarith [Nat.cast_nonneg (α := ℝ) (g n)])).2 hθ).symm
    exact tendsto_nhds_unique h1 h2
  -- Full weak convergence by the subsequence principle
  refine ⟨V, inferInstance, hVsupp, hVlap, fun φ => ?_⟩
  rw [tendsto_iff_seq_tendsto]
  intro s hs
  -- Show every subsequence of (fun n => ∫ φ ∂(ν (s n))) has a further subsequence converging to ∫
  -- φ ∂V
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  -- Extract strictly increasing indices k_m with dist ≥ ε and s(k_m) ≥ T
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hs.eventually (eventually_ge_atTop T))
  have hstep : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ ε ≤ dist (∫ x, φ x ∂(ν (s k))) (∫ v, φ v ∂V) := hbad
  let next : ℕ → ℕ := fun m => Classical.choose (hstep (max (m + 1) N0))
  let f : ℕ → ℕ := Nat.rec (Classical.choose (hstep N0)) (fun _ prev => next prev)
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun m => by
    have h := (Classical.choose_spec (hstep (max (f m + 1) N0))).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (f m)) ((le_max_left _ _).trans h)
  have hf_ge : ∀ m, N0 ≤ f m := by
    intro m; cases m with
    | zero => exact (Classical.choose_spec (hstep N0)).1
    | succ m => exact (le_max_right _ _).trans (Classical.choose_spec (hstep (max (f m + 1) N0))).1
  have hf_bad : ∀ m, ε ≤ dist (∫ x, φ x ∂(ν (s (f m)))) (∫ v, φ v ∂V) := by
    intro m; cases m with
    | zero => exact (Classical.choose_spec (hstep N0)).2
    | succ m => exact (Classical.choose_spec (hstep (max (f m + 1) N0))).2
  let μs : ℕ → ProbabilityMeasure ℝ := fun m => ⟨ν (s (f m)), (hT (s (f m)) (hN0 _ (hf_ge m))).1⟩
  have htights : IsTightMeasureSet {((μs m : ProbabilityMeasure ℝ) : Measure ℝ) | m} :=
    htight_seq (s ∘ f) (hs.comp hf_mono.tendsto_atTop)
      (fun m => (hT (s (f m)) (hN0 _ (hf_ge m))).1)
      (fun m => (hT (s (f m)) (hN0 _ (hf_ge m))).2)
  obtain ⟨g', hg', Wp, hWlim⟩ :=
    (MathlibExt.Probability.ProkhorovSequential.prokhorov_sequential μs).1 htights id strictMono_id
  let W : Measure ℝ := (Wp : Measure ℝ)
  have : IsProbabilityMeasure W := Wp.prop
  have hWweak : ∀ ψ : ℝ →ᵇ ℝ,
      Tendsto (fun m => ∫ x, ψ x ∂(ν (s (f (g' m))))) atTop (𝓝 (∫ v, ψ v ∂W)) :=
    fun ψ => (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hWlim) ψ
  have hWsupp : W (Iio 0) = 0 :=
    measure_Iio_zero_of_weak_limit
      (Eventually.of_forall fun m => (hT (s (f (g' m))) (hN0 _ (hf_ge (g' m)))).2) hWweak
  have hWlap : ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂W = exp (-(C * θ ^ α)) := by
    intro θ hθ
    rw [← integral_laplaceBCF_of_Iio_zero hWsupp hθ]
    have h1 := hWweak (laplaceBCF hθ)
    have h2 : Tendsto (fun m => ∫ x, laplaceBCF hθ x ∂(ν (s (f (g' m))))) atTop
        (𝓝 (exp (-(C * θ ^ α)))) := by
      refine ((hlap θ hθ).comp ((hs.comp hf_mono.tendsto_atTop).comp hg'.tendsto_atTop)).congr
        fun m => ?_
      exact (integral_laplaceBCF_of_Iio_zero (hT (s (f (g' m))) (hN0 _ (hf_ge (g' m)))).2 hθ).symm
    exact tendsto_nhds_unique h1 h2
  have hWV : W = V :=
    eq_of_laplace_eq hWsupp hVsupp fun θ hθ => (hWlap θ hθ).trans (hVlap θ hθ).symm
  have hconv := hWweak φ
  rw [hWV] at hconv
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 hconv ε hε
  exact not_lt_of_ge (hf_bad (g' m)) (hm m le_rfl)

private lemma convPow_Iio_zero {V : Measure ℝ} [IsProbabilityMeasure V] (hV : V (Iio 0) = 0)
    (n : ℕ) : (V.convPow n) (Iio 0) = 0 := by
  induction n with
  | zero =>
    rw [Measure.convPow_zero, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  | succ n ih =>
    have : IsProbabilityMeasure (V.convPow n) := Measure.isProbabilityMeasure_convPow n
    rw [Measure.convPow_succ, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
      intro p hp
      simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
      by_contra h
      push Not at h
      linarith
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, ih, zero_mul]
    · rw [Measure.prod_prod, hV, mul_zero]

private lemma integral_exp_neg_convPow_real {V : Measure ℝ} [IsProbabilityMeasure V]
    {θ : ℝ} (n : ℕ) :
    ∫ x, exp (-(θ * x)) ∂(V.convPow n) = (∫ x, exp (-(θ * x)) ∂V) ^ n := by
  induction n with
  | zero => simp [Measure.convPow_zero]
  | succ n ih =>
    have : IsProbabilityMeasure (V.convPow n) := Measure.isProbabilityMeasure_convPow n
    rw [Measure.convPow_succ, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
    have hsplit : (fun p : ℝ × ℝ => exp (-(θ * (p.1 + p.2)))) =
        fun p : ℝ × ℝ => exp (-(θ * p.1)) * exp (-(θ * p.2)) := by
      funext p; rw [← exp_add]; congr 1; ring
    rw [hsplit, MeasureTheory.integral_prod_mul (f := fun x : ℝ => exp (-(θ * x)))
      (g := fun x : ℝ => exp (-(θ * x))), ih, pow_succ]

private lemma isStable_of_laplace_eq {V : Measure ℝ} [IsProbabilityMeasure V]
    {C α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hV : V (Iio 0) = 0)
    (hlap : ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-(C * θ ^ α))) :
    IsStable V α := by
  refine ⟨inferInstance, hα0, by linarith, fun n hn => ⟨0, ?_⟩⟩
  have : IsProbabilityMeasure (V.convPow n) := Measure.isProbabilityMeasure_convPow n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hspos : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn' _
  have : IsProbabilityMeasure (V.map (fun x => (n : ℝ) ^ (1 / α) * x + 0)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap0 : (V.map (fun x => (n : ℝ) ^ (1 / α) * x + 0)) (Iio 0) = 0 := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    refine measure_mono_null (fun x hx => ?_) hV
    simp only [mem_preimage, mem_Iio, add_zero] at hx ⊢
    exact (mul_neg_iff.1 hx).resolve_right (fun h => not_lt_of_ge hspos.le h.1) |>.2
  refine eq_of_laplace_eq (convPow_Iio_zero hV n) hmap0 fun θ hθ => ?_
  rw [integral_exp_neg_convPow_real n, hlap θ hθ, ← exp_nat_mul,
    integral_map (by fun_prop) (by fun_prop)]
  have hlin : (fun x : ℝ => exp (-(θ * ((n : ℝ) ^ (1 / α) * x + 0)))) =
      fun x : ℝ => exp (-((θ * (n : ℝ) ^ (1 / α)) * x)) := by
    funext x; congr 1; ring
  rw [hlin, hlap (θ * (n : ℝ) ^ (1 / α)) (mul_nonneg hθ hspos.le)]
  congr 1
  rw [Real.mul_rpow hθ hspos.le, ← Real.rpow_mul hn'.le, one_div_mul_cancel hα0.ne',
    Real.rpow_one]
  ring

private lemma tail_bounds_of_laplace_eq {V : Measure ℝ} [IsProbabilityMeasure V]
    {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hα1 : α < 1) (hV : V (Iio 0) = 0)
    (hlap : ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-(C * θ ^ α))) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ v in atTop,
      C₁ * v ^ (-α) ≤ V.real (Ioi v) ∧ V.real (Ioi v) ≤ C₂ * v ^ (-α) := by
  have hc0 : 0 < 1 - exp (-1) := sub_pos.2 (exp_lt_one_iff.2 (by norm_num))
  -- Upper bound for ALL v > 0
  let C₂ : ℝ := C / (1 - exp (-1))
  have hC₂ : 0 < C₂ := div_pos hC hc0
  have hupper : ∀ v : ℝ, 0 < v → V.real (Ioi v) ≤ C₂ * v ^ (-α) := by
    intro v hv
    have hmk := markov_tail_of_laplace hV hv
    rw [hlap v⁻¹ (inv_nonneg.2 hv.le)] at hmk
    have hexp : 1 - exp (-(C * v⁻¹ ^ α)) ≤ C * v⁻¹ ^ α := by
      linarith [add_one_le_exp (-(C * v⁻¹ ^ α))]
    have hpow : v⁻¹ ^ α = v ^ (-α) := by
      rw [Real.inv_rpow hv.le, Real.rpow_neg hv.le]
    rw [hpow] at hmk hexp
    have : (1 - exp (-1)) * V.real (Ioi v) ≤ C * v ^ (-α) := hmk.trans hexp
    rw [show C₂ * v ^ (-α) = C * v ^ (-α) / (1 - exp (-1)) by dsimp [C₂]; ring,
      le_div_iff₀ hc0, mul_comm]
    exact this
  -- Integration by parts identity for 1 - L(θ)
  have hibp : ∀ θ : ℝ, 0 < θ →
      1 - exp (-(C * θ ^ α)) = ∫ y in Ioi (0 : ℝ), θ * exp (-(θ * y)) * V.real (Ioi y) := by
    intro θ hθ
    have hae : ∀ᵐ x ∂V, 0 ≤ x := by
      rw [ae_iff]; convert hV using 2; ext x; simp [not_le]
    have h1 : 1 - exp (-(C * θ ^ α)) = ∫ x, (1 - exp (-(θ * x))) ∂V := by
      rw [← hlap θ hθ.le, integral_sub (integrable_const (1 : ℝ))]
      · simp
      · refine ((laplaceBCF hθ.le).integrable V).congr ?_
        filter_upwards [hae] with x hx
        simp [laplaceBCF, max_eq_left hx]
    have hnn_x : 0 ≤ᵐ[V] fun x : ℝ => 1 - exp (-(θ * x)) := by
      filter_upwards [hae] with x hx
      exact sub_nonneg.2 (exp_le_one_iff.2 (by nlinarith))
    have hftc_x : ∀ᵐ x ∂V, ENNReal.ofReal (1 - exp (-(θ * x))) =
        ∫⁻ y in Ioi (0 : ℝ), (Iio x).indicator
          (fun y => ENNReal.ofReal (θ * exp (-(θ * y)))) y := by
      filter_upwards [hae] with x hx
      rcases hx.eq_or_lt with rfl | hxpos
      · rw [mul_zero, neg_zero, exp_zero, sub_self, ENNReal.ofReal_zero]
        symm
        refine (lintegral_eq_zero_iff (Measurable.indicator (by fun_prop) measurableSet_Iio)).2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        simp [Set.indicator, not_lt.2 (le_of_lt hy)]
      · have hftc : 1 - exp (-(θ * x)) = ∫ y in Ioc (0 : ℝ) x, θ * exp (-(θ * y)) := by
          rw [← intervalIntegral.integral_of_le hxpos.le]
          have hd : ∀ y ∈ uIcc (0 : ℝ) x,
              HasDerivAt (fun u => -exp (-(θ * u))) (θ * exp (-(θ * y))) y := by
            intro y _
            have h' : HasDerivAt (fun u => -(θ * u)) (-θ) y := by
              have := (hasDerivAt_id y).const_mul (-θ)
              simpa [neg_mul] using this
            convert h'.exp.neg using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
          simp; ring
        have hint : IntegrableOn (fun y => θ * exp (-(θ * y))) (Ioc 0 x) :=
          (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
        rw [hftc, ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun y => by positivity),
          lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          Iio_inter_Ioi, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hmeas_p : Measurable (fun p : ℝ × ℝ =>
        (Iio p.1).indicator (fun y => ENNReal.ofReal (θ * exp (-(θ * y)))) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        measurableSet_lt measurable_snd measurable_fst
      have heq : (fun p : ℝ × ℝ => (Iio p.1).indicator
          (fun y => ENNReal.ofReal (θ * exp (-(θ * y)))) p.2) =
          {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => ENNReal.ofReal (θ * exp (-(θ * p.2)))) := by
        funext p; by_cases hp : p.2 < p.1 <;> simp [Set.indicator, hp]
      rw [heq]
      exact Measurable.indicator (by fun_prop) hset
    have hlint_eq : ∫⁻ x, ENNReal.ofReal (1 - exp (-(θ * x))) ∂V =
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (θ * exp (-(θ * y)) * V.real (Ioi y)) := by
      rw [lintegral_congr_ae hftc_x, lintegral_lintegral_swap hmeas_p.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      have hcongr : (fun x : ℝ => (Iio x).indicator
          (fun y => ENNReal.ofReal (θ * exp (-(θ * y)))) y) =
          (Ioi y).indicator (fun _ => ENNReal.ofReal (θ * exp (-(θ * y)))) := by
        funext x; by_cases h : y < x <;> simp [Set.indicator, h]
      rw [hcongr, lintegral_indicator_const measurableSet_Ioi]
      symm
      rw [Measure.real, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top V (Ioi y))]
    have hmeas_r : AEStronglyMeasurable (fun y => θ * exp (-(θ * y)) * V.real (Ioi y))
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hm : Measurable (fun y : ℝ => V.real (Ioi y)) :=
        (Antitone.measurable fun a b hab => measureReal_mono (Ioi_subset_Ioi hab))
      exact ((by fun_prop : Measurable fun y => θ * exp (-(θ * y))).mul hm).aestronglyMeasurable
    have hnn_r : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun y => θ * exp (-(θ * y)) * V.real (Ioi y) :=
      Eventually.of_forall fun y => mul_nonneg (by positivity) measureReal_nonneg
    rw [h1, integral_eq_lintegral_of_nonneg_ae hnn_x (by fun_prop), hlint_eq,
      ← integral_eq_lintegral_of_nonneg_ae hnn_r hmeas_r]
  -- Choose δ ∈ (0, 1) so that C₂ / (1 - α) * δ^(1 - α) ≤ C / 4
  let δ : ℝ := min (1 / 2) ((C * (1 - α) / (4 * C₂)) ^ (1 / (1 - α)))
  have hδpos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by
    have : 0 < 1 - α := by linarith
    positivity) _)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδbound : C₂ / (1 - α) * δ ^ (1 - α) ≤ C / 4 := by
    have h1 : δ ≤ (C * (1 - α) / (4 * C₂)) ^ (1 / (1 - α)) := min_le_right _ _
    have h1α : 0 < 1 - α := by linarith
    have h2 : δ ^ (1 - α) ≤ C * (1 - α) / (4 * C₂) := by
      calc δ ^ (1 - α)
          ≤ ((C * (1 - α) / (4 * C₂)) ^ (1 / (1 - α))) ^ (1 - α) :=
            Real.rpow_le_rpow hδpos.le h1 h1α.le
        _ = C * (1 - α) / (4 * C₂) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
    calc C₂ / (1 - α) * δ ^ (1 - α)
        ≤ C₂ / (1 - α) * (C * (1 - α) / (4 * C₂)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C / 4 := by field_simp
  let C₁ : ℝ := C * δ ^ α / 4
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  -- For u large enough that C * (u / δ)^(-α) ≤ 1 (i.e. u ≥ δ * C^(1/α))
  filter_upwards [eventually_gt_atTop (max 0 (δ * C ^ (1 / α)))] with u hu
  have hupos : 0 < u := lt_of_le_of_lt (le_max_left _ _) hu
  refine ⟨?_, hupper u hupos⟩
  set v : ℝ := u / δ
  have hvpos : 0 < v := div_pos hupos hδpos
  have huv : δ * v = u := mul_div_cancel₀ u hδpos.ne'
  have hCv1 : C * v ^ (-α) ≤ 1 := by
    have huC : δ * C ^ (1 / α) < u := lt_of_le_of_lt (le_max_right _ _) hu
    have hvC : C ^ (1 / α) < v := (lt_div_iff₀ hδpos).2 (by linarith)
    have hpow : C ≤ v ^ α := by
      calc C = (C ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul hC.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
        _ ≤ v ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hvC.le hα0.le
    rw [Real.rpow_neg hvpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hvpos _)]
    linarith
  have hlhs : C / 2 * v ^ (-α) ≤ 1 - exp (-(C * v⁻¹ ^ α)) := by
    have hpow : v⁻¹ ^ α = v ^ (-α) := by rw [Real.inv_rpow hvpos.le, Real.rpow_neg hvpos.le]
    rw [hpow]
    set z : ℝ := C * v ^ (-α)
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 1 := hCv1
    -- For 0 ≤ z ≤ 1, exp(-z) ≤ 1 - z/2 (since exp(z) ≥ 1 + z and (1+z)(1-z/2) ≥ 1)
    have hexp_le : exp (-z) ≤ 1 - z / 2 := by
      have h1 : 1 + z ≤ exp z := by linarith [add_one_le_exp z]
      have h2 : (1 - z / 2) * (1 + z) = 1 + z * (1 - z) / 2 := by ring
      have h3 : 1 ≤ (1 - z / 2) * exp z := by
        calc (1 : ℝ) ≤ 1 + z * (1 - z) / 2 := by nlinarith
          _ = (1 - z / 2) * (1 + z) := h2.symm
          _ ≤ (1 - z / 2) * exp z := mul_le_mul_of_nonneg_left h1 (by linarith)
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos z)]
      linarith
    linarith
  have hibp_v := hibp v⁻¹ (inv_pos.2 hvpos)
  -- Split ∫_{Ioi 0} = ∫_{Ioc 0 u} + ∫_{Ioi u}
  have hint_full : IntegrableOn (fun y => v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y)) (Ioi 0) := by
    have hm : Measurable (fun y : ℝ => V.real (Ioi y)) :=
      Antitone.measurable fun a b hab => measureReal_mono (Ioi_subset_Ioi hab)
    have hdom : IntegrableOn (fun y => v⁻¹ * exp (-(v⁻¹ * y))) (Ioi 0) :=
      (integrableOn_Ioi_zero_comp_mul_left (inv_pos.2 hvpos)
        (integrableOn_exp_neg_Ioi 0)).const_mul v⁻¹
    refine hdom.mono' (((by fun_prop : Measurable fun y =>
      v⁻¹ * exp (-(v⁻¹ * y))).mul hm).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    have hle1 : V.real (Ioi y) ≤ 1 := by
      simp
    exact mul_le_of_le_one_right (by positivity) hle1
  have hsplit : ∫ y in Ioi (0 : ℝ), v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y) =
      (∫ y in Ioc (0 : ℝ) u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y)) +
        ∫ y in Ioi u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_full.mono_set Ioc_subset_Ioi_self)
      (hint_full.mono_set (Ioi_subset_Ioi hupos.le)), Ioc_union_Ioi_eq_Ioi hupos.le]
  have hpart1 : ∫ y in Ioc (0 : ℝ) u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y) ≤
      C₂ / (1 - α) * δ ^ (1 - α) * v ^ (-α) := by
    have hint_rpow : IntegrableOn (fun y : ℝ => v⁻¹ * C₂ * y ^ (-α)) (Ioc 0 u) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u) (r := -α) (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hupos.le] at this
      exact this.const_mul (v⁻¹ * C₂)
    have hle : ∫ y in Ioc (0 : ℝ) u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y) ≤
        ∫ y in Ioc (0 : ℝ) u, v⁻¹ * C₂ * y ^ (-α) := by
      refine setIntegral_mono_on (hint_full.mono_set Ioc_subset_Ioi_self) hint_rpow
        measurableSet_Ioc fun y hy => ?_
      have hy0 : 0 < y := hy.1
      have hexp1 : exp (-(v⁻¹ * y)) ≤ 1 :=
        exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (inv_nonneg.2 hvpos.le) hy0.le))
      calc v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y)
          ≤ v⁻¹ * 1 * (C₂ * y ^ (-α)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.2 hvpos.le))
              (hupper y hy0) measureReal_nonneg (by positivity)
        _ = v⁻¹ * C₂ * y ^ (-α) := by ring
    refine hle.trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hupos.le,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    rw [show -α + 1 = 1 - α by ring, ← huv, Real.mul_rpow hδpos.le hvpos.le]
    have hvpow : v⁻¹ * v ^ (1 - α) = v ^ (-α) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hvpos]
      congr 1; ring
    calc v⁻¹ * C₂ * (δ ^ (1 - α) * v ^ (1 - α) / (1 - α))
        = C₂ / (1 - α) * δ ^ (1 - α) * (v⁻¹ * v ^ (1 - α)) := by ring
      _ = C₂ / (1 - α) * δ ^ (1 - α) * v ^ (-α) := by rw [hvpow]
      _ ≤ C₂ / (1 - α) * δ ^ (1 - α) * v ^ (-α) := le_rfl
  have hpart2 : ∫ y in Ioi u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y) ≤ V.real (Ioi u) := by
    have hdom : IntegrableOn (fun y => v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi u)) (Ioi u) :=
      ((integrableOn_Ioi_zero_comp_mul_left (inv_pos.2 hvpos)
        (integrableOn_exp_neg_Ioi 0)).mono_set (Ioi_subset_Ioi hupos.le)).const_mul v⁻¹
        |>.mul_const _
    have hle : ∫ y in Ioi u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi y) ≤
        ∫ y in Ioi u, v⁻¹ * exp (-(v⁻¹ * y)) * V.real (Ioi u) := by
      refine setIntegral_mono_on (hint_full.mono_set (Ioi_subset_Ioi hupos.le)) hdom
        measurableSet_Ioi fun y hy => ?_
      exact mul_le_mul_of_nonneg_left (measureReal_mono (Ioi_subset_Ioi (le_of_lt hy))) (by
        positivity)
    refine hle.trans ?_
    rw [integral_mul_const, integral_const_mul]
    have hle1 : v⁻¹ * ∫ y in Ioi u, exp (-(v⁻¹ * y)) ≤ 1 := by
      have h1 : ∫ y in Ioi u, exp (-(v⁻¹ * y)) ≤ ∫ y in Ioi (0 : ℝ), exp (-(v⁻¹ * y)) :=
        setIntegral_mono_set
          (integrableOn_Ioi_zero_comp_mul_left (inv_pos.2 hvpos) (integrableOn_exp_neg_Ioi 0))
          (Eventually.of_forall fun y => (exp_pos _).le)
          (Eventually.of_forall fun y hy => lt_trans hupos hy)
      rw [integral_exp_neg_mul_Ioi_zero (inv_pos.2 hvpos), inv_inv] at h1
      calc v⁻¹ * ∫ y in Ioi u, exp (-(v⁻¹ * y)) ≤ v⁻¹ * v :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hvpos.le)
        _ = 1 := inv_mul_cancel₀ hvpos.ne'
    nlinarith [measureReal_nonneg (μ := V) (s := Ioi u)]
  have hVge : C / 4 * v ^ (-α) ≤ V.real (Ioi u) := by
    have h1 : C₂ / (1 - α) * δ ^ (1 - α) * v ^ (-α) ≤ C / 4 * v ^ (-α) :=
      mul_le_mul_of_nonneg_right hδbound (Real.rpow_nonneg hvpos.le _)
    linarith [hlhs, hibp_v, hsplit, hpart1, hpart2]
  have hC1eq : C₁ * u ^ (-α) = C / 4 * v ^ (-α) := by
    rw [← huv, Real.mul_rpow hδpos.le hvpos.le]
    have hδpow : δ ^ α * δ ^ (-α) = 1 := by
      rw [← Real.rpow_add hδpos, add_neg_cancel, Real.rpow_zero]
    dsimp [C₁]
    calc C * δ ^ α / 4 * (δ ^ (-α) * v ^ (-α))
        = C / 4 * (δ ^ α * δ ^ (-α)) * v ^ (-α) := by ring
      _ = C / 4 * v ^ (-α) := by rw [hδpow, mul_one]
  linarith

/-! ### Section 3: First-generation cluster intensity and Laplace exponent asymptotics -/

private lemma measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun x => ∑' n, f n x) := by
  have heq : (fun x => ∑' n, f n x) = fun x => ⨆ N : ℕ, ∑ n ∈ Finset.range N, f n x := by
    funext x; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hf n

private lemma measurable_prob_pair {a₀ d₀ t : ℝ} (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => prob (a₀ + p.2) d₀ (t - p.1) n) := by
  have hm_e : Measurable (fun p : ℝ × ℝ => extinctionProb (a₀ + p.2) d₀ (t - p.1)) := by
    unfold extinctionProb
    refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hm_g : Measurable (fun p : ℝ × ℝ => geomRatio (a₀ + p.2) d₀ (t - p.1)) := by
    unfold geomRatio
    refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  cases n with
  | zero => exact hm_e
  | succ n =>
    exact ((measurable_const.sub hm_e).mul (measurable_const.sub hm_g)).mul (hm_g.pow_const n)

private lemma firstClusterIntensity_term_enn {V₀ a₀ d₀ u₁ b G t : ℝ} {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hh : ∀ n, 0 ≤ h n ∧ h n ≤ 1) (n : ℕ) :
    ENNReal.ofReal (u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
      exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) =
    ENNReal.ofReal (u₁ * V₀) * ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ x in Ioc (0 : ℝ) b,
      ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) := by
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hinner_int : ∀ s ∈ Ioc (0 : ℝ) t,
      IntegrableOn (fun x => exp ((a₀ - d₀) * s) * g x *
        (h n * prob (a₀ + x) d₀ (t - s) n)) (Ioc 0 b) := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    refine (integrableOn_const (C := exp ((a₀ - d₀) * s) * G)
      (hs := measure_Ioc_lt_top.ne)).mono'
      (((by fun_prop : Measurable fun x => exp ((a₀ - d₀) * s) * g x).mul
        (measurable_const.mul ((measurable_prob_pair n).comp
          (measurable_const.prodMk measurable_id)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hpn := prob_nonneg (b := a₀ + x) (d := d₀) (t := t - s) (by linarith) hd₀ hts n
    have hp1 : prob (a₀ + x) d₀ (t - s) n ≤ 1 := by
      have hsum := hasSum_prob (b := a₀ + x) (d := d₀) (t := t - s) (by linarith) hd₀ hts
      exact le_hasSum hsum n fun k _ => prob_nonneg (by linarith) hd₀ hts k
    obtain ⟨gx0, gxG⟩ := hg x ⟨hx0, hx.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le gx0)
      (mul_nonneg (hh n).1 hpn))]
    have h1 : h n * prob (a₀ + x) d₀ (t - s) n ≤ 1 := by nlinarith [(hh n).1, (hh n).2, hpn, hp1]
    calc exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)
        ≤ exp ((a₀ - d₀) * s) * g x * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ exp ((a₀ - d₀) * s) * G := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left gxG (exp_pos _).le
  have hinner_eq : ∀ s ∈ Ioc (0 : ℝ) t,
      ENNReal.ofReal (∫ x in (0 : ℝ)..b,
          exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) =
        ∫⁻ x in Ioc (0 : ℝ) b,
          ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) := by
    intro s hs
    rw [intervalIntegral.integral_of_le hb.le,
      ofReal_integral_eq_lintegral_ofReal (hinner_int s hs)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hpn := prob_nonneg (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1]) hd₀
      (sub_nonneg.2 hs.2) n
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hg x ⟨hx.1.le, hx.2⟩).1)
      (mul_nonneg (hh n).1 hpn)
  have houter_int : IntegrableOn (fun s => ∫ x in (0 : ℝ)..b,
      exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) (Ioc 0 t) := by
    have hm_outer : Measurable (fun s => ∫ x in Ioc (0 : ℝ) b,
        exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) := by
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_right ?_
      exact (((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * p.1) * g p.2).mul
        (measurable_const.mul (measurable_prob_pair n))).stronglyMeasurable)
    have hmeas_eq : (fun s => ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) =
        fun s => ∫ x in Ioc (0 : ℝ) b,
          exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n) := by
      funext s; rw [intervalIntegral.integral_of_le hb.le]
    rw [hmeas_eq]
    refine (integrableOn_const (C := exp ((a₀ - d₀) * t) * G * b)
      (hs := measure_Ioc_lt_top.ne)).mono' hm_outer.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hnn : 0 ≤ ∫ x in Ioc (0 : ℝ) b,
        exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n) := by
      refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
      have hpn := prob_nonneg (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1]) hd₀ hts n
      exact mul_nonneg (mul_nonneg (exp_pos _).le (hg x ⟨hx.1.le, hx.2⟩).1)
        (mul_nonneg (hh n).1 hpn)
    rw [Real.norm_of_nonneg hnn]
    calc ∫ x in Ioc (0 : ℝ) b,
            exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)
        ≤ ∫ _x in Ioc (0 : ℝ) b, exp ((a₀ - d₀) * t) * G := by
          refine setIntegral_mono_on (hinner_int s hs)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
            fun x hx => ?_
          have hpn := prob_nonneg (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1])
            hd₀ hts n
          have hp1 : prob (a₀ + x) d₀ (t - s) n ≤ 1 :=
            le_hasSum (hasSum_prob (by linarith [hx.1]) hd₀ hts) n fun k _ =>
              prob_nonneg (by linarith [hx.1]) hd₀ hts k
          have h1 : h n * prob (a₀ + x) d₀ (t - s) n ≤ 1 := by
            nlinarith [(hh n).1, (hh n).2, hpn, hp1]
          have hexp : exp ((a₀ - d₀) * s) ≤ exp ((a₀ - d₀) * t) :=
            exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hl₀.le)
          calc exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)
              ≤ exp ((a₀ - d₀) * s) * g x * 1 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (exp_pos _).le (hg x ⟨hx.1.le, hx.2⟩).1)
            _ ≤ exp ((a₀ - d₀) * t) * G := by
                rw [mul_one]
                exact mul_le_mul hexp (hg x ⟨hx.1.le, hx.2⟩).2 (hg x ⟨hx.1.le, hx.2⟩).1
                  (exp_pos _).le
      _ = exp ((a₀ - d₀) * t) * G * b := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hb.le, sub_zero, mul_comm]
  rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal houter_int]
  · exact setLIntegral_congr_fun measurableSet_Ioc hinner_eq
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [intervalIntegral.integral_of_le hb.le]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx => ?_
    have hpn := prob_nonneg (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1]) hd₀
      (sub_nonneg.2 hs.2) n
    exact mul_nonneg (mul_nonneg (exp_pos _).le (hg x ⟨hx.1.le, hx.2⟩).1)
      (mul_nonneg (hh n).1 hpn)

private lemma lintegral_firstClusterIntensity_of_nonneg_le_one {V₀ a₀ d₀ u₁ b G t : ℝ}
    {g : ℝ → ℝ} {h : ℕ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hh : ∀ n, 0 ≤ h n ∧ h n ≤ 1) :
    ∫⁻ n : ℕ, ENNReal.ofReal (h n) ∂(firstClusterIntensity V₀ a₀ d₀ u₁ b g t) =
      ENNReal.ofReal (u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * ∫ r in (0 : ℝ)..t,
        exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n) := by
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  rw [firstClusterIntensity, lintegral_sum_measure]
  have hdirac : ∀ n : ℕ, ∫⁻ m : ℕ, ENNReal.ofReal (h m) ∂(ENNReal.ofReal (u₁ * V₀ *
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n) • Measure.dirac n) =
      ENNReal.ofReal (u₁ * V₀ * ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..b,
        exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) := by
    intro n
    rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul, mul_comm,
      ← ENNReal.ofReal_mul (hh n).1]
    congr 1
    have hmul : ∀ s : ℝ, ∫ x in (0 : ℝ)..b, exp ((a₀ - d₀) * s) * g x *
        (h n * prob (a₀ + x) d₀ (t - s) n) =
        h n * ∫ x in (0 : ℝ)..b, exp ((a₀ - d₀) * s) * g x * prob (a₀ + x) d₀ (t - s) n := by
      intro s
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    simp_rw [hmul, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hdirac, firstClusterIntensity_term_enn hV₀ hd₀ hda hu₁ hb ht hgm hg hh]
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun n => by
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (exp ((a₀ - d₀) * p.1) * g p.2 *
        (h n * prob (a₀ + p.2) d₀ (t - p.1) n))) :=
      Measurable.ennreal_ofReal (((by fun_prop : Measurable fun p : ℝ × ℝ =>
        exp ((a₀ - d₀) * p.1) * g p.2).mul
        (measurable_const.mul (measurable_prob_pair n))))
    exact hm.lintegral_prod_right'.aemeasurable)]
  -- Swap s and x via lintegral_lintegral_swap on the tsum of ENNReal.ofReal
  have hm_enn : Measurable (fun p : ℝ × ℝ =>
      ∑' n : ℕ, ENNReal.ofReal (exp ((a₀ - d₀) * p.1) * g p.2 *
        (h n * prob (a₀ + p.2) d₀ (t - p.1) n))) :=
    measurable_tsum_ennreal fun n => Measurable.ennreal_ofReal
      ((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * p.1) * g p.2).mul
        (measurable_const.mul (measurable_prob_pair n)))
  have htsum_in2 : ∀ s ∈ Ioc (0 : ℝ) t,
      ∑' n : ℕ, ∫⁻ x in Ioc (0 : ℝ) b,
          ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x * (h n * prob (a₀ + x) d₀ (t - s) n)) =
        ∫⁻ x in Ioc (0 : ℝ) b,
          ∑' n : ℕ, ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x *
            (h n * prob (a₀ + x) d₀ (t - s) n)) := by
    intro s _
    have hf : ∀ n : ℕ, AEMeasurable (fun x => ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x *
        (h n * prob (a₀ + x) d₀ (t - s) n))) (volume.restrict (Ioc 0 b)) := fun n =>
      (Measurable.ennreal_ofReal (((by fun_prop : Measurable fun x => exp ((a₀ - d₀) * s) * g x).mul
        (measurable_const.mul ((measurable_prob_pair n).comp
          (measurable_const.prodMk measurable_id)))))).aemeasurable
    exact (lintegral_tsum hf).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc htsum_in2,
    lintegral_lintegral_swap hm_enn.aemeasurable, ENNReal.ofReal_mul (by positivity)]
  -- Now convert ∫⁻ x in Ioc 0 b, ∫⁻ s in Ioc 0 t, (∑' n, ofReal (...)) to ofReal of interval
  -- integrals
  have hH_eq : ∀ x ∈ Ioc (0 : ℝ) b, ∀ s ∈ Ioc (0 : ℝ) t,
      ∑' n : ℕ, ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x *
          (h n * prob (a₀ + x) d₀ (t - s) n)) =
        ENNReal.ofReal (g x * (exp ((a₀ - d₀) * s) *
          ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n)) := by
    intro x hx s hs
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hsumm : Summable (fun n : ℕ => h n * prob (a₀ + x) d₀ (t - s) n) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hh n).1
        (prob_nonneg (by linarith [hx.1]) hd₀ hts n)) (fun n => ?_)
        (hasSum_prob (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1]) hd₀ hts).summable
      exact mul_le_of_le_one_left (prob_nonneg (by linarith [hx.1]) hd₀ hts n) (hh n).2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (mul_nonneg (exp_pos _).le
      (hg x ⟨hx.1.le, hx.2⟩).1) (mul_nonneg (hh n).1
        (prob_nonneg (by linarith [hx.1]) hd₀ hts n))) (hsumm.mul_left _), tsum_mul_left]
    congr 1; ring
  have hH_bound : ∀ x ∈ Ioc (0 : ℝ) b, ∀ r ∈ Ioc (0 : ℝ) t,
      0 ≤ ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n ∧
      ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n ≤ 1 := by
    intro x hx r hr
    have hprob := hasSum_prob (b := a₀ + x) (d := d₀) (t := r) (by linarith [hx.1]) hd₀ hr.1.le
    have hsumm : Summable (fun n : ℕ => h n * prob (a₀ + x) d₀ r n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (hh n).1
        (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n)) (fun n =>
          mul_le_of_le_one_left (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n) (hh n).2)
        hprob.summable
    refine ⟨tsum_nonneg fun n => mul_nonneg (hh n).1
      (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n), ?_⟩
    calc ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n
        ≤ ∑' n : ℕ, prob (a₀ + x) d₀ r n :=
          hsumm.tsum_le_tsum (fun n => mul_le_of_le_one_left
            (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n) (hh n).2) hprob.summable
      _ = 1 := hprob.tsum_eq
  have hm_H : Measurable (fun p : ℝ × ℝ =>
      (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + p.2) d₀ (t - p.1) n)).toReal) :=
    Measurable.ennreal_toReal (measurable_tsum_ennreal fun n =>
      Measurable.ennreal_ofReal (measurable_const.mul (measurable_prob_pair n)))
  have hH_toReal : ∀ x ∈ Ioc (0 : ℝ) b, ∀ s ∈ Ioc (0 : ℝ) t,
      (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - s) n)).toReal =
        ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n := by
    intro x hx s hs
    have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hsumm : Summable (fun n : ℕ => h n * prob (a₀ + x) d₀ (t - s) n) :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (hh n).1
        (prob_nonneg (by linarith [hx.1]) hd₀ hts n)) (fun n =>
          mul_le_of_le_one_left (prob_nonneg (by linarith [hx.1]) hd₀ hts n) (hh n).2)
        (hasSum_prob (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1]) hd₀ hts).summable
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hh n).1
      (prob_nonneg (by linarith [hx.1]) hd₀ hts n)) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (hh n).1
        (prob_nonneg (by linarith [hx.1]) hd₀ hts n))]
  have hinner_x : ∀ x ∈ Ioc (0 : ℝ) b,
      ∫⁻ s in Ioc (0 : ℝ) t,
          ∑' n : ℕ, ENNReal.ofReal (exp ((a₀ - d₀) * s) * g x *
            (h n * prob (a₀ + x) d₀ (t - s) n)) =
        ENNReal.ofReal (g x * ∫ r in (0 : ℝ)..t,
          exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n) := by
    intro x hx
    rw [setLIntegral_congr_fun measurableSet_Ioc (hH_eq x hx)]
    have hint_s : IntegrableOn (fun s => g x * (exp ((a₀ - d₀) * s) *
        ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n)) (Ioc 0 t) := by
      have hmeas_s : AEStronglyMeasurable (fun s => g x * (exp ((a₀ - d₀) * s) *
          ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n)) (volume.restrict (Ioc 0 t)) := by
        have hm_Hs : Measurable (fun s =>
            (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - s) n)).toReal) :=
          Measurable.ennreal_toReal (measurable_tsum_ennreal fun n =>
            Measurable.ennreal_ofReal (measurable_const.mul
              ((measurable_prob_pair n).comp (measurable_id.prodMk measurable_const))))
        have hm1 : Measurable (fun s => g x * (exp ((a₀ - d₀) * s) *
            (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - s) n)).toReal)) :=
          measurable_const.mul ((by fun_prop : Measurable fun s => exp ((a₀ - d₀) * s)).mul hm_Hs)
        refine hm1.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [hH_toReal x hx s hs]
      refine (integrableOn_const (C := G * exp ((a₀ - d₀) * t))
        (hs := measure_Ioc_lt_top.ne)).mono' hmeas_s ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hts : 0 ≤ t - s := sub_nonneg.2 hs.2
      have hprob := hasSum_prob (b := a₀ + x) (d := d₀) (t := t - s) (by linarith [hx.1]) hd₀ hts
      have hsumm : Summable (fun n : ℕ => h n * prob (a₀ + x) d₀ (t - s) n) :=
        Summable.of_nonneg_of_le (fun n => mul_nonneg (hh n).1
          (prob_nonneg (by linarith [hx.1]) hd₀ hts n)) (fun n =>
            mul_le_of_le_one_left (prob_nonneg (by linarith [hx.1]) hd₀ hts n) (hh n).2)
          hprob.summable
      have h0 : 0 ≤ ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n :=
        tsum_nonneg fun n => mul_nonneg (hh n).1 (prob_nonneg (by linarith [hx.1]) hd₀ hts n)
      have h1 : ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n ≤ 1 := by
        calc _ ≤ ∑' n : ℕ, prob (a₀ + x) d₀ (t - s) n :=
              hsumm.tsum_le_tsum (fun n => mul_le_of_le_one_left
                (prob_nonneg (by linarith [hx.1]) hd₀ hts n) (hh n).2) hprob.summable
          _ = 1 := hprob.tsum_eq
      rw [Real.norm_of_nonneg (mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 (mul_nonneg (exp_pos _).le h0))]
      have hexp : exp ((a₀ - d₀) * s) ≤ exp ((a₀ - d₀) * t) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hl₀.le)
      calc g x * (exp ((a₀ - d₀) * s) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n)
          ≤ g x * (exp ((a₀ - d₀) * s) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
              (hg x ⟨hx.1.le, hx.2⟩).1
        _ ≤ G * exp ((a₀ - d₀) * t) := by
            rw [mul_one]
            exact mul_le_mul (hg x ⟨hx.1.le, hx.2⟩).2 hexp (exp_pos _).le hG
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s]
    · congr 1
      rw [integral_const_mul, ← intervalIntegral.integral_of_le ht]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun r => exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n) t (a :=
          0) (b := t)
      simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
      exact hsub
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h0 : 0 ≤ ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n :=
        tsum_nonneg fun n => mul_nonneg (hh n).1
          (prob_nonneg (by linarith [hx.1]) hd₀ (sub_nonneg.2 hs.2) n)
      exact mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 (mul_nonneg (exp_pos _).le h0)
  rw [setLIntegral_congr_fun measurableSet_Ioc hinner_x]
  have hint_outer : IntegrableOn (fun x => g x * ∫ r in (0 : ℝ)..t,
      exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n) (Ioc 0 b) := by
    have hm_out : AEStronglyMeasurable (fun x => g x * ∫ r in (0 : ℝ)..t,
        exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n)
        (volume.restrict (Ioc 0 b)) := by
      have hm1 : Measurable (fun x => g x * ∫ s in Ioc (0 : ℝ) t,
          exp ((a₀ - d₀) * s) *
            (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - s) n)).toReal) := by
        refine hgm.mul (StronglyMeasurable.measurable ?_)
        refine StronglyMeasurable.integral_prod_left ?_
        exact (((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * p.1)).mul
          hm_H).stronglyMeasurable)
      refine hm1.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      congr 1
      have h1 : ∫ s in Ioc (0 : ℝ) t, exp ((a₀ - d₀) * s) *
          (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - s) n)).toReal =
          ∫ s in Ioc (0 : ℝ) t, exp ((a₀ - d₀) * s) *
            ∑' n : ℕ, h n * prob (a₀ + x) d₀ (t - s) n :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by rw [hH_toReal x hx s hs]
      rw [h1, ← intervalIntegral.integral_of_le ht]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun r => exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n) t (a :=
          0) (b := t)
      simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
      exact hsub
    refine (integrableOn_const (C := G * (exp ((a₀ - d₀) * t) * t))
      (hs := measure_Ioc_lt_top.ne)).mono' hm_out ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [intervalIntegral.integral_of_le ht]
    have hnn_in : 0 ≤ ∫ r in Ioc (0 : ℝ) t,
        exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n :=
      setIntegral_nonneg measurableSet_Ioc fun r hr =>
        mul_nonneg (exp_pos _).le (hH_bound x hx r hr).1
    rw [Real.norm_of_nonneg (mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 hnn_in)]
    have hle_in : ∫ r in Ioc (0 : ℝ) t,
        exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n ≤
        exp ((a₀ - d₀) * t) * t := by
      calc ∫ r in Ioc (0 : ℝ) t,
              exp ((a₀ - d₀) * (t - r)) * ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n
          ≤ ∫ _r in Ioc (0 : ℝ) t, exp ((a₀ - d₀) * t) := by
            have hmeas_r : AEStronglyMeasurable (fun r => exp ((a₀ - d₀) * (t - r)) *
                ∑' n : ℕ, h n * prob (a₀ + x) d₀ r n) (volume.restrict (Ioc 0 t)) := by
              have hm_Hr : Measurable (fun r =>
                  (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - (t - r)) n)).toReal) :=
                Measurable.ennreal_toReal (measurable_tsum_ennreal fun n =>
                  Measurable.ennreal_ofReal (measurable_const.mul
                    ((measurable_prob_pair n).comp
                      ((measurable_const.sub measurable_id).prodMk measurable_const))))
              have hm_r : Measurable (fun r => exp ((a₀ - d₀) * (t - r)) *
                  (∑' n : ℕ, ENNReal.ofReal (h n * prob (a₀ + x) d₀ (t - (t - r)) n)).toReal) :=
                (by fun_prop : Measurable fun r => exp ((a₀ - d₀) * (t - r))).mul hm_Hr
              refine hm_r.aestronglyMeasurable.congr ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              simp only [sub_sub_cancel]
              have hsumm : Summable (fun n : ℕ => h n * prob (a₀ + x) d₀ r n) :=
                Summable.of_nonneg_of_le (fun n => mul_nonneg (hh n).1
                  (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n)) (fun n =>
                    mul_le_of_le_one_left (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n) (hh n).2)
                  (hasSum_prob (b :=
                    a₀ + x) (d := d₀) (t := r) (by linarith [hx.1]) hd₀ hr.1.le).summable
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hh n).1
                (prob_nonneg (by linarith [hx.1]) hd₀ hr.1.le n)) hsumm,
                ENNReal.toReal_ofReal (hH_bound x hx r hr).1]
            refine setIntegral_mono_on ?_
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun r hr => ?_
            · refine (integrableOn_const (C := exp ((a₀ - d₀) * t))
                (hs := measure_Ioc_lt_top.ne)).mono' hmeas_r ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hH_bound x hx r hr).1)]
              have hexp : exp ((a₀ - d₀) * (t - r)) ≤ exp ((a₀ - d₀) * t) :=
                exp_le_exp.2 (by nlinarith [hr.1])
              exact (mul_le_of_le_one_right (exp_pos _).le (hH_bound x hx r hr).2).trans hexp
            · have hexp : exp ((a₀ - d₀) * (t - r)) ≤ exp ((a₀ - d₀) * t) :=
                exp_le_exp.2 (by nlinarith [hr.1])
              exact (mul_le_of_le_one_right (exp_pos _).le (hH_bound x hx r hr).2).trans hexp
        _ = exp ((a₀ - d₀) * t) * t := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht, sub_zero, mul_comm]
    exact mul_le_mul (hg x ⟨hx.1.le, hx.2⟩).2 hle_in hnn_in hG
  rw [intervalIntegral.integral_of_le hb.le, ← ofReal_integral_eq_lintegral_ofReal hint_outer]
  · rw [← ENNReal.ofReal_mul hu₁.le, ← ENNReal.ofReal_mul (mul_nonneg hu₁.le hV₀.le)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [intervalIntegral.integral_of_le ht]
    exact mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 (setIntegral_nonneg measurableSet_Ioc fun r hr =>
      mul_nonneg (exp_pos _).le (hH_bound x hx r hr).1)

private lemma isFiniteMeasure_firstClusterIntensity {V₀ a₀ d₀ u₁ b G t : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (ht : 0 ≤ t)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    IsFiniteMeasure (firstClusterIntensity V₀ a₀ d₀ u₁ b g t) := by
  refine ⟨?_⟩
  have h := lintegral_firstClusterIntensity_of_nonneg_le_one (h := fun _ => (1 : ℝ))
    hV₀ hd₀ hda hu₁ hb ht hgm hg (fun _ => ⟨zero_le_one, le_rfl⟩)
  simp only [ENNReal.ofReal_one, lintegral_const, one_mul] at h
  rw [h]
  exact ENNReal.ofReal_lt_top

private lemma integral_one_sub_exp_firstClusterIntensity {V₀ a₀ d₀ u₁ b G t r : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    ∫ n : ℕ, (1 - exp (-(r * n))) ∂(firstClusterIntensity V₀ a₀ d₀ u₁ b g t) =
      u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * ∫ s in (0 : ℝ)..t,
        exp ((a₀ - d₀) * (t - s)) *
          ((1 - exp (-r)) * exp ((a₀ - d₀ + x) * s) /
            (1 + (a₀ + x) / (a₀ - d₀ + x) * (1 - exp (-r)) *
              (exp ((a₀ - d₀ + x) * s) - 1))) := by
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  have hh : ∀ n : ℕ, 0 ≤ 1 - exp (-(r * n)) ∧ 1 - exp (-(r * n)) ≤ 1 := fun n =>
    ⟨sub_nonneg.2 (exp_le_one_iff.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) n])),
     by linarith [exp_pos (-(r * n))]⟩
  have hlint := lintegral_firstClusterIntensity_of_nonneg_le_one hV₀ hd₀ hda hu₁ hb ht hgm hg hh
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun n => (hh n).1) (by fun_prop),
    hlint]
  have htsum_eq : ∀ x ∈ Ioc (0 : ℝ) b, ∀ s ∈ Ioc (0 : ℝ) t,
      ∑' n : ℕ, (1 - exp (-(r * n))) * prob (a₀ + x) d₀ s n =
        (1 - exp (-r)) * exp ((a₀ - d₀ + x) * s) /
          (1 + (a₀ + x) / (a₀ - d₀ + x) * (1 - exp (-r)) *
            (exp ((a₀ - d₀ + x) * s) - 1)) := by
    intro x hx s hs
    have hax : 0 ≤ a₀ + x := by linarith [hx.1]
    have hne : a₀ + x ≠ d₀ := by linarith [hx.1]
    have hlx : 0 < a₀ - d₀ + x := by linarith [hx.1]
    have hz : |exp (-r)| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (by linarith)
    have h1 := hasSum_prob (b := a₀ + x) (d := d₀) (t := s) hax hd₀ hs.1.le
    have h2 := hasSum_prob_mul_pow_of_ne (b := a₀ + x) (d := d₀) (t := s) (z := exp (-r))
      hax hd₀ hs.1.le hne hz
    have hsub := h1.sub h2
    have hcongr : (fun n : ℕ => prob (a₀ + x) d₀ s n - prob (a₀ + x) d₀ s n * exp (-r) ^ n) =
        fun n : ℕ => (1 - exp (-(r * n))) * prob (a₀ + x) d₀ s n := by
      funext n
      rw [← exp_nat_mul]
      have : (n : ℝ) * -r = -(r * n) := by ring
      rw [this]; ring
    rw [hcongr] at hsub
    rw [hsub.tsum_eq]
    have hsub_eq : a₀ + x - d₀ = a₀ - d₀ + x := by ring
    rw [hsub_eq]
    set E := exp ((a₀ - d₀ + x) * s)
    set ε := 1 - exp (-r)
    have hE1 : 1 ≤ E := one_le_exp (mul_nonneg hlx.le hs.1.le)
    have hε0 : 0 ≤ ε := sub_nonneg.2 (exp_le_one_iff.2 (by linarith))
    have hden1 : 0 < (a₀ + x) * ε * E + (a₀ + x) * exp (-r) - d₀ := by
      have : (a₀ + x) * ε * E + (a₀ + x) * exp (-r) - d₀ =
          (a₀ + x) * ε * (E - 1) + (a₀ - d₀ + x) := by dsimp [ε]; ring
      rw [this]
      nlinarith [mul_nonneg (mul_nonneg hax hε0) (sub_nonneg.2 hE1)]
    have hden2 : 0 < 1 + (a₀ + x) / (a₀ - d₀ + x) * ε * (E - 1) := by
      have : 0 ≤ (a₀ + x) / (a₀ - d₀ + x) * ε * (E - 1) := by positivity
      linarith
    have hden1' : (a₀ + x) * (1 - exp (-r)) * E + (a₀ + x) * exp (-r) - d₀ ≠ 0 := hden1.ne'
    have hden2' : 1 + (a₀ + x) / (a₀ - d₀ + x) * (1 - exp (-r)) * (E - 1) ≠ 0 := hden2.ne'
    have hlx' : a₀ - d₀ + x ≠ 0 := hlx.ne'
    dsimp only [ε]
    field_simp
    ring
  have hnonneg : 0 ≤ u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * ∫ s in (0 : ℝ)..t,
      exp ((a₀ - d₀) * (t - s)) * ∑' n : ℕ, (1 - exp (-(r * n))) * prob (a₀ + x) d₀ s n := by
    refine mul_nonneg (by positivity) ?_
    rw [intervalIntegral.integral_of_le hb.le]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx => mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 ?_
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs => mul_nonneg (exp_pos _).le
      (tsum_nonneg fun n => mul_nonneg (hh n).1 (prob_nonneg (by linarith [hx.1]) hd₀ hs.1.le n))
  rw [ENNReal.toReal_ofReal hnonneg]
  congr 1
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  congr 1
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [htsum_eq x hx s hs]

private lemma firstClusterIntensity_tail_eq {V₀ a₀ d₀ u₁ b G t : ℝ} {g : ℝ → ℝ} {N : ℕ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (ht : 0 ≤ t)
    (hN : 1 ≤ N) (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | N ≤ n} =
      ENNReal.ofReal (u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * ∫ s in (0 : ℝ)..t,
        exp ((a₀ - d₀) * (t - s)) *
          ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ (N - 1))) := by
  let h : ℕ → ℝ := fun n => if N ≤ n then 1 else 0
  have hh : ∀ n, 0 ≤ h n ∧ h n ≤ 1 := fun n => by dsimp [h]; split_ifs <;> norm_num
  have hmeas_ind : firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | N ≤ n} =
      ∫⁻ n : ℕ, ENNReal.ofReal (h n) ∂(firstClusterIntensity V₀ a₀ d₀ u₁ b g t) := by
    have hcongr : (fun n : ℕ => ENNReal.ofReal (h n)) =
        Set.indicator {n : ℕ | N ≤ n} (fun _ => (1 : ℝ≥0∞)) := by
      funext n; by_cases hn : N ≤ n <;> simp [h, Set.indicator, hn]
    rw [hcongr, lintegral_indicator_const (MeasurableSet.of_discrete), one_mul]
  rw [hmeas_ind, lintegral_firstClusterIntensity_of_nonneg_le_one hV₀ hd₀ hda hu₁ hb ht hgm hg hh]
  congr 2
  rw [intervalIntegral.integral_of_le hb.le, intervalIntegral.integral_of_le hb.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  congr 1
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  congr 1
  have hax : 0 ≤ a₀ + x := by linarith [hx.1]
  have hne : a₀ + x ≠ d₀ := by linarith [hx.1]
  have hlx : 0 < a₀ - d₀ + x := by linarith [hx.1]
  -- Evaluate ∑_{n ≥ N} prob (a₀ + x) d₀ s n = (1 - α) * β ^ (N - 1)
  have hβ0 : 0 ≤ geomRatio (a₀ + x) d₀ s := by
    unfold geomRatio
    rw [ite_eq_right hne]
    have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) := one_le_exp (mul_nonneg (by linarith) hs.1.le)
    have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by nlinarith [hx.1, hda, hE1]
    exact div_nonneg (mul_nonneg hax (by linarith)) hden.le
  have hβ1 : geomRatio (a₀ + x) d₀ s < 1 := by
    have h1 := one_sub_geomRatio_of_ne hax hs.1.le hne
    have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) := one_le_exp (mul_nonneg (by linarith) hs.1.le)
    have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by nlinarith [hx.1, hda, hE1]
    have hpos : 0 < 1 - geomRatio (a₀ + x) d₀ s := by rw [h1]; exact div_pos (by linarith) hden
    linarith
  have hgeom : HasSum (fun k : ℕ => (1 - extinctionProb (a₀ + x) d₀ s) *
      (1 - geomRatio (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ (N - 1 + k))
      ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ (N - 1)) := by
    have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_left
      ((1 - extinctionProb (a₀ + x) d₀ s) * (1 - geomRatio (a₀ + x) d₀ s) *
        geomRatio (a₀ + x) d₀ s ^ (N - 1))
    convert hg using 1
    · funext k; rw [pow_add]; ring
    · have hne1 : 1 - geomRatio (a₀ + x) d₀ s ≠ 0 := by linarith
      field_simp
  have hshift : HasSum (fun n : ℕ => h n * prob (a₀ + x) d₀ s n)
      ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ (N - 1)) := by
    rw [← hasSum_nat_add_iff' N]
    have hzero : ∑ i ∈ Finset.range N, h i * prob (a₀ + x) d₀ s i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have : ¬ N ≤ i := not_le.2 (Finset.mem_range.1 hi)
      simp [h, this]
    rw [hzero, sub_zero]
    refine hgeom.congr_fun fun k => ?_
    have hsucc : k + N = (N - 1 + k) + 1 := by omega
    have hle : N ≤ (N - 1 + k) + 1 := by omega
    rw [hsucc]
    simp [h, hle, prob]
  exact hshift.tsum_eq

/-! ### Shared scaling identity for `firstScale` -/

private lemma firstScale_pos {a₀ d₀ b t : ℝ} (ht : 0 < t) : 0 < firstScale a₀ d₀ b t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (exp_pos _)

private lemma tendsto_firstScale_zero {a₀ d₀ b : ℝ} (hda : d₀ < a₀) (hb : 0 < b) :
    Tendsto (fun t : ℝ => firstScale a₀ d₀ b t) atTop (𝓝 0) := by
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have h1 : Tendsto (fun u : ℝ => u ^ (1 + b / (a₀ - d₀)) * exp (-u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 + b / (a₀ - d₀)) 1 one_pos
      |> fun h => by simpa using h
  have h2 := h1.comp (tendsto_id.const_mul_atTop hlb)
  have h3 := h2.div_const ((a₀ - d₀ + b) ^ (1 + b / (a₀ - d₀)))
  rw [zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, id, firstScale]
  rw [Real.mul_rpow hlb.le ht.le]
  have hne : (a₀ - d₀ + b) ^ (1 + b / (a₀ - d₀)) ≠ 0 := (Real.rpow_pos_of_pos hlb _).ne'
  field_simp

private lemma scale_rpow_eq_exp {a₀ d₀ b t y : ℝ} (hda : d₀ < a₀) (hb : 0 < b)
    (ht : 0 < t) (hy : y ≤ b * t) :
    t⁻¹ * exp ((a₀ - d₀) * t) *
        (firstScale a₀ d₀ b t) ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))) =
      exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y)) := by
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hx0 : 0 ≤ b - y / t := by
    have : y / t ≤ b := (div_le_iff₀ ht).2 hy
    linarith
  have hlx : 0 < a₀ - d₀ + (b - y / t) := by linarith
  set αx := (a₀ - d₀) / (a₀ - d₀ + (b - y / t))
  rw [firstScale, Real.mul_rpow (Real.rpow_nonneg ht.le _) (exp_pos _).le,
    ← Real.rpow_mul ht.le, ← Real.exp_mul]
  have ht_inv : t⁻¹ = exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht]
  have ht_pow : t ^ ((1 + b / (a₀ - d₀)) * αx) =
      exp (Real.log t * ((1 + b / (a₀ - d₀)) * αx)) := by
    rw [Real.rpow_def_of_pos ht]
  rw [ht_inv, ht_pow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp only [αx]
  have hl₀' : a₀ - d₀ ≠ 0 := hl₀.ne'
  have hlx' : a₀ - d₀ + (b - y / t) ≠ 0 := hlx.ne'
  have ht' : t ≠ 0 := ht.ne'
  have h1 : (1 + b / (a₀ - d₀)) * ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))) =
      (a₀ - d₀ + b) / (a₀ - d₀ + (b - y / t)) := by field_simp
  rw [h1]
  have h2 : -Real.log t + Real.log t * ((a₀ - d₀ + b) / (a₀ - d₀ + (b - y / t))) =
      Real.log t / t / (a₀ - d₀ + (b - y / t)) * y := by
    apply mul_left_cancel₀ hlx'
    have hmul : (a₀ - d₀ + (b - y / t)) * ((a₀ - d₀ + b) / (a₀ - d₀ + (b - y / t))) =
        a₀ - d₀ + b := mul_div_cancel₀ _ hlx'
    have hmul2 : (a₀ - d₀ + (b - y / t)) * (Real.log t / t / (a₀ - d₀ + (b - y / t))) =
        Real.log t / t := mul_div_cancel₀ _ hlx'
    calc (a₀ - d₀ + (b - y / t)) * (-Real.log t + Real.log t *
      ((a₀ - d₀ + b) / (a₀ - d₀ + (b - y / t))))
        = -(a₀ - d₀ + (b - y / t)) * Real.log t +
            Real.log t * ((a₀ - d₀ + (b - y / t)) * ((a₀ - d₀ + b) / (a₀ - d₀ + (b - y / t)))) := by
              ring
      _ = -(a₀ - d₀ + (b - y / t)) * Real.log t + Real.log t * (a₀ - d₀ + b) := by rw [hmul]
      _ = Real.log t * (y / t) := by ring
      _ = Real.log t / t * y := by ring
      _ = (a₀ - d₀ + (b - y / t)) * (Real.log t / t / (a₀ - d₀ + (b - y / t)) * y) := by
          rw [← mul_assoc, hmul2]
  have h3 : (a₀ - d₀) * t + -((a₀ - d₀ + b) * t) * ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))) =
      -((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) * y) := by
    apply mul_left_cancel₀ hlx'
    have hmul : (a₀ - d₀ + (b - y / t)) * ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))) = a₀ - d₀ :=
      mul_div_cancel₀ _ hlx'
    calc (a₀ - d₀ + (b - y / t)) *
            ((a₀ - d₀) * t + -((a₀ - d₀ + b) * t) * ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))))
        = (a₀ - d₀ + (b - y / t)) * ((a₀ - d₀) * t) -
            (a₀ - d₀ + b) * t * ((a₀ - d₀ + (b - y / t)) * ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) :=
              by ring
      _ = (a₀ - d₀ + (b - y / t)) * ((a₀ - d₀) * t) - (a₀ - d₀ + b) * t * (a₀ - d₀) := by rw [hmul]
      _ = -(a₀ - d₀) * (y / t * t) := by ring
      _ = -(a₀ - d₀) * y := by rw [div_mul_cancel₀ _ ht']
      _ = (a₀ - d₀ + (b - y / t)) * -((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) * y) := by
          rw [mul_neg, ← mul_assoc, hmul]; ring
  have h4 : -(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y) =
      Real.log t / t / (a₀ - d₀ + (b - y / t)) * y + -((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) * y) :=
        by
    rw [sub_div]; ring
  rw [h4, ← h2, ← h3]
  ring

/-! ### Theorem 2 Part 1: Asymptotics of the Laplace exponent -/

private lemma laplace_inner_sub {a₀ d₀ b θ t x : ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hθ : 0 < θ) (ht : 0 < t)
    (hxb1 : b / 2 ≤ x) (_hxb2 : x ≤ b) :
    let ε := 1 - exp (-(θ * firstScale a₀ d₀ b t))
    let κ := (a₀ + x) / (a₀ - d₀ + x)
    ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
        (ε * exp ((a₀ - d₀ + x) * s) / (1 + κ * ε * (exp ((a₀ - d₀ + x) * s) - 1))) =
      exp ((a₀ - d₀) * t) * (κ * ε) ^ ((a₀ - d₀) / (a₀ - d₀ + x)) / (κ * (a₀ - d₀ + x)) *
        ∫ v in (κ * ε)..(κ * ε * exp ((a₀ - d₀ + x) * t)),
          v ^ (-((a₀ - d₀) / (a₀ - d₀ + x))) / (1 - κ * ε + v) := by
  intro ε κ
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hε0 : 0 < ε := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht))))
  have hlx : 0 < a₀ - d₀ + x := by linarith
  have hκ : 0 < κ := div_pos (by linarith) hlx
  set c := κ * ε
  have hc : 0 < c := mul_pos hκ hε0
  set αx := (a₀ - d₀) / (a₀ - d₀ + x)
  let f : ℝ → ℝ := fun s => c * exp ((a₀ - d₀ + x) * s)
  have hf_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f ((a₀ - d₀ + x) * f s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => (a₀ - d₀ + x) * s) (a₀ - d₀ + x) s := by
      simpa using (hasDerivAt_id s).const_mul (a₀ - d₀ + x)
    have h2 := h1.exp.const_mul c
    convert h2 using 1; dsimp [f]; ring
  have hf_cont : ContinuousOn (fun s => (a₀ - d₀ + x) * f s) (uIcc 0 t) := by
    dsimp [f]; fun_prop
  have hg_cont : ContinuousOn (fun v => v ^ (-αx) / (1 - c + v)) (f '' uIcc 0 t) := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := hv
    rw [uIcc_of_le ht.le] at hs
    have hfpos : 0 < f s := mul_pos hc (exp_pos _)
    have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) := one_le_exp (mul_nonneg hlx.le hs.1)
    have hden : 0 < 1 - c + f s := by
      have : 1 - c + f s = 1 + c * (exp ((a₀ - d₀ + x) * s) - 1) := by dsimp [f]; ring
      rw [this]; nlinarith
    exact ((Real.continuousAt_rpow_const (f s) (-αx) (Or.inl hfpos.ne')).div
      (continuousAt_const.add continuousAt_id) hden.ne').continuousWithinAt
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf_cont hg_cont
  have hf0 : f 0 = c := by simp [f]
  have hft : f t = c * exp ((a₀ - d₀ + x) * t) := rfl
  rw [hf0, hft] at hcomp
  rw [← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.le] at hs
  have hpow : (f s) ^ (-αx) = c ^ (-αx) * exp (-((a₀ - d₀) * s)) := by
    dsimp [f]
    rw [Real.mul_rpow hc.le (exp_pos _).le, ← Real.exp_mul]
    congr 2; dsimp [αx]; field_simp
  have hcpow : c ^ αx * c ^ (-αx) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have hden_eq : 1 - c + f s = 1 + κ * ε * (exp ((a₀ - d₀ + x) * s) - 1) := by
    dsimp [f, c]; ring
  have hexp_split : exp ((a₀ - d₀) * (t - s)) =
      exp ((a₀ - d₀) * t) * exp (-((a₀ - d₀) * s)) := by
    rw [← exp_add]; congr 1; ring
  simp only [Function.comp_apply]
  rw [hpow, hden_eq, hexp_split]
  have hκ' : κ ≠ 0 := hκ.ne'
  have hlx' : a₀ - d₀ + x ≠ 0 := hlx.ne'
  dsimp [f, c]
  calc exp ((a₀ - d₀) * t) * exp (-((a₀ - d₀) * s)) *
          (ε * exp ((a₀ - d₀ + x) * s) / (1 + κ * ε * (exp ((a₀ - d₀ + x) * s) - 1)))
      = exp ((a₀ - d₀) * t) * (c ^ αx * c ^ (-αx)) * exp (-((a₀ - d₀) * s)) *
          (ε * exp ((a₀ - d₀ + x) * s) / (1 + κ * ε * (exp ((a₀ - d₀ + x) * s) - 1))) := by
        rw [hcpow, mul_one]
    _ = exp ((a₀ - d₀) * t) * (κ * ε) ^ αx / (κ * (a₀ - d₀ + x)) *
          (((κ * ε) ^ (-αx) * exp (-((a₀ - d₀) * s)) /
              (1 + κ * ε * (exp ((a₀ - d₀ + x) * s) - 1))) *
            ((a₀ - d₀ + x) * (κ * ε * exp ((a₀ - d₀ + x) * s)))) := by
        dsimp [c]; field_simp

private lemma laplace_inner_v_tendsto {a₀ d₀ b θ y : ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hθ : 0 < θ) (hy : 0 < y) :
    let α := (a₀ - d₀) / (a₀ - d₀ + b)
    let ε : ℝ → ℝ := fun t => 1 - exp (-(θ * firstScale a₀ d₀ b t))
    let κ : ℝ → ℝ := fun x => (a₀ + x) / (a₀ - d₀ + x)
    Tendsto (fun t : ℝ =>
        ∫ v in (κ (b - y / t) * ε t)..(κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t)),
          v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) / (1 - κ (b - y / t) * ε t + v))
      atTop (𝓝 (Gamma α * Gamma (1 - α))) := by
  intro α ε κ
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have ha₀ : 0 < a₀ := by linarith
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hα1 : α < 1 := (div_lt_one hlb).2 (by linarith)
  set αmax : ℝ := (a₀ - d₀) / (a₀ - d₀ + b / 2)
  have hαmax1 : αmax < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := ((tendsto_firstScale_zero hda hb).const_mul θ).neg
    simp only [mul_zero, neg_zero] at h1
    have h2 : Tendsto (fun t => exp (-(θ * firstScale a₀ d₀ b t))) atTop (𝓝 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp h1
      rwa [Real.exp_zero] at hcomp
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    rwa [sub_self] at hsub
  have hε_ratio : Tendsto (fun t => ε t / firstScale a₀ d₀ b t) atTop (𝓝 θ) := by
    have hderiv : HasDerivAt (fun u : ℝ => 1 - exp (-(θ * u))) θ 0 := by
      have h1 : HasDerivAt (fun u : ℝ => -(θ * u)) (-θ) 0 := by
        simpa [neg_mul] using (hasDerivAt_id (0 : ℝ)).const_mul (-θ)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
      convert h2 using 1
      simp [mul_zero, neg_zero, exp_zero]
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
    have hS0 : Tendsto (fun t => firstScale a₀ d₀ b t) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_firstScale_zero hda hb,
        (eventually_gt_atTop (0 : ℝ)).mono fun t ht => (firstScale_pos ht).ne'⟩
    refine (hslope.comp hS0).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    simp [ε, div_eq_inv_mul]
  let domV : ℝ → ℝ := fun v => if v ≤ 1 then 2 * v ^ (-αmax) else v ^ (-α - 1)
  have hdomV_int : IntegrableOn domV (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -αmax)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
      refine IntegrableOn.congr_fun (h1.const_mul 2) (fun v hv => ?_) measurableSet_Ioc
      simp [domV, hv.2]
    · have h2 := integrableOn_Ioi_rpow_of_lt (a := -α - 1) (c := 1) (by linarith) one_pos
      refine IntegrableOn.congr_fun h2 (fun v hv => ?_) measurableSet_Ioi
      simp [domV, not_le.2 hv]
  rw [← integral_rpow_div_one_add hα0 hα1]
  have hx_lim : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
  have hκb : Tendsto (fun t : ℝ => κ (b - y / t)) atTop (𝓝 (κ b)) :=
    ((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.add continuousAt_id) hlb.ne').tendsto.comp hx_lim
  have hlow : Tendsto (fun t => κ (b - y / t) * ε t) atTop (𝓝 0) := by
    simpa using hκb.mul hε_lim
  have hhigh : Tendsto (fun t => κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t))
      atTop atTop := by
    have hconst : 0 < κ b * θ * exp (-y) :=
      mul_pos (mul_pos (div_pos (by linarith) hlb) hθ) (exp_pos _)
    have hpow : Tendsto (fun t : ℝ => t ^ (1 + b / (a₀ - d₀))) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    have hprod := Filter.Tendsto.pos_mul_atTop hconst
      (hκb.mul hε_ratio |>.mul_const (exp (-y))) hpow
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hexp : exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + (b - y / t)) * t) = exp (-y) := by
      rw [← exp_add]; congr 1; field_simp; ring
    dsimp only [firstScale]
    calc κ (b - y / t) * (ε t / (t ^ (1 + b / (a₀ - d₀)) * exp (-((a₀ - d₀ + b) * t)))) *
            exp (-y) * t ^ (1 + b / (a₀ - d₀))
        = κ (b - y / t) * (ε t / (t ^ (1 + b / (a₀ - d₀)) * exp (-((a₀ - d₀ + b) * t)))) *
            (exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + (b - y / t)) * t)) *
            t ^ (1 + b / (a₀ - d₀)) := by rw [hexp]
      _ = κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t) := by
            have h1 : t ^ (1 + b / (a₀ - d₀)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
            have h2 : exp (-((a₀ - d₀ + b) * t)) ≠ 0 := (exp_pos _).ne'
            field_simp
  have hrewrite : ∀ᶠ t in atTop,
      ∫ v in (κ (b - y / t) * ε t)..(κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t)),
        v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) / (1 - κ (b - y / t) * ε t + v) =
      ∫ v in Ioi (0 : ℝ),
        (Ioc (κ (b - y / t) * ε t)
          (κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t))).indicator
          (fun v => v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) /
            (1 - κ (b - y / t) * ε t + v)) v := by
    filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hyb : y ≤ b * t / 2 := by
      have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
    have hx1 : b / 2 ≤ b - y / t := by
      have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
    have hκpos : 0 < κ (b - y / t) := div_pos (by linarith) (by linarith)
    have hε0 : 0 < ε t :=
      sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht0))))
    have hcpos : 0 < κ (b - y / t) * ε t := mul_pos hκpos hε0
    have hE1 : 1 ≤ exp ((a₀ - d₀ + (b - y / t)) * t) := one_le_exp (mul_nonneg (by linarith) ht0.le)
    rw [intervalIntegral.integral_of_le (le_mul_of_one_le_right hcpos.le hE1),
      setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (show Ioc (κ (b - y / t) * ε t)
        (κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t)) ⊆ Ioi (0 : ℝ) from
        fun v hv => hcpos.trans hv.1)]
  refine Filter.Tendsto.congr' (hrewrite.mono fun _ h => h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence domV ?_ ?_ hdomV_int ?_
  · exact Eventually.of_forall fun t =>
      ((Measurable.div (by fun_prop) (by fun_prop)).indicator
        measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (max 0 (2 * y / b)),
      hε_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < (a₀ - d₀) / (2 * a₀) by positivity))]
      with t ht hεt
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hyb : y ≤ b * t / 2 := by
      have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
    have hx1 : b / 2 ≤ b - y / t := by
      have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
    have hx2 : b - y / t ≤ b := by have : 0 ≤ y / t := div_nonneg hy.le ht0.le; linarith
    have hκle : κ (b - y / t) ≤ a₀ / (a₀ - d₀) := by
      dsimp [κ]; rw [div_le_div_iff₀ (by linarith) hl₀]; nlinarith [hd₀, hx1, hb]
    have hε0 : 0 < ε t :=
      sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht0))))
    have hchalf : κ (b - y / t) * ε t ≤ 1 / 2 := by
      have h1 : a₀ / (a₀ - d₀) * ε t ≤ 1 / 2 := by
        have h2 := mul_lt_mul_of_pos_left hεt (div_pos ha₀ hl₀)
        have h3 : a₀ / (a₀ - d₀) * ((a₀ - d₀) / (2 * a₀)) = 1 / 2 := by field_simp
        linarith
      exact (mul_le_mul_of_nonneg_right hκle hε0.le).trans h1
    set αx := (a₀ - d₀) / (a₀ - d₀ + (b - y / t))
    have hα_le : α ≤ αx := div_le_div_of_nonneg_left hl₀.le (by linarith) (by linarith)
    have hαx_le : αx ≤ αmax := div_le_div_of_nonneg_left hl₀.le (by linarith) (by linarith)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    by_cases hmem : v ∈ Ioc (κ (b - y / t) * ε t)
        (κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t))
    · rw [indicator_of_mem hmem]
      have hnn : 0 ≤ v ^ (-αx) / (1 - κ (b - y / t) * ε t + v) :=
        div_nonneg (rpow_nonneg hv0.le _) (by linarith)
      rw [Real.norm_of_nonneg hnn]
      dsimp [domV]
      split_ifs with hv1
      · have hp : v ^ (-αx) ≤ v ^ (-αmax) :=
          Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
        calc v ^ (-αx) / (1 - κ (b - y / t) * ε t + v) ≤ v ^ (-αx) / (1 / 2) :=
              div_le_div_of_nonneg_left (rpow_nonneg hv0.le _) (by norm_num) (by linarith)
          _ = 2 * v ^ (-αx) := by ring
          _ ≤ 2 * v ^ (-αmax) := by linarith
      · push Not at hv1
        have hp : v ^ (-αx) ≤ v ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
        calc v ^ (-αx) / (1 - κ (b - y / t) * ε t + v) ≤ v ^ (-α) / v :=
              div_le_div₀ (rpow_nonneg hv0.le _) hp hv0 (by linarith)
          _ = v ^ (-α - 1) := by rw [Real.rpow_sub hv0, Real.rpow_one]
    · rw [indicator_of_notMem hmem, norm_zero]
      dsimp [domV]; split_ifs <;> positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := hv
    have hev : ∀ᶠ t in atTop,
        (Ioc (κ (b - y / t) * ε t)
          (κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t))).indicator
          (fun v => v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) /
            (1 - κ (b - y / t) * ε t + v)) v =
        v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) / (1 - κ (b - y / t) * ε t + v) := by
      filter_upwards [hlow.eventually (Iio_mem_nhds hv0), hhigh.eventually (eventually_ge_atTop v)]
        with t h1 h2
      exact indicator_of_mem (Set.mem_Ioc.2 ⟨h1, h2⟩) _
    refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hαlim : Tendsto (fun t : ℝ => -((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) atTop (𝓝 (-α)) :=
      (tendsto_const_nhds.div (tendsto_const_nhds.add hx_lim) hlb.ne').neg
    have hnum : Tendsto (fun t : ℝ => v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))))
        atTop (𝓝 (v ^ (-α))) :=
      (Real.continuousAt_const_rpow hv0.ne').tendsto.comp hαlim
    have hden : Tendsto (fun t : ℝ => 1 - κ (b - y / t) * ε t + v) atTop (𝓝 (1 + v)) := by
      simpa using (tendsto_const_nhds.sub hlow).add tendsto_const_nhds
    exact hnum.div hden (by linarith)

private lemma laplace_partA_tendsto_zero {a₀ d₀ b G θ : ℝ} {g : ℝ → ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hθ : 0 < θ)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    let ε : ℝ → ℝ := fun t => 1 - exp (-(θ * firstScale a₀ d₀ b t))
    let κ : ℝ → ℝ := fun x => (a₀ + x) / (a₀ - d₀ + x)
    Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..b / 2, g x * ∫ s in (0 : ℝ)..t,
        exp ((a₀ - d₀) * (t - s)) *
          (ε t * exp ((a₀ - d₀ + x) * s) /
            (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1)))) atTop (𝓝 0) := by
  intro ε κ
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  have hbound_lim : Tendsto (fun t : ℝ => G * (b / 2) *
      (θ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (2 + b / (a₀ - d₀)) * exp (-u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + b / (a₀ - d₀)) 1 one_pos
    have h2 := h1.comp (tendsto_id.const_mul_atTop (half_pos hb))
    have h3 := (h2.div_const ((b / 2) ^ (2 + b / (a₀ - d₀)))).const_mul (G * (b / 2) * θ)
    simp only [zero_div, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply, id]
    rw [Real.mul_rpow (half_pos hb).le ht.le]
    have hne : (b / 2) ^ (2 + b / (a₀ - d₀)) ≠ 0 := (Real.rpow_pos_of_pos (half_pos hb) _).ne'
    field_simp
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hε0 : 0 < ε t :=
    sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht))))
  have hε_le : ε t ≤ θ * firstScale a₀ d₀ b t := by
    dsimp [ε]; linarith [add_one_le_exp (-(θ * firstScale a₀ d₀ b t))]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b / 2)
    (f := fun x => g x * ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
      (ε t * exp ((a₀ - d₀ + x) * s) / (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1))))
    (C := G * (θ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)))) fun x hx => by
    rw [uIoc_of_le (half_pos hb).le] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hxb : x ≤ b / 2 := hx.2
    have hκ0 : 0 ≤ κ x := div_nonneg (by linarith) (by linarith)
    have hJ_nn : 0 ≤ ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
        (ε t * exp ((a₀ - d₀ + x) * s) / (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1))) := by
      rw [intervalIntegral.integral_of_le ht.le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
      have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) := one_le_exp (mul_nonneg (by linarith) hs.1.le)
      have hden : 0 < 1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1) := by
        have : 0 ≤ κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1) :=
          mul_nonneg (mul_nonneg hκ0 hε0.le) (sub_nonneg.2 hE1)
        linarith
      exact mul_nonneg (exp_pos _).le (div_nonneg (by positivity) hden.le)
    have hJ_le : ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
        (ε t * exp ((a₀ - d₀ + x) * s) / (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1))) ≤
        θ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)) := by
      have hle1 : ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
          (ε t * exp ((a₀ - d₀ + x) * s) / (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1))) ≤
          ∫ _s in (0 : ℝ)..t, ε t * exp ((a₀ - d₀ + b / 2) * t) := by
        refine intervalIntegral.integral_mono_on ht.le ?_ intervalIntegrable_const fun s hs => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
          intro s' hs'
          rw [uIcc_of_le ht.le] at hs'
          have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s') := one_le_exp (mul_nonneg (by linarith) hs'.1)
          have : 0 ≤ κ x * ε t * (exp ((a₀ - d₀ + x) * s') - 1) :=
            mul_nonneg (mul_nonneg hκ0 hε0.le) (sub_nonneg.2 hE1)
          linarith
        · have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) := one_le_exp (mul_nonneg (by linarith) hs.1)
          have hden1 : 1 ≤ 1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1) := by
            have : 0 ≤ κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1) :=
              mul_nonneg (mul_nonneg hκ0 hε0.le) (sub_nonneg.2 hE1)
            linarith
          have hdiv : ε t * exp ((a₀ - d₀ + x) * s) /
              (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1)) ≤
              ε t * exp ((a₀ - d₀ + x) * s) := div_le_self (by positivity) hden1
          calc exp ((a₀ - d₀) * (t - s)) *
                  (ε t * exp ((a₀ - d₀ + x) * s) /
                    (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1)))
              ≤ exp ((a₀ - d₀) * (t - s)) * (ε t * exp ((a₀ - d₀ + x) * s)) :=
                mul_le_mul_of_nonneg_left hdiv (exp_pos _).le
            _ = ε t * exp ((a₀ - d₀) * t + x * s) := by
                rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]; congr 2; ring
            _ ≤ ε t * exp ((a₀ - d₀ + b / 2) * t) := by
                refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hε0.le
                nlinarith [hs.1, hs.2, hx0, hxb]
      refine hle1.trans ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpow : t * t ^ (1 + b / (a₀ - d₀)) = t ^ (2 + b / (a₀ - d₀)) := by
        rw [mul_comm, ← Real.rpow_add_one ht.ne']
        congr 1; ring
      have hexp : exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + b / 2) * t) =
          exp (-(b / 2 * t)) := by rw [← exp_add]; congr 1; ring
      calc t * (ε t * exp ((a₀ - d₀ + b / 2) * t))
          ≤ t * (θ * firstScale a₀ d₀ b t * exp ((a₀ - d₀ + b / 2) * t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_le (exp_pos _).le) ht.le
        _ = θ * (t * t ^ (1 + b / (a₀ - d₀))) *
              (exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + b / 2) * t)) := by
            dsimp [firstScale]; ring
        _ = θ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)) := by rw [hpow, hexp]
    obtain ⟨gx0, gxG⟩ := hg x ⟨hx0, by linarith⟩
    rw [Real.norm_of_nonneg (mul_nonneg gx0 hJ_nn)]
    exact mul_le_mul gxG hJ_le hJ_nn hG
  refine hnorm.trans_eq ?_
  rw [sub_zero, abs_of_pos (half_pos hb)]
  ring

private lemma laplace_inner_v_bound {a₀ d₀ b θ t y : ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hθ : 0 < θ) (ht : 0 < t)
    (hy : 0 < y) (hyb : y ≤ b * t / 2)
    (hεhalf : a₀ / (a₀ - d₀) * (1 - exp (-(θ * firstScale a₀ d₀ b t))) ≤ 1 / 2) :
    let α := (a₀ - d₀) / (a₀ - d₀ + b)
    let αmax := (a₀ - d₀) / (a₀ - d₀ + b / 2)
    let ε := 1 - exp (-(θ * firstScale a₀ d₀ b t))
    let κ : ℝ → ℝ := fun x => (a₀ + x) / (a₀ - d₀ + x)
    let domV : ℝ → ℝ := fun v => if v ≤ 1 then 2 * v ^ (-αmax) else v ^ (-α - 1)
    ∫ v in (κ (b - y / t) * ε)..(κ (b - y / t) * ε * exp ((a₀ - d₀ + (b - y / t)) * t)),
      v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) / (1 - κ (b - y / t) * ε + v) ≤
    ∫ v in Ioi (0 : ℝ), domV v := by
  intro α αmax ε κ domV
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hαmax1 : αmax < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hdomV_int : IntegrableOn domV (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -αmax)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
      refine IntegrableOn.congr_fun (h1.const_mul 2) (fun v hv => ?_) measurableSet_Ioc
      simp [domV, hv.2]
    · have h2 := integrableOn_Ioi_rpow_of_lt (a := -α - 1) (c := 1) (by linarith) one_pos
      refine IntegrableOn.congr_fun h2 (fun v hv => ?_) measurableSet_Ioi
      simp [domV, not_le.2 hv]
  set x := b - y / t
  have hx1 : b / 2 ≤ x := by have : y / t ≤ b / 2 := (div_le_iff₀ ht).2 (by linarith); linarith
  have hx2 : x ≤ b := by have : 0 ≤ y / t := div_nonneg hy.le ht.le; linarith
  have hlx : 0 < a₀ - d₀ + x := by linarith
  have hκpos : 0 < κ x := div_pos (by linarith) hlx
  have hκle : κ x ≤ a₀ / (a₀ - d₀) := by
    dsimp [κ]; rw [div_le_div_iff₀ hlx hl₀]; nlinarith [hd₀, hx1, hb]
  have hε0 : 0 < ε := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht))))
  set c := κ x * ε
  have hcpos : 0 < c := mul_pos hκpos hε0
  have hchalf : c ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hκle hε0.le).trans hεhalf
  have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * t) := one_le_exp (mul_nonneg hlx.le ht.le)
  have hle_lim : c ≤ c * exp ((a₀ - d₀ + x) * t) := le_mul_of_one_le_right hcpos.le hE1
  set αx := (a₀ - d₀) / (a₀ - d₀ + x)
  have hα_le : α ≤ αx := div_le_div_of_nonneg_left hl₀.le hlx (by linarith)
  have hαx_le : αx ≤ αmax := div_le_div_of_nonneg_left hl₀.le (by linarith) (by linarith)
  rw [intervalIntegral.integral_of_le hle_lim]
  have hsub : Ioc c (c * exp ((a₀ - d₀ + x) * t)) ⊆ Ioi (0 : ℝ) := fun v hv => hcpos.trans hv.1
  calc ∫ v in Ioc c (c * exp ((a₀ - d₀ + x) * t)), v ^ (-αx) / (1 - c + v)
      ≤ ∫ v in Ioc c (c * exp ((a₀ - d₀ + x) * t)), domV v := by
        refine setIntegral_mono_on ?_ (hdomV_int.mono_set hsub) measurableSet_Ioc fun v hv => ?_
        · refine (hdomV_int.mono_set hsub).mono'
            ((Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          have hv0 : 0 < v := hcpos.trans hv.1
          have hnn : 0 ≤ v ^ (-αx) / (1 - c + v) := div_nonneg (rpow_nonneg hv0.le _) (by linarith)
          rw [Real.norm_of_nonneg hnn]
          dsimp [domV]
          split_ifs with hv1
          · have hp : v ^ (-αx) ≤ v ^ (-αmax) :=
              Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
            calc v ^ (-αx) / (1 - c + v) ≤ v ^ (-αx) / (1 / 2) :=
                  div_le_div_of_nonneg_left (rpow_nonneg hv0.le _) (by norm_num) (by linarith)
              _ = 2 * v ^ (-αx) := by ring
              _ ≤ 2 * v ^ (-αmax) := by linarith
          · push Not at hv1
            have hp : v ^ (-αx) ≤ v ^ (-α) :=
              Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
            calc v ^ (-αx) / (1 - c + v) ≤ v ^ (-α) / v :=
                  div_le_div₀ (rpow_nonneg hv0.le _) hp hv0 (by linarith)
              _ = v ^ (-α - 1) := by rw [Real.rpow_sub hv0, Real.rpow_one]
        · have hv0 : 0 < v := hcpos.trans hv.1
          dsimp [domV]
          split_ifs with hv1
          · have hp : v ^ (-αx) ≤ v ^ (-αmax) :=
              Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
            calc v ^ (-αx) / (1 - c + v) ≤ v ^ (-αx) / (1 / 2) :=
                  div_le_div_of_nonneg_left (rpow_nonneg hv0.le _) (by norm_num) (by linarith)
              _ = 2 * v ^ (-αx) := by ring
              _ ≤ 2 * v ^ (-αmax) := by linarith
          · push Not at hv1
            have hp : v ^ (-αx) ≤ v ^ (-α) :=
              Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
            calc v ^ (-αx) / (1 - c + v) ≤ v ^ (-α) / v :=
                  div_le_div₀ (rpow_nonneg hv0.le _) hp hv0 (by linarith)
              _ = v ^ (-α - 1) := by rw [Real.rpow_sub hv0, Real.rpow_one]
    _ ≤ ∫ v in Ioi (0 : ℝ), domV v := by
        refine setIntegral_mono_set hdomV_int ?_ (Eventually.of_forall hsub)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv0 : 0 < v := hv
        dsimp [domV]; split_ifs <;> positivity

private lemma tendsto_laplace_exponent {V₀ a₀ d₀ u₁ b G θ : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (hθ : 0 < θ)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) :
    Tendsto (fun t : ℝ => ∫ n : ℕ, (1 - exp (-(θ * firstScale a₀ d₀ b t * n)))
        ∂(firstClusterIntensity V₀ a₀ d₀ u₁ b g t)) atTop
      (𝓝 (V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) * firstConst (g b) a₀ (a₀ - d₀) b)) := by
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have ha₀ : 0 < a₀ := by linarith
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  set α : ℝ := (a₀ - d₀) / (a₀ - d₀ + b)
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hα1 : α < 1 := (div_lt_one hlb).2 (by linarith)
  set αmax : ℝ := (a₀ - d₀) / (a₀ - d₀ + b / 2)
  have hαmax0 : 0 < αmax := div_pos hl₀ (by linarith)
  have hαmax1 : αmax < 1 := (div_lt_one (by linarith)).2 (by linarith)
  -- ε(t) = 1 - exp(-(θ * S(t)))
  let ε : ℝ → ℝ := fun t => 1 - exp (-(θ * firstScale a₀ d₀ b t))
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 := ((tendsto_firstScale_zero hda hb).const_mul θ).neg
    simp only [mul_zero, neg_zero] at h1
    have h2 : Tendsto (fun t => exp (-(θ * firstScale a₀ d₀ b t))) atTop (𝓝 1) := by
      have hcomp := (Real.continuous_exp.tendsto 0).comp h1
      rw [Real.exp_zero] at hcomp
      exact hcomp
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
    rw [sub_self] at hsub
    exact hsub
  have hε_ratio : Tendsto (fun t => ε t / firstScale a₀ d₀ b t) atTop (𝓝 θ) := by
    have hderiv : HasDerivAt (fun u : ℝ => 1 - exp (-(θ * u))) θ 0 := by
      have h1 : HasDerivAt (fun u : ℝ => -(θ * u)) (-θ) 0 := by
        simpa [neg_mul] using (hasDerivAt_id (0 : ℝ)).const_mul (-θ)
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
      convert h2 using 1
      simp [mul_zero, neg_zero, exp_zero]
    have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
    have hS0 : Tendsto (fun t => firstScale a₀ d₀ b t) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_firstScale_zero hda hb,
        (eventually_gt_atTop (0 : ℝ)).mono fun t ht => (firstScale_pos ht).ne'⟩
    refine (hslope.comp hS0).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    simp [ε, div_eq_inv_mul]
  -- Define inner integral J(t, x)
  let κ : ℝ → ℝ := fun x => (a₀ + x) / (a₀ - d₀ + x)
  let J : ℝ → ℝ → ℝ := fun t x => ∫ s in (0 : ℝ)..t,
    exp ((a₀ - d₀) * (t - s)) *
      (ε t * exp ((a₀ - d₀ + x) * s) /
        (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1)))
  -- Step 1: Part A on [0, b/2] tends to 0
  have hPartA : Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..b / 2, g x * J t x) atTop (𝓝 0) :=
    laplace_partA_tendsto_zero hd₀ hda hb hθ hg
  -- Step 2: Change of variables in J(t, x) for x ∈ [b/2, b]
  have hJ_sub : ∀ t x : ℝ, 0 < t → b / 2 ≤ x → x ≤ b →
      J t x = exp ((a₀ - d₀) * t) * (κ x * ε t) ^ ((a₀ - d₀) / (a₀ - d₀ + x)) /
          (κ x * (a₀ - d₀ + x)) *
        ∫ v in (κ x * ε t)..(κ x * ε t * exp ((a₀ - d₀ + x) * t)),
          v ^ (-((a₀ - d₀) / (a₀ - d₀ + x))) / (1 - κ x * ε t + v) :=
    fun t x ht hx1 hx2 => laplace_inner_sub hd₀ hda hb hθ ht hx1 hx2
  -- Step 3: Part B on [b/2, b] via x = b - y / t and DCT
  let F : ℝ → ℝ → ℝ := fun t y => g (b - y / t) * (t⁻¹ * J t (b - y / t))
  have hBeq : ∀ t : ℝ, 0 < t →
      ∫ x in b / 2..b, g x * J t x = ∫ y in Ioi (0 : ℝ), (Iic (b * t / 2)).indicator (F t) y := by
    intro t ht
    have h := intervalIntegral.integral_comp_sub_div (f := fun x => g x * J t x)
      (a := 0) (b := b * t / 2) ht.ne' b
    have e1 : b - b * t / 2 / t = b / 2 := by field_simp; ring
    have e2 : b - 0 / t = b := by simp
    rw [e1, e2, smul_eq_mul] at h
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le (by positivity)]
    have h2 : ∫ y in (0 : ℝ)..b * t / 2, F t y =
        t⁻¹ * ∫ y in (0 : ℝ)..b * t / 2, g (b - y / t) * J t (b - y / t) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext y; dsimp [F]; ring
    rw [h2, h]
    field_simp
  -- Uniform bound on the inner v-integral
  let domV : ℝ → ℝ := fun v => if v ≤ 1 then 2 * v ^ (-αmax) else v ^ (-α - 1)
  have hdomV_int : IntegrableOn domV (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -αmax)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
      refine IntegrableOn.congr_fun (h1.const_mul 2) (fun v hv => ?_) measurableSet_Ioc
      simp [domV, hv.2]
    · have h2 := integrableOn_Ioi_rpow_of_lt (a := -α - 1) (c := 1) (by linarith) one_pos
      refine IntegrableOn.congr_fun h2 (fun v hv => ?_) measurableSet_Ioi
      simp [domV, not_le.2 hv]
  have hV_bound : ∀ t y : ℝ, 0 < t → 0 < y → y ≤ b * t / 2 →
      a₀ / (a₀ - d₀) * ε t ≤ 1 / 2 →
      ∫ v in (κ (b - y / t) * ε t)..(κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t)),
        v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) / (1 - κ (b - y / t) * ε t + v) ≤
      ∫ v in Ioi (0 : ℝ), domV v :=
    fun t y ht hy hyb hεhalf => laplace_inner_v_bound hd₀ hda hb hθ ht hy hyb hεhalf
  -- Pointwise limit of the inner v-integral for fixed y > 0
  have hV_lim : ∀ y : ℝ, 0 < y →
      Tendsto (fun t : ℝ =>
          ∫ v in (κ (b - y / t) * ε t)..(κ (b - y / t) * ε t * exp ((a₀ - d₀ + (b - y / t)) * t)),
            v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) / (1 - κ (b - y / t) * ε t + v))
        atTop (𝓝 (Gamma α * Gamma (1 - α))) :=
    fun y hy => laplace_inner_v_tendsto hd₀ hda hb hθ hy
  -- Now apply DCT to the outer y-integral ∫_{Ioi 0} (Iic (b * t / 2)).indicator (F t) y
  let Cdom : ℝ := G * (a₀ / (a₀ - d₀)) * max 1 θ / (a₀ - d₀) * ∫ v in Ioi (0 : ℝ), domV v
  have hB : Tendsto (fun t => ∫ y in Ioi (0 : ℝ), (Iic (b * t / 2)).indicator (F t) y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), g b * (exp (-(α * y)) * (κ b * θ) ^ α /
        (κ b * (a₀ - d₀ + b)) * (Gamma α * Gamma (1 - α))))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => Cdom * exp (-(α / 2 * y)))
      ?_ ?_ (((integrableOn_Ioi_zero_comp_mul_left (half_pos hα0)
        (integrableOn_exp_neg_Ioi 0)).const_mul Cdom)) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hJm : Measurable (fun y => J t (b - y / t)) := by
        refine StronglyMeasurable.measurable ?_
        have hJeq : (fun y => J t (b - y / t)) = fun y => ∫ s in Ioc (0 : ℝ) t,
            exp ((a₀ - d₀) * (t - s)) *
              (ε t * exp ((a₀ - d₀ + (b - y / t)) * s) /
                (1 + κ (b - y / t) * ε t * (exp ((a₀ - d₀ + (b - y / t)) * s) - 1))) := by
          funext y; dsimp only [J]; rw [intervalIntegral.integral_of_le ht.le]
        rw [hJeq]
        refine StronglyMeasurable.integral_prod_right ?_
        exact (Measurable.mul (by fun_prop) (Measurable.div (by fun_prop) (by
          fun_prop))).stronglyMeasurable
      exact ((hgm.comp (by fun_prop)).mul (measurable_const.mul hJm)).indicator
        measurableSet_Iic |>.aestronglyMeasurable
    · have hlog_lim : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        hlog_lim.eventually (Iio_mem_nhds (half_pos hl₀)),
        hε_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < (a₀ - d₀) / (2 * a₀) by positivity))]
        with t ht hlogt hεt
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hε0 : 0 < ε t :=
        sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht0))))
      have hεhalf : a₀ / (a₀ - d₀) * ε t ≤ 1 / 2 := by
        have h2 := mul_lt_mul_of_pos_left hεt (div_pos ha₀ hl₀)
        have h3 : a₀ / (a₀ - d₀) * ((a₀ - d₀) / (2 * a₀)) = 1 / 2 := by field_simp
        linarith
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      by_cases hyc : y ∈ Iic (b * t / 2)
      · rw [indicator_of_mem hyc]
        have hyb : y ≤ b * t / 2 := hyc
        set x := b - y / t
        have hx1 : b / 2 ≤ x := by
          have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
        have hx2 : x ≤ b := by have : 0 ≤ y / t := div_nonneg hy0.le ht0.le; linarith
        have hlx : 0 < a₀ - d₀ + x := by linarith
        have hκ1 : 1 ≤ κ x := (one_le_div hlx).2 (by linarith)
        have hκle : κ x ≤ a₀ / (a₀ - d₀) := by
          dsimp [κ]; rw [div_le_div_iff₀ hlx hl₀]; nlinarith [hd₀, hx1, hb]
        set αx := (a₀ - d₀) / (a₀ - d₀ + x)
        have hαx0 : 0 < αx := div_pos hl₀ hlx
        have hαx1 : αx ≤ 1 := (div_le_one hlx).2 (by linarith)
        have hJeq := hJ_sub t x ht0 hx1 hx2
        have hVbd := hV_bound t y ht0 hy0 hyb hεhalf
        have hVnn : 0 ≤ ∫ v in (κ x * ε t)..(κ x * ε t * exp ((a₀ - d₀ + x) * t)),
            v ^ (-αx) / (1 - κ x * ε t + v) := by
          have hcpos : 0 < κ x * ε t := mul_pos (by linarith) hε0
          have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * t) := one_le_exp (mul_nonneg hlx.le ht0.le)
          rw [intervalIntegral.integral_of_le (le_mul_of_one_le_right hcpos.le hE1)]
          refine setIntegral_nonneg measurableSet_Ioc fun v hv => ?_
          have hv0 : 0 < v := hcpos.trans hv.1
          have hchalf : κ x * ε t ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hκle hε0.le).trans hεhalf
          exact div_nonneg (rpow_nonneg hv0.le _) (by linarith)
        have hdomV_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), domV v :=
          setIntegral_nonneg measurableSet_Ioi fun v hv => by
            dsimp [domV]
            split_ifs
            · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hv.le _)
            · exact Real.rpow_nonneg hv.le _
        obtain ⟨gx0, gxG⟩ := hg x ⟨by linarith, hx2⟩
        have hFnn : 0 ≤ F t y := by
          dsimp [F]
          rw [hJeq]
          have hκpos : 0 < κ x := div_pos (by linarith) hlx
          exact mul_nonneg gx0 (mul_nonneg (inv_nonneg.2 ht0.le)
            (mul_nonneg (div_nonneg (mul_nonneg (exp_pos _).le
              (Real.rpow_nonneg (mul_nonneg hκpos.le hε0.le) _))
              (mul_nonneg hκpos.le hlx.le)) hVnn))
        rw [Real.norm_of_nonneg hFnn]
        have hscale_eq := scale_rpow_eq_exp hda hb ht0 (by linarith : y ≤ b * t)
        have hε_le : ε t / firstScale a₀ d₀ b t ≤ θ := by
          rw [div_le_iff₀ (firstScale_pos ht0)]
          dsimp [ε]; linarith [add_one_le_exp (-(θ * firstScale a₀ d₀ b t))]
        have hrat_pow : (ε t / firstScale a₀ d₀ b t) ^ αx ≤ max 1 θ := by
          have h1 : (ε t / firstScale a₀ d₀ b t) ^ αx ≤ (max 1 θ) ^ αx :=
            Real.rpow_le_rpow (div_nonneg hε0.le (firstScale_pos ht0).le)
              (hε_le.trans (le_max_right 1 θ)) hαx0.le
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 θ) hαx1 |>.trans_eq
            (Real.rpow_one _))
        have hκpow : (κ x) ^ αx / κ x ≤ a₀ / (a₀ - d₀) := by
          have h1 : (κ x) ^ αx ≤ κ x :=
            (Real.rpow_le_rpow_of_exponent_le hκ1 hαx1).trans_eq (Real.rpow_one _)
          have h2 : (κ x) ^ αx / κ x ≤ 1 := (div_le_one (by linarith)).2 h1
          exact h2.trans ((one_le_div hl₀).2 (by linarith))
        have hexp_bd : exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) * y)) ≤
            exp (-(α / 2 * y)) := by
          apply exp_le_exp.2
          have h1 : (a₀ - d₀) / 2 ≤ (a₀ - d₀) - Real.log t / t := by linarith
          have h2 : α / 2 ≤ ((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) := by
            calc α / 2 = ((a₀ - d₀) / 2) / (a₀ - d₀ + b) := by dsimp [α]; ring
              _ ≤ ((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + b) :=
                  div_le_div_of_nonneg_right h1 hlb.le
              _ ≤ ((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) :=
                  div_le_div_of_nonneg_left (by linarith) hlx (by linarith)
          nlinarith
        have hsplit_pref : t⁻¹ * (exp ((a₀ - d₀) * t) * (κ x * ε t) ^ αx / (κ x * (a₀ - d₀ + x))) =
            ((κ x) ^ αx / κ x) * (ε t / firstScale a₀ d₀ b t) ^ αx / (a₀ - d₀ + x) *
              (t⁻¹ * exp ((a₀ - d₀) * t) * (firstScale a₀ d₀ b t) ^ αx) := by
          rw [Real.mul_rpow (by linarith) hε0.le,
            Real.div_rpow hε0.le (firstScale_pos ht0).le]
          have hS : (firstScale a₀ d₀ b t) ^ αx ≠ 0 :=
            (Real.rpow_pos_of_pos (firstScale_pos ht0) _).ne'
          field_simp
        dsimp only [F]
        rw [hJeq, ← mul_assoc (t⁻¹), hsplit_pref, hscale_eq]
        have hpref_bd : ((κ x) ^ αx / κ x) * (ε t / firstScale a₀ d₀ b t) ^ αx / (a₀ - d₀ + x) ≤
            (a₀ / (a₀ - d₀)) * max 1 θ / (a₀ - d₀) := by
          have hnum : ((κ x) ^ αx / κ x) * (ε t / firstScale a₀ d₀ b t) ^ αx ≤
              (a₀ / (a₀ - d₀)) * max 1 θ :=
            mul_le_mul hκpow hrat_pow (Real.rpow_nonneg (div_nonneg hε0.le (firstScale_pos ht0).le)
              _)
              (div_nonneg ha₀.le hl₀.le)
          calc ((κ x) ^ αx / κ x) * (ε t / firstScale a₀ d₀ b t) ^ αx / (a₀ - d₀ + x)
              ≤ ((a₀ / (a₀ - d₀)) * max 1 θ) / (a₀ - d₀ + x) :=
                div_le_div_of_nonneg_right hnum hlx.le
            _ ≤ ((a₀ / (a₀ - d₀)) * max 1 θ) / (a₀ - d₀) :=
                div_le_div_of_nonneg_left (by positivity) hl₀ (by linarith)
        have hpref_nn : 0 ≤
          ((κ x) ^ αx / κ x) * (ε t / firstScale a₀ d₀ b t) ^ αx / (a₀ - d₀ + x) :=
          div_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
            (Real.rpow_nonneg (div_nonneg hε0.le (firstScale_pos ht0).le) _)) hlx.le
        calc g x * (((κ x) ^ αx / κ x) * (ε t / firstScale a₀ d₀ b t) ^ αx / (a₀ - d₀ + x) *
                exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) * y)) *
                ∫ v in (κ x * ε t)..(κ x * ε t * exp ((a₀ - d₀ + x) * t)),
                  v ^ (-αx) / (1 - κ x * ε t + v))
            ≤ G * ((a₀ / (a₀ - d₀)) * max 1 θ / (a₀ - d₀) * exp (-(α / 2 * y)) *
                ∫ v in Ioi (0 : ℝ), domV v) := by
              refine mul_le_mul gxG ?_ (mul_nonneg (mul_nonneg hpref_nn (exp_pos _).le) hVnn) hG
              refine mul_le_mul (mul_le_mul hpref_bd hexp_bd (exp_pos _).le (by positivity))
                hVbd hVnn (by positivity)
          _ = Cdom * exp (-(α / 2 * y)) := by dsimp [Cdom]; ring
      · rw [indicator_of_notMem hyc, norm_zero]
        have hdomV_nn : 0 ≤ ∫ v in Ioi (0 : ℝ), domV v :=
          setIntegral_nonneg measurableSet_Ioi fun v hv => by
            dsimp [domV]
            split_ifs
            · exact mul_nonneg (by norm_num) (Real.rpow_nonneg hv.le _)
            · exact Real.rpow_nonneg hv.le _
        have hCdom_nn : 0 ≤ Cdom := mul_nonneg (by positivity) hdomV_nn
        exact mul_nonneg hCdom_nn (exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      have hev : ∀ᶠ t in atTop,
          (Iic (b * t / 2)).indicator (F t) y =
            g (b - y / t) *
              (exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y)) *
                (κ (b - y / t) * (ε t / firstScale a₀ d₀ b t)) ^
                  ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))) /
                (κ (b - y / t) * (a₀ - d₀ + (b - y / t))) *
                ∫ v in (κ (b - y / t) * ε t)..(κ (b - y / t) * ε t *
                    exp ((a₀ - d₀ + (b - y / t)) * t)),
                  v ^ (-((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) /
                    (1 - κ (b - y / t) * ε t + v)) := by
        filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
        have hyb : y ≤ b * t / 2 := by
          have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
        have hx1 : b / 2 ≤ b - y / t := by
          have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
        have hx2 : b - y / t ≤ b := by have : 0 ≤ y / t := div_nonneg hy0.le ht0.le; linarith
        rw [indicator_of_mem (Set.mem_Iic.2 hyb)]
        dsimp only [F]
        rw [hJ_sub t (b - y / t) ht0 hx1 hx2]
        congr 1
        have hscale := scale_rpow_eq_exp hda hb ht0 (by linarith : y ≤ b * t)
        have hε0 : 0 < ε t :=
          sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht0))))
        have hκpos : 0 < κ (b - y / t) := div_pos (by linarith) (by linarith)
        have hSpos : 0 < firstScale a₀ d₀ b t := firstScale_pos ht0
        set αx := (a₀ - d₀) / (a₀ - d₀ + (b - y / t))
        have hpow_eq : (κ (b - y / t) * (ε t / firstScale a₀ d₀ b t)) ^ αx *
            (firstScale a₀ d₀ b t) ^ αx = (κ (b - y / t) * ε t) ^ αx := by
          rw [← Real.mul_rpow (by positivity) hSpos.le]
          congr 1; field_simp
        rw [← hscale, ← mul_assoc]
        congr 1
        rw [← hpow_eq]
        ring
      refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have hx : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
      have hx_le : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝[≤] b) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hx, (eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
          Set.mem_Iic.2 (by have := div_nonneg hy0.le ht.le; linarith)⟩
      have hg_lim : Tendsto (fun t : ℝ => g (b - y / t)) atTop (𝓝 (g b)) := hgc.tendsto.comp hx_le
      have hlog_lim : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hexp_lim : Tendsto (fun t : ℝ =>
          exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y)))
          atTop (𝓝 (exp (-(α * y)))) := by
        have harg : Tendsto (fun t : ℝ =>
            -(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y))
            atTop (𝓝 (-(α * y))) := by
          have h1 := ((tendsto_const_nhds (x := a₀ - d₀)).sub hlog_lim).div
            ((tendsto_const_nhds (x := a₀ - d₀)).add hx) hlb.ne'
          simpa [α] using (h1.mul_const y).neg
        exact (Real.continuous_exp.tendsto _).comp harg
      have hκ_lim : Tendsto (fun t : ℝ => κ (b - y / t)) atTop (𝓝 (κ b)) :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add continuousAt_id) hlb.ne').tendsto.comp hx
      have hα_lim : Tendsto (fun t : ℝ => (a₀ - d₀) / (a₀ - d₀ + (b - y / t))) atTop (𝓝 α) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hx) hlb.ne'
      have hpow_lim : Tendsto (fun t : ℝ =>
          (κ (b - y / t) * (ε t / firstScale a₀ d₀ b t)) ^
            ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)))) atTop (𝓝 ((κ b * θ) ^ α)) :=
        (hκ_lim.mul hε_ratio).rpow hα_lim (Or.inl (mul_pos (div_pos (by linarith) hlb) hθ).ne')
      have hden_lim : Tendsto (fun t : ℝ => κ (b - y / t) * (a₀ - d₀ + (b - y / t)))
          atTop (𝓝 (κ b * (a₀ - d₀ + b))) := hκ_lim.mul (tendsto_const_nhds.add hx)
      have hκb_pos : 0 < κ b * (a₀ - d₀ + b) := mul_pos (div_pos (by linarith) hlb) hlb
      exact hg_lim.mul (((hexp_lim.mul hpow_lim).div hden_lim hκb_pos.ne').mul (hV_lim y hy0))
  -- Evaluate the limit integral and combine Part A + Part B
  have hBval : ∫ y in Ioi (0 : ℝ), g b * (exp (-(α * y)) * (κ b * θ) ^ α /
      (κ b * (a₀ - d₀ + b)) * (Gamma α * Gamma (1 - α))) =
      θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b := by
    have hfactor : (fun y : ℝ => g b * (exp (-(α * y)) * (κ b * θ) ^ α /
        (κ b * (a₀ - d₀ + b)) * (Gamma α * Gamma (1 - α)))) =
        fun y : ℝ => (g b * (κ b * θ) ^ α / (κ b * (a₀ - d₀ + b)) *
          (Gamma α * Gamma (1 - α))) * exp (-(α * y)) := by
      funext y; ring
    rw [hfactor, integral_const_mul, integral_exp_neg_mul_Ioi_zero hα0]
    have hκb : 0 < κ b := div_pos (by linarith) hlb
    rw [Real.mul_rpow hκb.le hθ.le]
    have hκpow : (κ b) ^ α / κ b = ((a₀ + b) / (a₀ - d₀ + b)) ^ (-b / (a₀ - d₀ + b)) := by
      have h1 : (κ b) ^ α / κ b = (κ b) ^ (α - 1) := by
        rw [Real.rpow_sub hκb, Real.rpow_one]
      rw [h1]
      congr 1
      dsimp [α]; field_simp; ring
    have hαinv : α⁻¹ / (a₀ - d₀ + b) = 1 / (a₀ - d₀) := by dsimp [α]; field_simp
    dsimp [firstConst]
    calc g b * ((κ b) ^ α * θ ^ α) / (κ b * (a₀ - d₀ + b)) * (Gamma α * Gamma (1 - α)) * α⁻¹
        = θ ^ α * (g b * (α⁻¹ / (a₀ - d₀ + b)) * ((κ b) ^ α / κ b) * Gamma α * Gamma (1 - α)) := by
          have hκb' : κ b ≠ 0 := hκb.ne'
          have hlb' : a₀ - d₀ + b ≠ 0 := hlb.ne'
          field_simp
      _ = θ ^ α * (g b / (a₀ - d₀) * ((a₀ + b) / (a₀ - d₀ + b)) ^ (-b / (a₀ - d₀ + b)) *
            Gamma α * Gamma (1 - α)) := by rw [hαinv, hκpow]; ring
  rw [hBval] at hB
  have hB' : Tendsto (fun t => ∫ x in b / 2..b, g x * J t x) atTop
      (𝓝 (θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b)) :=
    hB.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hBeq t ht).symm)
  have hAB : Tendsto (fun t => ∫ x in (0 : ℝ)..b, g x * J t x) atTop
      (𝓝 (θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b)) := by
    have hsum := hPartA.add hB'
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hint_J : IntervalIntegrable (fun x => g x * J t x) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
      have hε0 : 0 < ε t :=
        sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hθ (firstScale_pos ht))))
      have hJm : Measurable (fun x => J t x) := by
        have hJeq : (fun x => J t x) = fun x => ∫ s in Ioc (0 : ℝ) t,
            exp ((a₀ - d₀) * (t - s)) *
              (ε t * exp ((a₀ - d₀ + x) * s) /
                (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1))) := by
          funext x; dsimp only [J]; rw [intervalIntegral.integral_of_le ht.le]
        rw [hJeq]
        exact (StronglyMeasurable.integral_prod_right
          ((Measurable.mul (by fun_prop) (Measurable.div (by fun_prop) (by
            fun_prop))).stronglyMeasurable)).measurable
      refine (integrableOn_const (C := G * (t * (ε t * exp ((a₀ - d₀ + b) * t))))
        (hs := measure_Ioc_lt_top.ne)).mono' (hgm.mul hJm).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hJnn : 0 ≤ J t x := by
        dsimp only [J]
        rw [intervalIntegral.integral_of_le ht.le]
        refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
        have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) :=
          one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1.le)
        have hκ0 : 0 ≤ κ x := div_nonneg (by linarith [hx.1]) (by linarith [hx.1])
        have hden : 0 < 1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1) := by
          have := mul_nonneg (mul_nonneg hκ0 hε0.le) (sub_nonneg.2 hE1); linarith
        exact mul_nonneg (exp_pos _).le (div_nonneg (by positivity) hden.le)
      have hJle : J t x ≤ t * (ε t * exp ((a₀ - d₀ + b) * t)) := by
        have h1 : J t x ≤ ∫ _s in (0 : ℝ)..t, ε t * exp ((a₀ - d₀ + b) * t) := by
          refine intervalIntegral.integral_mono_on ht.le ?_ intervalIntegrable_const fun s hs => ?_
          · refine ContinuousOn.intervalIntegrable ?_
            refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
            intro s' hs'; rw [uIcc_of_le ht.le] at hs'
            have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s') :=
              one_le_exp (mul_nonneg (by linarith [hx.1]) hs'.1)
            have hκ0 : 0 ≤ κ x := div_nonneg (by linarith [hx.1]) (by linarith [hx.1])
            have := mul_nonneg (mul_nonneg hκ0 hε0.le) (sub_nonneg.2 hE1); linarith
          · have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) :=
            one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1)
            have hκ0 : 0 ≤ κ x := div_nonneg (by linarith [hx.1]) (by linarith [hx.1])
            have hden1 : 1 ≤ 1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1) := by
              have := mul_nonneg (mul_nonneg hκ0 hε0.le) (sub_nonneg.2 hE1); linarith
            have hdiv : ε t * exp ((a₀ - d₀ + x) * s) /
                (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1)) ≤
                ε t * exp ((a₀ - d₀ + x) * s) := div_le_self (by positivity) hden1
            calc exp ((a₀ - d₀) * (t - s)) *
                    (ε t * exp ((a₀ - d₀ + x) * s) /
                      (1 + κ x * ε t * (exp ((a₀ - d₀ + x) * s) - 1)))
                ≤ exp ((a₀ - d₀) * (t - s)) * (ε t * exp ((a₀ - d₀ + x) * s)) :=
                  mul_le_mul_of_nonneg_left hdiv (exp_pos _).le
              _ = ε t * exp ((a₀ - d₀) * t + x * s) := by
                  rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]; congr 2; ring
              _ ≤ ε t * exp ((a₀ - d₀ + b) * t) :=
                  mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hs.1, hs.2, hx.1,
                    hx.2])) hε0.le
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        exact h1
      rw [Real.norm_of_nonneg (mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 hJnn)]
      exact mul_le_mul (hg x ⟨hx.1.le, hx.2⟩).2 hJle hJnn hG
    have hsub1 : uIcc 0 (b / 2) ⊆ uIcc 0 b :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith))
    have hsub2 : uIcc (b / 2) b ⊆ uIcc 0 b :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith)) Set.right_mem_uIcc
    exact intervalIntegral.integral_add_adjacent_intervals (hint_J.mono_set hsub1)
      (hint_J.mono_set hsub2)
  have hfinal := hAB.const_mul (u₁ * V₀)
  refine (hfinal.congr' ?_).trans_eq (by ring)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (integral_one_sub_exp_firstClusterIntensity hV₀ hd₀ hda hu₁ hb ht.le
    (mul_nonneg hθ.le (firstScale_pos ht).le) hgm hg).symm

/-! ### Section 4: Cluster tail intensity asymptotics (Theorem 3 Part 1) -/

private lemma poisson_partA_tendsto_zero {a₀ d₀ b G z : ℝ} {g : ℝ → ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hz : 0 < z)
    (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G) :
    Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..b / 2, g x * ∫ s in (0 : ℝ)..t,
        exp ((a₀ - d₀) * (t - s)) *
          ((1 - extinctionProb (a₀ + x) d₀ s) *
            geomRatio (a₀ + x) d₀ s ^ ⌊z / firstScale a₀ d₀ b t⌋₊)) atTop (𝓝 0) := by
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  have hbound_lim : Tendsto (fun t : ℝ => G * (b / 2) *
      (z⁻¹ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (2 + b / (a₀ - d₀)) * exp (-u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + b / (a₀ - d₀)) 1 one_pos
    have h2 := h1.comp (tendsto_id.const_mul_atTop (half_pos hb))
    have h3 := (h2.div_const ((b / 2) ^ (2 + b / (a₀ - d₀)))).const_mul (G * (b / 2) * z⁻¹)
    simp only [zero_div, mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply, id]
    rw [Real.mul_rpow (half_pos hb).le ht.le]
    have hne : (b / 2) ^ (2 + b / (a₀ - d₀)) ≠ 0 := (Real.rpow_pos_of_pos (half_pos hb) _).ne'
    field_simp
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_firstScale_zero hda hb).eventually (Iio_mem_nhds hz)] with t ht hSz
  have hSpos : 0 < firstScale a₀ d₀ b t := firstScale_pos ht
  set k : ℕ := ⌊z / firstScale a₀ d₀ b t⌋₊
  have hk_ge : z / firstScale a₀ d₀ b t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := b / 2)
    (f := fun x => g x * ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
      ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k))
    (C := G * (z⁻¹ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)))) fun x hx => by
    rw [uIoc_of_le (half_pos hb).le] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hxb : x ≤ b / 2 := hx.2
    have hax : 0 ≤ a₀ + x := by linarith
    have hne : a₀ + x ≠ d₀ := by linarith
    have hJnn : 0 ≤ ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
        ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k) := by
      rw [intervalIntegral.integral_of_le ht.le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
      have hsurv := (one_sub_extinctionProb_pos hax hd₀ hs.1.le).le
      have hβ0 : 0 ≤ geomRatio (a₀ + x) d₀ s := by
        unfold geomRatio; rw [ite_eq_right hne]
        have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) := one_le_exp (mul_nonneg (by linarith) hs.1.le)
        have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by nlinarith [hx.1, hda, hE1]
        exact div_nonneg (mul_nonneg hax (by linarith)) hden.le
      exact mul_nonneg (exp_pos _).le (mul_nonneg hsurv (pow_nonneg hβ0 _))
    have hJle : ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
        ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k) ≤
        z⁻¹ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)) := by
      -- Markov bound: (1 - α) * β^k ≤ ((k + 1) : ℝ)⁻¹ * E[X_s] = (k + 1)⁻¹ * exp((a₀ - d₀ + x) * s)
      have hmarkov : ∀ s ∈ Icc (0 : ℝ) t,
          (1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k ≤
            (firstScale a₀ d₀ b t / z) * exp ((a₀ - d₀ + x) * s) := by
        intro s hs
        have hsurv := (one_sub_extinctionProb_pos hax hd₀ hs.1).le
        have hβ0 : 0 ≤ geomRatio (a₀ + x) d₀ s := by
          unfold geomRatio; rw [ite_eq_right hne]
          have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) := one_le_exp (mul_nonneg (by linarith) hs.1)
          have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by nlinarith [hx.1, hda, hE1]
          exact div_nonneg (mul_nonneg hax (by linarith)) hden.le
        have h1β : 0 < 1 - geomRatio (a₀ + x) d₀ s := by
          rw [one_sub_geomRatio_of_ne hax hs.1 hne]
          have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) := one_le_exp (mul_nonneg (by linarith) hs.1)
          have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by nlinarith [hx.1, hda, hE1]
          exact div_pos (by linarith) hden
        -- (k + 1) * (1 - β) * β^k ≤ 1 (since (1 - β) ∑_{j=0}^k β^j = 1 - β^(k+1) ≤ 1 and β^k ≤ β^j)
        have hgeom_le : ((k : ℝ) + 1) * (1 - geomRatio (a₀ + x) d₀ s) *
            geomRatio (a₀ + x) d₀ s ^ k ≤ 1 := by
          set β := geomRatio (a₀ + x) d₀ s
          have hβ1 : β ≤ 1 := by linarith
          have hsum_le : ((k : ℝ) + 1) * β ^ k ≤ ∑ j ∈ Finset.range (k + 1), β ^ j := by
            calc ((k : ℝ) + 1) * β ^ k = ∑ _j ∈ Finset.range (k + 1), β ^ k := by
                  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ ∑ j ∈ Finset.range (k + 1), β ^ j := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  exact pow_le_pow_of_le_one hβ0 hβ1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
          have hmul : (∑ j ∈ Finset.range (k + 1), β ^ j) * (1 - β) = 1 - β ^ (k + 1) := by
            have := geom_sum_mul β (k + 1)
            linarith
          have h1 : ((k : ℝ) + 1) * β ^ k * (1 - β) ≤ 1 - β ^ (k + 1) := by
            rw [← hmul]; exact mul_le_mul_of_nonneg_right hsum_le h1β.le
          have h2 : 0 ≤ β ^ (k + 1) := pow_nonneg hβ0 _
          nlinarith
        have hratio : (1 - extinctionProb (a₀ + x) d₀ s) / (1 - geomRatio (a₀ + x) d₀ s) =
            exp ((a₀ - d₀ + x) * s) := by
          rw [one_sub_extinctionProb_of_ne hax hs.1 hne, one_sub_geomRatio_of_ne hax hs.1 hne]
          have hden : (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ ≠ 0 := denom_ne_zero hax hs.1 hne
          have hlx' : a₀ + x - d₀ ≠ 0 := by linarith
          have : a₀ + x - d₀ = a₀ - d₀ + x := by ring
          rw [this] at hden hlx' ⊢
          have hden' : exp ((a₀ - d₀ + x) * s) * (a₀ + x) - d₀ ≠ 0 := by rwa [mul_comm]
          field_simp
        have hstep1 : ((k : ℝ) + 1) * ((1 - extinctionProb (a₀ + x) d₀ s) *
            geomRatio (a₀ + x) d₀ s ^ k) ≤ exp ((a₀ - d₀ + x) * s) := by
          have h1 : (1 - extinctionProb (a₀ + x) d₀ s) =
              (1 - geomRatio (a₀ + x) d₀ s) * exp ((a₀ - d₀ + x) * s) := by
            rw [← hratio, mul_div_cancel₀ _ h1β.ne']
          rw [h1]
          calc ((k : ℝ) + 1) * ((1 - geomRatio (a₀ + x) d₀ s) * exp ((a₀ - d₀ + x) * s) *
                  geomRatio (a₀ + x) d₀ s ^ k)
              = (((k : ℝ) + 1) * (1 - geomRatio (a₀ + x) d₀ s) *
                  geomRatio (a₀ + x) d₀ s ^ k) * exp ((a₀ - d₀ + x) * s) := by ring
            _ ≤ 1 * exp ((a₀ - d₀ + x) * s) :=
                mul_le_mul_of_nonneg_right hgeom_le (exp_pos _).le
            _ = exp ((a₀ - d₀ + x) * s) := one_mul _
        have hinv : ((k : ℝ) + 1)⁻¹ ≤ firstScale a₀ d₀ b t / z := by
          rw [inv_le_comm₀ (by positivity) (div_pos hSpos hz), inv_div]
          exact hk_ge.le
        calc (1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k
            ≤ ((k : ℝ) + 1)⁻¹ * exp ((a₀ - d₀ + x) * s) := by
              rwa [le_inv_mul_iff₀ (by positivity)]
          _ ≤ (firstScale a₀ d₀ b t / z) * exp ((a₀ - d₀ + x) * s) :=
              mul_le_mul_of_nonneg_right hinv (exp_pos _).le
      have hle1 : ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
          ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k) ≤
          ∫ _s in (0 : ℝ)..t, (firstScale a₀ d₀ b t / z) * exp ((a₀ - d₀ + b / 2) * t) := by
        refine intervalIntegral.integral_mono_on ht.le ?_ intervalIntegrable_const fun s hs => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          have hce : ContinuousOn (fun s => 1 - extinctionProb (a₀ + x) d₀ s) (uIcc 0 t) := by
            have heq : EqOn (fun s => 1 - extinctionProb (a₀ + x) d₀ s)
                (fun s => (a₀ + x - d₀) * exp ((a₀ + x - d₀) * s) /
                  ((a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀)) (uIcc 0 t) := by
              intro s hs; rw [uIcc_of_le ht.le] at hs
              exact one_sub_extinctionProb_of_ne hax hs.1 hne
            refine ContinuousOn.congr ?_ heq
            refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
            rw [uIcc_of_le ht.le] at hs
            exact denom_ne_zero hax hs.1 hne
          have hcg : ContinuousOn (fun s => geomRatio (a₀ + x) d₀ s) (uIcc 0 t) := by
            have heq : EqOn (fun s => geomRatio (a₀ + x) d₀ s)
                (fun s => (a₀ + x) * (exp ((a₀ + x - d₀) * s) - 1) /
                  ((a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀)) (uIcc 0 t) := by
              intro s _; simp [geomRatio, ite_eq_right hne]
            refine ContinuousOn.congr ?_ heq
            refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
            rw [uIcc_of_le ht.le] at hs
            exact denom_ne_zero hax hs.1 hne
          exact (by fun_prop : ContinuousOn (fun s => exp ((a₀ - d₀) * (t - s))) (uIcc 0 t)).mul
            (hce.mul (hcg.pow k))
        · calc exp ((a₀ - d₀) * (t - s)) *
                  ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k)
              ≤ exp ((a₀ - d₀) * (t - s)) *
                  ((firstScale a₀ d₀ b t / z) * exp ((a₀ - d₀ + x) * s)) :=
                mul_le_mul_of_nonneg_left (hmarkov s hs) (exp_pos _).le
            _ = (firstScale a₀ d₀ b t / z) * exp ((a₀ - d₀) * t + x * s) := by
                rw [← mul_assoc, mul_comm (exp _), mul_assoc, ← exp_add]; congr 2; ring
            _ ≤ (firstScale a₀ d₀ b t / z) * exp ((a₀ - d₀ + b / 2) * t) := by
                refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (div_nonneg hSpos.le hz.le)
                nlinarith [hs.1, hs.2, hx0, hxb]
      refine hle1.trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hpow : t * t ^ (1 + b / (a₀ - d₀)) = t ^ (2 + b / (a₀ - d₀)) := by
        rw [mul_comm, ← Real.rpow_add_one ht.ne']; congr 1; ring
      have hexp : exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + b / 2) * t) =
          exp (-(b / 2 * t)) := by rw [← exp_add]; congr 1; ring
      calc t * (firstScale a₀ d₀ b t / z * exp ((a₀ - d₀ + b / 2) * t))
          = z⁻¹ * (t * t ^ (1 + b / (a₀ - d₀))) *
              (exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + b / 2) * t)) := by
            dsimp [firstScale]; ring
        _ = z⁻¹ * t ^ (2 + b / (a₀ - d₀)) * exp (-(b / 2 * t)) := by rw [hpow, hexp]
    obtain ⟨gx0, gxG⟩ := hg x ⟨hx0, by linarith⟩
    rw [Real.norm_of_nonneg (mul_nonneg gx0 hJnn)]
    exact mul_le_mul gxG hJle hJnn hG
  refine hnorm.trans_eq ?_
  rw [sub_zero, abs_of_pos (half_pos hb)]
  ring

private lemma poisson_inner_sub {a₀ d₀ b z t x : ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hz : 0 < z) (ht : 0 < t)
    (hxb1 : b / 2 ≤ x) (_hxb2 : x ≤ b) :
    let S := firstScale a₀ d₀ b t
    let κ := (a₀ + x) / (a₀ - d₀ + x)
    let k := ⌊z / S⌋₊
    let E : ℝ → ℝ := fun w => z / (S * κ * w)
    ∫ s in (0 : ℝ)..t, exp ((a₀ - d₀) * (t - s)) *
        ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ k) =
      exp ((a₀ - d₀) * t) * (S * κ / z) ^ ((a₀ - d₀) / (a₀ - d₀ + x)) / (a₀ - d₀ + x) *
        ∫ w in (z / (S * κ * exp ((a₀ - d₀ + x) * t)))..(z / (S * κ)),
          w ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) *
            ((E w / (κ * E w - (κ - 1))) *
              (1 - 1 / (κ * E w - (κ - 1))) ^ k) := by
  intro S κ k E
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlx : 0 < a₀ - d₀ + x := by linarith
  have hax : 0 ≤ a₀ + x := by linarith
  have hne : a₀ + x ≠ d₀ := by linarith
  have hS : 0 < S := firstScale_pos ht
  have hκ : 0 < κ := div_pos (by linarith) hlx
  have hκ1 : 1 ≤ κ := (one_le_div hlx).2 (by linarith)
  set c := z / (S * κ)
  have hc : 0 < c := div_pos hz (mul_pos hS hκ)
  set αx := (a₀ - d₀) / (a₀ - d₀ + x)
  let f : ℝ → ℝ := fun s => c * exp (-((a₀ - d₀ + x) * s))
  have hf_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f (-(a₀ - d₀ + x) * f s) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -((a₀ - d₀ + x) * s)) (-(a₀ - d₀ + x)) s := by
      have h' := (hasDerivAt_id s).const_mul (-(a₀ - d₀ + x))
      convert h' using 1
      · funext y; simp only [id_eq]; ring
      · simp
    have h2 := h1.exp.const_mul c
    convert h2 using 1; dsimp [f]; ring
  have hf_cont : ContinuousOn (fun s => -(a₀ - d₀ + x) * f s) (uIcc 0 t) := by
    dsimp [f]; fun_prop
  let h : ℝ → ℝ := fun w => w ^ (αx - 1) *
    ((E w / (κ * E w - (κ - 1))) * (1 - 1 / (κ * E w - (κ - 1))) ^ k)
  have hg_cont : ContinuousOn h (f '' uIcc 0 t) := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := hw
    rw [uIcc_of_le ht.le] at hs
    have hfpos : 0 < f s := mul_pos hc (exp_pos _)
    have hEfs : E (f s) = exp ((a₀ - d₀ + x) * s) := by
      dsimp [E, f, c]
      rw [Real.exp_neg]
      have hS' : S ≠ 0 := hS.ne'; have hκ' : κ ≠ 0 := hκ.ne'
      have hz' : z ≠ 0 := hz.ne'; have he' : exp ((a₀ - d₀ + x) * s) ≠ 0 := (exp_pos _).ne'
      field_simp
    have hE1 : 1 ≤ E (f s) := hEfs ▸ one_le_exp (mul_nonneg hlx.le hs.1)
    have hden : 0 < κ * E (f s) - (κ - 1) := by nlinarith
    have hEc : ContinuousAt E (f s) :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos (mul_pos hS hκ)
        hfpos).ne'
    have hden_c : ContinuousAt (fun w => κ * E w - (κ - 1)) (f s) :=
      (continuousAt_const.mul hEc).sub continuousAt_const
    exact ((Real.continuousAt_rpow_const (f s) (αx - 1) (Or.inl hfpos.ne')).mul
      ((hEc.div hden_c hden.ne').mul
        ((continuousAt_const.sub (continuousAt_const.div hden_c hden.ne')).pow
          k))).continuousWithinAt
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf_cont hg_cont
  have hf0 : f 0 = c := by simp [f]
  have hft : f t = z / (S * κ * exp ((a₀ - d₀ + x) * t)) := by
    dsimp [f, c]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
  rw [hf0, hft, intervalIntegral.integral_symm (z / (S * κ * exp ((a₀ - d₀ + x) * t))) c] at hcomp
  have hneg : ∫ w in (z / (S * κ * exp ((a₀ - d₀ + x) * t)))..c, h w =
      ∫ s in (0 : ℝ)..t, h (f s) * ((a₀ - d₀ + x) * f s) := by
    rw [← neg_neg (∫ w in _..c, h w), ← hcomp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Function.comp_apply]; ring
  rw [hneg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.le] at hs
  have hEfs : E (f s) = exp ((a₀ - d₀ + x) * s) := by
    dsimp [E, f, c]
    rw [Real.exp_neg]
    have hS' : S ≠ 0 := hS.ne'; have hκ' : κ ≠ 0 := hκ.ne'
    have hz' : z ≠ 0 := hz.ne'; have he' : exp ((a₀ - d₀ + x) * s) ≠ 0 := (exp_pos _).ne'
    field_simp
  have hsurv : 1 - extinctionProb (a₀ + x) d₀ s = E (f s) / (κ * E (f s) - (κ - 1)) := by
    rw [one_sub_extinctionProb_of_ne hax hs.1 hne, hEfs]
    have hsub_eq : a₀ + x - d₀ = a₀ - d₀ + x := by ring
    rw [hsub_eq]
    have hden1 : (a₀ + x) * exp ((a₀ - d₀ + x) * s) - d₀ ≠ 0 := by
      have := denom_ne_zero hax hs.1 hne; rwa [hsub_eq] at this
    have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) := one_le_exp (mul_nonneg hlx.le hs.1)
    have hden2 : κ * exp ((a₀ - d₀ + x) * s) - (κ - 1) ≠ 0 := by nlinarith
    have hlx' : a₀ - d₀ + x ≠ 0 := hlx.ne'
    dsimp [κ]; field_simp; ring
  have hβ : geomRatio (a₀ + x) d₀ s = 1 - 1 / (κ * E (f s) - (κ - 1)) := by
    have h1 := one_sub_geomRatio_of_ne hax hs.1 hne
    have hsub_eq : a₀ + x - d₀ = a₀ - d₀ + x := by ring
    rw [hsub_eq] at h1
    have h2 : 1 - geomRatio (a₀ + x) d₀ s = 1 / (κ * E (f s) - (κ - 1)) := by
      rw [h1, hEfs]
      have hden1 : (a₀ + x) * exp ((a₀ - d₀ + x) * s) - d₀ ≠ 0 := by
        have := denom_ne_zero hax hs.1 hne; rwa [hsub_eq] at this
      have hE1 : 1 ≤ exp ((a₀ - d₀ + x) * s) := one_le_exp (mul_nonneg hlx.le hs.1)
      have hden2 : κ * exp ((a₀ - d₀ + x) * s) - (κ - 1) ≠ 0 := by nlinarith
      have hlx' : a₀ - d₀ + x ≠ 0 := hlx.ne'
      dsimp only [κ] at hden2 ⊢
      have hden3 : (a₀ + x) * exp ((a₀ - d₀ + x) * s) - (a₀ + x - (a₀ - d₀ + x)) ≠ 0 := by
        have h1' : ((a₀ + x) / (a₀ - d₀ + x) * exp ((a₀ - d₀ + x) * s) -
            ((a₀ + x) / (a₀ - d₀ + x) - 1)) * (a₀ - d₀ + x) =
            (a₀ + x) * exp ((a₀ - d₀ + x) * s) - (a₀ + x - (a₀ - d₀ + x)) := by field_simp
        rw [← h1']; exact mul_ne_zero hden2 hlx'
      field_simp; ring
    linarith
  have hfpos : 0 < f s := mul_pos hc (exp_pos _)
  have hpow : (f s) ^ (αx - 1) * f s = c ^ αx * exp (-((a₀ - d₀) * s)) := by
    rw [← Real.rpow_add_one hfpos.ne', sub_add_cancel]
    dsimp [f]
    rw [Real.mul_rpow hc.le (exp_pos _).le, ← Real.exp_mul]
    congr 2; dsimp [αx]; field_simp
  have hcpow : (S * κ / z) ^ αx * c ^ αx = 1 := by
    rw [← Real.mul_rpow (by positivity) hc.le]
    have : S * κ / z * c = 1 := by dsimp [c]; field_simp
    rw [this, Real.one_rpow]
  have hexp_split : exp ((a₀ - d₀) * (t - s)) =
      exp ((a₀ - d₀) * t) * exp (-((a₀ - d₀) * s)) := by
    rw [← exp_add]; congr 1; ring
  rw [hsurv, hβ, hexp_split]
  dsimp only [h]
  have hlx' : a₀ - d₀ + x ≠ 0 := hlx.ne'
  calc exp ((a₀ - d₀) * t) * exp (-((a₀ - d₀) * s)) *
          (E (f s) / (κ * E (f s) - (κ - 1)) * (1 - 1 / (κ * E (f s) - (κ - 1))) ^ k)
      = exp ((a₀ - d₀) * t) * ((S * κ / z) ^ αx * c ^ αx) * exp (-((a₀ - d₀) * s)) *
          (E (f s) / (κ * E (f s) - (κ - 1)) * (1 - 1 / (κ * E (f s) - (κ - 1))) ^ k) := by
        rw [hcpow, mul_one]
    _ = exp ((a₀ - d₀) * t) * (S * κ / z) ^ αx / (a₀ - d₀ + x) *
          ((a₀ - d₀ + x) * (c ^ αx * exp (-((a₀ - d₀) * s))) *
            (E (f s) / (κ * E (f s) - (κ - 1)) * (1 - 1 / (κ * E (f s) - (κ - 1))) ^ k)) := by
        field_simp
    _ = exp ((a₀ - d₀) * t) * (S * κ / z) ^ αx / (a₀ - d₀ + x) *
          ((f s) ^ (αx - 1) * (E (f s) / (κ * E (f s) - (κ - 1)) *
              (1 - 1 / (κ * E (f s) - (κ - 1))) ^ k) * ((a₀ - d₀ + x) * f s)) := by
        rw [← hpow]; ring

private lemma poisson_inner_w_tendsto {a₀ d₀ b z y : ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hz : 0 < z) (hy : 0 < y) :
    let α := (a₀ - d₀) / (a₀ - d₀ + b)
    let S : ℝ → ℝ := fun t => firstScale a₀ d₀ b t
    let κ : ℝ → ℝ := fun x => (a₀ + x) / (a₀ - d₀ + x)
    let E : ℝ → ℝ → ℝ := fun t w => z / (S t * κ (b - y / t) * w)
    Tendsto (fun t : ℝ =>
        ∫ w in (z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))..
            (z / (S t * κ (b - y / t))),
          w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1) *
            ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
              (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊))
      atTop (𝓝 ((κ b)⁻¹ * Gamma α)) := by
  intro α S κ E
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hα1 : α < 1 := (div_lt_one hlb).2 (by linarith)
  have hκb_pos : 0 < κ b := div_pos (by linarith) hlb
  have hx_lim : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
  have hκ_lim : Tendsto (fun t : ℝ => κ (b - y / t)) atTop (𝓝 (κ b)) :=
    ((continuousAt_const.add continuousAt_id).div
      (continuousAt_const.add continuousAt_id) hlb.ne').tendsto.comp hx_lim
  have hS_lim : Tendsto S atTop (𝓝 0) := tendsto_firstScale_zero hda hb
  have hS_pos_ev : ∀ᶠ t in atTop, 0 < S t :=
    (eventually_gt_atTop (0 : ℝ)).mono fun t ht => firstScale_pos ht
  have hhigh : Tendsto (fun t => z / (S t * κ (b - y / t))) atTop atTop := by
    have hprod0 : Tendsto (fun t => S t * κ (b - y / t)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa using hS_lim.mul hκ_lim, ?_⟩
      filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
      have hyb : y ≤ b * t / 2 := by
        have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
      have hx1 : b / 2 ≤ b - y / t := by
        have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
      exact mul_pos (firstScale_pos ht0) (div_pos (by linarith) (by linarith))
    exact (tendsto_inv_nhdsGT_zero.comp hprod0).const_mul_atTop hz |>.congr fun t => by
      simp [div_eq_mul_inv]
  have hlow : Tendsto (fun t => z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))
      atTop (𝓝 0) := by
    have hden_top : Tendsto (fun t => S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t))
        atTop atTop := by
      have hpow : Tendsto (fun t : ℝ => t ^ (1 + b / (a₀ - d₀))) atTop atTop :=
        tendsto_rpow_atTop (by positivity)
      have hprod := Filter.Tendsto.pos_mul_atTop (mul_pos hκb_pos (exp_pos (-y)))
        (hκ_lim.mul_const (exp (-y))) hpow
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hexp : exp (-((a₀ - d₀ + b) * t)) * exp ((a₀ - d₀ + (b - y / t)) * t) = exp (-y) := by
        rw [← exp_add]; congr 1; field_simp; ring
      dsimp only [S, firstScale]
      rw [← hexp]; ring
    exact (tendsto_const_nhds (x := z)).div_atTop hden_top
  -- Dominating function on Ioi 0: if w ≤ 1 then w^(α - 1) else exp(-(w / 2))
  let domW : ℝ → ℝ := fun w => if w ≤ 1 then w ^ (α - 1) else exp (-(w / 2))
  have hdomW_int : IntegrableOn domW (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
      refine IntegrableOn.congr_fun h1 (fun w hw => ?_) measurableSet_Ioc
      simp [domW, hw.2]
    · have h2 := (integrableOn_Ioi_zero_comp_mul_left (c := 1 / 2) (by norm_num)
        (integrableOn_exp_neg_Ioi 0)).mono_set (Ioi_subset_Ioi zero_le_one)
      refine IntegrableOn.congr_fun h2 (fun w hw => ?_) measurableSet_Ioi
      simp only [domW, not_le.2 hw, ↓reduceIte]
      congr 1; ring
  have hlim_eq : (κ b)⁻¹ * Gamma α = ∫ w in Ioi (0 : ℝ), w ^ (α - 1) * ((κ b)⁻¹ * exp (-w)) := by
    rw [Real.Gamma_eq_integral hα0, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => by ring
  rw [hlim_eq]
  have hrewrite : ∀ᶠ t in atTop,
      ∫ w in (z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))..
          (z / (S t * κ (b - y / t))),
        w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1) *
          ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
            (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊) =
      ∫ w in Ioi (0 : ℝ),
        (Ioc (z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))
          (z / (S t * κ (b - y / t)))).indicator
          (fun w => w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1) *
            ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
              (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊)) w := by
    filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hyb : y ≤ b * t / 2 := by
      have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
    have hx1 : b / 2 ≤ b - y / t := by
      have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
    have hκpos : 0 < κ (b - y / t) := div_pos (by linarith) (by linarith)
    have hSpos : 0 < S t := firstScale_pos ht0
    have hE1 : 1 ≤ exp ((a₀ - d₀ + (b - y / t)) * t) := one_le_exp (mul_nonneg (by linarith) ht0.le)
    have hle : z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)) ≤
        z / (S t * κ (b - y / t)) :=
      div_le_div_of_nonneg_left hz.le (mul_pos hSpos hκpos) (le_mul_of_one_le_right (mul_pos hSpos
        hκpos).le hE1)
    have hlo_pos : 0 < z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)) := by
      positivity
    rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (show Ioc _ _ ⊆ Ioi (0 : ℝ) from fun w hw => hlo_pos.trans hw.1)]
  refine Filter.Tendsto.congr' (hrewrite.mono fun _ h => h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence domW ?_ ?_ hdomW_int ?_
  · exact Eventually.of_forall fun t =>
      ((Measurable.mul (by fun_prop) (Measurable.mul
        (Measurable.div (by fun_prop) (by fun_prop))
        ((measurable_const.sub (Measurable.div measurable_const (by fun_prop))).pow_const
          _))).indicator
        measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (max 0 (2 * y / b)),
      hS_lim.eventually (Iio_mem_nhds (half_pos hz))] with t ht hSz2
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have hyb : y ≤ b * t / 2 := by
      have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
    have hx1 : b / 2 ≤ b - y / t := by
      have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
    have hx2 : b - y / t ≤ b := by have : 0 ≤ y / t := div_nonneg hy.le ht0.le; linarith
    have hSpos : 0 < S t := firstScale_pos ht0
    have hκ1 : 1 ≤ κ (b - y / t) := (one_le_div (by linarith)).2 (by linarith)
    set αx := (a₀ - d₀) / (a₀ - d₀ + (b - y / t))
    have hα_le : α ≤ αx := div_le_div_of_nonneg_left hl₀.le (by linarith) (by linarith)
    have hαx_lt : αx < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hk_half : z / (2 * S t) ≤ (⌊z / S t⌋₊ : ℝ) := by
      have hge2 : 2 ≤ z / S t := by
        rw [le_div_iff₀ hSpos]; have : S t < z / 2 := hSz2; linarith
      have hsub := Nat.sub_one_lt_floor (z / S t)
      have : z / (2 * S t) = z / S t / 2 := by ring
      linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    by_cases hmem : w ∈ Ioc (z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))
        (z / (S t * κ (b - y / t)))
    · rw [indicator_of_mem hmem]
      have hEw1 : 1 ≤ E t w := by
        dsimp [E]
        rw [one_le_div (mul_pos (mul_pos hSpos (by linarith)) hw0)]
        have h1 : w ≤ z / (S t * κ (b - y / t)) := hmem.2
        rwa [le_div_iff₀ (mul_pos hSpos (by linarith)), mul_comm] at h1
      have hden_ge1 : 1 ≤ κ (b - y / t) * E t w - (κ (b - y / t) - 1) := by nlinarith
      have hden_le : κ (b - y / t) * E t w - (κ (b - y / t) - 1) ≤ κ (b - y / t) * E t w := by
        linarith
      have hsurv_le1 : E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]; nlinarith
      have hsurv_nn : 0 ≤ E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)) :=
        div_nonneg (by linarith) (by linarith)
      have h1β_ge : S t * w / z ≤ 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)) := by
        have h1 : (κ (b - y / t) * E t w)⁻¹ = S t * w / z := by
          dsimp [E]
          set Kx := κ (b - y / t)
          have hS' : S t ≠ 0 := hSpos.ne'; have hκ' : Kx ≠ 0 := by linarith
          have hz' : z ≠ 0 := hz.ne'; have hw' : w ≠ 0 := hw0.ne'
          field_simp
        rw [← h1, one_div]
        exact inv_anti₀ (by linarith) hden_le
      have hβ_nn : 0 ≤ 1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)) := by
        have : 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)) ≤ 1 :=
          div_le_one_of_le₀ hden_ge1 (by linarith)
        linarith
      have hβ_le : (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊ ≤
          exp (-(w / 2)) := by
        have h1 : 1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)) ≤
            exp (-(1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)))) := by
          linarith [add_one_le_exp (-(1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))))]
        calc (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊
            ≤ (exp (-(1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))))) ^ ⌊z / S t⌋₊ :=
              pow_le_pow_left₀ hβ_nn h1 _
          _ = exp (-((⌊z / S t⌋₊ : ℝ) * (1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))))) := by
              rw [← exp_nat_mul]; congr 1; ring
          _ ≤ exp (-(w / 2)) := by
              apply exp_le_exp.2
              have hprod : w / 2 ≤
                (⌊z / S t⌋₊ : ℝ) * (1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) := by
                calc w / 2 = z / (2 * S t) * (S t * w / z) := by field_simp
                  _ ≤ (⌊z / S t⌋₊ : ℝ) * (1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) :=
                      mul_le_mul hk_half h1β_ge (by positivity) (Nat.cast_nonneg _)
              linarith
      have hval_nn : 0 ≤ w ^ (αx - 1) * ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
          (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊) :=
        mul_nonneg (Real.rpow_nonneg hw0.le _) (mul_nonneg hsurv_nn (pow_nonneg hβ_nn _))
      rw [Real.norm_of_nonneg hval_nn]
      dsimp [domW]
      split_ifs with hw1
      · have hpow : w ^ (αx - 1) ≤ w ^ (α - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
        have hβ1 : (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊ ≤ 1 :=
          hβ_le.trans (exp_le_one_iff.2 (by linarith))
        calc w ^ (αx - 1) * ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
                (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊)
            ≤ w ^ (α - 1) * (1 * 1) :=
              mul_le_mul hpow (mul_le_mul hsurv_le1 hβ1 (pow_nonneg hβ_nn _) zero_le_one)
                (mul_nonneg hsurv_nn (pow_nonneg hβ_nn _)) (Real.rpow_nonneg hw0.le _)
          _ = w ^ (α - 1) := by ring
      · push Not at hw1
        have hpow : w ^ (αx - 1) ≤ 1 :=
          (Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith : αx - 1 ≤
            0)).trans_eq (Real.rpow_zero _)
        calc w ^ (αx - 1) * ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
                (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊)
            ≤ 1 * (1 * exp (-(w / 2))) :=
              mul_le_mul hpow (mul_le_mul hsurv_le1 hβ_le (pow_nonneg hβ_nn _) zero_le_one)
                (mul_nonneg hsurv_nn (pow_nonneg hβ_nn _)) zero_le_one
          _ = exp (-(w / 2)) := by ring
    · rw [indicator_of_notMem hmem, norm_zero]
      dsimp [domW]
      split_ifs
      · exact Real.rpow_nonneg hw0.le _
      · exact (exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hw
    have hev : ∀ᶠ t in atTop,
        (Ioc (z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))
          (z / (S t * κ (b - y / t)))).indicator
          (fun w => w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1) *
            ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
              (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊)) w =
        w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1) *
          ((E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) *
            (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊) := by
      filter_upwards [hlow.eventually (Iio_mem_nhds hw0), hhigh.eventually (eventually_ge_atTop w)]
        with t h1 h2
      exact indicator_of_mem (Set.mem_Ioc.2 ⟨h1, h2⟩) _
    refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have hEinv : Tendsto (fun t => (E t w)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => S t * κ (b - y / t) * w / z) atTop (𝓝 0) := by
        simpa using ((hS_lim.mul hκ_lim).mul_const w).div_const z
      refine h1.congr fun t => ?_
      dsimp [E]; rw [inv_div]
    have hpow_lim : Tendsto (fun t => w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1))
        atTop (𝓝 (w ^ (α - 1))) := by
      have hαlim : Tendsto (fun t : ℝ => (a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1)
          atTop (𝓝 (α - 1)) :=
        ((tendsto_const_nhds (x := a₀ - d₀)).div
          ((tendsto_const_nhds (x := a₀ - d₀)).add hx_lim) hlb.ne').sub tendsto_const_nhds
      exact (Real.continuousAt_const_rpow hw0.ne').tendsto.comp hαlim
    have hsurv_lim : Tendsto (fun t => E t w / (κ (b - y / t) * E t w - (κ (b - y / t) - 1)))
        atTop (𝓝 (κ b)⁻¹) := by
      have hden_lim : Tendsto (fun t => κ (b - y / t) - (κ (b - y / t) - 1) * (E t w)⁻¹)
          atTop (𝓝 (κ b)) := by
        simpa using hκ_lim.sub ((hκ_lim.sub tendsto_const_nhds).mul hEinv)
      have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim hκb_pos.ne'
      rw [one_div] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
      have hyb : y ≤ b * t / 2 := by
        have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
      have hx1 : b / 2 ≤ b - y / t := by
        have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
      have hEpos : 0 < E t w :=
        div_pos hz (mul_pos (mul_pos (firstScale_pos ht0) (div_pos (by linarith) (by linarith)))
          hw0)
      have hE' : E t w ≠ 0 := hEpos.ne'
      simp only [Pi.div_apply]
      set Kx := κ (b - y / t)
      field_simp
    have hβpow_lim : Tendsto (fun t =>
        (1 - 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊)
        atTop (𝓝 (exp (-w))) := by
      let u : ℝ → ℝ := fun t => 1 / (κ (b - y / t) * E t w - (κ (b - y / t) - 1))
      have hu_lim : Tendsto u atTop (𝓝 0) := by
        have hden0 : Tendsto (fun t => κ (b - y / t) - (κ (b - y / t) - 1) * (E t w)⁻¹)
            atTop (𝓝 (κ b)) := by
          simpa using hκ_lim.sub ((hκ_lim.sub tendsto_const_nhds).mul hEinv)
        have h1 : Tendsto (fun t => (E t w)⁻¹ / (κ (b - y / t) - (κ (b - y / t) - 1) * (E t w)⁻¹))
            atTop (𝓝 0) := by
          have h := hEinv.div hden0 hκb_pos.ne'
          rw [zero_div] at h
          exact h
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
        have hyb : y ≤ b * t / 2 := by
          have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
        have hx1 : b / 2 ≤ b - y / t := by
          have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
        have hEpos : 0 < E t w :=
          div_pos hz (mul_pos (mul_pos (firstScale_pos ht0) (div_pos (by linarith) (by linarith)))
            hw0)
        have hE' : E t w ≠ 0 := hEpos.ne'
        dsimp [u]
        set Kx := κ (b - y / t)
        field_simp
      have hku_lim : Tendsto (fun t => (⌊z / S t⌋₊ : ℝ) * u t) atTop (𝓝 w) := by
        have hfloor_ratio : Tendsto (fun t => (⌊z / S t⌋₊ : ℝ) / (z / S t)) atTop (𝓝 1) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hS_lim.div_const z))
            tendsto_const_nhds ?_ ?_
          · filter_upwards [hS_pos_ev] with t hSt
            have h1 := Nat.sub_one_lt_floor (z / S t)
            rw [le_div_iff₀ (div_pos hz hSt)]
            have : (1 - S t / z) * (z / S t) = z / S t - 1 := by field_simp
            linarith
          · filter_upwards [hS_pos_ev] with t hSt
            rw [div_le_one (div_pos hz hSt)]
            exact Nat.floor_le (div_nonneg hz.le hSt.le)
        have hzu_lim : Tendsto (fun t => (z / S t) * u t) atTop (𝓝 w) := by
          have h1 : Tendsto (fun t => w / (1 - (κ (b - y / t) - 1) / κ (b - y / t) * (E t w)⁻¹))
              atTop (𝓝 w) := by
            have hden : Tendsto (fun t => 1 - (κ (b - y / t) - 1) / κ (b - y / t) * (E t w)⁻¹)
                atTop (𝓝 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                (((hκ_lim.sub tendsto_const_nhds).div hκ_lim hκb_pos.ne').mul hEinv)
            have h := (tendsto_const_nhds (x := w)).div hden one_ne_zero
            rw [div_one] at h
            exact h
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
          have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
          have hyb : y ≤ b * t / 2 := by
            have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
          have hx1 : b / 2 ≤ b - y / t := by
            have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
          have hS' : S t ≠ 0 := (firstScale_pos ht0).ne'
          have hz' : z ≠ 0 := hz.ne'; have hw' : w ≠ 0 := hw0.ne'
          dsimp [u, E]
          set Kx := κ (b - y / t)
          have hκ' : Kx ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
          field_simp
        have hprod := hfloor_ratio.mul hzu_lim
        rw [one_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [hS_pos_ev] with t hSt
        have hne : z / S t ≠ 0 := (div_pos hz hSt).ne'
        field_simp
      have hlog_ratio : Tendsto (fun t => Real.log (1 - u t) / u t) atTop (𝓝 (-1)) := by
        have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
            have h' := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)
            rw [zero_sub] at h'
            exact h'
          have h2 := h1.log (by norm_num)
          simpa using h2
        have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
        have hu_nhds : Tendsto u atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hu_lim, ?_⟩
          filter_upwards [eventually_gt_atTop (max 0 (2 * y / b)),
            hhigh.eventually (eventually_ge_atTop w)]
            with t ht hw_le
          have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
          have hyb : y ≤ b * t / 2 := by
            have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
          have hx1 : b / 2 ≤ b - y / t := by
            have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
          have hSpos : 0 < S t := firstScale_pos ht0
          have hκ1 : 1 ≤ κ (b - y / t) := (one_le_div (by linarith)).2 (by linarith)
          have hEw1 : 1 ≤ E t w := by
            dsimp [E]; rw [one_le_div (mul_pos (mul_pos hSpos (by linarith)) hw0)]
            rwa [le_div_iff₀ (mul_pos hSpos (by linarith)), mul_comm] at hw_le
          have hden : 0 < κ (b - y / t) * E t w - (κ (b - y / t) - 1) := by nlinarith
          exact (one_div_pos.2 hden).ne'
        refine (hslope.comp hu_nhds).congr' ?_
        filter_upwards with t
        simp [div_eq_inv_mul]
      have hexp_arg : Tendsto (fun t => (⌊z / S t⌋₊ : ℝ) * Real.log (1 - u t)) atTop (𝓝 (-w)) := by
        have hprod := hku_lim.mul hlog_ratio
        rw [mul_neg_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 (2 * y / b)),
          hhigh.eventually (eventually_ge_atTop w)]
          with t ht hw_le
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
        have hyb : y ≤ b * t / 2 := by
          have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
        have hx1 : b / 2 ≤ b - y / t := by
          have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
        have hSpos : 0 < S t := firstScale_pos ht0
        have hκ1 : 1 ≤ κ (b - y / t) := (one_le_div (by linarith)).2 (by linarith)
        have hEw1 : 1 ≤ E t w := by
          dsimp [E]; rw [one_le_div (mul_pos (mul_pos hSpos (by linarith)) hw0)]
          rwa [le_div_iff₀ (mul_pos hSpos (by linarith)), mul_comm] at hw_le
        have hu_pos : 0 < u t := one_div_pos.2 (by nlinarith)
        field_simp
      have hexp_lim : Tendsto (fun t => exp ((⌊z / S t⌋₊ : ℝ) * Real.log (1 - u t)))
          atTop (𝓝 (exp (-w))) :=
        (Real.continuous_exp.tendsto (-w)).comp hexp_arg
      refine hexp_lim.congr' ?_
      filter_upwards [hu_lim.eventually (Iio_mem_nhds one_pos)] with t hu1
      have h1u : 0 < 1 - u t := by linarith
      rw [Real.exp_nat_mul, Real.exp_log h1u]
    exact hpow_lim.mul (hsurv_lim.mul hβpow_lim)

private lemma poisson_inner_w_bound {a₀ d₀ b z t x : ℝ}
    (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hb : 0 < b) (hz : 0 < z) (ht : 0 < t)
    (hx1 : b / 2 ≤ x) (hx2 : x ≤ b) (hSz2 : firstScale a₀ d₀ b t < z / 2) :
    let α := (a₀ - d₀) / (a₀ - d₀ + b)
    let S := firstScale a₀ d₀ b t
    let κ := (a₀ + x) / (a₀ - d₀ + x)
    let E : ℝ → ℝ := fun w => z / (S * κ * w)
    let domW : ℝ → ℝ := fun w => if w ≤ 1 then w ^ (α - 1) else exp (-(w / 2))
    0 ≤ ∫ w in (z / (S * κ * exp ((a₀ - d₀ + x) * t)))..(z / (S * κ)),
        w ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) *
          ((E w / (κ * E w - (κ - 1))) * (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊) ∧
      ∫ w in (z / (S * κ * exp ((a₀ - d₀ + x) * t)))..(z / (S * κ)),
        w ^ ((a₀ - d₀) / (a₀ - d₀ + x) - 1) *
          ((E w / (κ * E w - (κ - 1))) * (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊) ≤
        ∫ w in Ioi (0 : ℝ), domW w := by
  intro α S κ E domW
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hlx : 0 < a₀ - d₀ + x := by linarith
  have hSpos : 0 < S := firstScale_pos ht
  have hκ1 : 1 ≤ κ := (one_le_div hlx).2 (by linarith)
  have hα0 : 0 < α := div_pos hl₀ hlb
  set αx := (a₀ - d₀) / (a₀ - d₀ + x)
  have hα_le : α ≤ αx := div_le_div_of_nonneg_left hl₀.le hlx (by linarith)
  have hαx_lt : αx < 1 := (div_lt_one hlx).2 (by linarith)
  have hdomW_int : IntegrableOn domW (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
      refine IntegrableOn.congr_fun h1 (fun w hw => ?_) measurableSet_Ioc
      simp [domW, hw.2]
    · have h2 := (integrableOn_Ioi_zero_comp_mul_left (c := 1 / 2) (by norm_num)
        (integrableOn_exp_neg_Ioi 0)).mono_set (Ioi_subset_Ioi zero_le_one)
      refine IntegrableOn.congr_fun h2 (fun w hw => ?_) measurableSet_Ioi
      simp only [domW, not_le.2 hw, ↓reduceIte]
      congr 1; ring
  have hk_half : z / (2 * S) ≤ (⌊z / S⌋₊ : ℝ) := by
    have hge2 : 2 ≤ z / S := by rw [le_div_iff₀ hSpos]; linarith
    have hsub := Nat.sub_one_lt_floor (z / S)
    have : z / (2 * S) = z / S / 2 := by ring
    linarith
  have hE1_t : 1 ≤ exp ((a₀ - d₀ + x) * t) := one_le_exp (mul_nonneg hlx.le ht.le)
  have hle_lim : z / (S * κ * exp ((a₀ - d₀ + x) * t)) ≤ z / (S * κ) :=
    div_le_div_of_nonneg_left hz.le (mul_pos hSpos (by linarith))
      (le_mul_of_one_le_right (mul_pos hSpos (by linarith)).le hE1_t)
  have hlo_pos : 0 < z / (S * κ * exp ((a₀ - d₀ + x) * t)) := by positivity
  have hWsub : Ioc (z / (S * κ * exp ((a₀ - d₀ + x) * t))) (z / (S * κ)) ⊆ Ioi (0 : ℝ) :=
    fun w hw => hlo_pos.trans hw.1
  have hnn_pt : ∀ w ∈ Ioc (z / (S * κ * exp ((a₀ - d₀ + x) * t))) (z / (S * κ)),
      0 ≤ w ^ (αx - 1) * ((E w / (κ * E w - (κ - 1))) *
        (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊) := by
    intro w hw
    have hw0 : 0 < w := hlo_pos.trans hw.1
    have hEw1 : 1 ≤ E w := by
      dsimp [E]; rw [one_le_div (mul_pos (mul_pos hSpos (by linarith)) hw0)]
      have h1 : w ≤ z / (S * κ) := hw.2
      rwa [le_div_iff₀ (mul_pos hSpos (by linarith)), mul_comm] at h1
    have hden_ge1 : 1 ≤ κ * E w - (κ - 1) := by nlinarith
    have hβ_nn : 0 ≤ 1 - 1 / (κ * E w - (κ - 1)) := by
      have := div_le_one_of_le₀ hden_ge1 (by linarith); linarith
    exact mul_nonneg (Real.rpow_nonneg hw0.le _)
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) (pow_nonneg hβ_nn _))
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_of_le hle_lim]
    exact setIntegral_nonneg measurableSet_Ioc hnn_pt
  rw [intervalIntegral.integral_of_le hle_lim]
  have hpt : ∀ w ∈ Ioc (z / (S * κ * exp ((a₀ - d₀ + x) * t))) (z / (S * κ)),
      w ^ (αx - 1) * ((E w / (κ * E w - (κ - 1))) *
        (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊) ≤ domW w := by
    intro w hw
    have hw0 : 0 < w := hlo_pos.trans hw.1
    have hEw1 : 1 ≤ E w := by
      dsimp [E]; rw [one_le_div (mul_pos (mul_pos hSpos (by linarith)) hw0)]
      have h1 : w ≤ z / (S * κ) := hw.2
      rwa [le_div_iff₀ (mul_pos hSpos (by linarith)), mul_comm] at h1
    have hden_ge1 : 1 ≤ κ * E w - (κ - 1) := by nlinarith
    have hden_le : κ * E w - (κ - 1) ≤ κ * E w := by linarith
    have hsurv_le1 : E w / (κ * E w - (κ - 1)) ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith
    have hsurv_nn : 0 ≤ E w / (κ * E w - (κ - 1)) := div_nonneg (by linarith) (by linarith)
    have hβ_nn : 0 ≤ 1 - 1 / (κ * E w - (κ - 1)) := by
      have := div_le_one_of_le₀ hden_ge1 (by linarith); linarith
    have h1β_ge : S * w / z ≤ 1 / (κ * E w - (κ - 1)) := by
      have h1 : (κ * E w)⁻¹ = S * w / z := by
        dsimp [E]
        have hS' : S ≠ 0 := hSpos.ne'; have hκ' : κ ≠ 0 := by linarith
        have hz' : z ≠ 0 := hz.ne'; have hw' : w ≠ 0 := hw0.ne'
        field_simp
      rw [← h1, one_div]; exact inv_anti₀ (by linarith) hden_le
    have hβ_le : (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊ ≤ exp (-(w / 2)) := by
      have h1 : 1 - 1 / (κ * E w - (κ - 1)) ≤ exp (-(1 / (κ * E w - (κ - 1)))) := by
        linarith [add_one_le_exp (-(1 / (κ * E w - (κ - 1))))]
      calc (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊
          ≤ (exp (-(1 / (κ * E w - (κ - 1))))) ^ ⌊z / S⌋₊ := pow_le_pow_left₀ hβ_nn h1 _
        _ = exp (-((⌊z / S⌋₊ : ℝ) * (1 / (κ * E w - (κ - 1))))) := by
            rw [← exp_nat_mul]; congr 1; ring
        _ ≤ exp (-(w / 2)) := by
            apply exp_le_exp.2
            have hprod : w / 2 ≤ (⌊z / S⌋₊ : ℝ) * (1 / (κ * E w - (κ - 1))) := by
              calc w / 2 = z / (2 * S) * (S * w / z) := by field_simp
                _ ≤ (⌊z / S⌋₊ : ℝ) * (1 / (κ * E w - (κ - 1))) :=
                    mul_le_mul hk_half h1β_ge (by positivity) (Nat.cast_nonneg _)
            linarith
    dsimp [domW]
    split_ifs with hw1
    · have hpow : w ^ (αx - 1) ≤ w ^ (α - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
      have hβ1 : (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊ ≤ 1 :=
        hβ_le.trans (exp_le_one_iff.2 (by linarith))
      calc w ^ (αx - 1) * ((E w / (κ * E w - (κ - 1))) * (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊)
          ≤ w ^ (α - 1) * (1 * 1) :=
            mul_le_mul hpow (mul_le_mul hsurv_le1 hβ1 (pow_nonneg hβ_nn _) zero_le_one)
              (mul_nonneg hsurv_nn (pow_nonneg hβ_nn _)) (Real.rpow_nonneg hw0.le _)
        _ = w ^ (α - 1) := by ring
    · push Not at hw1
      have hpow : w ^ (αx - 1) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith : αx - 1 ≤
          0)).trans_eq (Real.rpow_zero _)
      calc w ^ (αx - 1) * ((E w / (κ * E w - (κ - 1))) * (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊)
          ≤ 1 * (1 * exp (-(w / 2))) :=
            mul_le_mul hpow (mul_le_mul hsurv_le1 hβ_le (pow_nonneg hβ_nn _) zero_le_one)
              (mul_nonneg hsurv_nn (pow_nonneg hβ_nn _)) zero_le_one
        _ = exp (-(w / 2)) := by ring
  calc ∫ w in Ioc (z / (S * κ * exp ((a₀ - d₀ + x) * t))) (z / (S * κ)),
          w ^ (αx - 1) * ((E w / (κ * E w - (κ - 1))) * (1 - 1 / (κ * E w - (κ - 1))) ^ ⌊z / S⌋₊)
      ≤ ∫ w in Ioc (z / (S * κ * exp ((a₀ - d₀ + x) * t))) (z / (S * κ)), domW w := by
        refine setIntegral_mono_on ?_ (hdomW_int.mono_set hWsub) measurableSet_Ioc hpt
        refine (hdomW_int.mono_set hWsub).mono'
          ((Measurable.mul (by fun_prop) (Measurable.mul
            (Measurable.div (by fun_prop) (by fun_prop))
            ((measurable_const.sub (Measurable.div measurable_const (by fun_prop))).pow_const
              _))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        rw [Real.norm_of_nonneg (hnn_pt w hw)]
        exact hpt w hw
    _ ≤ ∫ w in Ioi (0 : ℝ), domW w :=
        setIntegral_mono_set hdomW_int
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
              dsimp [domW]; split_ifs
              · exact Real.rpow_nonneg hw.le _
              · exact (exp_pos _).le)
          (Eventually.of_forall hWsub)

private lemma tendsto_firstClusterIntensity_tail {V₀ a₀ d₀ u₁ b G z : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b) (hz : 0 < z)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) :
    Tendsto (fun t : ℝ =>
        firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | z < firstScale a₀ d₀ b t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        z ^ (-((a₀ - d₀) / (a₀ - d₀ + b)))))) := by
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have ha₀ : 0 < a₀ := by linarith
  have hlb : 0 < a₀ - d₀ + b := by linarith
  have hG : 0 ≤ G := (hg b ⟨hb.le, le_rfl⟩).1.trans (hg b ⟨hb.le, le_rfl⟩).2
  set α : ℝ := (a₀ - d₀) / (a₀ - d₀ + b)
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hα1 : α < 1 := (div_lt_one hlb).2 (by linarith)
  let S : ℝ → ℝ := fun t => firstScale a₀ d₀ b t
  let κ : ℝ → ℝ := fun x => (a₀ + x) / (a₀ - d₀ + x)
  let K : ℝ → ℝ → ℝ := fun t x => ∫ s in (0 : ℝ)..t,
    exp ((a₀ - d₀) * (t - s)) *
      ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ ⌊z / S t⌋₊)
  have hPartA : Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..b / 2, g x * K t x) atTop (𝓝 0) :=
    poisson_partA_tendsto_zero hd₀ hda hb hz hg
  let F : ℝ → ℝ → ℝ := fun t y => g (b - y / t) * (t⁻¹ * K t (b - y / t))
  have hBeq : ∀ t : ℝ, 0 < t →
      ∫ x in b / 2..b, g x * K t x = ∫ y in Ioi (0 : ℝ), (Iic (b * t / 2)).indicator (F t) y := by
    intro t ht
    have h := intervalIntegral.integral_comp_sub_div (f := fun x => g x * K t x)
      (a := 0) (b := b * t / 2) ht.ne' b
    have e1 : b - b * t / 2 / t = b / 2 := by field_simp; ring
    have e2 : b - 0 / t = b := by simp
    rw [e1, e2, smul_eq_mul] at h
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le (by positivity)]
    have h2 : ∫ y in (0 : ℝ)..b * t / 2, F t y =
        t⁻¹ * ∫ y in (0 : ℝ)..b * t / 2, g (b - y / t) * K t (b - y / t) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext y; dsimp [F]; ring
    rw [h2, h]
    field_simp
  let domW : ℝ → ℝ := fun w => if w ≤ 1 then w ^ (α - 1) else exp (-(w / 2))
  have hdomW_int : IntegrableOn domW (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1)
        (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
      refine IntegrableOn.congr_fun h1 (fun w hw => ?_) measurableSet_Ioc
      simp [domW, hw.2]
    · have h2 := (integrableOn_Ioi_zero_comp_mul_left (c := 1 / 2) (by norm_num)
        (integrableOn_exp_neg_Ioi 0)).mono_set (Ioi_subset_Ioi zero_le_one)
      refine IntegrableOn.congr_fun h2 (fun w hw => ?_) measurableSet_Ioi
      simp only [domW, not_le.2 hw, ↓reduceIte]
      congr 1; ring
  have hdomW_nn : 0 ≤ ∫ w in Ioi (0 : ℝ), domW w :=
    setIntegral_nonneg measurableSet_Ioi fun w hw => by
      dsimp [domW]; split_ifs
      · exact Real.rpow_nonneg hw.le _
      · exact (exp_pos _).le
  let Cdom : ℝ := G * (a₀ / (a₀ - d₀)) * max 1 z⁻¹ / (a₀ - d₀) * ∫ w in Ioi (0 : ℝ), domW w
  have hB : Tendsto (fun t => ∫ y in Ioi (0 : ℝ), (Iic (b * t / 2)).indicator (F t) y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), g b * (exp (-(α * y)) * (κ b / z) ^ α / (a₀ - d₀ + b) *
        ((κ b)⁻¹ * Gamma α)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => Cdom * exp (-(α / 2 * y)))
      ?_ ?_ ((integrableOn_Ioi_zero_comp_mul_left (half_pos hα0)
        (integrableOn_exp_neg_Ioi 0)).const_mul Cdom) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hKm : Measurable (fun y => K t (b - y / t)) := by
        have hKeq : (fun y => K t (b - y / t)) = fun y => ∫ s in Ioc (0 : ℝ) t,
            exp ((a₀ - d₀) * (t - s)) *
              ((1 - extinctionProb (a₀ + (b - y / t)) d₀ s) *
                geomRatio (a₀ + (b - y / t)) d₀ s ^ ⌊z / S t⌋₊) := by
          funext y; dsimp only [K]; rw [intervalIntegral.integral_of_le ht.le]
        rw [hKeq]
        refine (StronglyMeasurable.integral_prod_right ?_).measurable
        have hm_e : Measurable (fun p : ℝ × ℝ => extinctionProb (a₀ + (b - p.1 / t)) d₀ p.2) := by
          unfold extinctionProb
          refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
          exact measurableSet_eq_fun (by fun_prop) measurable_const
        have hm_g : Measurable (fun p : ℝ × ℝ => geomRatio (a₀ + (b - p.1 / t)) d₀ p.2) := by
          unfold geomRatio
          refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
          exact measurableSet_eq_fun (by fun_prop) measurable_const
        exact ((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * (t - p.2))).mul
          ((measurable_const.sub hm_e).mul (hm_g.pow_const _))).stronglyMeasurable
      exact ((hgm.comp (by fun_prop)).mul (measurable_const.mul hKm)).indicator
        measurableSet_Iic |>.aestronglyMeasurable
    · have hlog_lim : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      filter_upwards [eventually_gt_atTop (1 : ℝ),
        hlog_lim.eventually (Iio_mem_nhds (half_pos hl₀)),
        (tendsto_firstScale_zero hda hb).eventually (Iio_mem_nhds (half_pos hz))]
        with t ht hlogt hSz2
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hSpos : 0 < S t := firstScale_pos ht0
      have hk_half : z / (2 * S t) ≤ (⌊z / S t⌋₊ : ℝ) := by
        have hge2 : 2 ≤ z / S t := by rw [le_div_iff₀ hSpos]; have : S t < z / 2 := hSz2; linarith
        have hsub := Nat.sub_one_lt_floor (z / S t)
        have : z / (2 * S t) = z / S t / 2 := by ring
        linarith
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      by_cases hyc : y ∈ Iic (b * t / 2)
      · rw [indicator_of_mem hyc]
        have hyb : y ≤ b * t / 2 := hyc
        set x := b - y / t
        have hx1 : b / 2 ≤ x := by
          have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
        have hx2 : x ≤ b := by have : 0 ≤ y / t := div_nonneg hy0.le ht0.le; linarith
        have hlx : 0 < a₀ - d₀ + x := by linarith
        have hκ1 : 1 ≤ κ x := (one_le_div hlx).2 (by linarith)
        have hκle : κ x ≤ a₀ / (a₀ - d₀) := by
          dsimp [κ]; rw [div_le_div_iff₀ hlx hl₀]; nlinarith [hd₀, hx1, hb]
        set αx := (a₀ - d₀) / (a₀ - d₀ + x)
        have hαx0 : 0 < αx := div_pos hl₀ hlx
        have hαx1 : αx ≤ 1 := (div_le_one hlx).2 (by linarith)
        have hα_le : α ≤ αx := div_le_div_of_nonneg_left hl₀.le hlx (by linarith)
        have hKeq := poisson_inner_sub hd₀ hda hb hz ht0 hx1 hx2
        let E : ℝ → ℝ := fun w => z / (S t * κ x * w)
        obtain ⟨hWnn, hWbd⟩ := poisson_inner_w_bound hd₀ hda hb hz ht0 hx1 hx2 hSz2
        obtain ⟨gx0, gxG⟩ := hg x ⟨by linarith, hx2⟩
        have hFnn : 0 ≤ F t y := by
          dsimp only [F, K, S]; rw [hKeq]
          exact mul_nonneg gx0 (mul_nonneg (inv_nonneg.2 ht0.le)
            (mul_nonneg (div_nonneg (mul_nonneg (exp_pos _).le
              (Real.rpow_nonneg (div_nonneg (mul_nonneg hSpos.le (by linarith)) hz.le) _)) hlx.le)
                hWnn))
        rw [Real.norm_of_nonneg hFnn]
        have hscale_eq := scale_rpow_eq_exp hda hb ht0 (by linarith : y ≤ b * t)
        have hκpow : (κ x) ^ αx ≤ a₀ / (a₀ - d₀) :=
          ((Real.rpow_le_rpow_of_exponent_le hκ1 hαx1).trans_eq (Real.rpow_one _)).trans hκle
        have hzpow : (z⁻¹) ^ αx ≤ max 1 z⁻¹ := by
          have h1 : (z⁻¹) ^ αx ≤ (max 1 z⁻¹) ^ αx :=
            Real.rpow_le_rpow (inv_nonneg.2 hz.le) (le_max_right 1 z⁻¹) hαx0.le
          exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 z⁻¹) hαx1).trans_eq
            (Real.rpow_one _))
        have hexp_bd : exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) * y)) ≤
            exp (-(α / 2 * y)) := by
          apply exp_le_exp.2
          have h1 : (a₀ - d₀) / 2 ≤ (a₀ - d₀) - Real.log t / t := by linarith
          have h2 : α / 2 ≤ ((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) := by
            calc α / 2 = ((a₀ - d₀) / 2) / (a₀ - d₀ + b) := by dsimp [α]; ring
              _ ≤ ((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + b) :=
                div_le_div_of_nonneg_right h1 hlb.le
              _ ≤ ((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) :=
                  div_le_div_of_nonneg_left (by linarith) hlx (by linarith)
          nlinarith
        have hsplit_pref : t⁻¹ * (exp ((a₀ - d₀) * t) * (S t * κ x / z) ^ αx / (a₀ - d₀ + x)) =
            ((κ x) ^ αx * (z⁻¹) ^ αx / (a₀ - d₀ + x)) *
              (t⁻¹ * exp ((a₀ - d₀) * t) * (S t) ^ αx) := by
          have h1 : S t * κ x / z = S t * (κ x * z⁻¹) := by ring
          rw [h1, Real.mul_rpow hSpos.le (mul_nonneg (by linarith) (inv_nonneg.2 hz.le)),
            Real.mul_rpow (by linarith) (inv_nonneg.2 hz.le)]
          ring
        dsimp only [F, K, S]
        rw [hKeq, ← mul_assoc (t⁻¹), hsplit_pref, hscale_eq]
        have hpref_bd : (κ x) ^ αx * (z⁻¹) ^ αx / (a₀ - d₀ + x) ≤
            (a₀ / (a₀ - d₀)) * max 1 z⁻¹ / (a₀ - d₀) := by
          have hnum : (κ x) ^ αx * (z⁻¹) ^ αx ≤ (a₀ / (a₀ - d₀)) * max 1 z⁻¹ :=
            mul_le_mul hκpow hzpow (Real.rpow_nonneg (inv_nonneg.2 hz.le) _) (div_nonneg ha₀.le
              hl₀.le)
          calc (κ x) ^ αx * (z⁻¹) ^ αx / (a₀ - d₀ + x)
              ≤ (a₀ / (a₀ - d₀)) * max 1 z⁻¹ / (a₀ - d₀ + x) :=
                div_le_div_of_nonneg_right hnum hlx.le
            _ ≤ (a₀ / (a₀ - d₀)) * max 1 z⁻¹ / (a₀ - d₀) :=
                div_le_div_of_nonneg_left (by positivity) hl₀ (by linarith)
        have hpref_nn : 0 ≤ (κ x) ^ αx * (z⁻¹) ^ αx / (a₀ - d₀ + x) :=
          div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (inv_nonneg.2
            hz.le) _)) hlx.le
        calc g x * ((κ x) ^ αx * (z⁻¹) ^ αx / (a₀ - d₀ + x) *
                exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + x) * y)) *
                ∫ w in (z / (S t * κ x * exp ((a₀ - d₀ + x) * t)))..(z / (S t * κ x)),
                  w ^ (αx - 1) * ((E w / (κ x * E w - (κ x - 1))) *
                    (1 - 1 / (κ x * E w - (κ x - 1))) ^ ⌊z / S t⌋₊))
            ≤ G * ((a₀ / (a₀ - d₀)) * max 1 z⁻¹ / (a₀ - d₀) * exp (-(α / 2 * y)) *
                ∫ w in Ioi (0 : ℝ), domW w) := by
              refine mul_le_mul gxG ?_ (mul_nonneg (mul_nonneg hpref_nn (exp_pos _).le) hWnn) hG
              refine mul_le_mul (mul_le_mul hpref_bd hexp_bd (exp_pos _).le (by positivity))
                hWbd hWnn (by positivity)
          _ = Cdom * exp (-(α / 2 * y)) := by dsimp [Cdom]; ring
      · rw [indicator_of_notMem hyc, norm_zero]
        have hCdom_nn : 0 ≤ Cdom := mul_nonneg (by positivity) hdomW_nn
        exact mul_nonneg hCdom_nn (exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      let E' : ℝ → ℝ → ℝ := fun t w => z / (S t * κ (b - y / t) * w)
      have hev : ∀ᶠ t in atTop,
          (Iic (b * t / 2)).indicator (F t) y =
            g (b - y / t) *
              (exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y)) *
                (κ (b - y / t) / z) ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))) /
                (a₀ - d₀ + (b - y / t)) *
                ∫ w in (z / (S t * κ (b - y / t) * exp ((a₀ - d₀ + (b - y / t)) * t)))..
                    (z / (S t * κ (b - y / t))),
                  w ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t)) - 1) *
                    ((E' t w / (κ (b - y / t) * E' t w - (κ (b - y / t) - 1))) *
                      (1 - 1 / (κ (b - y / t) * E' t w - (κ (b - y / t) - 1))) ^ ⌊z / S t⌋₊)) := by
        filter_upwards [eventually_gt_atTop (max 0 (2 * y / b))] with t ht
        have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
        have hyb : y ≤ b * t / 2 := by
          have := (div_lt_iff₀ hb).1 (lt_of_le_of_lt (le_max_right _ _) ht); linarith
        have hx1 : b / 2 ≤ b - y / t := by
          have : y / t ≤ b / 2 := (div_le_iff₀ ht0).2 (by linarith); linarith
        have hx2 : b - y / t ≤ b := by have : 0 ≤ y / t := div_nonneg hy0.le ht0.le; linarith
        rw [indicator_of_mem (Set.mem_Iic.2 hyb)]
        dsimp only [F, K, S]
        rw [poisson_inner_sub hd₀ hda hb hz ht0 hx1 hx2]
        congr 1
        have hscale := scale_rpow_eq_exp hda hb ht0 (by linarith : y ≤ b * t)
        have hSpos : 0 < S t := firstScale_pos ht0
        have hκpos : 0 < κ (b - y / t) := div_pos (by linarith) (by linarith)
        set αx := (a₀ - d₀) / (a₀ - d₀ + (b - y / t))
        have hpow_eq : (S t * κ (b - y / t) / z) ^ αx = (S t) ^ αx * (κ (b - y / t) / z) ^ αx := by
          rw [mul_div_assoc, Real.mul_rpow hSpos.le (div_nonneg hκpos.le hz.le)]
        rw [← hscale, ← mul_assoc]
        congr 1
        rw [hpow_eq]
        ring
      refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have hx : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝 b) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
      have hx_le : Tendsto (fun t : ℝ => b - y / t) atTop (𝓝[≤] b) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hx, (eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
          Set.mem_Iic.2 (by have := div_nonneg hy0.le ht.le; linarith)⟩
      have hg_lim : Tendsto (fun t : ℝ => g (b - y / t)) atTop (𝓝 (g b)) := hgc.tendsto.comp hx_le
      have hlog_lim : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hexp_lim : Tendsto (fun t : ℝ =>
          exp (-(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y)))
          atTop (𝓝 (exp (-(α * y)))) := by
        have harg : Tendsto (fun t : ℝ =>
            -(((a₀ - d₀) - Real.log t / t) / (a₀ - d₀ + (b - y / t)) * y))
            atTop (𝓝 (-(α * y))) := by
          have h1 := ((tendsto_const_nhds (x := a₀ - d₀)).sub hlog_lim).div
            ((tendsto_const_nhds (x := a₀ - d₀)).add hx) hlb.ne'
          simpa [α] using (h1.mul_const y).neg
        exact (Real.continuous_exp.tendsto _).comp harg
      have hκ_lim : Tendsto (fun t : ℝ => κ (b - y / t)) atTop (𝓝 (κ b)) :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.add continuousAt_id) hlb.ne').tendsto.comp hx
      have hα_lim : Tendsto (fun t : ℝ => (a₀ - d₀) / (a₀ - d₀ + (b - y / t))) atTop (𝓝 α) :=
        (tendsto_const_nhds (x := a₀ - d₀)).div ((tendsto_const_nhds (x := a₀ - d₀)).add hx) hlb.ne'
      have hpow_lim : Tendsto (fun t : ℝ =>
          (κ (b - y / t) / z) ^ ((a₀ - d₀) / (a₀ - d₀ + (b - y / t))))
          atTop (𝓝 ((κ b / z) ^ α)) :=
        (hκ_lim.div_const z).rpow hα_lim (Or.inl (div_pos (div_pos (by linarith) hlb) hz).ne')
      exact hg_lim.mul (((hexp_lim.mul hpow_lim).div
        ((tendsto_const_nhds (x := a₀ - d₀)).add hx) hlb.ne').mul
        (poisson_inner_w_tendsto hd₀ hda hb hz hy0))
  have hBval : ∫ y in Ioi (0 : ℝ), g b * (exp (-(α * y)) * (κ b / z) ^ α / (a₀ - d₀ + b) *
      ((κ b)⁻¹ * Gamma α)) = poissonConst (g b) a₀ (a₀ - d₀) b * z ^ (-α) := by
    have hfactor : (fun y : ℝ => g b * (exp (-(α * y)) * (κ b / z) ^ α / (a₀ - d₀ + b) *
        ((κ b)⁻¹ * Gamma α))) =
        fun y : ℝ => (g b * (κ b / z) ^ α / (a₀ - d₀ + b) * ((κ b)⁻¹ * Gamma α)) * exp (-(α * y)) :=
          by
      funext y; ring
    rw [hfactor, integral_const_mul, integral_exp_neg_mul_Ioi_zero hα0]
    have hκb : 0 < κ b := div_pos (by linarith) hlb
    rw [Real.div_rpow hκb.le hz.le]
    have hκpow : (κ b) ^ α * (κ b)⁻¹ = ((a₀ - d₀ + b) / (a₀ + b)) ^ (b / (a₀ - d₀ + b)) := by
      have hsub1 : (κ b) ^ α * (κ b)⁻¹ = (κ b) ^ (α - 1) := by
        rw [← div_eq_mul_inv, Real.rpow_sub hκb, Real.rpow_one]
      rw [hsub1]
      have h1 : α - 1 = -(b / (a₀ - d₀ + b)) := by dsimp [α]; field_simp; ring
      rw [h1, Real.rpow_neg hκb.le, ← Real.inv_rpow hκb.le]
      dsimp [κ]; rw [inv_div]
    have hzpow : (z ^ α)⁻¹ = z ^ (-α) := by rw [Real.rpow_neg hz.le]
    have hαinv : α⁻¹ / (a₀ - d₀ + b) = 1 / (a₀ - d₀) := by dsimp [α]; field_simp
    dsimp [poissonConst]
    calc g b * ((κ b) ^ α / z ^ α) / (a₀ - d₀ + b) * ((κ b)⁻¹ * Gamma α) * α⁻¹
        = g b * (α⁻¹ / (a₀ - d₀ + b)) * ((κ b) ^ α * (κ b)⁻¹) * Gamma α * (z ^ α)⁻¹ := by ring
      _ = g b / (a₀ - d₀) * ((a₀ - d₀ + b) / (a₀ + b)) ^ (b / (a₀ - d₀ + b)) * Gamma α * z ^ (-α) :=
        by
          rw [hαinv, hκpow, hzpow]; ring
  rw [hBval] at hB
  have hB' : Tendsto (fun t => ∫ x in b / 2..b, g x * K t x) atTop
      (𝓝 (poissonConst (g b) a₀ (a₀ - d₀) b * z ^ (-α))) :=
    hB.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hBeq t ht).symm)
  have hAB : Tendsto (fun t => ∫ x in (0 : ℝ)..b, g x * K t x) atTop
      (𝓝 (poissonConst (g b) a₀ (a₀ - d₀) b * z ^ (-α))) := by
    have hsum := hPartA.add hB'
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hint_K : IntervalIntegrable (fun x => g x * K t x) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
      have hKm : Measurable (fun x => K t x) := by
        have hKeq : (fun x => K t x) = fun x => ∫ s in Ioc (0 : ℝ) t,
            exp ((a₀ - d₀) * (t - s)) *
              ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ ⌊z / S t⌋₊) := by
          funext x; dsimp only [K]; rw [intervalIntegral.integral_of_le ht.le]
        rw [hKeq]
        refine (StronglyMeasurable.integral_prod_right ?_).measurable
        have hm_e : Measurable (fun p : ℝ × ℝ => extinctionProb (a₀ + p.1) d₀ p.2) := by
          unfold extinctionProb
          refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
          exact measurableSet_eq_fun (by fun_prop) measurable_const
        have hm_g : Measurable (fun p : ℝ × ℝ => geomRatio (a₀ + p.1) d₀ p.2) := by
          unfold geomRatio
          refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
          exact measurableSet_eq_fun (by fun_prop) measurable_const
        exact ((by fun_prop : Measurable fun p : ℝ × ℝ => exp ((a₀ - d₀) * (t - p.2))).mul
          ((measurable_const.sub hm_e).mul (hm_g.pow_const _))).stronglyMeasurable
      refine (integrableOn_const (C := G * (t * exp ((a₀ - d₀) * t)))
        (hs := measure_Ioc_lt_top.ne)).mono' (hgm.mul hKm).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hax : 0 ≤ a₀ + x := by linarith [hx.1]
      have hne : a₀ + x ≠ d₀ := by linarith [hx.1]
      have hKnn : 0 ≤ K t x := by
        dsimp only [K]; rw [intervalIntegral.integral_of_le ht.le]
        refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
        have hsurv := (one_sub_extinctionProb_pos hax hd₀ hs.1.le).le
        have hβ0 : 0 ≤ geomRatio (a₀ + x) d₀ s := by
          unfold geomRatio; rw [ite_eq_right hne]
          have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) :=
            one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1.le)
          have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by nlinarith [hx.1, hda, hE1]
          exact div_nonneg (mul_nonneg hax (by linarith)) hden.le
        exact mul_nonneg (exp_pos _).le (mul_nonneg hsurv (pow_nonneg hβ0 _))
      have hKle : K t x ≤ t * exp ((a₀ - d₀) * t) := by
        dsimp only [K]; rw [intervalIntegral.integral_of_le ht.le]
        calc ∫ s in Ioc (0 : ℝ) t, exp ((a₀ - d₀) * (t - s)) *
                ((1 - extinctionProb (a₀ + x) d₀ s) * geomRatio (a₀ + x) d₀ s ^ ⌊z / S t⌋₊)
            ≤ ∫ _s in Ioc (0 : ℝ) t, exp ((a₀ - d₀) * t) := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                measurableSet_Ioc fun s hs => ?_
              · refine (integrableOn_const (C := exp ((a₀ - d₀) * t))
                  (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
                · have hm_e : Measurable (fun s => extinctionProb (a₀ + x) d₀ s) := by
                    unfold extinctionProb
                    exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_const)
                      (by fun_prop) (by fun_prop)
                  have hm_g : Measurable (fun s => geomRatio (a₀ + x) d₀ s) := by
                    unfold geomRatio
                    exact Measurable.ite (measurableSet_eq_fun measurable_const measurable_const)
                      (by fun_prop) (by fun_prop)
                  exact ((by fun_prop : Measurable fun s => exp ((a₀ - d₀) * (t - s))).mul
                    ((measurable_const.sub hm_e).mul (hm_g.pow_const _))).aestronglyMeasurable
                · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                  have hsurv0 := (one_sub_extinctionProb_pos hax hd₀ hs.1.le).le
                  have hsurv1 : 1 - extinctionProb (a₀ + x) d₀ s ≤ 1 := by
                    linarith [extinctionProb_nonneg hax hd₀ hs.1.le]
                  have hβ0 : 0 ≤ geomRatio (a₀ + x) d₀ s := by
                    unfold geomRatio; rw [ite_eq_right hne]
                    have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) :=
                      one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1.le)
                    have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by
                      nlinarith [hx.1, hda, hE1]
                    exact div_nonneg (mul_nonneg hax (by linarith)) hden.le
                  have hβ1 : geomRatio (a₀ + x) d₀ s ≤ 1 := by
                    have h1 := one_sub_geomRatio_of_ne hax hs.1.le hne
                    have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) :=
                      one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1.le)
                    have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by
                      nlinarith [hx.1, hda, hE1]
                    have : 0 < 1 - geomRatio (a₀ + x) d₀ s := by
                      rw [h1]; exact div_pos (by linarith [hx.1]) hden
                    linarith
                  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg hsurv0 (pow_nonneg
                    hβ0 _)))]
                  have hle1 : (1 - extinctionProb (a₀ + x) d₀ s) *
                    geomRatio (a₀ + x) d₀ s ^ ⌊z / S t⌋₊ ≤ 1 :=
                    (mul_le_of_le_one_right hsurv0 (pow_le_one₀ hβ0 hβ1)).trans hsurv1
                  exact (mul_le_of_le_one_right (exp_pos _).le hle1).trans
                    (exp_le_exp.2 (by nlinarith [hs.1]))
              · have hsurv1 : 1 - extinctionProb (a₀ + x) d₀ s ≤ 1 := by
                  linarith [extinctionProb_nonneg hax hd₀ hs.1.le]
                have hβ0 : 0 ≤ geomRatio (a₀ + x) d₀ s := by
                  unfold geomRatio; rw [ite_eq_right hne]
                  have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) :=
                    one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1.le)
                  have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by
                    nlinarith [hx.1, hda, hE1]
                  exact div_nonneg (mul_nonneg hax (by linarith)) hden.le
                have hβ1 : geomRatio (a₀ + x) d₀ s ≤ 1 := by
                  have h1 := one_sub_geomRatio_of_ne hax hs.1.le hne
                  have hE1 : 1 ≤ exp ((a₀ + x - d₀) * s) :=
                    one_le_exp (mul_nonneg (by linarith [hx.1]) hs.1.le)
                  have hden : 0 < (a₀ + x) * exp ((a₀ + x - d₀) * s) - d₀ := by
                    nlinarith [hx.1, hda, hE1]
                  have : 0 < 1 - geomRatio (a₀ + x) d₀ s := by
                    rw [h1]; exact div_pos (by linarith [hx.1]) hden
                  linarith
                have hsurv0 := (one_sub_extinctionProb_pos hax hd₀ hs.1.le).le
                have hle1 : (1 - extinctionProb (a₀ + x) d₀ s) *
                  geomRatio (a₀ + x) d₀ s ^ ⌊z / S t⌋₊ ≤ 1 :=
                  (mul_le_of_le_one_right hsurv0 (pow_le_one₀ hβ0 hβ1)).trans hsurv1
                exact (mul_le_of_le_one_right (exp_pos _).le hle1).trans
                  (exp_le_exp.2 (by nlinarith [hs.1]))
          _ = t * exp ((a₀ - d₀) * t) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le, sub_zero]
      rw [Real.norm_of_nonneg (mul_nonneg (hg x ⟨hx.1.le, hx.2⟩).1 hKnn)]
      exact mul_le_mul (hg x ⟨hx.1.le, hx.2⟩).2 hKle hKnn hG
    have hsub1 : uIcc 0 (b / 2) ⊆ uIcc 0 b :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith))
    have hsub2 : uIcc (b / 2) b ⊆ uIcc 0 b :=
      Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le (by positivity) (by linarith)) Set.right_mem_uIcc
    exact intervalIntegral.integral_add_adjacent_intervals (hint_K.mono_set hsub1)
      (hint_K.mono_set hsub2)
  have hreal : Tendsto (fun t : ℝ => u₁ * V₀ * ∫ x in (0 : ℝ)..b, g x * K t x) atTop
      (𝓝 (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ * z ^ (-α))) := by
    have h := hAB.const_mul (u₁ * V₀)
    convert h using 2
    ring
  have henn := (ENNReal.continuous_ofReal.tendsto _).comp hreal
  refine henn.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hSpos : 0 < S t := firstScale_pos ht
  have hset : {n : ℕ | z < firstScale a₀ d₀ b t * n} = {n : ℕ | ⌊z / S t⌋₊ + 1 ≤ n} := by
    ext n
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have h1 : z / S t < n := (div_lt_iff₀ hSpos).2 (by linarith)
      exact Nat.succ_le_of_lt (Nat.floor_lt (div_nonneg hz.le hSpos.le) |>.2 h1)
    · intro h
      have h1 : z / S t < n := (Nat.lt_floor_add_one (z / S t)).trans_le (by exact_mod_cast h)
      have := (div_lt_iff₀ hSpos).1 h1
      linarith
  rw [hset]
  dsimp only [Function.comp_apply]
  have htail := firstClusterIntensity_tail_eq (N := ⌊z / S t⌋₊ + 1)
    hV₀ hd₀ hda hu₁ hb ht.le (Nat.le_add_left 1 ⌊z / S t⌋₊) hgm hg
  simpa only [Nat.add_sub_cancel] using htail.symm

/-! ### Main theorems (Theorems 2 and 3) -/

/-- **Stable Laplace limit of the first generation (Theorem 2).** Let `V₀ > 0`, `0 ≤ d₀ < a₀`,
`u₁ > 0` and `b > 0`, and let `g` be measurable with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b`
from the left (`ContinuousWithinAt g (Iic b) b`) and with `g(b) > 0`. Write `λ₀ = a₀ - d₀`,
`α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t = t^{1 + b/λ₀} e^{-(λ₀ + b) t}` and
`c_1 = firstConst (g b) a₀ λ₀ b`, and let `μ_t = firstGenerationLaw V₀ a₀ d₀ u₁ b g t` be the
law of `Z₁(t)`. Then:

* for every `θ ≥ 0`, `∫ e^{-θ S(t) n} dμ_t(n) → exp(-V₀ u₁ θ^α c_1)` as `t → ∞`;
* there is a probability law `V₁` on `[0, ∞)` with `∫ e^{-θ v} dV₁(v) = exp(-V₀ u₁ θ^α c_1)`
  for every `θ ≥ 0`, such that `∫ φ(S(t) n) dμ_t(n) → ∫ φ dV₁` for every bounded continuous
  `φ : ℝ → ℝ` (convergence in distribution of `S(t) Z₁(t)` to `V₁`);
* `V₁` is stable of index `α` (`IsStable`), and there are `C₁, C₂ > 0` with
  `C₁ v^{-α} ≤ P(V₁ > v) ≤ C₂ v^{-α}` for all large `v`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 2 and Eq. (1.1), with the constant of Eq. (3.8) and the
tail remark after Theorem 2; proof in Section 3. -/
public theorem firstGeneration_laplace_limit {V₀ a₀ d₀ u₁ b G : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    (∀ θ : ℝ, 0 ≤ θ → Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * firstScale a₀ d₀ b t * n))
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop
      (𝓝 (exp (-(V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) *
        firstConst (g b) a₀ (a₀ - d₀) b))))) ∧
    ∃ V : Measure ℝ, IsProbabilityMeasure V ∧ V (Iio 0) = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V =
        exp (-(V₀ * u₁ * θ ^ ((a₀ - d₀) / (a₀ - d₀ + b)) * firstConst (g b) a₀ (a₀ - d₀) b))) ∧
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V))) ∧
      IsStable V ((a₀ - d₀) / (a₀ - d₀ + b)) ∧
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ v in atTop,
        C₁ * v ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) ≤ V.real (Ioi v) ∧
          V.real (Ioi v) ≤ C₂ * v ^ (-((a₀ - d₀) / (a₀ - d₀ + b))) := by
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlb : 0 < a₀ - d₀ + b := by linarith
  set α : ℝ := (a₀ - d₀) / (a₀ - d₀ + b)
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hα1 : α < 1 := (div_lt_one hlb).2 (by linarith)
  set C : ℝ := V₀ * u₁ * firstConst (g b) a₀ (a₀ - d₀) b
  have hc1_pos : 0 < firstConst (g b) a₀ (a₀ - d₀) b := by
    unfold firstConst
    have h1 : 0 < ((a₀ + b) / (a₀ - d₀ + b)) ^ (-b / (a₀ - d₀ + b)) :=
      Real.rpow_pos_of_pos (div_pos (by linarith) hlb) _
    have h2 : 0 < Gamma α := Real.Gamma_pos_of_pos hα0
    have h3 : 0 < Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hC : 0 < C := mul_pos (mul_pos hV₀ hu₁) hc1_pos
  have hlap : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun t : ℝ => ∫ n : ℕ, exp (-(θ * firstScale a₀ d₀ b t * n))
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop
        (𝓝 (exp (-(V₀ * u₁ * θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b)))) := by
    intro θ hθ
    rcases hθ.eq_or_lt with rfl | hθpos
    · rw [Real.zero_rpow hα0.ne']
      simp only [zero_mul, mul_zero, neg_zero, exp_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have : IsFiniteMeasure (firstClusterIntensity V₀ a₀ d₀ u₁ b g t) :=
        isFiniteMeasure_firstClusterIntensity hV₀ hd₀ hda hu₁ hb ht.le hgm hg
      have : IsProbabilityMeasure (firstGenerationLaw V₀ a₀ d₀ u₁ b g t) :=
        isProbabilityMeasure_compoundPoissonLaw
      simp
    · have hexp := tendsto_laplace_exponent hV₀ hd₀ hda hu₁ hb hθpos hgm hg hgc
      have hcont := (Real.continuous_exp.tendsto _).comp hexp.neg
      refine hcont.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have : IsFiniteMeasure (firstClusterIntensity V₀ a₀ d₀ u₁ b g t) :=
        isFiniteMeasure_firstClusterIntensity hV₀ hd₀ hda hu₁ hb ht.le hgm hg
      exact (integral_exp_neg_compoundPoissonLaw
        (r := θ * firstScale a₀ d₀ b t) (mul_nonneg hθpos.le (firstScale_pos ht).le)).symm
  -- Pushforward laws ν_t = (firstGenerationLaw ... t).map (fun n => S(t) * n)
  let ν : ℝ → Measure ℝ := fun t =>
    (firstGenerationLaw V₀ a₀ d₀ u₁ b g t).map (fun n : ℕ => firstScale a₀ d₀ b t * n)
  have hν_prob : ∀ᶠ t in atTop, IsProbabilityMeasure (ν t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have : IsFiniteMeasure (firstClusterIntensity V₀ a₀ d₀ u₁ b g t) :=
      isFiniteMeasure_firstClusterIntensity hV₀ hd₀ hda hu₁ hb ht.le hgm hg
    have : IsProbabilityMeasure (firstGenerationLaw V₀ a₀ d₀ u₁ b g t) :=
      isProbabilityMeasure_compoundPoissonLaw
    exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_supp : ∀ᶠ t in atTop, ν t (Iio 0) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hempty : (fun n : ℕ => firstScale a₀ d₀ b t * n) ⁻¹' Iio 0 = ∅ := by
      ext n; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact mul_nonneg (firstScale_pos ht).le (Nat.cast_nonneg n)
    rw [hempty, measure_empty]
  have hν_lap : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun t => ∫ x, exp (-(θ * x)) ∂(ν t)) atTop (𝓝 (exp (-(C * θ ^ α)))) := by
    intro θ hθ
    have h1 := hlap θ hθ
    have heq : exp (-(C * θ ^ α)) =
        exp (-(V₀ * u₁ * θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b)) := by
      dsimp [C]; congr 1; ring
    rw [heq]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    rw [integral_map (by fun_prop) (by fun_prop)]
    congr 1; funext n; ring_nf
  obtain ⟨V, hVprob, hVsupp, hVlap, hVweak⟩ :=
    exists_weak_limit_of_laplace_tendsto hα0 hν_prob hν_supp hν_lap
  have hVlap' : ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V =
      exp (-(V₀ * u₁ * θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b)) := by
    intro θ hθ
    rw [hVlap θ hθ]
    dsimp [C]; congr 1; ring
  have hVweak' : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
      ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V)) := by
    intro φ
    refine (hVweak φ).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    exact integral_map (by fun_prop) φ.continuous.aestronglyMeasurable
  exact ⟨hlap, V, hVprob, hVsupp, hVlap', hVweak',
    isStable_of_laplace_eq hα0 hα1 hVsupp hVlap,
    tail_bounds_of_laplace_eq hC hα0 hα1 hVsupp hVlap⟩

/-- **Poisson point-process limit of the first generation (Theorem 3).** Under the hypotheses
of `firstGeneration_laplace_limit` (`V₀ > 0`, `0 ≤ d₀ < a₀`, `u₁ > 0`, `b > 0`, `g` measurable
with `0 ≤ g ≤ G` on `[0, b]`, continuous at `b` from the left, `g(b) > 0`), write
`λ₀ = a₀ - d₀`, `α = λ₀ / (λ₀ + b)`, `S(t) = firstScale a₀ d₀ b t`,
`A = poissonConst (g b) a₀ λ₀ b · u₁ · V₀` and `η_t = firstClusterIntensity V₀ a₀ d₀ u₁ b g t`
for the intensity of the first-generation clone sizes. Then:

* for every `z > 0`, the expected number `η_t {n | z < S(t) n}` of clones contributing more
  than `z` to `S(t) Z₁(t)` tends to `A z^{-α}`;
* every probability law `V₁` on `ℝ` to which `S(t) Z₁(t)` converges in distribution (tested
  against bounded continuous functions) has, for every `θ ≥ 0`, the Laplace transform
  `∫ e^{-θ v} dV₁(v) = exp(-∫ (1 - e^{-θ z}) dμ(z))` of the sum of the points of a Poisson
  process with mean measure `μ = poissonMeanMeasure A α`, for which `μ(z, ∞) = A z^{-α}`.

Source: R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010);
arXiv:1003.1927, Section 1.1, Theorem 3; proof and the constant `A_1(λ₀, b)` in Section 3. -/
public theorem firstGeneration_poisson_limit {V₀ a₀ d₀ u₁ b G : ℝ} {g : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hd₀ : 0 ≤ d₀) (hda : d₀ < a₀) (hu₁ : 0 < u₁) (hb : 0 < b)
    (hgm : Measurable g) (hg : ∀ x ∈ Icc 0 b, 0 ≤ g x ∧ g x ≤ G)
    (hgc : ContinuousWithinAt g (Iic b) b) (hgb : 0 < g b) :
    (∀ z : ℝ, 0 < z → Tendsto (fun t : ℝ =>
        firstClusterIntensity V₀ a₀ d₀ u₁ b g t {n : ℕ | z < firstScale a₀ d₀ b t * n}) atTop
      (𝓝 (ENNReal.ofReal (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ *
        z ^ (-((a₀ - d₀) / (a₀ - d₀ + b))))))) ∧
    ∀ V : Measure ℝ, IsProbabilityMeasure V →
      (∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t : ℝ => ∫ n : ℕ, φ (firstScale a₀ d₀ b t * n)
        ∂(firstGenerationLaw V₀ a₀ d₀ u₁ b g t)) atTop (𝓝 (∫ v, φ v ∂V))) →
      ∀ θ : ℝ, 0 ≤ θ → ∫ v, exp (-(θ * v)) ∂V = exp (-∫ z, (1 - exp (-(θ * z)))
        ∂(poissonMeanMeasure (poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀)
          ((a₀ - d₀) / (a₀ - d₀ + b)))) := by
  refine ⟨fun z hz => tendsto_firstClusterIntensity_tail hV₀ hd₀ hda hu₁ hb hz hgm hg hgc, ?_⟩
  intro V hVprob hVweak θ hθ
  have hl₀ : 0 < a₀ - d₀ := sub_pos.2 hda
  have hlb : 0 < a₀ - d₀ + b := by linarith
  set α : ℝ := (a₀ - d₀) / (a₀ - d₀ + b)
  have hα0 : 0 < α := div_pos hl₀ hlb
  have hα1 : α < 1 := (div_lt_one hlb).2 (by linarith)
  obtain ⟨hlap, V₁, _, hV₁supp, hV₁lap, hV₁weak, _, _⟩ :=
    firstGeneration_laplace_limit hV₀ hd₀ hda hu₁ hb hgm hg hgc hgb
  -- V has V (Iio 0) = 0 and the same integrals against all bounded continuous functions as V₁
  have hVsupp : V (Iio 0) = 0 := by
    let ν : ℝ → Measure ℝ := fun t =>
      (firstGenerationLaw V₀ a₀ d₀ u₁ b g t).map (fun n : ℕ => firstScale a₀ d₀ b t * n)
    have hν0 : ∀ᶠ t in atTop, ν t (Iio 0) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
      have hempty : (fun n : ℕ => firstScale a₀ d₀ b t * n) ⁻¹' Iio 0 = ∅ := by
        ext n; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact mul_nonneg (firstScale_pos ht).le (Nat.cast_nonneg n)
      rw [hempty, measure_empty]
    have hνweak : ∀ φ : ℝ →ᵇ ℝ, Tendsto (fun t => ∫ x, φ x ∂(ν t)) atTop (𝓝 (∫ v, φ v ∂V)) := by
      intro φ
      refine (hVweak φ).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
      exact (integral_map (by fun_prop) φ.continuous.aestronglyMeasurable).symm
    exact measure_Iio_zero_of_weak_limit hν0 hνweak
  have hVlap : ∫ v, exp (-(θ * v)) ∂V =
      exp (-(V₀ * u₁ * θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b)) := by
    rw [← integral_laplaceBCF_of_Iio_zero hVsupp hθ,
      tendsto_nhds_unique (hVweak (laplaceBCF hθ)) (hV₁weak (laplaceBCF hθ)),
      integral_laplaceBCF_of_Iio_zero hV₁supp hθ, hV₁lap θ hθ]
  have hA_nn : 0 ≤ poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ := by
    have h1 : 0 ≤ poissonConst (g b) a₀ (a₀ - d₀) b := by
      unfold poissonConst
      have := Real.rpow_nonneg (div_nonneg hlb.le (by linarith : 0 ≤ a₀ + b)) (b / (a₀ - d₀ + b))
      have := Real.Gamma_nonneg_of_nonneg hα0.le
      positivity
    positivity
  rw [hVlap, integral_poissonMeanMeasure_one_sub_exp hA_nn hα0 hα1 hθ]
  congr 2
  have hpg := poissonConst_mul_Gamma (g b) (a := a₀) (l := a₀ - d₀) (b := b)
    (by linarith) hl₀ hb.le
  calc V₀ * u₁ * θ ^ α * firstConst (g b) a₀ (a₀ - d₀) b
      = V₀ * u₁ * θ ^ α * (poissonConst (g b) a₀ (a₀ - d₀) b * Gamma (1 - α)) := by rw [hpg]
    _ = poissonConst (g b) a₀ (a₀ - d₀) b * u₁ * V₀ * θ ^ α * Gamma (1 - α) := by ring

end WantedExt.Biology.CancerGenomics.RandomFitnessGenerationsWanted
