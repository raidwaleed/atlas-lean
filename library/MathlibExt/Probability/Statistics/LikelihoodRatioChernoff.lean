/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellingerDistance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The likelihood-ratio Chernoff bound

Let `p` and `q` be probability distributions on a countable set `X`, with Bhattacharyya
coefficient `BC(p, q) = ∑ₓ √(p(x) q(x))`, and let `x₁, …, xₙ` be independent samples from `p`.
The probability that the likelihood of `q` is at least that of `p`,
`∏ᵢ p(xᵢ) ≤ ∏ᵢ q(xᵢ)`, is at most `BC(p, q)ⁿ`, which is at most `exp(-n h²(p, q))` for the
squared Hellinger distance `h²(p, q) = 1 - BC(p, q)`.

## Main results

* `likelihood_ratio_chernoff_bound`: for a countable `X` whose singletons are measurable,
  distributions `p` and `q` on `X`, and `n` independent, almost everywhere measurable random
  variables with law `p` on a probability space, the squared Hellinger distance of the measures
  of `p` and `q` (`hellingerDist`) is `1 - BC(p, q)`, and
  `Pr[∏ᵢ p(Yᵢ) ≤ ∏ᵢ q(Yᵢ)] ≤ BC(p, q)ⁿ ≤ exp(-n h²(p, q))`.

## Implementation notes

The joint law of the samples is the product measure of `n` copies of `p` (independence). On the
event, `∏ᵢ p(xᵢ) ≤ √(∏ᵢ p(xᵢ) ∏ᵢ q(xᵢ)) = ∏ᵢ √(p(xᵢ) q(xᵢ))`, so summing over the countable set
`Xⁿ` bounds the probability by `∑_{x ∈ Xⁿ} ∏ᵢ √(p(xᵢ) q(xᵢ)) = BC(p, q)ⁿ`. The usual proof
applies Markov's inequality to `√(∏ᵢ q(xᵢ)/p(xᵢ))`; the estimate here is the same, written
without dividing by masses that may vanish. The Hellinger identity comes from
`hellingerDist_withDensity` with the counting measure as reference, and the last bound from
`1 - h² ≤ exp(-h²)`. The pointwise step is the one of `InformationTheory.pairwise_error_le`,
which bounds the one-sample mass `∑_{p(x) ≤ q(x)} p(x)` by `∑ₓ √(p(x) q(x))` for nonnegative
vectors on a finite alphabet; here the alphabet `Xⁿ` may be infinite and the sums are
`tsum`s.

## References

* C. L. Canonne, *Topics and Techniques in Distribution Testing: A Biased but Representative
  Sample*, Foundations and Trends in Communications and Information Theory (2022)
  (not read; unverified).
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009)
  (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.LikelihoodRatioChernoff

open MeasureTheory ProbabilityTheory MathlibExt.Probability.HellingerDistance
open scoped ENNReal

variable {X : Type*}

-- The measure of a distribution has the distribution as density with respect to the counting
-- measure.
private theorem toMeasure_eq_count_withDensity [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) : p.toMeasure = Measure.count.withDensity (fun x => p x) := by
  ext s hs
  rw [withDensity_apply _ hs, PMF.toMeasure_apply_eq_tsum, ← lintegral_indicator hs,
    lintegral_count]

private theorem summable_toReal (p : PMF X) : Summable fun x => (p x).toReal :=
  ENNReal.summable_toReal (by simp)

private theorem tsum_toReal (p : PMF X) : ∑' x, (p x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top _ x), PMF.tsum_coe, ENNReal.toReal_one]

private theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sqrt_nonneg (a * b)
  nlinarith [sq_nonneg (a - b), sq_nonneg (√(a * b) - (a + b) / 2)]

private theorem summable_sqrt (p q : PMF X) :
    Summable fun x => √((p x).toReal * (q x).toReal) :=
  Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _)
    (fun _ => sqrt_mul_le_half_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (((summable_toReal p).add (summable_toReal q)).div_const 2)

-- The squared Hellinger distance of two distributions on a countable set is one minus their
-- Bhattacharyya coefficient.
private theorem hellingerDist_sq_eq [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (p q : PMF X) :
    hellingerDist p.toMeasure q.toMeasure ^ 2 = 1 - ∑' x, √((p x).toReal * (q x).toReal) := by
  have hsq : ∀ x, (√((p x).toReal) - √((q x).toReal)) ^ 2 =
      (p x).toReal + (q x).toReal - 2 * √((p x).toReal * (q x).toReal) := by
    intro x
    rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
      Real.sqrt_mul ENNReal.toReal_nonneg]
    ring
  have hsum : Summable fun x => (√((p x).toReal) - √((q x).toReal)) ^ 2 := by
    simp_rw [hsq]
    exact ((summable_toReal p).add (summable_toReal q)).sub ((summable_sqrt p q).mul_left 2)
  have hint : Integrable (fun x => (√((p x).toReal) - √((q x).toReal)) ^ 2) Measure.count :=
    integrable_count_iff.2 (hsum.congr fun _ => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  rw [toMeasure_eq_count_withDensity p, toMeasure_eq_count_withDensity q,
    hellingerDist_withDensity (Measurable.of_discrete) (Measurable.of_discrete)
      (ae_of_all _ fun x => p.apply_ne_top x) (ae_of_all _ fun x => q.apply_ne_top x),
    Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)),
    integral_countable hint]
  simp only [count_real_singleton, one_smul]
  simp_rw [hsq]
  rw [Summable.tsum_sub ((summable_toReal p).add (summable_toReal q))
      ((summable_sqrt p q).mul_left 2),
    Summable.tsum_add (summable_toReal p) (summable_toReal q), tsum_mul_left, tsum_toReal,
    tsum_toReal]
  ring

-- Sums of products over `Xⁿ` factor.
private theorem tsum_pi_prod (b : X → ℝ≥0∞) :
    ∀ n : ℕ, ∑' x : Fin n → X, ∏ i, b (x i) = (∑' y, b y) ^ n
  | 0 => by simp
  | n + 1 => by
    have hcons : ∀ c : X × (Fin n → X),
        ∏ i, b ((Fin.consEquiv fun _ : Fin (n + 1) => X) c i) = b c.1 * ∏ i, b (c.2 i) := by
      intro c
      simp [Fin.consEquiv, Fin.prod_univ_succ]
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => X).tsum_eq, pow_succ', ← tsum_pi_prod b n,
      ← ENNReal.tsum_mul_right]
    simp_rw [hcons]
    exact (tsum_prod (f := fun (y : X) (x : Fin n → X) => b y * ∏ i, b (x i))).trans
      (tsum_congr fun y => ENNReal.tsum_mul_left)

-- The bound for the product measure.
private theorem pi_le_ofReal_pow [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (p q : PMF X) (n : ℕ) :
    Measure.pi (fun _ : Fin n => p.toMeasure)
        {x | ∏ i, (p (x i)).toReal ≤ ∏ i, (q (x i)).toReal} ≤
      ENNReal.ofReal ((∑' y, √((p y).toReal * (q y).toReal)) ^ n) := by
  set E := {x : Fin n → X | ∏ i, (p (x i)).toReal ≤ ∏ i, (q (x i)).toReal}
  rw [← Measure.tsum_indicator_apply_singleton _ E MeasurableSet.of_discrete]
  calc ∑' x, E.indicator (fun x => Measure.pi (fun _ : Fin n => p.toMeasure) {x}) x
      ≤ ∑' x : Fin n → X, ∏ i, ENNReal.ofReal √((p (x i)).toReal * (q (x i)).toReal) := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx, Measure.pi_singleton]
          simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
          have hp : ∏ i, p (x i) = ENNReal.ofReal (∏ i, (p (x i)).toReal) := by
            rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
            exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_toReal (p.apply_ne_top _)).symm
          rw [hp, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.sqrt_nonneg _]
          refine ENNReal.ofReal_le_ofReal ?_
          have hP : 0 ≤ ∏ i, (p (x i)).toReal :=
            Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
          have hQ : 0 ≤ ∏ i, (q (x i)).toReal :=
            Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
          rw [← Real.sqrt_prod _ fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            Finset.prod_mul_distrib]
          calc ∏ i, (p (x i)).toReal = √((∏ i, (p (x i)).toReal) * ∏ i, (p (x i)).toReal) :=
                (Real.sqrt_mul_self hP).symm
            _ ≤ √((∏ i, (p (x i)).toReal) * ∏ i, (q (x i)).toReal) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hP)
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
    _ = ENNReal.ofReal ((∑' y, √((p y).toReal * (q y).toReal)) ^ n) := by
        rw [tsum_pi_prod (fun y => ENNReal.ofReal √((p y).toReal * (q y).toReal)),
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.sqrt_nonneg _) (summable_sqrt p q),
          ENNReal.ofReal_pow (tsum_nonneg fun _ => Real.sqrt_nonneg _)]

/-- **Likelihood-ratio Chernoff bound.** Let `p` and `q` be probability distributions on a
countable set `X`, whose measurable structure has every singleton measurable (so every subset of
`X` is measurable), and let `BC(p, q) = ∑ₓ √(p(x) q(x))` be their Bhattacharyya coefficient. Then
the squared Hellinger distance `h²(p, q)` of their measures, with `h(p, q)` the value of
`hellingerDist` (normalising constant `½`) on `p.toMeasure` and `q.toMeasure`, is
`h²(p, q) = 1 - BC(p, q)`. Moreover, let
`Y₁, …, Yₙ` be independent random variables on a probability space `(Ω, P)`, almost everywhere
measurable, each with law `p`: an i.i.d. sample of size `n` from `p`. Then

`P[∏ᵢ p(Yᵢ) ≤ ∏ᵢ q(Yᵢ)] ≤ BC(p, q)ⁿ ≤ exp(-n h²(p, q))`.

No relation between `p` and `q` is assumed: points with `p(x) = 0` or `q(x) = 0` are allowed. For
`n = 0` the event is the whole space and both bounds equal `1`. The masses enter as real numbers
(`ENNReal.toReal` of the masses, which are finite).

Source: C. L. Canonne, *Topics and Techniques in Distribution Testing: A Biased but
Representative Sample*, Foundations and Trends in Communications and Information Theory (2022)
(not read; unverified); A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer
(2009) (not read; unverified). -/
theorem likelihood_ratio_chernoff_bound [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (p q : PMF X) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (Y : Fin n → Ω → X) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun Y P) (hlaw : ∀ i, P.map (Y i) = p.toMeasure) :
    hellingerDist p.toMeasure q.toMeasure ^ 2 = 1 - ∑' x, √((p x).toReal * (q x).toReal) ∧
      P.real {ω | ∏ i, (p (Y i ω)).toReal ≤ ∏ i, (q (Y i ω)).toReal} ≤
        (∑' x, √((p x).toReal * (q x).toReal)) ^ n ∧
      (∑' x, √((p x).toReal * (q x).toReal)) ^ n ≤
        Real.exp (-(n * hellingerDist p.toMeasure q.toMeasure ^ 2)) := by
  have hH := hellingerDist_sq_eq p q
  set BC := ∑' x, √((p x).toReal * (q x).toReal)
  have hBC : 0 ≤ BC := tsum_nonneg fun _ => Real.sqrt_nonneg _
  refine ⟨hH, ?_, ?_⟩
  · have hjoint : P.map (fun ω i => Y i ω) = Measure.pi (fun _ : Fin n => p.toMeasure) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map hY).1 hind]
      exact congrArg Measure.pi (funext hlaw)
    have hset : P {ω | ∏ i, (p (Y i ω)).toReal ≤ ∏ i, (q (Y i ω)).toReal} =
        Measure.pi (fun _ : Fin n => p.toMeasure)
          {x | ∏ i, (p (x i)).toReal ≤ ∏ i, (q (x i)).toReal} := by
      rw [← hjoint, Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hY)
        MeasurableSet.of_discrete]
      rfl
    rw [measureReal_def, hset]
    exact ENNReal.toReal_le_of_le_ofReal (pow_nonneg hBC n) (pi_le_ofReal_pow p q n)
  · have h1 : BC ≤ Real.exp (-hellingerDist p.toMeasure q.toMeasure ^ 2) := by
      have := Real.add_one_le_exp (-hellingerDist p.toMeasure q.toMeasure ^ 2)
      linarith
    calc BC ^ n ≤ Real.exp (-hellingerDist p.toMeasure q.toMeasure ^ 2) ^ n :=
          pow_le_pow_left₀ hBC h1 n
      _ = Real.exp (-(n * hellingerDist p.toMeasure q.toMeasure ^ 2)) := by
          rw [← Real.exp_nat_mul]
          ring_nf

end MathlibExt.Probability.Statistics.LikelihoodRatioChernoff
