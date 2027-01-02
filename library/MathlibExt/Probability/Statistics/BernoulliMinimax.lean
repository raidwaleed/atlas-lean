/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Constructions.Pi

import MathlibExt.Probability.Statistics.LeCamTwoPoint
import MathlibExt.InformationTheory.ProductKLPinsker
import MathlibExt.InformationTheory.BinaryRelativeEntropy

/-!
# Minimax lower bounds for estimating a Bernoulli mean

Observe `n` independent flips of a coin with unknown bias `p ∈ [0, 1]`, that is, a sample from
the product law `Ber(p)^⊗n` on `Fin n → Bool`. A (possibly randomised) real-valued estimator is a
Markov kernel `κ` from `Fin n → Bool` to `ℝ`; its output law under `p` is `κ ∘ₘ Ber(p)^⊗n`.
Every such estimator has worst-case squared risk at least `1 / (72 n)` and worst-case absolute
risk at least `1 / (12 √n)`. For `n = 0` both bounds read `0` (Lean's `1 / 0 = 0`).

## Main result

* `bernoulli_mean_minimax_lower_bound`: both bounds, for every `n` and every Markov kernel.

## Proof

For `n ≥ 1`, Le Cam's two-point method (`mul_one_sub_totalVariationDist_le_two_mul_max`) is
applied to the output laws at the biases `1/2` and `1/2 + δ`, `δ = 1 / (3 √n)`. Data processing
(`totalVariationDist_comp_le_self`) bounds their total variation by that of the `n`-flip laws,
and the product Pinsker bound (`klDiv_pi_eq_sum_and_tv_le`) together with
`log x ≤ x - 1` gives `TV ≤ √(n · KL / 2) ≤ 1/2`, since
`n · KL = -(n/2) log (1 - 4δ²) ≤ 2nδ² / (1 - 4δ²) ≤ 2/5` (using `nδ² = 1/9` and `δ ≤ 1/3`).
The two-point bound then gives worst-case risks at least `δ² (1 - TV) / 4 ≥ 1 / (72 n)` (squared
loss, `α = 2`) and `δ (1 - TV) / 2 ≥ 1 / (12 √n)` (absolute loss, `α = 1`); for `n = 0` both
right-hand sides are `0`.

## References

* Lucien Le Cam, "Convergence of Estimates Under Dimensionality Restrictions", The Annals of
  Statistics 1(1), 1973 (not read; unverified).
* Alexandre B. Tsybakov, "Introduction to Nonparametric Estimation", Springer, 2009
  (not read; unverified).
-/

open MeasureTheory ProbabilityTheory ENNReal
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.Statistics.LeCamTwoPoint
open MathlibExt.InformationTheory.DobrushinContraction

namespace MathlibExt.Probability.Statistics.BernoulliMinimax

/-- Le Cam's two-point bound for a randomised real-valued estimator `κ` of a parameter in
`[0, 1]`, with the risk's supremum over all parameters on the right. -/
private lemma two_point {Ω : Type*} [MeasurableSpace Ω] (P : unitInterval → Measure Ω)
    [∀ p, IsProbabilityMeasure (P p)] (κ : Kernel Ω ℝ) [IsMarkovKernel κ]
    (ℓ : ℝ → ℝ → ℝ≥0∞) (hℓ : ∀ θ, Measurable (ℓ θ)) (α : ℝ≥0∞) (θ₀ θ₁ : unitInterval)
    (htri : ∀ t, ℓ θ₀ θ₁ ≤ α * (ℓ θ₀ t + ℓ θ₁ t)) :
    ℓ θ₀ θ₁ * ENNReal.ofReal (1 - totalVariationDist (P θ₀) (P θ₁)) ≤
      2 * α * ⨆ p : unitInterval, ∫⁻ y, ℓ p y ∂(κ ∘ₘ P p) := by
  calc ℓ θ₀ θ₁ * ENNReal.ofReal (1 - totalVariationDist (P θ₀) (P θ₁))
      ≤ ℓ θ₀ θ₁ * ENNReal.ofReal (1 - totalVariationDist (κ ∘ₘ P θ₀) (κ ∘ₘ P θ₁)) := by
        gcongr
        exact totalVariationDist_comp_le_self κ _ _
    _ ≤ 2 * α * max (∫⁻ y, ℓ θ₀ y ∂(κ ∘ₘ P θ₀)) (∫⁻ y, ℓ θ₁ y ∂(κ ∘ₘ P θ₁)) :=
        mul_one_sub_totalVariationDist_le_two_mul_max _ _ ℓ θ₀ θ₁ α htri id (hℓ θ₀) (hℓ θ₁)
    _ ≤ _ := by
        gcongr
        exact max_le (le_iSup (fun p : unitInterval => ∫⁻ y, ℓ p y ∂(κ ∘ₘ P p)) θ₀)
          (le_iSup (fun p : unitInterval => ∫⁻ y, ℓ p y ∂(κ ∘ₘ P p)) θ₁)

/-- If `0 < b < 1` and `n · KL(Ber(a) ‖ Ber(b)) ≤ 1/2`, then the `n`-flip laws are within total
variation `1/2`. -/
private lemma totalVariationDist_pi_le_half (n : ℕ) {a b : unitInterval} (hb0 : 0 < (b : ℝ))
    (hb1 : (b : ℝ) < 1)
    (hkl : (n : ℝ) * ((a : ℝ) * Real.log (a / (b : ℝ)) +
      (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b : ℝ)))) ≤ 1 / 2) :
    totalVariationDist (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false a)
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false b) ≤ 1 / 2 := by
  have hb0' : b ≠ 0 := fun h => by simp [h] at hb0
  have hb1' : b ≠ 1 := fun h => by simp [h] at hb1
  have hsupp : (bernoulliMeasure true false a).toPMF.support ⊆
      (bernoulliMeasure true false b).toPMF.support := by
    intro x _
    rw [PMF.mem_support_iff, Measure.toPMF_apply]
    cases x
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
        (by simp)]
      simp only [ne_eq, ENNReal.coe_eq_zero]
      intro h
      have h' := congrArg (fun x : NNReal => (x : ℝ)) h
      simp only [unitInterval.coe_toNNReal, NNReal.coe_zero, unitInterval.coe_symm_eq] at h'
      linarith
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
        (by simp)]
      simp only [ne_eq, ENNReal.coe_eq_zero]
      intro h
      have h' := congrArg (fun x : NNReal => (x : ℝ)) h
      simp only [unitInterval.coe_toNNReal, NNReal.coe_zero] at h'
      linarith
  have h := (_root_.InformationTheory.klDiv_pi_eq_sum_and_tv_le.{0, 0}.2 n _ _ hsupp).2
  simp only [Measure.toPMF_toMeasure] at h
  refine h.trans ?_
  have hKL : _root_.InformationTheory.klDiv (bernoulliMeasure true false a)
      (bernoulliMeasure true false b) = MathlibExt.InformationTheory.binaryRelativeEntropy a b :=
    rfl
  rw [hKL, MathlibExt.InformationTheory.binaryRelativeEntropy_eq_ofReal a b
    (fun h => absurd h hb0') (fun h => absurd h hb1'), ENNReal.toReal_ofReal']
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hhalf]
  refine Real.sqrt_le_sqrt ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_total 0 ((a : ℝ) * Real.log (a / (b : ℝ)) +
      (1 - (a : ℝ)) * Real.log ((1 - (a : ℝ)) / (1 - (b : ℝ)))) with hK | hK
  · rw [max_eq_left hK]
    linarith
  · rw [max_eq_right hK]
    norm_num

/-- **Minimax lower bounds for estimating a Bernoulli mean.** Let `n` be a natural number and
let `κ` be any Markov kernel from `Fin n → Bool` to `ℝ` (a possibly randomised estimator mapping
`n` coin flips to a real number; a deterministic estimator `T` is the kernel
`Kernel.deterministic T`, and every map from the finite discrete space `Fin n → Bool` to `ℝ` is
measurable). For a bias `p ∈ [0, 1]` the flips have the product law
`Ber(p)^⊗n = Measure.pi fun _ ↦ bernoulliMeasure true false p` (each flip is `true` with
probability `p`), and the estimate has law `κ ∘ₘ Ber(p)^⊗n`. Then
`sup_{p ∈ [0,1]} E_p[(p̂ - p)²] ≥ 1 / (72 n)` and `sup_{p ∈ [0,1]} E_p |p̂ - p| ≥ 1 / (12 √n)`.

The expectations are lower Lebesgue integrals in `[0, ∞]` of the nonnegative losses, so no
integrability is assumed (a risk may be `∞`), and the suprema are taken in `[0, ∞]`; the bounds
enter through `ENNReal.ofReal`. The usual statement assumes `n ≥ 1`; Lean does not need it,
because for `n = 0` both right-hand sides are `1 / 0 = 0` in `ℝ` and the bounds are trivial.

Sources: Lucien Le Cam, "Convergence of Estimates Under Dimensionality Restrictions", The Annals
of Statistics 1(1), 1973 (not read; unverified); Alexandre B. Tsybakov, "Introduction to
Nonparametric Estimation", Springer, 2009 (not read; unverified). -/
public theorem bernoulli_mean_minimax_lower_bound (n : ℕ) (κ : Kernel (Fin n → Bool) ℝ)
    [IsMarkovKernel κ] :
    ENNReal.ofReal (1 / (72 * n)) ≤ ⨆ p : unitInterval, ∫⁻ y, ENNReal.ofReal ((y - p) ^ 2)
        ∂(κ ∘ₘ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) ∧
      ENNReal.ofReal (1 / (12 * Real.sqrt n)) ≤ ⨆ p : unitInterval, ∫⁻ y, ENNReal.ofReal |y - p|
        ∂(κ ∘ₘ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set P : unitInterval → Measure (Fin n → Bool) :=
    fun p ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn1
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  set δ : ℝ := 1 / (3 * Real.sqrt n) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 3 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnδ : (n : ℝ) * δ ^ 2 = 1 / 9 := by
    rw [hδ, div_pow, mul_pow, hsq]
    field_simp
    ring
  let θ₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let θ₁ : unitInterval := ⟨1 / 2 + δ, by linarith, by linarith⟩
  have hθ₀ : (θ₀ : ℝ) = 1 / 2 := rfl
  have hθ₁ : (θ₁ : ℝ) = 1 / 2 + δ := rfl
  -- The divergence of the two `n`-flip laws is at most `2/5 ≤ 1/2`.
  have hkl : (n : ℝ) * ((θ₀ : ℝ) * Real.log (θ₀ / (θ₁ : ℝ)) +
      (1 - (θ₀ : ℝ)) * Real.log ((1 - (θ₀ : ℝ)) / (1 - (θ₁ : ℝ)))) ≤ 1 / 2 := by
    rw [hθ₀, hθ₁]
    set u : ℝ := 1 / 2 / (1 / 2 + δ) with hu
    set v : ℝ := (1 - 1 / 2) / (1 - (1 / 2 + δ)) with hv
    have hu0 : 0 < u := by rw [hu]; apply div_pos <;> linarith
    have hv0 : 0 < v := by rw [hv]; apply div_pos <;> linarith
    have hK : 1 / 2 * Real.log u + (1 - 1 / 2) * Real.log v = 1 / 2 * Real.log (u * v) := by
      rw [Real.log_mul hu0.ne' hv0.ne']
      ring
    have h4 : 0 < 1 - 4 * δ ^ 2 := by nlinarith
    have huv : u * v = 1 / (1 - 4 * δ ^ 2) := by
      have hprod : (1 / 2 + δ) * (1 - (1 / 2 + δ)) = (1 - 4 * δ ^ 2) / 4 := by ring
      rw [hu, hv, div_mul_div_comm, hprod]
      field_simp
      norm_num
    have hlog := Real.log_le_sub_one_of_pos (mul_pos hu0 hv0)
    rw [hK]
    have hb : (n : ℝ) * (u * v - 1) ≤ 1 := by
      have hδ2 : δ ^ 2 ≤ 1 / 9 := by nlinarith
      rw [huv, div_sub_one h4.ne', mul_div_assoc', div_le_one h4]
      nlinarith
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have htv : totalVariationDist (P θ₀) (P θ₁) ≤ 1 / 2 :=
    totalVariationDist_pi_le_half n (by rw [hθ₁]; linarith) (by rw [hθ₁]; linarith) hkl
  have hgap : (1 / 2 : ℝ) ≤ 1 - totalVariationDist (P θ₀) (P θ₁) := by linarith
  constructor
  · -- Squared loss, `α = 2`.
    have htri : ∀ t : ℝ, ENNReal.ofReal (((θ₁ : ℝ) - θ₀) ^ 2) ≤
        2 * (ENNReal.ofReal ((t - θ₀) ^ 2) + ENNReal.ofReal ((t - θ₁) ^ 2)) := by
      intro t
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (2 * t - θ₀ - θ₁)])
    have h := two_point P κ (fun θ t => ENNReal.ofReal ((t - θ) ^ 2))
      (fun θ => by fun_prop) 2 θ₀ θ₁ htri
    have key : 4 * ENNReal.ofReal (1 / (72 * n)) ≤ ENNReal.ofReal (((θ₁ : ℝ) - θ₀) ^ 2) *
        ENNReal.ofReal (1 - totalVariationDist (P θ₀) (P θ₁)) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [hθ₀, hθ₁, add_sub_cancel_left]
      have hδsq : δ ^ 2 = 1 / (9 * n) := by
        field_simp
        linarith
      calc (4 : ℝ) * (1 / (72 * n)) = δ ^ 2 * (1 / 2) := by
            rw [hδsq]
            field_simp
            ring
        _ ≤ δ ^ 2 * (1 - totalVariationDist (P θ₀) (P θ₁)) := by gcongr
    have h4 : 4 * ENNReal.ofReal (1 / (72 * n)) ≤ 4 * ⨆ p : unitInterval,
        ∫⁻ y, ENNReal.ofReal ((y - p) ^ 2) ∂(κ ∘ₘ P p) :=
      key.trans (h.trans (le_of_eq (by ring)))
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h4
  · -- Absolute loss, `α = 1`.
    have htri : ∀ t : ℝ, ENNReal.ofReal |(θ₁ : ℝ) - θ₀| ≤
        1 * (ENNReal.ofReal |t - θ₀| + ENNReal.ofReal |t - θ₁|) := by
      intro t
      rw [one_mul, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |(θ₁ : ℝ) - θ₀| ≤ |(θ₁ : ℝ) - t| + |t - θ₀| := abs_sub_le _ _ _
        _ = |t - θ₀| + |t - θ₁| := by rw [abs_sub_comm (θ₁ : ℝ) t, add_comm]
    have h := two_point P κ (fun θ t => ENNReal.ofReal |t - θ|)
      (fun θ => by fun_prop) 1 θ₀ θ₁ htri
    have key : 2 * ENNReal.ofReal (1 / (12 * Real.sqrt n)) ≤ ENNReal.ofReal |(θ₁ : ℝ) - θ₀| *
        ENNReal.ofReal (1 - totalVariationDist (P θ₀) (P θ₁)) := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [hθ₀, hθ₁, add_sub_cancel_left, abs_of_pos hδpos]
      calc (2 : ℝ) * (1 / (12 * Real.sqrt n)) = δ * (1 / 2) := by
            rw [hδ]
            field_simp
            ring
        _ ≤ δ * (1 - totalVariationDist (P θ₀) (P θ₁)) := by gcongr
    have h2 : 2 * ENNReal.ofReal (1 / (12 * Real.sqrt n)) ≤ 2 * ⨆ p : unitInterval,
        ∫⁻ y, ENNReal.ofReal |y - p| ∂(κ ∘ₘ P p) :=
      key.trans (h.trans (le_of_eq (by ring)))
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

end MathlibExt.Probability.Statistics.BernoulliMinimax
