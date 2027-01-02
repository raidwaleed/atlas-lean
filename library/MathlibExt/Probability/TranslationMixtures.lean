/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! # Finite mixtures of translates and fixed-slope kernel adjustment -/

@[expose] public section

namespace TranslationMixtures

open MeasureTheory Filter Set
open scoped NNReal Topology RealInnerProductSpace

-- Cancel the common characteristic function only at frequencies where it is nonzero.
private theorem weighted_cos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {a : ι → ℝ} {w : ι → ℝ≥0}
    (h : (∑ i, w i • μ.map (· + a i)) = (∑ i, w i) • μ)
    {t : ℝ} (ht : charFun μ t ≠ 0) :
    ∑ i, (w i : ℝ) * Real.cos (a i * t) = ∑ i, (w i : ℝ) := by
  have e := congrArg (fun ν => charFun ν t) h
  simp only [charFun_eq_integral_innerProbChar] at e
  rw [integral_finsetSum_measure (fun i _ =>
    (BoundedContinuousFunction.innerProbChar t).integrable _)] at e
  simp only [integral_smul_nnreal_measure, ← charFun_eq_integral_innerProbChar,
    charFun_map_add_const, Real.inner_apply, NNReal.smul_def, Complex.real_smul] at e
  simp_rw [mul_left_comm _ (charFun μ t)] at e
  rw [← Finset.mul_sum, mul_comm _ (charFun μ t)] at e
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, NNReal.coe_sum] using
    congrArg Complex.re (mul_left_cancel₀ ht e)

/-- For a Borel probability measure on the real line, a finite family of real shifts and
nonnegative weights, the weighted sum of the translated laws equals the total weight times
the original law exactly when each shift of positive weight is zero. No moments are needed.
If the total weight is zero, including for an empty family, both measures vanish and no
shift is constrained.

Derived here. Translations use `MeasureTheory.Measure.map`, the underlying push-forward in
`MeasureTheory.ProbabilityMeasure.map`. -/
theorem fixed_law_iff_zero_shifts (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (a : ι → ℝ) (w : ι → ℝ≥0) :
    let W := ∑ i, w i
    let M := ∑ i, w i • μ.map (· + a i)
    (M = W • μ ↔ ∀ i, 0 < w i → a i = 0) ∧
    (W = 0 → M = 0 ∧ W • μ = 0 ∧ ∀ i, ¬ 0 < w i) := by
  intro W M
  apply And.intro
  case right =>
    intro hW
    have hw (i : ι) : w i = 0 := Finset.sum_eq_zero_iff.mp hW i (Finset.mem_univ i)
    simp [M, hw, hW]
  unfold M W
  constructor
  · intro h i hi
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), charFun μ t ≠ 0 :=
      continuous_charFun.continuousAt.eventually_ne (by simp [charFun_zero])
    have hs : ∀ᶠ t in 𝓝 (0 : ℝ), a i * t ∈ Ioo (-(2 * Real.pi)) (2 * Real.pi) := by
      have hp : 0 < 2 * Real.pi := by positivity
      exact (continuous_const.mul continuous_id).continuousAt.eventually_mem
        (Ioo_mem_nhds (by simpa using neg_neg_of_pos hp) (by simpa using hp))
    have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := eventually_mem_nhdsWithin
    obtain ⟨t, ht, hμ, hl, hu⟩ := (hne.and ((hn.and hs).filter_mono nhdsWithin_le_nhds)).exists
    have bound (j : ι) (_ : j ∈ Finset.univ) : (w j : ℝ) * Real.cos (a j * t) ≤ w j :=
      mul_le_of_le_one_right (w j).coe_nonneg (Real.cos_le_one _)
    have hi' : 0 < (w i : ℝ) := hi
    have eq := (Finset.sum_eq_sum_iff_of_le bound).mp (weighted_cos h hμ) i (Finset.mem_univ _)
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt hl hu).mp ((mul_eq_left₀ hi'.ne').mp eq)
    exact (mul_eq_zero.mp hz).resolve_right ht
  · intro h
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    simp [h i (pos_of_ne_zero hi)]

/-- Fix an observed summary `s₀` and `n` simulated summaries `s i` in real Euclidean
`q`-space, a nonnegative tolerance `ε` and a nonnegative kernel `K` supported on `[0, ε]`.
Weight each parameter `t i` by the kernel at the distance of its summary from `s₀`. Adjust
it by subtracting the inner product of the slope with the summary displacement. Zero slope
gives the unnormalized rejection pairs, even at zero total weight.

Suppose the conditional laws `P x` throughout the closed tolerance window are the laws of
`g x` plus an error with common probability law `μ` on the real line, without moment
assumptions. For fixed slope `b`, the weighted sum of the adjusted laws over positive-weight
indices equals the total weight times `P s₀` exactly when each positive-weight increment of
`g` equals the corresponding slope correction. At zero total weight both measures vanish,
the condition is vacuous and no rescaling gives a probability law. For an affine `g` on the
window, adjustment by its slope gives `P s₀` at each positive-weight index separately.

Derived here. The closed window is the rejection ABC convention. The law after adjustment
uses the push-forward convention of `MeasureTheory.ProbabilityMeasure.map`. -/
theorem fixed_slope_kernel_adjustment {q : ℕ} (s₀ : EuclideanSpace ℝ (Fin q))
    {n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin q)) (ε : ℝ) (hε : 0 ≤ ε)
    (K : ℝ → ℝ≥0) (hK : Function.support K ⊆ Icc 0 ε) :
    let w := fun i => K ‖s i - s₀‖
    let W := ∑ i, w i
    ∀ (t : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin q)),
    let adjust := fun (c : EuclideanSpace ℝ (Fin q)) i (x : ℝ) => x - ⟪c, s i - s₀⟫
    let sample := fun c i => (adjust c i (t i), w i)
    sample 0 = (fun i => (t i, w i)) ∧
    ∀ (P : EuclideanSpace ℝ (Fin q) → Measure ℝ) (g : EuclideanSpace ℝ (Fin q) → ℝ)
      (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∀ x, ‖x - s₀‖ ≤ ε → P x = μ.map (g x + ·)) →
    let Q := fun c i => (P (s i)).map (adjust c i)
    let M := ∑ i with 0 < w i, w i • Q b i
    (M = W • P s₀ ↔ ∀ i, 0 < w i → g (s i) - g s₀ = ⟪b, s i - s₀⟫) ∧
    (W = 0 → M = 0 ∧ W • P s₀ = 0 ∧ (∀ i, ¬ 0 < w i) ∧
      ¬ ∃ c : ℝ≥0, IsProbabilityMeasure (c • M)) ∧
    ∀ (α : ℝ) (β : EuclideanSpace ℝ (Fin q)),
      (∀ x, ‖x - s₀‖ ≤ ε → g x = α + ⟪β, x - s₀⟫) → ∀ i, 0 < w i → Q β i = P s₀ := by
  intro w W t b adjust sample
  refine ⟨by simp [sample, adjust], ?_⟩
  intro P g μ hμ hP Q M
  have center : ‖s₀ - s₀‖ ≤ ε := by simpa using hε
  have window (i : Fin n) (hi : 0 < w i) : ‖s i - s₀‖ ≤ ε :=
    (hK (Function.mem_support.mpr hi.ne')).2
  have : IsProbabilityMeasure (P s₀) := by rw [hP _ center]; infer_instance
  let δ := fun (c : EuclideanSpace ℝ (Fin q)) i => g (s i) - g s₀ - ⟪c, s i - s₀⟫
  have translate (c : EuclideanSpace ℝ (Fin q)) (i : Fin n) (hi : 0 < w i) :
      Q c i = (P s₀).map (· + δ c i) := by
    dsimp only [Q, adjust, δ]
    rw [hP _ (window i hi), hP _ center, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext e
    simp only [Function.comp_apply]
    ring
  have mixture : M = ∑ i, w i • (P s₀).map (· + δ b i) := by
    unfold M
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : 0 < w i
    · rw [ite_eq_left hi, translate b i hi]
    rw [ite_eq_right hi, nonpos_iff_eq_zero.mp (not_lt.mp hi), zero_smul]
  rw [mixture]
  obtain ⟨criterion, zero⟩ := fixed_law_iff_zero_shifts (P s₀) (δ b) w
  refine ⟨by simpa only [δ, sub_eq_zero] using criterion, ?_, ?_⟩
  · intro hW
    obtain ⟨hm, hzero, hz⟩ := zero hW
    exact ⟨hm, hzero, hz, by simp [hm, isProbabilityMeasure_iff]⟩
  · intro α β hg i hi
    have he : δ β i = 0 := by simp [δ, hg _ (window i hi), hg _ center]
    rw [translate β i hi, he]
    simp

end TranslationMixtures
