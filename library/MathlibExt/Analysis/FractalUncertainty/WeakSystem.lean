/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.Regularizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularizing a weakly closed form with prescribed divergence

Test the two weak equations with translates of the same bump, then separate the
commutators from the averages. Only the former depend on the vector being regularized.
-/

open MeasureTheory Complex
open scoped ContDiff ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type} [Fintype ι] {μ : Measure (E × E)}
  [μ.IsAddHaarMeasure] {Φ : E × E → ℝ} {ε : ℝ} {e : OrthonormalBasis ι ℝ E}
  {q : ι → E × E → ℂ} {g : E × E → ℂ}

/-- An `L²` vector with vanishing twisted curl and backward divergence `g` in the weak
sense. Both equations are tested only with smooth compactly supported scalar functions. -/
public structure WeakSystem (μ : Measure (E × E)) (Φ : E × E → ℝ) (e : OrthonormalBasis ι ℝ E)
    (q : ι → E × E → ℂ) (g : E × E → ℂ) : Prop where
  vec : ∀ i, MemLp (q i) 2 μ
  rhs : MemLp g 2 μ
  div : ∀ f, IsTest f → (∑ i, ∫ z, conj (forward Φ (e i) f z) * q i z ∂μ) =
    -(∫ z, conj (f z) * g z ∂μ)
  closed : ∀ f, IsTest f → ∀ i j,
    (∫ z, conj (backward Φ (e i) f z) * q j z ∂μ) =
      ∫ z, conj (backward Φ (e j) f z) * q i z ∂μ

namespace WeakSystem

private lemma sq_norm_add (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le

private lemma sq_norm_sub (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans add_sq_le

private lemma sq_norm_sum (a : ι → ℂ) : ‖∑ i, a i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖a i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ ‖a i‖)

variable (h : WeakSystem μ Φ e q g) (hΦ : ContDiff ℝ ∞ Φ) (hε : 0 < ε)
  (r : Regularizer Φ ε)

include hΦ hε in
private lemma squared_error {u : E × E → ℂ} (hu : MemLp u 2 μ) {b c : ℂ}
    (hb : ‖b‖ = 1 / 2) (hc : ‖c‖ = 1) (i : ι) (x : E × E) :
    ‖twisted Φ b c (e i) (r.apply μ u) x + (r.cut x : ℂ) *
      ∫ y, conj (twisted Φ (-(conj b)) (conj c) (e i) (bumpTest μ r.bump x) y) * u y ∂μ‖ ^ 2 ≤
      (3 * ε) ^ 2 * squareMean μ r.bump u x := by
  have h₀ := r.error hΦ hε (hu.locallyIntegrable (by norm_num)) hb hc (e.norm_eq_one i) x
  refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (localMean_norm_sq_le _ hu x) (sq_nonneg _)

include h hΦ hε in
/-- For `Φ` smooth, a solution of the weak system, and a regularizer at `ε > 0`, the
squared divergence is at most twice the sum of the local square average of `g` and
`card ι * (3ε)²` times the sum of the component square averages. -/
public lemma divergence_bound (x : E × E) :
    ‖divergence Φ e (fun i ↦ r.apply μ (q i)) x‖ ^ 2 ≤
      2 * (Fintype.card ι * ∑ i, (3 * ε) ^ 2 * squareMean μ r.bump (q i) x +
        squareMean μ r.bump g x) := by
  let B := bumpTest μ r.bump x
  let d := fun i ↦ backward Φ (e i) (r.apply μ (q i)) x
  let t := fun i ↦ ∫ y, conj (forward Φ (e i) B y) * q i y ∂μ
  let a := fun i ↦ d i + (r.cut x : ℂ) * t i
  have ha (i : ι) : ‖a i‖ ^ 2 ≤ (3 * ε) ^ 2 * squareMean μ r.bump (q i) x := by
    have he := squared_error (e := e) hΦ hε r (h.vec i) (b := (-1 / 2 : ℂ)) (c := -I)
      (by simp) (by simp) i x
    simpa only [a, d, t, B, forward, backward, map_div₀, map_neg, map_one, map_ofNat,
      neg_div, neg_neg, conj_I] using he
  have ht : ∑ i, t i = -localMean μ r.bump g x := by
    rw [← integral_bumpTest]
    exact h.div B (isTest_bumpTest _ _)
  have hd : divergence Φ e (fun i ↦ r.apply μ (q i)) x =
      (∑ i, a i) + (r.cut x : ℂ) * localMean μ r.bump g x := by
    change (∑ i, d i) = _
    unfold a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht]
    ring
  rw [hd]
  refine (sq_norm_add _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact (sq_norm_sum a).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ ↦ ha i)) (by positivity))
  rw [norm_mul, norm_real, Real.norm_of_nonneg (r.range x).1]
  have hle := (mul_le_of_le_one_left (norm_nonneg (localMean μ r.bump g x)) (r.range x).2).trans
    (norm_localMean_le r.bump g x)
  exact (pow_le_pow_left₀ (mul_nonneg (r.range x).1 (norm_nonneg _)) hle 2).trans
    (localMean_norm_sq_le _ h.rhs x)

include h hΦ hε in
/-- For `Φ` smooth, a solution of the weak system, and a regularizer at `ε > 0`, the
squared curl component `i,j` is at most `2(3ε)²` times the sum of the local square
averages of components `i` and `j`. -/
public lemma curl_bound (i j : ι) (x : E × E) :
    ‖curl Φ e (fun i ↦ r.apply μ (q i)) i j x‖ ^ 2 ≤
      2 * ((3 * ε) ^ 2 * squareMean μ r.bump (q j) x +
        (3 * ε) ^ 2 * squareMean μ r.bump (q i) x) := by
  let B := bumpTest μ r.bump x
  let t := fun i j ↦ ∫ y, conj (backward Φ (e i) B y) * q j y ∂μ
  let d := fun i j ↦ forward Φ (e i) (r.apply μ (q j)) x
  let a := fun i j ↦ d i j + (r.cut x : ℂ) * t i j
  have ha (k l : ι) : ‖a k l‖ ^ 2 ≤ (3 * ε) ^ 2 * squareMean μ r.bump (q l) x := by
    have he := squared_error (e := e) hΦ hε r (h.vec l) (b := (1 / 2 : ℂ)) (c := I)
      (by simp) norm_I k x
    simpa only [a, d, t, B, forward, backward, map_div₀, map_one, map_ofNat, neg_div, conj_I]
      using he
  have ht : t i j = t j i := h.closed B (isTest_bumpTest _ _) i j
  have he : curl Φ e (fun i ↦ r.apply μ (q i)) i j x = a i j - a j i := by
    change d i j - d j i = _
    unfold a
    rw [ht, add_sub_add_right_eq_sub]
  rw [he]
  exact (sq_norm_sub _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (ha i j) (ha j i)) (by norm_num))

end WeakSystem
end FractalUncertainty
