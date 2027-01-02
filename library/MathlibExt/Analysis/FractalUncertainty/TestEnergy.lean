/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.LeviEntry
public import MathlibExt.Analysis.FractalUncertainty.TwistedAdjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coercive inequality for test forms

Move one derivative from each side of the commutator across the integral. The backward
terms produce the squared norm of the divergence. The forward terms are bounded by the
squares of the antisymmetric differences.
-/

open MeasureTheory Complex
open scoped ContDiff ComplexConjugate

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type} [Fintype ι] {Φ : E × E → ℝ}

/-- The divergence formed with the negative adjoints of the weighted partials. -/
@[expose] public noncomputable def divergence (Φ : E × E → ℝ) (e : OrthonormalBasis ι ℝ E)
    (u : ι → E × E → ℂ) (z : E × E) : ℂ := ∑ i, backward Φ (e i) (u i) z

/-- An antisymmetric difference of the forward derivatives of two components. -/
@[expose] public noncomputable def curl (Φ : E × E → ℝ) (e : OrthonormalBasis ι ℝ E)
    (u : ι → E × E → ℂ) (i j : ι) (z : E × E) : ℂ :=
  forward Φ (e i) (u j) z - forward Φ (e j) (u i) z

/-- For smooth `Φ`, the twisted divergence in an orthonormal basis of a vector of test
functions is itself a test function. -/
public lemma test_divergence (hΦ : ContDiff ℝ ∞ Φ) (e : OrthonormalBasis ι ℝ E)
    {u : ι → E × E → ℂ} (hu : ∀ i, IsTest (u i)) : IsTest (divergence Φ e u) :=
  IsTest.sum (F := fun i ↦ backward Φ (e i) (u i)) (fun i _ ↦ (hu i).bwd hΦ _)

/-- For smooth `Φ`, each component of the twisted curl in an orthonormal basis of a
vector of test functions is a test function. -/
public lemma test_curl (hΦ : ContDiff ℝ ∞ Φ) (e : OrthonormalBasis ι ℝ E)
    {u : ι → E × E → ℂ} (hu : ∀ i, IsTest (u i)) (i j : ι) : IsTest (curl Φ e u i j) :=
  ((hu j).fwd hΦ _).sub ((hu i).fwd hΦ _)

private lemma negative_cross (a b : ℂ) : -(conj a * b).re ≤ ‖b - a‖ ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, mul_re, conj_re, conj_im, sub_re, sub_im]
  linarith [sq_nonneg a.re, sq_nonneg b.re, sq_nonneg (a.re - b.re),
    sq_nonneg a.im, sq_nonneg b.im, sq_nonneg (a.im - b.im)]

private lemma cross_sum (a : ι → ℂ) (b : ι → ι → ℂ) :
    (∑ i, ∑ j, (conj (a i) * a j - conj (b j i) * b i j)).re ≤
      ‖∑ i, a i‖ ^ 2 + ∑ i, ∑ j, ‖b i j - b j i‖ ^ 2 := by
  have he : (∑ i, ∑ j, conj (a i) * a j) = conj (∑ i, a i) * (∑ i, a i) := by
    rw [map_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_sub_distrib, he, conj_mul', ← ofReal_pow, sub_re, ofReal_re, re_sum]
  rw [sub_eq_add_neg]
  refine add_le_add le_rfl ?_
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ negative_cross _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (E × E)} [μ.IsAddHaarMeasure]

/-- A smooth compactly supported function is square integrable for any additive Haar measure. -/
public lemma IsTest.memLp {f : E × E → ℂ} (hf : IsTest f) : MemLp f 2 μ :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

private lemma integrable_pair {f g : E × E → ℂ} (hf : IsTest f) (hg : IsTest g) :
    Integrable (fun z ↦ conj (f z) * g z) μ := (hf.conjugate.mul hg.1).integrable

private lemma entry_integral (hΦ : ContDiff ℝ ∞ Φ) {f g : E × E → ℂ} (hf : IsTest f)
    (hg : IsTest g) (v w : E) :
    (∫ z, conj (f z) * (leviEntry Φ v w z * g z) ∂μ) =
      ∫ z, conj (backward Φ v f z) * backward Φ w g z -
        conj (forward Φ w f z) * forward Φ v g z ∂μ := by
  have ht := hg.fwd hΦ v
  have ha := hg.bwd hΦ w
  simp_rw [← backward_forward hΦ hg.1 v w, mul_sub]
  rw [integral_sub (integrable_pair hf (ht.bwd hΦ w)) (integrable_pair hf (ha.fwd hΦ v)),
    integral_backward hΦ hf ht w, integral_forward hΦ hf ha v,
    integral_sub (integrable_pair (hf.bwd hΦ v) ha) (integrable_pair (hf.fwd hΦ w) ht)]
  ring

private lemma real_integral {X : Type} [MeasurableSpace X] {ν : Measure X} {g : X → ℂ}
    (hg : Integrable g ν) :
    ∫ z, (g z).re ∂ν = (∫ z, g z ∂ν).re := Complex.reCLM.integral_comp_comm hg

/-- Let `Φ` be a smooth real potential with complex line trace bounded below by `a z`
times squared length, for a nonnegative function `a`. For any orthonormal basis `e` and
smooth compactly supported vector `u`, the integral of `a` times the squared length of `u`
is bounded by the total squared norms of its twisted divergence and curl. -/
public theorem energy_test (hΦ : ContDiff ℝ ∞ Φ) {a : E × E → ℝ} (ha : ∀ z, 0 ≤ a z)
    (hl : ∀ z v, a z * radiusSq v ≤ tracePair Φ z v) (e : OrthonormalBasis ι ℝ E)
    {u : ι → E × E → ℂ} (hu : ∀ i, IsTest (u i)) :
    (∫ z, a z * (∑ i, ‖u i z‖ ^ 2) ∂μ) ≤
      (∫ z, ‖divergence Φ e u z‖ ^ 2 ∂μ) + ∑ i, ∑ j, ∫ z, ‖curl Φ e u i j z‖ ^ 2 ∂μ := by
  let L := fun (i j : ι) z ↦ conj (u i z) * (leviEntry Φ (e i) (e j) z * u j z)
  let F := fun (i j : ι) z ↦ forward Φ (e i) (u j) z
  let B := fun (i : ι) z ↦ backward Φ (e i) (u i) z
  let G := fun (i j : ι) z ↦ conj (B i z) * B j z - conj (F j i z) * F i j z
  have hiL (i j : ι) : Integrable (L i j) μ := by
    have hr : ContDiff ℝ ∞ (fun z ↦ (Φ z : ℂ)) := ofRealCLM.contDiff.comp hΦ
    have hd : ContDiff ℝ ∞ (leviEntry Φ (e i) (e j)) :=
      smooth_partialPair (smooth_partialPair hr _ _) _ _
    exact ((hu i).conjugate.mul (hd.mul (hu j).1)).integrable
  have hiG (i j : ι) : Integrable (G i j) μ :=
    (integrable_pair ((hu i).bwd hΦ _) ((hu j).bwd hΦ _)).sub
      (integrable_pair ((hu i).fwd hΦ _) ((hu j).fwd hΦ _))
  have hsum (P : ι → ι → E × E → ℂ) (hp : ∀ i j, Integrable (P i j) μ) :
      Integrable (fun z ↦ ∑ i, ∑ j, P i j z) μ ∧
      (∫ z, (∑ i, ∑ j, P i j z).re ∂μ) = (∑ i, ∑ j, ∫ z, P i j z ∂μ).re := by
    have h1 (i : ι) : Integrable (fun z ↦ ∑ j, P i j z) μ :=
      integrable_finsetSum _ fun j _ ↦ hp i j
    have h2 : Integrable (fun z ↦ ∑ i, ∑ j, P i j z) μ :=
      integrable_finsetSum _ fun i _ ↦ h1 i
    refine ⟨h2, ?_⟩
    rw [real_integral h2, integral_finsetSum _ (fun i _ ↦ h1 i)]
    simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hp _ j)]
  have hL := hsum L hiL
  have hG := hsum G hiG
  have h₁ : (∫ z, a z * (∑ i, ‖u i z‖ ^ 2) ∂μ) ≤ (∫ z, (∑ i, ∑ j, L i j z).re ∂μ) := by
    refine integral_mono_of_nonneg ?_ (Complex.reCLM.integrable_comp hL.1) ?_
    · exact Filter.Eventually.of_forall fun z ↦
        mul_nonneg (ha z) (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖u i z‖)
    · exact Filter.Eventually.of_forall fun z ↦ leviEntry_lower hΦ z (hl z) e (fun i ↦ u i z)
  have he (i j : ι) : (∫ z, L i j z ∂μ) = ∫ z, G i j z ∂μ :=
    entry_integral hΦ (hu i) (hu j) (e i) (e j)
  rw [hL.2] at h₁
  simp_rw [he] at h₁
  rw [← hG.2] at h₁
  have hsq {g : E × E → ℂ} (hg : IsTest g) : Integrable (fun z ↦ ‖g z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.memLp.aestronglyMeasurable).mp hg.memLp
  have hi (i j : ι) := hsq (test_curl hΦ e hu i j)
  have hj (i : ι) : Integrable (fun z ↦ ∑ j, ‖curl Φ e u i j z‖ ^ 2) μ :=
    integrable_finsetSum _ (fun j _ ↦ hi i j)
  refine h₁.trans ((integral_mono (Complex.reCLM.integrable_comp hG.1)
    ((hsq (test_divergence hΦ e hu)).add (integrable_finsetSum _ (fun i _ ↦ hj i)))
    (fun z ↦ cross_sum (fun i ↦ B i z) (fun i j ↦ F i j z))).trans_eq ?_)
  change (∫ z, ‖divergence Φ e u z‖ ^ 2 + ∑ i, ∑ j, ‖curl Φ e u i j z‖ ^ 2 ∂μ) = _
  rw [integral_add (hsq (test_divergence hΦ e hu)) (integrable_finsetSum _ (fun i _ ↦ hj i)),
    integral_finsetSum Finset.univ (fun i _ ↦ hj i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hi i j

end FractalUncertainty
