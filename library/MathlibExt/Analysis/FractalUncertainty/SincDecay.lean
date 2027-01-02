/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.EntireLines
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.Complex.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial decay at small exponential type

A product of entire sinc functions, one per coordinate, gives one power of decay in the
product norm. Scale the arguments before taking powers to keep the exponential type small.
-/

open Complex Set Metric
open scoped RealInnerProductSpace

namespace FractalUncertainty

private lemma sinc_diff : Differentiable ℂ sinc :=
  fun z ↦ (sinc_entire_and_maclaurin.1 z (mem_univ _)).differentiableAt

private lemma sinc_weighted (z : ℂ) : ‖sinc z‖ * ‖z‖ ≤ Real.exp |z.im| := by
  have he : sinc z * z = sin z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [sinc, ite_eq_right hz, div_mul_cancel₀ _ hz]
  rw [← norm_mul, he, sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_two]
  have h := norm_sub_le (exp (-z * I)) (exp (z * I))
  rw [norm_exp, norm_exp, mul_I_re, mul_I_re, neg_im, neg_neg] at h
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]

private lemma sinc_bound {s : ℝ} (hs : 0 < s) : ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ,
    ‖sinc (s * z)‖ * (1 + ‖z‖) ≤ K * Real.exp (s * |z.im|) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    sinc_diff.continuous.continuousOn
  refine ⟨|C| + 1 + s⁻¹, by positivity, ?_⟩
  intro z
  have hw := sinc_weighted (s * z)
  rw [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos hs] at hw
  have hu : ‖sinc (s * z)‖ ≤ (|C| + 1) * Real.exp (s * |z.im|) := by
    by_cases h : ‖(s : ℂ) * z‖ ≤ 1
    · exact (hC _ (mem_closedBall_zero_iff.mpr h)).trans
        (((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
    exact (le_mul_of_one_le_right (norm_nonneg _) (le_of_not_ge h)).trans
      (hw.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (abs_nonneg _))))
  rw [mul_add, mul_one, add_mul]
  refine add_le_add hu ?_
  rw [le_inv_mul_iff₀ hs]
  rw [norm_mul (s : ℂ), norm_real, Real.norm_of_nonneg hs.le] at hw
  exact le_trans (le_of_eq (by ring)) hw

private lemma sum_weight {ι : Type*} (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (t : Finset ι) :
    1 + ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 + a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (ha i)))
    linarith [mul_nonneg (ha i) (Finset.sum_nonneg fun j (_ : j ∈ t) ↦ ha j)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type} [Fintype ι]

private noncomputable def coord (v : E) (z : E × E) : ℂ :=
  (⟪v, z.1⟫ : ℂ) + (⟪v, z.2⟫ : ℂ) * I

private lemma coord_bound (e : OrthonormalBasis ι ℝ E) (z : E × E) :
    1 + ‖z‖ ≤ ∏ i, (1 + ‖coord (e i) z‖) := by
  have he (x : E) : ‖x‖ ≤ ∑ i, |⟪e i, x⟫| := by
    have h := norm_sum_le Finset.univ fun i ↦ (e.repr x i) • e i
    rw [e.sum_repr] at h
    simpa only [norm_smul, e.norm_eq_one, mul_one, e.repr_apply_apply, Real.norm_eq_abs] using h
  refine le_trans ?_ (sum_weight (fun i ↦ ‖coord (e i) z‖) (fun i ↦ norm_nonneg _) Finset.univ)
  rw [Prod.norm_def]
  refine add_le_add le_rfl (max_le ((he z.1).trans ?_) ((he z.2).trans ?_))
  · exact Finset.sum_le_sum fun i _ ↦ by simpa [coord] using abs_re_le_norm (coord (e i) z)
  exact Finset.sum_le_sum fun i _ ↦ by simpa [coord] using abs_im_le_norm (coord (e i) z)

private lemma coord_line (v x y : E) (z : ℂ) :
    coord v (linePoint x y z) = (⟪v, x⟫ : ℂ) + z * (⟪v, y⟫ : ℂ) := by
  simp only [coord, linePoint, inner_add_right, real_inner_smul_right, ofReal_add, ofReal_mul]
  conv_rhs => rw [← re_add_im z]
  ring

/-- For every orthonormal basis, natural power `n` and positive type `τ`, there is a
continuous function equal to one at zero, entire on real-direction complex lines, with
`‖J z‖ (1 + ‖z‖)^n ≤ C exp(τ ‖z.2‖)` for some `C > 0`. The norm on pairs is the maximum. -/
public theorem exists_decay_factor (e : OrthonormalBasis ι ℝ E) (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (J : E × E → ℂ) (C : ℝ), 0 < C ∧ Continuous J ∧ EntireLines J ∧ J 0 = 1 ∧
      ∀ z, ‖J z‖ * (1 + ‖z‖) ^ n ≤ C * Real.exp (τ * ‖z.2‖) := by
  let d := Fintype.card ι
  let s := τ / (n * (d : ℝ) + 1)
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨K, hK, hk⟩ := sinc_bound hs
  let j := fun z : E × E ↦ ∏ i, sinc (s * coord (e i) z)
  refine ⟨fun z ↦ (j z) ^ n, (K ^ d) ^ n, by positivity, ?_, ?_, ?_, ?_⟩
  · apply Continuous.pow
    refine continuous_finsetProd _ fun i _ ↦ sinc_diff.continuous.comp ?_
    unfold coord
    fun_prop
  · intro x v
    apply Differentiable.pow
    unfold j
    simp_rw [coord_line]
    exact Differentiable.fun_finsetProd fun i _ ↦ sinc_diff.comp (by fun_prop)
  · simp [j, coord, sinc]
  intro z
  have hbound (i) : ‖sinc (s * coord (e i) z)‖ * (1 + ‖coord (e i) z‖) ≤
      K * Real.exp (s * ‖z.2‖) := by
    refine (hk _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hs.le)) hK.le)
    simpa [coord, Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (e i) z.2
  have hj : ‖j z‖ * (1 + ‖z‖) ≤ (K * Real.exp (s * ‖z.2‖)) ^ d := by
    refine (mul_le_mul_of_nonneg_left (coord_bound e z) (norm_nonneg _)).trans ?_
    rw [show ‖j z‖ = _ from norm_prod _ _, ← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod₀ (s := Finset.univ) ?_ (fun i _ ↦ hbound i)).trans_eq ?_
    · intro i _; positivity
    rw [Finset.prod_const, Finset.card_univ]
  rw [norm_pow, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hj n).trans ?_
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  have ht : (n * (d : ℝ) + 1) * s = τ := mul_div_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (show n * (d : ℝ) * s ≤ τ by linarith) (norm_nonneg z.2)]

end FractalUncertainty
