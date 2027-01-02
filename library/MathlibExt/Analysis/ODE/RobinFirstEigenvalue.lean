/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict concavity of the lowest Robin eigenvalue on an interval

For `L > 0` and real `α` and `β`, consider `-u'' = μ u` on `[0, L]` with `u'(0) = α u(0)` and `u'(L)
= -β u(L)`. This file proves that the lowest eigenvalue exists, is a continuously differentiable and
strictly concave function of `(α, β)`, and has the gradient `(u(0)², u(L)²)`, with `u` the
eigenfunction of `∫ u² = 1`.

Every solution of the equation with the left boundary condition is a multiple of one explicit
function, which is `1` at `0` and depends continuously on `μ` and `α`. The intermediate value
theorem gives an eigenvalue for which this function is positive on `[0, L]`. For a positive
eigenfunction `w` of eigenvalue `ν` and any eigenfunction `u` of eigenvalue `μ`, the integral of
`(u' - (w' / w) u)²` is `(μ - ν) ∫ u²` plus boundary terms. So the eigenvalue of `w` is the lowest
one, and the supporting plane inequality holds and is strict. The identity of Lagrange for two such
functions expresses the difference of two lowest eigenvalues by the boundary values, which gives the
derivative.

## Main result

* `MathlibExt.Analysis.ODE.robin_first_eigenvalue_strictConcave`
-/

open Filter MeasureTheory Set Topology

open scoped Real

namespace MathlibExt.Analysis.ODE

namespace RobinFirstEigenvalue

/-- The solution of `y'' = -μ y` with `y 0 = 1` and `y' 0 = 0`. One of the two factors is `1`. -/
private noncomputable def cs (μ x : ℝ) : ℝ := Real.cos (√μ * x) * Real.cosh (√(-μ) * x)

/-- The solution of `y'' = -μ y` with `y 0 = 0` and `y' 0 = 1`. -/
private noncomputable def sn (μ x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, cs μ t

private theorem continuous_cs : Continuous fun q : ℝ × ℝ => cs q.1 q.2 := by
  unfold cs
  exact (Real.continuous_cos.comp (by fun_prop)).mul (Real.continuous_cosh.comp (by fun_prop))

private theorem continuous_cs_right (μ : ℝ) : Continuous (cs μ) :=
  continuous_cs.comp (continuous_const.prodMk continuous_id)

private theorem continuous_sn : Continuous fun q : ℝ × ℝ => sn q.1 q.2 :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (q : ℝ × ℝ) t => cs q.1 t)
    (continuous_cs.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd

private theorem cs_zero (μ : ℝ) : cs μ 0 = 1 := by simp [cs]

private theorem sn_zero (μ : ℝ) : sn μ 0 = 0 := by simp [sn]

private theorem hasDerivAt_sn (μ x : ℝ) : HasDerivAt (sn μ) (cs μ x) x :=
  ((continuous_cs_right μ).integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem cs_sq {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : cs (k ^ 2) x = Real.cos (k * x) := by
  rw [cs, Real.sqrt_sq hk, Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_mul, Real.cosh_zero,
    mul_one]

private theorem cs_neg_sq {k : ℝ} (hk : 0 ≤ k) (x : ℝ) : cs (-(k ^ 2)) x = Real.cosh (k * x) := by
  rw [cs, neg_neg, Real.sqrt_sq hk, Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_mul,
    Real.cos_zero, one_mul]

private theorem sn_sq {k : ℝ} (hk : 0 < k) (x : ℝ) : sn (k ^ 2) x = Real.sin (k * x) / k := by
  simp only [sn, cs_sq hk.le]
  have h (t : ℝ) : HasDerivAt (fun t => Real.sin (k * t) / k) (Real.cos (k * t)) t := by
    refine (((hasDerivAt_id t).const_mul k).sin.div_const k).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _)]
  simp

private theorem sn_neg_sq {k : ℝ} (hk : 0 < k) (x : ℝ) :
    sn (-(k ^ 2)) x = Real.sinh (k * x) / k := by
  simp only [sn, cs_neg_sq hk.le]
  have h (t : ℝ) : HasDerivAt (fun t => Real.sinh (k * t) / k) (Real.cosh (k * t)) t := by
    refine (((hasDerivAt_id t).const_mul k).sinh.div_const k).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((Real.continuous_cosh.comp (by fun_prop)).intervalIntegrable _ _)]
  simp

private theorem param_cases (μ : ℝ) : μ = 0 ∨ ∃ k > 0, μ = k ^ 2 ∨ μ = -(k ^ 2) := by
  rcases lt_trichotomy μ 0 with h | h | h
  · exact Or.inr ⟨√(-μ), Real.sqrt_pos.mpr (by linarith), Or.inr (by
      rw [Real.sq_sqrt (by linarith), neg_neg])⟩
  · exact Or.inl h
  · exact Or.inr ⟨√μ, Real.sqrt_pos.mpr h, Or.inl (Real.sq_sqrt h.le).symm⟩

private theorem hasDerivAt_cs (μ x : ℝ) : HasDerivAt (cs μ) (-(μ * sn μ x)) x := by
  rcases param_cases μ with rfl | ⟨k, hk, rfl | rfl⟩
  · have h : cs 0 = fun _ => 1 := by
      ext t
      simp [cs]
    rw [h, zero_mul, neg_zero]
    exact hasDerivAt_const x 1
  · rw [show cs (k ^ 2) = fun t => Real.cos (k * t) from funext (cs_sq hk.le), sn_sq hk]
    refine ((hasDerivAt_id x).const_mul k).cos.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  · rw [show cs (-(k ^ 2)) = fun t => Real.cosh (k * t) from funext (cs_neg_sq hk.le), sn_neg_sq hk]
    refine ((hasDerivAt_id x).const_mul k).cosh.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp

private theorem cs_sq_add (μ x : ℝ) : cs μ x ^ 2 + μ * sn μ x ^ 2 = 1 := by
  rcases param_cases μ with rfl | ⟨k, hk, rfl | rfl⟩
  · simp [cs]
  · rw [cs_sq hk.le, sn_sq hk]
    field_simp
    exact Real.cos_sq_add_sin_sq _
  · rw [cs_neg_sq hk.le, sn_neg_sq hk]
    field_simp
    linarith [Real.cosh_sq (k * x)]

/-- The solution of `y'' = -μ y` with `y 0 = 1` and `y' 0 = α`. -/
private noncomputable def w (μ α x : ℝ) : ℝ := cs μ x + α * sn μ x

/-- Its derivative. -/
private noncomputable def dw (μ α x : ℝ) : ℝ := α * cs μ x - μ * sn μ x

private theorem w_zero (μ α : ℝ) : w μ α 0 = 1 := by rw [w, cs_zero, sn_zero]; ring

private theorem dw_zero (μ α : ℝ) : dw μ α 0 = α := by rw [dw, cs_zero, sn_zero]; ring

private theorem hasDerivAt_w (μ α x : ℝ) : HasDerivAt (w μ α) (dw μ α x) x := by
  refine ((hasDerivAt_cs μ x).add ((hasDerivAt_sn μ x).const_mul α)).congr_deriv ?_
  rw [dw]
  ring

private theorem hasDerivAt_dw (μ α x : ℝ) : HasDerivAt (dw μ α) (-(μ * w μ α x)) x := by
  refine (((hasDerivAt_cs μ x).const_mul α).sub ((hasDerivAt_sn μ x).const_mul μ)).congr_deriv ?_
  rw [w]
  ring

private theorem continuous_w : Continuous fun q : (ℝ × ℝ) × ℝ => w q.1.1 q.1.2 q.2 :=
  (continuous_cs.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
    ((continuous_snd.comp continuous_fst).mul
      (continuous_sn.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

private theorem continuous_dw : Continuous fun q : (ℝ × ℝ) × ℝ => dw q.1.1 q.1.2 q.2 :=
  ((continuous_snd.comp continuous_fst).mul
    (continuous_cs.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).sub
      ((continuous_fst.comp continuous_fst).mul
        (continuous_sn.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

private theorem continuous_w_right (μ α : ℝ) : Continuous (w μ α) :=
  continuous_w.comp ((continuous_const (y := (μ, α))).prodMk continuous_id)

private theorem continuous_dw_right (μ α : ℝ) : Continuous (dw μ α) :=
  continuous_dw.comp ((continuous_const (y := (μ, α))).prodMk continuous_id)

/-- The function and its derivative do not vanish at the same point. -/
private theorem w_mul_sub (μ α x : ℝ) : w μ α x * cs μ x - dw μ α x * sn μ x = 1 := by
  rw [← cs_sq_add μ x, w, dw]
  ring

/-- An eigenfunction `u` of the Robin problem with the eigenvalue `μ`. -/
private def IsEig (L : ℝ) (p : ℝ × ℝ) (μ : ℝ) (u : ℝ → ℝ) : Prop :=
  (∃ x ∈ Icc 0 L, u x ≠ 0) ∧ ∃ v : ℝ → ℝ,
    (∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x) ∧
    (∀ x ∈ Icc 0 L, HasDerivWithinAt v (-(μ * u x)) (Icc 0 L) x) ∧
    v 0 = p.1 * u 0 ∧ v L = -(p.2 * u L)

/-- The parameter `μ` is an eigenvalue with a positive eigenfunction. -/
private def Ground (L : ℝ) (p : ℝ × ℝ) (μ : ℝ) : Prop :=
  (∀ x ∈ Icc 0 L, 0 < w μ p.1 x) ∧ dw μ p.1 L = -(p.2 * w μ p.1 L)

variable {L : ℝ} {p p₁ : ℝ × ℝ} {μ μ₁ : ℝ}

private theorem isEig_w (hL : 0 < L) (h : dw μ p.1 L = -(p.2 * w μ p.1 L)) :
    IsEig L p μ (w μ p.1) :=
  ⟨⟨0, ⟨le_rfl, hL.le⟩, by rw [w_zero]; exact one_ne_zero⟩, dw μ p.1,
    fun x _ => (hasDerivAt_w μ p.1 x).hasDerivWithinAt,
    fun x _ => (hasDerivAt_dw μ p.1 x).hasDerivWithinAt, by rw [dw_zero, w_zero, mul_one], h⟩

/-- Every eigenfunction is a multiple of the explicit solution. -/
private theorem IsEig.eq_mul (hL : 0 < L) {u : ℝ → ℝ} (hu : IsEig L p μ u) :
    u 0 ≠ 0 ∧ (∀ x ∈ Icc 0 L, u x = u 0 * w μ p.1 x) ∧ dw μ p.1 L = -(p.2 * w μ p.1 L) := by
  obtain ⟨⟨x₀, hx₀, hne⟩, v, h1, h2, h3, h4⟩ := hu
  have hconst {f : ℝ → ℝ} (hf : ∀ x ∈ Icc 0 L, HasDerivWithinAt f 0 (Icc 0 L) x) :
      ∀ x ∈ Icc 0 L, f x = f 0 :=
    constant_of_derivWithin_zero (fun x hx => (hf x hx).differentiableWithinAt) fun x hx =>
      (hf x (Ico_subset_Icc_self hx)).derivWithin (uniqueDiffOn_Icc hL x (Ico_subset_Icc_self hx))
  have hA := hconst (f := fun x => u x * cs μ x - v x * sn μ x) fun x hx =>
    (((h1 x hx).mul (hasDerivAt_cs μ x).hasDerivWithinAt).sub
      ((h2 x hx).mul (hasDerivAt_sn μ x).hasDerivWithinAt)).congr_deriv (by ring)
  have hB := hconst (f := fun x => u x * (μ * sn μ x) + v x * cs μ x) fun x hx =>
    (((h1 x hx).mul ((hasDerivAt_sn μ x).hasDerivWithinAt.const_mul μ)).add
      ((h2 x hx).mul (hasDerivAt_cs μ x).hasDerivWithinAt)).congr_deriv (by ring)
  simp only [cs_zero, sn_zero, mul_zero, mul_one, sub_zero, zero_add, h3] at hA hB
  have hu' (x : ℝ) (hx : x ∈ Icc 0 L) : u x = u 0 * w μ p.1 x := by
    rw [w]
    linear_combination cs μ x * hA x hx + sn μ x * hB x hx - u x * cs_sq_add μ x
  have hv' (x : ℝ) (hx : x ∈ Icc 0 L) : v x = u 0 * dw μ p.1 x := by
    rw [dw]
    linear_combination cs μ x * hB x hx - μ * sn μ x * hA x hx - v x * cs_sq_add μ x
  have h0 : u 0 ≠ 0 := fun h => hne (by rw [hu' x₀ hx₀, h, zero_mul])
  refine ⟨h0, hu', ?_⟩
  have hLm : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  rw [hu' L hLm, hv' L hLm] at h4
  exact mul_left_cancel₀ h0 (h4.trans (by ring))

private theorem integral_sq_pos (hL : 0 < L) (μ α : ℝ) : 0 < ∫ x in (0 : ℝ)..L, w μ α x ^ 2 :=
  intervalIntegral.integral_pos hL ((continuous_w_right μ α).pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨0, ⟨le_rfl, hL.le⟩, by rw [w_zero]; norm_num⟩

/-- The identity of Jacobi, with a positive solution in the denominator. -/
private theorem jacobi (hL : 0 < L) (h₁ : Ground L p₁ μ₁) (h : dw μ p.1 L = -(p.2 * w μ p.1 L)) :
    ContinuousOn (fun x => (dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x) ^ 2) (Icc 0 L) ∧
    ∫ x in (0 : ℝ)..L, (dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x) ^ 2 =
      (μ - μ₁) * (∫ x in (0 : ℝ)..L, w μ p.1 x ^ 2) + (p₁.1 - p.1) +
        (p₁.2 - p.2) * w μ p.1 L ^ 2 := by
  have hc : ContinuousOn
      (fun x => (dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x) ^ 2) (Icc 0 L) :=
    ((continuous_dw_right μ p.1).continuousOn.sub
      (((continuous_dw_right μ₁ p₁.1).continuousOn.div (continuous_w_right μ₁ p₁.1).continuousOn
        fun x hx => (h₁.1 x hx).ne').mul (continuous_w_right μ p.1).continuousOn)).pow 2
  refine ⟨hc, ?_⟩
  have hd (x : ℝ) (hx : x ∈ uIcc 0 L) : HasDerivAt
      (fun x => w μ p.1 x * dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x ^ 2)
      ((dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x) ^ 2 +
        (μ₁ - μ) * w μ p.1 x ^ 2) x := by
    have h0 : w μ₁ p₁.1 x ≠ 0 := (h₁.1 x (by rwa [uIcc_of_le hL.le] at hx)).ne'
    refine (((hasDerivAt_w μ p.1 x).mul (hasDerivAt_dw μ p.1 x)).sub
      (((hasDerivAt_dw μ₁ p₁.1 x).div (hasDerivAt_w μ₁ p₁.1 x) h0).mul
        ((hasDerivAt_w μ p.1 x).pow 2))).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hi1 : IntervalIntegrable
      (fun x => (dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x) ^ 2) volume 0 L :=
    (hc.mono (uIcc_of_le hL.le).le).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x => (μ₁ - μ) * w μ p.1 x ^ 2) volume 0 L :=
    (continuous_const.mul ((continuous_w_right μ p.1).pow 2)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, h, h₁.2, w_zero,
    dw_zero, w_zero, dw_zero] at hftc
  have h0 : w μ₁ p₁.1 L ≠ 0 := (h₁.1 L ⟨hL.le, le_rfl⟩).ne'
  rw [show -(p₁.2 * w μ₁ p₁.1 L) / w μ₁ p₁.1 L = -p₁.2 by field_simp] at hftc
  linear_combination hftc

/-- A positive eigenfunction belongs to the lowest eigenvalue. -/
private theorem Ground.isLeast (hL : 0 < L) (h : Ground L p μ) :
    IsLeast {ν | ∃ u, IsEig L p ν u} μ := by
  refine ⟨⟨_, isEig_w hL h.2⟩, ?_⟩
  rintro ν ⟨u, hu⟩
  have h1 := (jacobi hL h (hu.eq_mul hL).2.2).2
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..L, (dw ν p.1 x - dw μ p.1 x / w μ p.1 x * w ν p.1 x) ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  rw [h1] at h2
  have h3 := integral_sq_pos hL ν p.1
  by_contra! h4
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h4) h3]

/-- The strict supporting plane inequality, before normalization. -/
private theorem Ground.supporting (hL : 0 < L) (h : Ground L p μ) (h₁ : Ground L p₁ μ₁)
    (hne : p₁ ≠ p) : μ₁ * (∫ x in (0 : ℝ)..L, w μ p.1 x ^ 2) <
      μ * (∫ x in (0 : ℝ)..L, w μ p.1 x ^ 2) + (p₁.1 - p.1) + (p₁.2 - p.2) * w μ p.1 L ^ 2 := by
  obtain ⟨hc, h1⟩ := jacobi hL h₁ h.2
  have h2 : 0 < ∫ x in (0 : ℝ)..L,
      (dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x) ^ 2 := by
    refine intervalIntegral.integral_pos hL hc (fun _ _ => sq_nonneg _) ?_
    by_contra! h3
    have h4 (x : ℝ) (hx : x ∈ Icc 0 L) :
        dw μ p.1 x - dw μ₁ p₁.1 x / w μ₁ p₁.1 x * w μ p.1 x = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (h3 x hx) (sq_nonneg _))
    have h5 := h4 0 ⟨le_rfl, hL.le⟩
    have h6 := h4 L ⟨hL.le, le_rfl⟩
    rw [w_zero, w_zero, dw_zero, dw_zero] at h5
    have h7 := h.1 L ⟨hL.le, le_rfl⟩
    have h8 := h₁.1 L ⟨hL.le, le_rfl⟩
    rw [h.2, h₁.2, show -(p₁.2 * w μ₁ p₁.1 L) / w μ₁ p₁.1 L = -p₁.2 by field_simp] at h6
    have h9 : (p₁.2 - p.2) * w μ p.1 L = 0 := by linarith
    exact hne (Prod.ext (by linarith)
      (sub_eq_zero.mp ((mul_eq_zero.mp h9).resolve_right h7.ne')))
  rw [h1] at h2
  linarith

/-- The identity of Lagrange for two positive eigenfunctions. -/
private theorem lagrange (h : Ground L p μ) (h₁ : Ground L p₁ μ₁) :
    (μ₁ - μ) * ∫ x in (0 : ℝ)..L, w μ p.1 x * w μ₁ p₁.1 x =
      (p₁.1 - p.1) + (p₁.2 - p.2) * (w μ p.1 L * w μ₁ p₁.1 L) := by
  have hd (x : ℝ) : HasDerivAt
      (fun x => dw μ p.1 x * w μ₁ p₁.1 x - w μ p.1 x * dw μ₁ p₁.1 x)
      ((μ₁ - μ) * (w μ p.1 x * w μ₁ p₁.1 x)) x :=
    (((hasDerivAt_dw μ p.1 x).mul (hasDerivAt_w μ₁ p₁.1 x)).sub
      ((hasDerivAt_w μ p.1 x).mul (hasDerivAt_dw μ₁ p₁.1 x))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (fun x _ => hd x)
    ((continuous_const.mul ((continuous_w_right μ p.1).mul
      (continuous_w_right μ₁ p₁.1))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, h.2, h₁.2, w_zero, w_zero, dw_zero, dw_zero] at hftc
  linear_combination hftc

section Existence

/-- The left side of the right boundary condition. -/
private noncomputable def bd (L α β μ : ℝ) : ℝ := dw μ α L + β * w μ α L

private theorem continuous_bd (L α β : ℝ) : Continuous (bd L α β) := by
  have h : Continuous fun μ : ℝ => (((μ, α), L) : (ℝ × ℝ) × ℝ) := by fun_prop
  exact (continuous_dw.comp h).add (continuous_const.mul (continuous_w.comp h))

/-- For a very negative parameter the solution is positive and `bd` is positive. -/
private theorem exists_low (hL : 0 < L) (α β : ℝ) :
    ∃ m ≤ 0, (∀ x ∈ Icc 0 L, 0 < w m α x) ∧ 0 < bd L α β m := by
  obtain ⟨k, hk⟩ : ∃ k, k = (|α| + 2 * |β|) * (1 + 1 / L) + |α| + 1 := ⟨_, rfl⟩
  have hs : 0 ≤ (|α| + 2 * |β|) * (1 + 1 / L) := by positivity
  have hk0 : 0 < k := by linarith [abs_nonneg α]
  have hkα : |α| / k < 1 := (div_lt_one hk0).mpr (by linarith)
  have hk1 : 1 ≤ k := by linarith [abs_nonneg α]
  have hlow {x : ℝ} (hx : 0 ≤ x) : -Real.sinh (k * x) ≤ α * (Real.sinh (k * x) / k) ∧
      α * (Real.sinh (k * x) / k) ≤ Real.sinh (k * x) := by
    have h1 : 0 ≤ Real.sinh (k * x) := Real.sinh_nonneg_iff.mpr (by positivity)
    have h2 : |α * (Real.sinh (k * x) / k)| ≤ Real.sinh (k * x) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg h1 hk0.le), mul_div_assoc', ← div_mul_eq_mul_div]
      exact mul_le_of_le_one_left h1 hkα.le
    exact abs_le.mp h2
  refine ⟨-(k ^ 2), by nlinarith, fun x hx => ?_, ?_⟩
  · rw [w, cs_neg_sq hk0.le, sn_neg_sq hk0]
    linarith [(hlow hx.1).1, Real.sinh_lt_cosh (k * x)]
  · have h1 : L ≤ k * L := by nlinarith
    have h2 : k * L ≤ Real.sinh (k * L) := Real.self_le_sinh_iff.mpr (by positivity)
    have h3 : Real.cosh (k * L) ≤ (1 + 1 / L) * Real.sinh (k * L) := by
      have h4 : Real.cosh (k * L) - Real.sinh (k * L) ≤ 1 := by
        rw [Real.cosh_sub_sinh]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have h5 : 1 ≤ 1 / L * Real.sinh (k * L) := by
        rw [one_div, ← div_eq_inv_mul, one_le_div hL]
        linarith
      linarith
    have hsinh : 0 < Real.sinh (k * L) := by linarith
    have hcosh := Real.cosh_pos (k * L)
    rw [bd, w, dw, cs_neg_sq hk0.le, sn_neg_sq hk0]
    have h6 : -(|α| * Real.cosh (k * L)) ≤ α * Real.cosh (k * L) := by
      nlinarith [neg_abs_le α]
    have h7 : -(|β| * (2 * Real.cosh (k * L))) ≤
        β * (Real.cosh (k * L) + α * (Real.sinh (k * L) / k)) := by
      have h8 := hlow hL.le
      have h9 := Real.sinh_lt_cosh (k * L)
      have h10 : |β * (Real.cosh (k * L) + α * (Real.sinh (k * L) / k))| ≤
          |β| * (2 * Real.cosh (k * L)) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h8.1], by linarith [h8.2]⟩)
          (abs_nonneg β)
      exact (abs_le.mp h10).1
    have h11 : (|α| + 2 * |β|) * Real.cosh (k * L) ≤
        (|α| + 2 * |β|) * ((1 + 1 / L) * Real.sinh (k * L)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h12 : -(k ^ 2) * (Real.sinh (k * L) / k) = -(k * Real.sinh (k * L)) := by
      field_simp
    have h13 : (|α| + 2 * |β|) * ((1 + 1 / L) * Real.sinh (k * L)) < k * Real.sinh (k * L) := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith [abs_nonneg α]) hsinh
    rw [h12]
    linarith

/-- For some positive parameter `bd` is negative. -/
private theorem exists_high (hL : 0 < L) (α β : ℝ) : ∃ m ≥ 0, bd L α β m < 0 := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((|α * β| + 1) * L)
  obtain ⟨k, hk⟩ : ∃ k, k = (π / 2 + n * (2 * π)) / L := ⟨_, rfl⟩
  have hkL : k * L = π / 2 + n * (2 * π) := by rw [hk]; field_simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hπ : 0 < π := Real.pi_pos
  have h1 : |α * β| + 1 ≤ k := by
    rw [hk, le_div_iff₀ hL]
    nlinarith [Real.two_le_pi]
  have hk0 : 0 < k := by linarith [abs_nonneg (α * β)]
  refine ⟨k ^ 2, sq_nonneg k, ?_⟩
  rw [bd, w, dw, cs_sq hk0.le, sn_sq hk0, hkL, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have h2 : α * 0 - k ^ 2 * (1 / k) + β * (0 + α * (1 / k)) = (α * β - k ^ 2) / k := by
    field_simp
    ring
  rw [h2]
  refine div_neg_of_neg_of_pos ?_ hk0
  nlinarith [le_abs_self (α * β), abs_nonneg (α * β)]

private theorem isOpen_pos (L α : ℝ) : IsOpen {μ | ∀ x ∈ Icc 0 L, 0 < w μ α x} := by
  rw [isOpen_iff_eventually]
  intro μ hμ
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
  have h : Continuous fun q : ℝ × ℝ => w q.1 α q.2 :=
    continuous_w.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  exact h.continuousAt.eventually (lt_mem_nhds (hμ x hx))

private theorem isOpen_neg (L α : ℝ) : IsOpen {μ | ∃ x ∈ Icc 0 L, w μ α x < 0} := by
  have h : {μ | ∃ x ∈ Icc 0 L, w μ α x < 0} = ⋃ x ∈ Icc 0 L, {μ | w μ α x < 0} := by
    ext μ
    simp
  rw [h]
  refine isOpen_biUnion fun x _ => ?_
  have h1 : Continuous fun μ => w μ α x :=
    continuous_w.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  exact isOpen_lt h1 continuous_const

/-- A nonnegative solution with `bd ≥ 0` is positive. -/
private theorem pos_of_nonneg (hL : 0 < L) {α β μ : ℝ} (h : ∀ x ∈ Icc 0 L, 0 ≤ w μ α x)
    (hb : 0 ≤ bd L α β μ) : ∀ x ∈ Icc 0 L, 0 < w μ α x := by
  intro x hx
  refine (h x hx).lt_of_ne fun h0 => ?_
  have h1 : dw μ α x = 0 := by
    have hx0 : 0 < x := hx.1.lt_of_ne fun hx0 => by
      rw [← hx0, w_zero] at h0
      exact zero_ne_one h0
    rcases hx.2.lt_or_eq with hxL | rfl
    · refine IsLocalMin.hasDerivAt_eq_zero ?_ (hasDerivAt_w μ α x)
      filter_upwards [Ioo_mem_nhds hx0 hxL] with y hy
      rw [← h0]
      exact h y (Ioo_subset_Icc_self hy)
    · refine le_antisymm ?_ ?_
      · have h2 := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp
          ((hasDerivAt_w μ α x).hasDerivWithinAt (s := Iio x))
        refine le_of_tendsto h2 ?_
        filter_upwards [Ioo_mem_nhdsLT hx0] with y hy
        rw [slope_def_field, ← h0, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (h y (Ioo_subset_Icc_self hy)) (by linarith [hy.2])
      · rwa [bd, ← h0, mul_zero, add_zero] at hb
  have h2 := w_mul_sub μ α x
  rw [← h0, h1] at h2
  simp at h2

private theorem exists_ground (hL : 0 < L) (p : ℝ × ℝ) : ∃ μ, Ground L p μ := by
  obtain ⟨a, ha0, ha, hab⟩ := exists_low hL p.1 p.2
  obtain ⟨b, hb0, hbb⟩ := exists_high hL p.1 p.2
  have hcont := continuous_bd L p.1 p.2
  have hZ : IsCompact (Icc a b ∩ {μ | bd L p.1 p.2 μ = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hcont continuous_const)
  have hab' : a ≤ b := ha0.trans hb0
  have hne : (Icc a b ∩ {μ | bd L p.1 p.2 μ = 0}).Nonempty := by
    obtain ⟨μ, hμ, h⟩ := intermediate_value_Icc' hab' hcont.continuousOn ⟨hbb.le, hab.le⟩
    exact ⟨μ, hμ, h⟩
  obtain ⟨μ, ⟨hμ, hμ0⟩, hleast⟩ := hZ.exists_isLeast hne
  have hμ0' : bd L p.1 p.2 μ = 0 := hμ0
  have hnonneg (ν : ℝ) (hν : ν ∈ Icc a μ) : 0 ≤ bd L p.1 p.2 ν := by
    by_contra! h
    obtain ⟨ξ, hξ, h1⟩ := intermediate_value_Icc' hν.1 hcont.continuousOn ⟨h.le, hab.le⟩
    have h2 : μ ≤ ξ := hleast ⟨⟨hξ.1, hξ.2.trans (hν.2.trans hμ.2)⟩, h1⟩
    have h3 : ν = μ := le_antisymm hν.2 (h2.trans hξ.2)
    rw [h3, hμ0'] at h
    exact lt_irrefl _ h
  have hsub : Icc a μ ⊆ {ν | ∀ x ∈ Icc 0 L, 0 < w ν p.1 x} := by
    refine IsPreconnected.subset_left_of_subset_union (isOpen_pos L p.1) (isOpen_neg L p.1) ?_ ?_
      ⟨a, ⟨le_rfl, hμ.1⟩, ha⟩ isPreconnected_Icc
    · rw [Set.disjoint_left]
      rintro ν h ⟨x, hx, h1⟩
      exact lt_asymm (h x hx) h1
    · intro ν hν
      by_cases h : ∃ x ∈ Icc 0 L, w ν p.1 x < 0
      · exact Or.inr h
      · push Not at h
        exact Or.inl (pos_of_nonneg hL h (hnonneg ν hν))
  refine ⟨μ, hsub ⟨hμ.1, le_rfl⟩, ?_⟩
  rw [bd] at hμ0'
  linarith

end Existence

end RobinFirstEigenvalue

open RobinFirstEigenvalue

/-- **Strict joint concavity of the lowest Robin eigenvalue on an interval.** Let `L > 0`. For `p =
(α, β)`, an eigenfunction with the eigenvalue `μ` is a real function `u` on `[0, L]`, not
identically `0`, with a derivative `v` and `v' = -μ u` on `[0, L]`, one-sided at the ends, such that
`u'(0) = α u(0)` and `u'(L) = -β u(L)`. The numbers `α` and `β` may have either sign.

For every `p` there is a lowest eigenvalue. Let `lam p` be this eigenvalue. Then:

* `lam` is continuously differentiable and strictly concave on `ℝ × ℝ`;
* for every `p` there is an eigenfunction `u` of `lam p` with `∫ u² = 1` over `[0, L]`;
* for every such `u`, both `u(0)²` and `u(L)²` are positive, the derivative of `lam` at `p` is `(a,
  b) ↦ u(0)² a + u(L)² b`, that is, its gradient is `(u(0)², u(L)²)`, and `lam p' < lam p + u(0)²
  (α' - α) + u(L)² (β' - β)` for every `p' = (α', β')` other than `p`.

Source: derived here. For the variational treatment of Robin eigenvalues see V. Ivrii, *Partial
Differential Equations*, University of Toronto,
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf, Appendix 4.A. -/
public theorem robin_first_eigenvalue_strictConcave {L : ℝ} (hL : 0 < L) :
    let IsEigenfunction : ℝ × ℝ → ℝ → (ℝ → ℝ) → Prop := fun p μ u =>
      (∃ x ∈ Icc 0 L, u x ≠ 0) ∧ ∃ v : ℝ → ℝ,
        (∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x) ∧
        (∀ x ∈ Icc 0 L, HasDerivWithinAt v (-(μ * u x)) (Icc 0 L) x) ∧
        v 0 = p.1 * u 0 ∧ v L = -(p.2 * u L)
    (∀ p, ∃ μ, IsLeast {ν | ∃ u, IsEigenfunction p ν u} μ) ∧
    ∀ lam : ℝ × ℝ → ℝ, (∀ p, IsLeast {ν | ∃ u, IsEigenfunction p ν u} (lam p)) →
      ContDiff ℝ 1 lam ∧ StrictConcaveOn ℝ univ lam ∧
      ∀ p, (∃ u, IsEigenfunction p (lam p) u ∧ ∫ x in (0 : ℝ)..L, u x ^ 2 = 1) ∧
        ∀ u, IsEigenfunction p (lam p) u → ∫ x in (0 : ℝ)..L, u x ^ 2 = 1 →
          0 < u 0 ^ 2 ∧ 0 < u L ^ 2 ∧
          HasFDerivAt lam (u 0 ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
            u L ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
          ∀ p', p' ≠ p →
            lam p' < lam p + (u 0 ^ 2 * (p'.1 - p.1) + u L ^ 2 * (p'.2 - p.2)) := by
  intro IsEigenfunction
  refine ⟨fun p => ?_, fun lam hlam => ?_⟩
  · obtain ⟨μ, hμ⟩ := exists_ground hL p
    exact ⟨μ, hμ.isLeast hL⟩
  have hG (p : ℝ × ℝ) : Ground L p (lam p) := by
    obtain ⟨μ, hμ⟩ := exists_ground hL p
    rwa [(hlam p).unique (hμ.isLeast hL)]
  have hLm : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  let N : ℝ × ℝ → ℝ := fun p => ∫ x in (0 : ℝ)..L, w (lam p) p.1 x ^ 2
  have hN (p : ℝ × ℝ) : 0 < N p := integral_sq_pos hL _ _
  let g₁ : ℝ × ℝ → ℝ := fun p => 1 / N p
  let g₂ : ℝ × ℝ → ℝ := fun p => w (lam p) p.1 L ^ 2 / N p
  have hplane (p p' : ℝ × ℝ) (hne : p' ≠ p) :
      lam p' < lam p + (g₁ p * (p'.1 - p.1) + g₂ p * (p'.2 - p.2)) := by
    have h1 := (hG p).supporting hL (hG p') hne
    have h2 : lam p + (g₁ p * (p'.1 - p.1) + g₂ p * (p'.2 - p.2)) =
        (lam p * N p + (p'.1 - p.1) + (p'.2 - p.2) * w (lam p) p.1 L ^ 2) / N p := by
      have h3 := (hN p).ne'
      simp only [g₁, g₂]
      field_simp
      ring
    rw [h2, lt_div_iff₀ (hN p)]
    exact h1
  have hconc : StrictConcaveOn ℝ univ lam := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hx : x ≠ a • x + b • y := fun h => hxy (by
      have h1 : b • x = b • y := by
        have h2 : (a + b) • x = a • x + b • y := by rw [hab, one_smul]; exact h
        rw [add_smul] at h2
        exact add_left_cancel h2
      exact smul_right_injective _ hb.ne' h1)
    have hy : y ≠ a • x + b • y := fun h => hxy (by
      have h1 : a • y = a • x := by
        have h2 : (a + b) • y = a • x + b • y := by rw [hab, one_smul]; exact h
        rw [add_smul] at h2
        exact add_right_cancel h2
      exact (smul_right_injective _ ha.ne' h1).symm)
    have h1 := mul_lt_mul_of_pos_left (hplane _ x hx) ha
    have h2 := mul_lt_mul_of_pos_left (hplane _ y hy) hb
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
    obtain rfl : b = 1 - a := by linarith
    nlinarith
  have hcont : Continuous lam :=
    continuousOn_univ.mp (hconc.concaveOn.continuousOn isOpen_univ)
  have hpar : Continuous fun q : ℝ × ℝ => (lam q, q.1) := hcont.prodMk continuous_fst
  have hwL : Continuous fun q : ℝ × ℝ => w (lam q) q.1 L :=
    continuous_w.comp (hpar.prodMk continuous_const)
  have hwq : Continuous fun z : (ℝ × ℝ) × ℝ => w (lam z.1) z.1.1 z.2 :=
    continuous_w.comp ((hpar.comp continuous_fst).prodMk continuous_snd)
  have hNc : Continuous N :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) x => w (lam q) q.1 x ^ 2) ((continuous_pow 2).comp hwq) 0 L
  have hderiv (p : ℝ × ℝ) : HasFDerivAt lam (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    let I : ℝ × ℝ → ℝ := fun q => ∫ x in (0 : ℝ)..L, w (lam p) p.1 x * w (lam q) q.1 x
    have hIc : Continuous I :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) x => w (lam p) p.1 x * w (lam q) q.1 x)
        (((continuous_w_right (lam p) p.1).comp continuous_snd).mul hwq) 0 L
    have hI (q : ℝ × ℝ) : 0 < I q := by
      refine intervalIntegral.integral_pos hL
        ((continuous_w_right _ _).mul (continuous_w_right _ _)).continuousOn
        (fun x hx => ?_) ⟨0, ⟨le_rfl, hL.le⟩, by rw [w_zero, w_zero]; norm_num⟩
      exact (mul_pos ((hG p).1 x (Ioc_subset_Icc_self hx))
        ((hG q).1 x (Ioc_subset_Icc_self hx))).le
    have hIp : I p = N p := by
      simp only [I, N, pow_two]
    let A : ℝ × ℝ → ℝ := fun q => 1 / I q
    let B : ℝ × ℝ → ℝ := fun q => w (lam p) p.1 L * w (lam q) q.1 L / I q
    have hA : Continuous A := continuous_const.div hIc fun q => (hI q).ne'
    have hB : Continuous B := (continuous_const.mul hwL).div hIc fun q => (hI q).ne'
    have hdiff (q : ℝ × ℝ) : lam q - lam p = A q * (q.1 - p.1) + B q * (q.2 - p.2) := by
      have h1 := lagrange (hG p) (hG q)
      have h2 : A q * (q.1 - p.1) + B q * (q.2 - p.2) =
          ((q.1 - p.1) + (q.2 - p.2) * (w (lam p) p.1 L * w (lam q) q.1 L)) / I q := by
        simp only [A, B]
        ring
      rw [h2, eq_div_iff (hI q).ne', ← h1]
    have hAp : A p = g₁ p := by simp only [A, g₁, hIp]
    have hBp : B p = g₂ p := by simp only [B, g₂, hIp, pow_two]
    rw [hasFDerivAt_iff_isLittleO]
    have hsmall {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
        (fun q => f q - f p) =o[𝓝 p] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (hf.tendsto p).sub_const (f p)
    have h1 : (fun q : ℝ × ℝ => q.1 - p.1) =O[𝓝 p] fun q => ‖q - p‖ :=
      Asymptotics.IsBigO.of_bound 1 (.of_forall fun q => by
        rw [one_mul, norm_norm]
        exact norm_fst_le (q - p))
    have h2 : (fun q : ℝ × ℝ => q.2 - p.2) =O[𝓝 p] fun q => ‖q - p‖ :=
      Asymptotics.IsBigO.of_bound 1 (.of_forall fun q => by
        rw [one_mul, norm_norm]
        exact norm_snd_le (q - p))
    have h3 := ((hsmall hA).mul_isBigO h1).add ((hsmall hB).mul_isBigO h2)
    simp only [one_mul] at h3
    refine (Asymptotics.isLittleO_norm_right.mp h3).congr_left fun q => ?_
    rw [hdiff q, hAp, hBp]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    ring
  refine ⟨?_, hconc, fun p => ⟨?_, fun u hu hu1 => ?_⟩⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun p => (hderiv p).differentiableAt, ?_⟩
    rw [show fderiv ℝ lam = fun p => g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ from funext fun p => (hderiv p).fderiv]
    exact ((continuous_const.div hNc fun q => (hN q).ne').smul continuous_const).add
      (((hwL.pow 2).div hNc fun q => (hN q).ne').smul continuous_const)
  · have h1 : IsEig L p (lam p) fun x => (√(N p))⁻¹ * w (lam p) p.1 x := by
      have h0 : (√(N p))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hN p)).ne'
      obtain ⟨⟨x, hx, h2⟩, v, h3, h4, h5, h6⟩ := isEig_w hL (hG p).2
      refine ⟨⟨x, hx, mul_ne_zero h0 h2⟩, fun x => (√(N p))⁻¹ * v x,
        fun x hx => (h3 x hx).const_mul _,
        fun x hx => ((h4 x hx).const_mul _).congr_deriv (by ring), ?_, ?_⟩
      · beta_reduce
        rw [h5]
        ring
      · beta_reduce
        rw [h6]
        ring
    refine ⟨_, h1, ?_⟩
    simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul, inv_pow, Real.sq_sqrt (hN p).le]
    exact inv_mul_cancel₀ (hN p).ne'
  · obtain ⟨h0, h1, -⟩ := IsEig.eq_mul hL (show IsEig L p (lam p) u from hu)
    have h2 : u 0 ^ 2 * N p = 1 := by
      rw [← hu1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hL.le] at hx
      rw [h1 x hx]
      ring
    have h3 : u 0 ^ 2 = g₁ p := eq_div_of_mul_eq (hN p).ne' h2
    have h4 : u L ^ 2 = g₂ p := by
      rw [h1 L hLm, mul_pow, h3]
      simp only [g₁, g₂]
      ring
    have h5 := (hG p).1 L hLm
    rw [h3, h4]
    exact ⟨one_div_pos.mpr (hN p), div_pos (pow_pos h5 2) (hN p), hderiv p, hplane p⟩

end MathlibExt.Analysis.ODE
