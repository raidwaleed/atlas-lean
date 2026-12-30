/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AgeStructuredSIRD
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential decay of infections under the linearizing vaccination law

This module proves one theorem about the age-structured SIRD model whose vaccination rates are
the quotient feedback `Parameters.law` with positive gains `α₁` and `α₂`. In each class the
infected count decays exponentially for as long as the solution stays in the regularity domain.
The two constants depend on the class, but not on the initial state or on the length of the
interval. The bound contains the initial slope next to the initial count, so it also covers a
class without initial infections.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_exponential_decay`

## Proof

On the regularity domain the feedback is a continuous function of the state. Hence an integral
solution that stays there is differentiable on `[0, T]`, and the quotient cancels all other terms
in the derivative of the slope `w` of an infected count `z`. This leaves the linear system
`z' = w`, `w' = -α₂ w - α₁ z`.

For this system take `δ = 2 α₁ α₂ / (2 α₁ + α₂ ^ 2)` and `V = α₁ z ^ 2 + w ^ 2 + δ z w`. Then `V`
lies between `(α₁ z ^ 2 + w ^ 2) / 2` and `3 (α₁ z ^ 2 + w ^ 2) / 2`, and `V' ≤ -(δ / 3) V`. So
`V exp (δ t / 3)` is antitone, which bounds `|z T|` by a multiple of
`(|z 0| + |w 0|) exp (-δ T / 6)`.

## References

* The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
  locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and
  J. J. Winkin, arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Filter MeasureTheory Set Topology

/-! ### The damped linear oscillator -/

/-- The cross coefficient `δ` of the energy is positive and small, and it makes the energy
comparable to `α z ^ 2 + w ^ 2` and dissipated at rate `δ / 3`. -/
private lemma exists_cross_coefficient {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z w : ℝ,
      α * z ^ 2 + w ^ 2 ≤ 2 * (α * z ^ 2 + w ^ 2 + δ * (z * w)) ∧
      2 * (α * z ^ 2 + w ^ 2 + δ * (z * w)) ≤ 3 * (α * z ^ 2 + w ^ 2) ∧
      α * (2 * z * w) + 2 * w * (-(β * w) - α * z) + δ * (w * w + z * (-(β * w) - α * z)) ≤
        -(δ / 3) * (α * z ^ 2 + w ^ 2 + δ * (z * w)) := by
  have hden : 0 < 2 * α + β ^ 2 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * α * β / (2 * α + β ^ 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  have hmul : δ * (2 * α + β ^ 2) = 2 * α * β := by rw [hδ, div_mul_cancel₀ _ hden.ne']
  have hle : δ ≤ β := by
    refine le_of_mul_le_mul_right ?_ hden
    rw [hmul]
    nlinarith [pow_pos hβ 3]
  have hsq : 2 * δ ^ 2 ≤ α := by
    have h : 2 * δ ^ 2 * (2 * α + β ^ 2) ^ 2 ≤ α * (2 * α + β ^ 2) ^ 2 := by
      calc 2 * δ ^ 2 * (2 * α + β ^ 2) ^ 2 = 2 * (δ * (2 * α + β ^ 2)) ^ 2 := by ring
        _ = α * (8 * α * β ^ 2) := by rw [hmul]; ring
        _ ≤ α * (2 * α + β ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * α - β ^ 2)]) hα.le
    exact le_of_mul_le_mul_right h (by positivity)
  refine ⟨δ, hδ0, fun z w => ?_⟩
  have hz : 2 * δ ^ 2 * z ^ 2 ≤ α * z ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg z)
  have hnn : 0 ≤ δ ^ 2 * z ^ 2 := by positivity
  have hlow : α * z ^ 2 + w ^ 2 ≤ 2 * (α * z ^ 2 + w ^ 2 + δ * (z * w)) := by
    nlinarith [sq_nonneg (w + δ * z)]
  have hup : 2 * (α * z ^ 2 + w ^ 2 + δ * (z * w)) ≤ 3 * (α * z ^ 2 + w ^ 2) := by
    nlinarith [sq_nonneg (w - δ * z)]
  refine ⟨hlow, hup, ?_⟩
  -- completing the square absorbs the cross term in half of the dissipation
  have hdis : β * w ^ 2 + δ * α / 2 * z ^ 2 ≤
      (2 * β - δ) * w ^ 2 + δ * α * z ^ 2 + δ * β * (z * w) := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * α)
    have h : 0 ≤ δ * (α * z + β * w) ^ 2 := by positivity
    linear_combination h + w ^ 2 * hmul
  have hw : δ * w ^ 2 ≤ 2 * β * w ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
  have hV := mul_le_mul_of_nonneg_left hup hδ0.le
  linarith

/-- Solutions of `z' = w`, `w' = -β w - α z` with positive `α` and `β` decay exponentially, with
constants that depend on neither the solution nor the length of the interval. -/
private lemma exists_oscillator_decay {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ T : ℝ, 0 ≤ T → ∀ z w : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, HasDerivWithinAt z (w t) (Icc 0 T) t) →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt w (-(β * w t) - α * z t) (Icc 0 T) t) →
      |z T| ≤ C * (|z 0| + |w 0|) * Real.exp (-μ * T) := by
  obtain ⟨δ, hδ, hδV⟩ := exists_cross_coefficient hα hβ
  have hC : 1 ≤ 3 * (1 + 1 / α) := by linarith [one_div_pos.2 hα]
  refine ⟨3 * (1 + 1 / α), δ / 6, by positivity, by positivity, fun T hT z w hz hw => ?_⟩
  -- the weighted energy is antitone
  have hE (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt
        (fun s => (α * z s ^ 2 + w s ^ 2 + δ * (z s * w s)) * Real.exp (δ / 3 * s))
        ((α * (2 * z t * w t) + 2 * w t * (-(β * w t) - α * z t) +
          δ * (w t * w t + z t * (-(β * w t) - α * z t))) * Real.exp (δ / 3 * t) +
          (α * z t ^ 2 + w t ^ 2 + δ * (z t * w t)) * (Real.exp (δ / 3 * t) * (δ / 3)))
        (Icc 0 T) t := by
    have hz2 := ((hz t ht).fun_pow 2).const_mul α
    have hw2 := (hw t ht).fun_pow 2
    have hzw := ((hz t ht).fun_mul (hw t ht)).const_mul δ
    have he := ((hasDerivAt_id' t).hasDerivWithinAt (s := Icc 0 T)).const_mul (δ / 3) |>.exp
    exact (((hz2.fun_add hw2).fun_add hzw).fun_mul he).congr_deriv (by simp)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (fun t ht => (hE t ht).continuousWithinAt)
    (fun t ht => (hE t (interior_subset ht)).mono interior_subset) fun t _ => by
      have h := mul_le_mul_of_nonneg_right (hδV (z t) (w t)).2.2 (Real.exp_pos (δ / 3 * t)).le
      linarith
  have hVT := hanti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [mul_zero, Real.exp_zero, mul_one] at hVT
  -- compare the energy with the squares at both ends
  have hexp : Real.exp (δ / 3 * T) = Real.exp (δ / 6 * T) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hend : (|z T| * Real.exp (δ / 6 * T)) ^ 2 ≤
      (3 * (1 + 1 / α) * (|z 0| + |w 0|)) ^ 2 := by
    have h₁ : α * z T ^ 2 * Real.exp (δ / 3 * T) ≤ 3 * (α * z 0 ^ 2 + w 0 ^ 2) := by
      have h := mul_le_mul_of_nonneg_right (hδV (z T) (w T)).1 (Real.exp_pos (δ / 3 * T)).le
      have h' : 0 ≤ w T ^ 2 * Real.exp (δ / 3 * T) := by positivity
      linarith [(hδV (z 0) (w 0)).2.1]
    have h₂ : α * z 0 ^ 2 + w 0 ^ 2 ≤ (α + 1) * (|z 0| + |w 0|) ^ 2 := by
      have h₃ : z 0 ^ 2 ≤ (|z 0| + |w 0|) ^ 2 := by
        rw [← sq_abs (z 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2
      have h₄ : w 0 ^ 2 ≤ (|z 0| + |w 0|) ^ 2 := by
        rw [← sq_abs (w 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _)) 2
      linarith [mul_le_mul_of_nonneg_left h₃ hα.le]
    have h₅ : z T ^ 2 * Real.exp (δ / 3 * T) ≤ 3 * (1 + 1 / α) * (|z 0| + |w 0|) ^ 2 := by
      refine le_of_mul_le_mul_left ?_ hα
      calc α * (z T ^ 2 * Real.exp (δ / 3 * T)) = α * z T ^ 2 * Real.exp (δ / 3 * T) := by ring
        _ ≤ 3 * ((α + 1) * (|z 0| + |w 0|) ^ 2) := by linarith
        _ = α * (3 * (1 + 1 / α) * (|z 0| + |w 0|) ^ 2) := by field_simp
    calc (|z T| * Real.exp (δ / 6 * T)) ^ 2 = z T ^ 2 * Real.exp (δ / 3 * T) := by
          rw [mul_pow, sq_abs, hexp]
      _ ≤ 3 * (1 + 1 / α) * (|z 0| + |w 0|) ^ 2 := h₅
      _ ≤ (3 * (1 + 1 / α)) ^ 2 * (|z 0| + |w 0|) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (sq_nonneg _)
      _ = (3 * (1 + 1 / α) * (|z 0| + |w 0|)) ^ 2 := by ring
  have hfin := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hend
  calc |z T| = |z T| * Real.exp (δ / 6 * T) * Real.exp (-(δ / 6) * T) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ 3 * (1 + 1 / α) * (|z 0| + |w 0|) * Real.exp (-(δ / 6) * T) :=
        mul_le_mul_of_nonneg_right hfin (Real.exp_pos _).le

/-! ### Regular solutions of the closed loop -/

variable {n : ℕ} (m : Parameters n)

variable (a : Gains n)

private lemma continuous_force (k : Fin n) : Continuous fun i : Fin n → ℝ => m.force i k := by
  unfold Parameters.force
  fun_prop

/-- On the regularity domain the closed-loop field is continuous. -/
private lemma continuousOn_closedLoop :
    ContinuousOn (fun y => m.field y (m.law a y)) m.domain := by
  have hS (k : Fin n) : Continuous fun y : State n => y.1.1 k := by fun_prop
  have hI (k : Fin n) : Continuous fun y : State n => y.1.2 k := by fun_prop
  have hF (k : Fin n) : Continuous fun y : State n => m.force y.1.2 k :=
    (continuous_force m k).comp (by fun_prop)
  have hslope (k : Fin n) : Continuous fun y : State n => m.slope y k :=
    ((hS k).mul (hF k)).sub ((hI k).const_mul _)
  have hG (k : Fin n) : Continuous fun y : State n => m.force (m.slope y) k :=
    (continuous_force m k).comp (continuous_pi hslope)
  have hdrift (k : Fin n) : Continuous fun y : State n => m.drift y k :=
    (((hS k).mul ((hF k).pow 2)).neg.add ((hS k).mul (hG k))).sub ((hslope k).const_mul _)
  have hcoeff (k : Fin n) : Continuous fun y : State n => m.coefficient y k :=
    (((hS k).const_mul _).mul (hF k)).neg
  have hlaw (k : Fin n) : ContinuousOn (fun y : State n => m.law a y k) m.domain := by
    refine ContinuousOn.div ?_ (hcoeff k).continuousOn fun y hy => ?_
    · exact ((((hslope k).const_mul _).neg.sub ((hI k).const_mul _)).sub
        (hdrift k)).continuousOn
    · exact neg_ne_zero.2 (mul_ne_zero
        (mul_ne_zero (m.efficacy_mem k).1.ne' (hy k).1) (hy k).2)
  have hvac (k : Fin n) :
      ContinuousOn (fun y : State n => m.efficacy k * m.law a y k * y.1.1 k) m.domain :=
    (continuousOn_const.mul (hlaw k)).mul (hS k).continuousOn
  exact ((continuousOn_pi.2 fun k => ((hS k).mul (hF k)).neg.continuousOn.sub (hvac k)).prodMk
    (continuous_pi hslope).continuousOn).prodMk
    ((continuousOn_pi.2 fun k => ((hI k).const_mul _).continuousOn.add (hvac k)).prodMk
      (continuous_pi fun k => (hI k).const_mul _).continuousOn)

/-- An integral solution of the closed loop that stays in the regularity domain is
differentiable within `[0, T]` (with one-sided derivatives at the endpoints when `0 < T`). -/
private lemma hasDerivWithinAt_of_isSolutionOn {T : ℝ} (hT : 0 ≤ T) {x : ℝ → State n}
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, x t ∈ m.domain)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt x (m.field (x t) (m.law a (x t))) (Icc 0 T) t := by
  have hc : ContinuousOn x (Icc 0 T) := by
    have h := (continuousOn_const (c := x 0)).add
      (intervalIntegral.continuousOn_primitive_interval' (hx T ⟨hT, le_rfl⟩).1 left_mem_uIcc)
    rw [uIcc_of_le hT] at h
    exact h.congr fun s hs => (hx s hs).2
  have hF : ContinuousOn (fun s => m.field (x s) (m.law a (x s))) (Icc 0 T) :=
    (continuousOn_closedLoop m a).comp hc hd
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (hx t ht).1
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hF t ht)).const_add
    (x 0)).congr (fun s hs => (hx s hs).2) (hx t ht).2

/-- The quotient feedback cancels the drift: at a regular state the slope changes at the rate
`-α₂ w - α₁ z`, where `z` is the infected count and `w` its slope. -/
private lemma drift_add_coefficient_mul_law {y : State n} (hy : y ∈ m.domain) (k : Fin n) :
    m.drift y k + m.coefficient y k * m.law a y k =
      -(a.α₂ k * m.slope y k) - a.α₁ k * y.1.2 k := by
  have h : m.coefficient y k ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (m.efficacy_mem k).1.ne' (hy k).1) (hy k).2)
  rw [Parameters.law, mul_div_cancel₀ _ h]
  ring

/-- Along a differentiable curve driven by the controlled field, the slope of an infected count
has derivative `drift + coefficient * u`. -/
private lemma hasDerivWithinAt_slope {s : Set ℝ} {x : ℝ → State n} {t : ℝ} {u : Fin n → ℝ}
    (hx : HasDerivWithinAt x (m.field (x t) u) s t) (k : Fin n) :
    HasDerivWithinAt (fun r => m.slope (x r) k)
      (m.drift (x t) k + m.coefficient (x t) k * u k) s t := by
  have hS := hasDerivWithinAt_pi.1 hx.fst.fst k
  have hI := hasDerivWithinAt_pi.1 hx.fst.snd
  have hF : HasDerivWithinAt (fun r => m.force (x r).1.2 k) (m.force (m.slope (x t)) k) s t :=
    (HasDerivWithinAt.fun_sum fun j _ =>
      ((hI j).const_mul (m.contact k j)).div_const (m.size j)).const_mul m.transmission
  refine ((hS.fun_mul hF).fun_sub ((hI k).const_mul (m.removal k))).congr_deriv ?_
  simp only [Parameters.field, Parameters.drift, Parameters.coefficient]
  ring

/-- Corrected estimate, derived here. For positive gains and each class `k` there are positive
`C, μ` independent of the initial state and duration. For every `T ≥ 0` and every solution from
the box under the quotient feedback staying in `𝒟` on `[0,T]`, the infected count satisfies
`Iₖ(T) ≤ C (Iₖ(0) + |Iₖ'(0)|) exp(-μ T)`, with the initial slope given by the field.

Source: For the feedback, not the corrected bound, the ATLAS roadmap, *Feedback-linearizing
vaccination law for the age-structured SIRD model*, locates exponential stability in Section 4 of
[C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin, arXiv:2410.19481 (2024)
(not read; unverified)][sonveaux2024observer]. -/
theorem sird_exponential_decay (k : Fin n) :
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ (T : ℝ), 0 ≤ T → ∀ x : ℝ → State n, x 0 ∈ m.box →
      m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) → (∀ t ∈ Icc 0 T, x t ∈ m.domain) →
      (x T).1.2 k ≤ C * ((x 0).1.2 k + |m.slope (x 0) k|) * Real.exp (-μ * T) := by
  obtain ⟨C, μ, hC, hμ, h⟩ := exists_oscillator_decay (a.first_pos k) (a.second_pos k)
  refine ⟨C, μ, hC, hμ, fun T hT x h₀ hx hd => ?_⟩
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) := hasDerivWithinAt_of_isSolutionOn m a hT hx hd ht
  have hdecay := h T hT (fun t => (x t).1.2 k) (fun t => m.slope (x t) k)
    (fun t ht => hasDerivWithinAt_pi.1 (hderiv t ht).fst.snd k) fun t ht =>
      (hasDerivWithinAt_slope m (hderiv t ht) k).congr_deriv
        (drift_add_coefficient_mul_law m a (hd t ht) k)
  simp only [abs_of_nonneg (h₀ k).2.1] at hdecay
  exact (le_abs_self _).trans hdecay

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
