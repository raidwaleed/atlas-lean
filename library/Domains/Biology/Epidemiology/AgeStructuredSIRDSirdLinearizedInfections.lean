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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic.Ring

/-!
# Linear infected dynamics under the quotient vaccination law

In the age-structured SIRD model of
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters`, the feedback
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.law` divides by the coefficient of the
vaccination rate in the second derivative of the infected count. On the regularity domain
`Domains.Biology.Epidemiology.AgeStructuredSIRD.Parameters.domain` that coefficient is nonzero,
and the feedback replaces the nonlinear second derivative by a linear one, class by class.

## Main results

* `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.sird_linearized_infections`: let a
  solution of the closed loop stay in the regularity domain on `[0,T]` with `T > 0`. Then at every
  time of `[0,T]`, endpoints included, the infected count of each class has the slope as its
  derivative within `[0,T]`, and the slope has the derivative `-α₂ z₂ - α₁ I`, where `z₂` is the
  slope, `I` the infected count, and `α₁`, `α₂` the positive gains of the class.

## Proof

A solution is only assumed to satisfy an integral equation with an integrable right hand side.

* A primitive of an integrable function is continuous, so the solution is continuous on `[0,T]`.
* The closed-loop field is continuous on the regularity domain
  (`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.continuousOn_closedLoop`),
  because the law is a quotient of continuous functions
  (`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.continuous_force`,
  `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.continuous_slope`) whose denominator does
  not vanish there (`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.coefficient_ne_zero`,
  `WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.continuousOn_law`).
* Hence the right hand side is continuous in time, and Mathlib's
  `ODE.hasDerivWithinAt_picard_Icc` differentiates the integral equation within `[0,T]`
  (`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.hasDerivWithinAt_solution`).
* The infected component of this derivative is the slope. The product rule and the linearity of
  the force of infection
  (`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.hasDerivWithinAt_force`) give the
  derivative of the slope as the drift plus the coefficient times the vaccination rate, and the
  law turns this into the linear expression
  (`WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted.drift_add_coefficient_mul_law`).

The definitions of the model are unfolded through `import all`.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer].
-/

public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open Set

variable {n : ℕ} (m : Parameters n)

/-- The force of infection depends continuously on the infected counts. -/
private lemma continuous_force {X : Type*} [TopologicalSpace X] {i : X → Fin n → ℝ}
    (hi : Continuous i) (k : Fin n) : Continuous fun y => m.force (i y) k := by
  unfold Parameters.force
  fun_prop

/-- The slope of the infected count is a continuous function of the state. -/
private lemma continuous_slope (k : Fin n) : Continuous fun y : State n => m.slope y k := by
  have hF := continuous_force m (i := fun y : State n => y.1.2) (by fun_prop) k
  unfold Parameters.slope
  fun_prop

/-- The coefficient of the vaccination rate does not vanish on the regularity domain. -/
private lemma coefficient_ne_zero {y : State n} (hy : y ∈ m.domain) (k : Fin n) :
    m.coefficient y k ≠ 0 :=
  neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (m.efficacy_mem k).1.ne' (hy k).1) (hy k).2)

/-- The force of infection is linear in the infected counts, so its derivative is the force
evaluated at their derivatives. -/
private lemma hasDerivWithinAt_force {i : ℝ → Fin n → ℝ} {i' : Fin n → ℝ} {J : Set ℝ} {t : ℝ}
    (hi : ∀ j, HasDerivWithinAt (fun s => i s j) (i' j) J t) (k : Fin n) :
    HasDerivWithinAt (fun s => m.force (i s) k) (m.force i' k) J t :=
  (HasDerivWithinAt.fun_sum fun j _ => ((hi j).const_mul _).div_const _).const_mul _

variable (a : Gains n)

/-- The quotient law is continuous on the regularity domain. -/
private lemma continuousOn_law : ContinuousOn (m.law a) m.domain := by
  refine continuousOn_pi.mpr fun k => ContinuousOn.div ?_ ?_ fun y hy => coefficient_ne_zero m hy k
  all_goals
    refine Continuous.continuousOn ?_
    have hF := continuous_force m (i := fun y : State n => y.1.2) (by fun_prop) k
    have hG := continuous_force m (i := m.slope) (continuous_pi (continuous_slope m)) k
    have hs := continuous_slope m k
    simp only [Parameters.drift, Parameters.coefficient]
    fun_prop

/-- The SIRD field under the quotient law is continuous on the regularity domain. -/
private lemma continuousOn_closedLoop :
    ContinuousOn (fun y => m.field y (m.law a y)) m.domain := by
  have hl := continuousOn_pi.mp (continuousOn_law m a)
  have hF := continuous_force m (i := fun y : State n => y.1.2) (by fun_prop)
  have hs := continuous_pi (continuous_slope m)
  have hv (k : Fin n) :
      ContinuousOn (fun y : State n => m.efficacy k * m.law a y k * y.1.1 k) m.domain :=
    (continuousOn_const.mul (hl k)).mul (by fun_prop)
  unfold Parameters.field
  refine ((continuousOn_pi.mpr fun k => ?_).prodMk hs.continuousOn).prodMk
    ((continuousOn_pi.mpr fun k => ?_).prodMk (by fun_prop))
  · exact ContinuousOn.sub (Continuous.continuousOn (by fun_prop)) (hv k)
  · exact ContinuousOn.add (Continuous.continuousOn (by fun_prop)) (hv k)

/-- At a regular state the quotient law makes the second derivative of the infected count linear. -/
private lemma drift_add_coefficient_mul_law {y : State n} (hy : y ∈ m.domain) (k : Fin n) :
    m.drift y k + m.coefficient y k * m.law a y k =
      -(a.α₂ k * m.slope y k) - a.α₁ k * y.1.2 k := by
  rw [Parameters.law, mul_div_cancel₀ _ (coefficient_ne_zero m hy k), add_sub_cancel]

/-- A closed-loop solution that stays in the regularity domain on `[0,T]` is differentiable within
`[0,T]`, and its derivative is the field. -/
private lemma hasDerivWithinAt_solution {T : ℝ} (hT : 0 ≤ T) {x : ℝ → State n}
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, x t ∈ m.domain)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt x (m.field (x t) (m.law a (x t))) (Icc 0 T) t := by
  have hc : ContinuousOn x (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (hx T ⟨hT, le_rfl⟩).1
      left_mem_uIcc
    rw [uIcc_of_le hT] at h
    exact (h.const_add (x 0)).congr fun s hs => (hx s hs).2
  have hf : ContinuousOn (Function.uncurry fun (_ : ℝ) y => m.field y (m.law a y))
      (Icc 0 T ×ˢ m.domain) :=
    (continuousOn_closedLoop m a).comp continuousOn_snd fun _ hz => hz.2
  exact (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hf hc hd (x 0) ht).congr
    (fun s hs => (hx s hs).2) (hx t ht).2

/-- Sonveaux, Prieur, Besançon and Winkin state that the quotient feedback gives linear
infected dynamics. Along any solution staying in `𝒟` on `[0,T]` with `T > 0`, each infected
count has derivative `z₂` and `z₂` has derivative `-α₂ z₂ - α₁ I` in that class, with positive
gains. Derivatives at the endpoints are taken from within the interval.

Source: The ATLAS roadmap, *Feedback-linearizing vaccination law for the age-structured SIRD model*,
locates exponential stability in Section 4 of [C. Sonveaux, C. Prieur, G. Besançon and J. J. Winkin,
arXiv:2410.19481 (2024) (not read; unverified)][sonveaux2024observer]. -/
theorem sird_linearized_infections (T : ℝ) (hT : 0 < T) (x : ℝ → State n)
    (hx : m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T)) (hd : ∀ t ∈ Icc 0 T, x t ∈ m.domain) :
    ∀ k t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => (x s).1.2 k) (m.slope (x t) k) (Icc 0 T) t ∧
      HasDerivWithinAt (fun s => m.slope (x s) k)
        (-(a.α₂ k * m.slope (x t) k) - a.α₁ k * (x t).1.2 k) (Icc 0 T) t := by
  intro k t ht
  have h := hasDerivWithinAt_solution m a hT.le hx hd ht
  have hS : HasDerivWithinAt (fun s => (x s).1.1 k)
      (-((x t).1.1 k * m.force (x t).1.2 k) -
        m.efficacy k * m.law a (x t) k * (x t).1.1 k) (Icc 0 T) t :=
    (hasDerivWithinAt_pi.mp h.hasFDerivWithinAt.fst.fst.hasDerivWithinAt k).congr_deriv
      (by simp [Parameters.field])
  have hI (j : Fin n) :
      HasDerivWithinAt (fun s => (x s).1.2 j) (m.slope (x t) j) (Icc 0 T) t :=
    (hasDerivWithinAt_pi.mp h.hasFDerivWithinAt.fst.snd.hasDerivWithinAt j).congr_deriv
      (by simp [Parameters.field])
  refine ⟨hI k, ?_⟩
  rw [← drift_add_coefficient_mul_law m a (hd t ht) k]
  refine ((hS.fun_mul (hasDerivWithinAt_force m hI k)).fun_sub
    ((hI k).const_mul (m.removal k))).congr_deriv ?_
  simp only [Parameters.drift, Parameters.coefficient]
  ring

end WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
