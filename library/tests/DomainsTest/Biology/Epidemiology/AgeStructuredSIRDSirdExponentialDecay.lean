/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdExponentialDecay
import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for exponential decay under the linearizing vaccination law

* An explicit regular solution with two interacting classes on every `[0, T]`. Class `0` starts
  without infections and with slope `2`, class `1` starts with one infection and slope `-1`. The
  theorem bounds both infected counts.
* In class `0` of that solution the infected count becomes positive, so a bound by a multiple of
  the initial count alone fails there.
* In any model, a deadline after which the infected count is below a given positive level. The
  deadline serves all regular solutions from the box with a given bound on the initial slope.
-/

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdExponentialDecay

open Domains.Biology.Epidemiology.AgeStructuredSIRD
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted
open Filter MeasureTheory Set Topology

/-- Two classes of size four in full contact, with removal rate two in each class. Nobody dies
in class `1`. -/
private noncomputable def mixing : Parameters 2 where
  classes := Nat.succ_pos 1
  size _ := 4
  contact _ _ := 8
  transmission := 1 / 2
  recovery := ![1, 2]
  mortality := ![1, 0]
  efficacy := ![1 / 2, 1]
  size_pos _ := by norm_num
  contact_nonneg _ _ := by norm_num
  transmission_mem := by norm_num
  recovery_nonneg k := by fin_cases k <;> norm_num
  mortality_nonneg k := by fin_cases k <;> norm_num
  removal_pos k := by fin_cases k <;> norm_num
  efficacy_mem k := by fin_cases k <;> norm_num

/-- The infected counts solve `z'' + 3 z' + 2 z = 0` and `z'' + 2 z' + z = 0`. -/
private def gains : Gains 2 where
  α₁ := ![2, 1]
  α₂ := ![3, 2]
  first_pos k := by fin_cases k <;> norm_num
  second_pos k := by fin_cases k <;> norm_num

/-- The infected counts are `2 e - 2 e ^ 2` and `e`, where `e = exp (-t)`. -/
private noncomputable def path (t : ℝ) : State 2 :=
  ((![2 * (3 - 2 * Real.exp (-t))⁻¹, (3 - 2 * Real.exp (-t))⁻¹],
      ![2 * Real.exp (-t) - 2 * Real.exp (-t) ^ 2, Real.exp (-t)]),
    (![3 - 2 * (3 - 2 * Real.exp (-t))⁻¹ + Real.exp (-t) ^ 2,
        4 - (3 - 2 * Real.exp (-t))⁻¹ - Real.exp (-t)],
      ![(1 - Real.exp (-t)) ^ 2, 0]))

/-- The time derivative of `path` for `t ≥ 0`. -/
private noncomputable def velocity (t : ℝ) : State 2 :=
  ((![-(4 * Real.exp (-t) / (3 - 2 * Real.exp (-t)) ^ 2),
        -(2 * Real.exp (-t) / (3 - 2 * Real.exp (-t)) ^ 2)],
      ![-(2 * Real.exp (-t)) + 4 * Real.exp (-t) ^ 2, -Real.exp (-t)]),
    (![4 * Real.exp (-t) / (3 - 2 * Real.exp (-t)) ^ 2 - 2 * Real.exp (-t) ^ 2,
        2 * Real.exp (-t) / (3 - 2 * Real.exp (-t)) ^ 2 + Real.exp (-t)],
      ![2 * (1 - Real.exp (-t)) * Real.exp (-t), 0]))

private lemma denominator_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 3 - 2 * Real.exp (-t) := by
  linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]

private lemma force_path (t : ℝ) (k : Fin 2) :
    mixing.force (path t).1.2 k = Real.exp (-t) * (3 - 2 * Real.exp (-t)) := by
  simp only [Parameters.force, mixing, path, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private lemma path_zero_mem : path 0 ∈ mixing.box := by
  intro k
  fin_cases k <;> norm_num [path, mixing]

private lemma path_mem_domain {t : ℝ} (ht : 0 ≤ t) : path t ∈ mixing.domain := by
  have hq := (denominator_pos ht).ne'
  intro k
  refine ⟨?_, ?_⟩
  · fin_cases k <;> simp [path, hq]
  · rw [force_path]
    exact mul_ne_zero (Real.exp_ne_zero _) hq

private lemma slope_path {t : ℝ} (ht : 0 ≤ t) :
    mixing.slope (path t) = (velocity t).1.2 := by
  have hq := (denominator_pos ht).ne'
  funext k
  rw [Parameters.slope, force_path]
  fin_cases k <;>
    simp only [Parameters.removal, mixing, path, velocity, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    field_simp <;> ring

private lemma field_path {t : ℝ} (ht : 0 ≤ t) :
    mixing.field (path t) (mixing.law gains (path t)) = velocity t := by
  have hq := (denominator_pos ht).ne'
  have he := Real.exp_ne_zero (-t)
  have hlaw (k : Fin 2) : mixing.efficacy k * mixing.law gains (path t) k * (path t).1.1 k =
      ![4 * Real.exp (-t) / (3 - 2 * Real.exp (-t)) ^ 2 - 2 * Real.exp (-t),
        2 * Real.exp (-t) / (3 - 2 * Real.exp (-t)) ^ 2 - Real.exp (-t)] k := by
    rw [Parameters.law, Parameters.drift, Parameters.coefficient, force_path, slope_path ht]
    fin_cases k <;>
      simp only [Parameters.force, Parameters.removal, mixing, gains, path, velocity,
        Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      field_simp <;> ring
  refine Prod.ext (Prod.ext (funext fun k => ?_) (slope_path ht))
    (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · change -((path t).1.1 k * mixing.force (path t).1.2 k) -
      mixing.efficacy k * mixing.law gains (path t) k * (path t).1.1 k = _
    rw [hlaw, force_path]
    fin_cases k <;>
      simp only [path, velocity, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      field_simp <;> ring
  · change mixing.recovery k * (path t).1.2 k +
      mixing.efficacy k * mixing.law gains (path t) k * (path t).1.1 k = _
    rw [hlaw]
    fin_cases k <;>
      simp only [mixing, path, velocity, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      ring
  · change mixing.mortality k * (path t).1.2 k = _
    fin_cases k <;>
      simp only [mixing, path, velocity, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      ring

private lemma hasDerivAt_path {t : ℝ} (ht : 0 ≤ t) : HasDerivAt path (velocity t) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).fun_neg.exp
  have hq := ((he.const_mul 2).const_sub 3).fun_inv (denominator_pos ht).ne'
  have h2 := he.fun_pow 2
  refine ((hasDerivAt_pi.2 fun k => ?_).prodMk (hasDerivAt_pi.2 fun k => ?_)).prodMk
    ((hasDerivAt_pi.2 fun k => ?_).prodMk (hasDerivAt_pi.2 fun k => ?_))
  · fin_cases k
    · exact (hq.const_mul 2).congr_deriv (by simp; ring)
    · exact hq.congr_deriv (by simp; ring)
  · fin_cases k
    · exact ((he.const_mul 2).fun_sub (h2.const_mul 2)).congr_deriv (by simp; ring)
    · exact he
  · fin_cases k
    · exact (((hq.const_mul 2).const_sub 3).fun_add h2).congr_deriv (by simp; ring)
    · exact ((hq.const_sub 4).fun_sub he).congr_deriv (by simp; ring)
  · fin_cases k
    · exact ((he.const_sub 1).fun_pow 2).congr_deriv (by simp)
    · exact hasDerivAt_const t (0 : ℝ)

private lemma isSolutionOn_path (T : ℝ) :
    mixing.IsSolutionOn (mixing.law gains ∘ path) path (Icc 0 T) := by
  intro t ht
  have hf (s : ℝ) (hs : s ∈ uIcc 0 t) : 0 ≤ s := (uIcc_of_le ht.1 ▸ hs).1
  have hv : IntervalIntegrable velocity volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    have hq (s : ℝ) (hs : s ∈ uIcc 0 t) : (3 - 2 * Real.exp (-s)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (denominator_pos (hf s hs)).ne'
    refine ((continuousOn_pi.2 fun k => ?_).prodMk (continuousOn_pi.2 fun k => ?_)).prodMk
      ((continuousOn_pi.2 fun k => ?_).prodMk (continuousOn_pi.2 fun k => ?_))
    all_goals
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> fun_prop (disch := assumption)
  have heq : EqOn (fun s => mixing.field (path s) ((mixing.law gains ∘ path) s)) velocity
      (uIcc 0 t) := fun s hs => field_path (hf s hs)
  refine ⟨(intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).2 hv, ?_⟩
  rw [intervalIntegral.integral_congr heq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hasDerivAt_path (hf s hs)) hv,
    add_sub_cancel]

-- The theorem applies to both classes. The bound of class `0` comes from the slope alone, and
-- in class `1` the initial slope is negative.
example : ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ T : ℝ, 0 ≤ T →
    2 * Real.exp (-T) - 2 * Real.exp (-T) ^ 2 ≤ C * (0 + |2|) * Real.exp (-μ * T) := by
  obtain ⟨C, μ, hC, hμ, h⟩ := sird_exponential_decay mixing gains 0
  refine ⟨C, μ, hC, hμ, fun T hT => ?_⟩
  have h' := h T hT path path_zero_mem (isSolutionOn_path T) fun t ht => path_mem_domain ht.1
  rw [slope_path le_rfl] at h'
  norm_num [path, velocity] at h' ⊢
  exact h'

example : ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ T : ℝ, 0 ≤ T →
    Real.exp (-T) ≤ C * (1 + |(-1 : ℝ)|) * Real.exp (-μ * T) := by
  obtain ⟨C, μ, hC, hμ, h⟩ := sird_exponential_decay mixing gains 1
  refine ⟨C, μ, hC, hμ, fun T hT => ?_⟩
  have h' := h T hT path path_zero_mem (isSolutionOn_path T) fun t ht => path_mem_domain ht.1
  rw [slope_path le_rfl] at h'
  norm_num [path, velocity] at h' ⊢
  exact h'

-- Without the slope term the bound is false: class `0` has no initial infections, but it has
-- some at every later time.
example (C μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ (path T).1.2 0 ≤ C * (path 0).1.2 0 * Real.exp (-μ * T) := by
  have h₁ : Real.exp (-T) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hT)
  have h₂ : 0 < Real.exp (-T) * (1 - Real.exp (-T)) :=
    mul_pos (Real.exp_pos _) (sub_pos.2 h₁)
  simp only [path, Matrix.cons_val_zero, neg_zero, Real.exp_zero]
  norm_num
  linarith

-- One deadline for regular solutions from the box whose initial slope has `|slope| ≤ B`.
example {n : ℕ} (m : Parameters n) (a : Gains n) (k : Fin n) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, 0 ≤ T → ∀ x : ℝ → State n, x 0 ∈ m.box → |m.slope (x 0) k| ≤ B →
      m.IsSolutionOn (m.law a ∘ x) x (Icc 0 T) → (∀ t ∈ Icc 0 T, x t ∈ m.domain) →
      (x T).1.2 k < ε := by
  obtain ⟨C, μ, hC, hμ, h⟩ := sird_exponential_decay m a k
  have hlim : Tendsto (fun T => C * (m.size k + B) * Real.exp (-μ * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ))).const_mul (C * (m.size k + B))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨T₀, fun T hT hT0 x h₀ hB hx hd => (h T hT0 x h₀ hx hd).trans_lt ?_⟩
  refine lt_of_le_of_lt ?_ (hT₀ T hT)
  have hI : (x 0).1.2 k ≤ m.size k := by linarith [h₀ k]
  gcongr

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdExponentialDecay
