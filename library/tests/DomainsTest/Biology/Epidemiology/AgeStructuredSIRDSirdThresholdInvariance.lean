/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.AgeStructuredSIRD
import Domains.Biology.Epidemiology.AgeStructuredSIRDSirdThresholdInvariance
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the smaller invariant box of the age-structured SIRD system

In the two-class model `chain` the only contacts are those of class `0` with class `1`, so class
`1` has a zero contact row. The explicit solution `path` under the time-varying nonnegative input
`rate` starts with no infections in class `0`; that count rises to `1/8` at `log 2`. The
thresholds `(2, 2)` for the susceptible and `(2, 1)` for the infected counts meet the hypothesis
with equality in class `0` and are attained initially except by the infections of class `0`.
-/

open Domains.Biology.Epidemiology.AgeStructuredSIRD Set MeasureTheory
open WantedExt.Biology.Epidemiology.AgeStructuredSIRDWanted

namespace DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdThresholdInvariance

noncomputable section

/-- Class `0` meets only class `1`, and class `1` has no contacts. -/
private def chain : Parameters 2 where
  classes := by norm_num
  size _ := 4
  contact := ![![0, 1], ![0, 0]]
  transmission := 1
  recovery _ := 1 / 2
  mortality _ := 1 / 2
  efficacy _ := 1 / 2
  size_pos _ := by norm_num
  contact_nonneg k j := by fin_cases k <;> fin_cases j <;> norm_num
  transmission_mem := ⟨zero_lt_one, le_rfl⟩
  recovery_nonneg _ := by norm_num
  mortality_nonneg _ := by norm_num
  removal_pos _ := by norm_num
  efficacy_mem _ := by norm_num

/-- The threshold inequality holds in both classes, with equality in class `0`. -/
private lemma chain_threshold (k : Fin 2) :
    chain.transmission * (∑ j, chain.contact k j) * (![2, 2] : Fin 2 → ℝ) k ≤
      chain.removal k * (![2, 1] : Fin 2 → ℝ) k := by
  fin_cases k <;> norm_num [chain, Parameters.removal, Fin.sum_univ_two]

-- Every solution of the model from the smaller box, whatever the input, has at most three
-- infections in total, although the population box alone would allow eight.
example (T : ℝ) (hT : 0 ≤ T) (u : ℝ → Fin 2 → ℝ) (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k)
    (hint : IntervalIntegrable u volume 0 T) (x : ℝ → State 2) (h₀ : x 0 ∈ chain.box)
    (hS : (x 0).1.1 ≤ ![2, 2]) (hI : (x 0).1.2 ≤ ![2, 1])
    (hx : chain.IsSolutionOn u x (Icc 0 T)) : (x T).1.2 0 + (x T).1.2 1 ≤ 3 := by
  have h := (sird_threshold_invariance chain ![2, 2] ![2, 1]
    (fun k => by fin_cases k <;> norm_num) (fun k => by fin_cases k <;> norm_num)
    chain_threshold T hT u hu hint x h₀ ⟨hS, hI⟩ hx T ⟨hT, le_rfl⟩).2
  have h0 : (x T).1.2 0 ≤ 2 := h 0
  have h1 : (x T).1.2 1 ≤ 1 := h 1
  linarith

/-- A vector of quadratic polynomials in `exp (-t)`. -/
private def mode (a b c : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun k => a k + b k * Real.exp (-t) + c k * Real.exp (-t) ^ 2

private lemma hasDerivAt_mode (a b c : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (mode a b c) (mode 0 (-b) (-2 • c) t) t := by
  refine hasDerivAt_pi.mpr fun k => ?_
  have he : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  refine (((he.const_mul (b k)).const_add (a k)).add ((he.pow 2).const_mul (c k))).congr_deriv ?_
  simp [mode]
  ring

private lemma continuous_mode (a b c : Fin 2 → ℝ) : Continuous (mode a b c) := by
  unfold mode
  fun_prop

/-- The infections of class `0` are `(exp (-t) - exp (-2 t)) / 2`. -/
private def path (t : ℝ) : State 2 :=
  ((mode 0 ![2, 2] 0 t, mode 0 ![1 / 2, 1] ![-1 / 2, 0] t),
    (mode ![31 / 8, 7 / 2] ![-9 / 4, -5 / 2] ![3 / 8, 0] t,
      mode ![1 / 8, 1 / 2] ![-1 / 4, -1 / 2] ![1 / 8, 0] t))

/-- The vaccination rates, nonnegative for `t ≥ 0`. -/
private def rate (t : ℝ) : Fin 2 → ℝ := mode ![2, 2] ![-1 / 2, 0] 0 t

private lemma rate_nonneg {t : ℝ} (ht : 0 ≤ t) (k : Fin 2) : 0 ≤ rate t k := by
  have h : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  fin_cases k
  · norm_num [rate, mode]
    linarith
  · norm_num [rate, mode]

private lemma path_zero_mem_box : path 0 ∈ chain.box := by
  intro k
  fin_cases k <;> norm_num [path, mode, chain]

private lemma isSolutionOn_path (T : ℝ) : chain.IsSolutionOn rate path (Icc 0 T) := by
  intro t _
  let v : ℝ → State 2 := fun s =>
    ((mode 0 (-![2, 2]) (-2 • 0) s, mode 0 (-![1 / 2, 1]) (-2 • ![-1 / 2, 0]) s),
      (mode 0 (-![-9 / 4, -5 / 2]) (-2 • ![3 / 8, 0]) s,
        mode 0 (-![-1 / 4, -1 / 2]) (-2 • ![1 / 8, 0]) s))
  have hf (s : ℝ) : chain.field (path s) (rate s) = v s := by
    ext k <;> fin_cases k <;>
      simp [Parameters.field, Parameters.slope, Parameters.force, Parameters.removal, chain, path,
        rate, mode, v, Fin.sum_univ_two] <;> ring
  have hv : IntervalIntegrable v volume 0 t :=
    (((continuous_mode _ _ _).prodMk (continuous_mode _ _ _)).prodMk
      ((continuous_mode _ _ _).prodMk (continuous_mode _ _ _))).intervalIntegrable _ _
  have hd (s : ℝ) : HasDerivAt path (v s) s :=
    ((hasDerivAt_mode _ _ _ s).prodMk (hasDerivAt_mode _ _ _ s)).prodMk
      ((hasDerivAt_mode _ _ _ s).prodMk (hasDerivAt_mode _ _ _ s))
  simp only [hf]
  exact ⟨hv, by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hv,
    add_sub_cancel]⟩

private lemma path_zero_le : (path 0).1.1 ≤ ![2, 2] ∧ (path 0).1.2 ≤ ![2, 1] := by
  constructor <;> intro k <;> fin_cases k <;> norm_num [path, mode]

-- All hypotheses hold together for this solution, and the bounds persist for all time.
example (t : ℝ) (ht : 0 ≤ t) : (path t).1.1 ≤ ![2, 2] ∧ (path t).1.2 ≤ ![2, 1] :=
  sird_threshold_invariance chain ![2, 2] ![2, 1]
    (fun k => by fin_cases k <;> norm_num) (fun k => by fin_cases k <;> norm_num)
    chain_threshold t ht rate (fun _ hr k => rate_nonneg hr.1 k)
    ((continuous_mode _ _ _).intervalIntegrable _ _) path path_zero_mem_box path_zero_le
    (isSolutionOn_path t) t ⟨ht, le_rfl⟩

/-- At time `log 2` class `0` has `1 / 8` infections, after starting with none. -/
private lemma path_log_two : (path 0).1.2 0 = 0 ∧ (path (Real.log 2)).1.2 0 = 1 / 8 := by
  constructor <;> norm_num [path, mode, Real.exp_neg, Real.exp_log]

-- The threshold inequality matters. With the infected threshold `1 / 16` in class `0` it fails
-- there, and the same solution satisfies the initial bounds but exceeds that threshold later.
example : ¬ chain.transmission * (∑ j, chain.contact 0 j) * 2 ≤ chain.removal 0 * (1 / 16) ∧
    ((path 0).1.1 ≤ ![2, 2] ∧ (path 0).1.2 ≤ ![1 / 16, 1]) ∧
    ¬ (path (Real.log 2)).1.2 ≤ ![1 / 16, 1] := by
  refine ⟨?_, ⟨path_zero_le.1, fun k => ?_⟩, fun h => ?_⟩
  · norm_num [chain, Parameters.removal, Fin.sum_univ_two]
  · fin_cases k <;> norm_num [path, mode]
  · have h0 : (path (Real.log 2)).1.2 0 ≤ 1 / 16 := h 0
    rw [path_log_two.2] at h0
    norm_num at h0

end

end DomainsTest.Biology.Epidemiology.AgeStructuredSIRDSirdThresholdInvariance
