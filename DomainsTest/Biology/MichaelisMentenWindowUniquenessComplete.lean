/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.MichaelisMentenWindowUniquenessComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.MichaelisMentenWindowUniquenessComplete`

Positive test on an explicit nonzero exponential-decay window solution (`k₁ = 0`, `kb = 0`,
`k₂ = 1`, `e₀ = 1`, `t₁ = 2`, `s t = 5`, `c t = 2 * exp (-t)`), plus a genuine negative
boundary test showing uniqueness fails when the initial complex condition `c 0 = c' 0` is
dropped.
-/

namespace DomainsTest.Biology.MichaelisMentenWindowUniquenessComplete

open MathlibExt.Biology.Dynamics.MichaelisMenten
open WantedExt.Biology.MichaelisMentenWindowUniquenessWanted

private lemma exp_solution :
    IsSolutionOn 0 0 1 1 2 (fun _ => (5 : ℝ)) (fun t => 2 * Real.exp (-t)) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · simpa [substrateRate] using hasDerivAt_const t (5 : ℝ)
  · have hlin : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
    have hmul : HasDerivAt (fun x : ℝ => 2 * Real.exp (-x)) (2 * (Real.exp (-t) * (-1))) t :=
      (hlin.exp).const_mul 2
    convert hmul using 1
    simp [complexRate]

/-- Positive test: any window solution on `[0, 2]` with `k₁ = 0, kb = 0, k₂ = 1, e₀ = 1`
matching initial data `s' 0 = 5, c' 0 = 2` agrees with `(5, 2 * exp (-t))` at `t = 1`. -/
example (s' c' : ℝ → ℝ) (h' : IsSolutionOn 0 0 1 1 2 s' c')
    (hs : s' 0 = 5) (hc : c' 0 = 2) :
    s' 1 = 5 ∧ c' 1 = 2 * Real.exp (-1) := by
  have h := eq_of_initial 0 0 1 1 2 (by norm_num)
    (fun _ => 5) (fun t => 2 * Real.exp (-t)) s' c'
    exp_solution h' (by simpa using hs.symm) (by simpa using hc.symm)
    1 (by norm_num)
  exact ⟨h.1.symm, h.2.symm⟩

/-- Genuine negative boundary test: dropping `c 0 = c' 0` allows two distinct window
solutions on `[0, 2]` (`(5, 2 * exp (-t))` and `(5, 0)`) with identical `s 0 = s' 0 = 5`
that disagree at `t = 1 ∈ [0, 2]`. -/
example :
    ∃ s c s' c' : ℝ → ℝ,
      IsSolutionOn 0 0 1 1 2 s c ∧
      IsSolutionOn 0 0 1 1 2 s' c' ∧
      s 0 = s' 0 ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 2, s t = s' t ∧ c t = c' t) := by
  refine ⟨fun _ => 5, fun t => 2 * Real.exp (-t), fun _ => 5, fun _ => 0,
    exp_solution, ?_, rfl, ?_⟩
  · refine ⟨fun t _ => ?_, fun t _ => ?_⟩
    · simpa [substrateRate] using hasDerivAt_const t (5 : ℝ)
    · simpa [complexRate] using hasDerivAt_const t (0 : ℝ)
  · intro h
    have h1 := (h 1 (by norm_num)).2
    have hpos : (0 : ℝ) < 2 * Real.exp (-1) := mul_pos (by norm_num) (Real.exp_pos _)
    linarith

end DomainsTest.Biology.MichaelisMentenWindowUniquenessComplete
