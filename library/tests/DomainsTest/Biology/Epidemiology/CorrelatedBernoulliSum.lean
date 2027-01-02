/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CorrelatedBernoulliSum
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean and variance of a sum of correlated Bernoulli variables
-/

namespace DomainsTest.Biology.Epidemiology.CorrelatedBernoulliSum

open MeasureTheory ProbabilityTheory
open Domains.Biology.Epidemiology.CorrelatedBernoulliSum

-- With one variable, the theorem gives the mean `p` and the variance `p (1 - p)` of a Bernoulli
-- variable.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → ℝ}
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hb : Measurable b) (h01 : ∀ᵐ ω ∂μ, b ω = 0 ∨ b ω = 1)
    (hP : μ.real {ω | b ω = 1} = p) : μ[b] = p ∧ Var[b; μ] = p * (1 - p) := by
  have h := mean_and_variance (n := 1) (B := fun _ => b) hp (fun _ => hb) (fun _ => h01)
    (fun _ => hP)
  simpa using h

-- A fair coin on `Bool`: the hypotheses hold for two copies of the same variable, whose sum has
-- mean `1`.
-- The success probability `1 / 2` as an element of the unit interval.
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable abbrev coin : Measure Bool := bernoulliMeasure true false half

private def bit (ω : Bool) : ℝ := if ω then 1 else 0

private theorem coin_real_bit : coin.real {ω | bit ω = 1} = 1 / 2 := by
  have hset : {ω | bit ω = 1} = {true} := by
    ext ω
    cases ω <;> simp [bit]
  rw [hset, bernoulliMeasure_real_apply_of_mem_of_notMem half (measurableSet_singleton true) rfl
    (by simp)]
  rfl

example : ∫ ω, ∑ _i : Fin 2, bit ω ∂coin = 1 := by
  have h := (mean_and_variance (μ := coin) (n := 2) (B := fun _ => bit) (p := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (fun _ => measurable_of_finite _)
    (fun _ => ae_of_all _ fun ω => by cases ω <;> simp [bit]) (fun _ => coin_real_bit)).1
  rw [h]
  norm_num

end DomainsTest.Biology.Epidemiology.CorrelatedBernoulliSum
