/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.PoissonMutationSelection
import Domains.Biology.PopulationGenetics.MutationSelectionBalance
import MathlibExt.Probability.Distributions.PoissonGeneratingFunction
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# A Poisson mutation load stays Poisson in an asexual population

At the census after mutation and before selection, `generation U s` weights the count law
by multiplicative fitness and then adds an independent Poisson count of mean `U`.
Starting with a Poisson law, the entire trajectory follows the scalar recursion `linStep`.
Both the initial rate and `U` may vanish: `ProbabilityTheory.poissonMeasure_zero` identifies
the zero-rate law with the point mass at zero.
-/

public section

namespace Domains.Biology.PopulationGenetics

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence
open MathlibExt.Biology.PopulationGenetics.MutationSelectionBalance
open WantedExt.Biology.PoissonMutationSelectionWanted

private theorem select_poissonMeasure (s r : ℝ) (hs : s < 1) (hr : 0 ≤ r) :
    select s (poissonMeasure r.toNNReal) = poissonMeasure ((1 - s) * r).toNNReal := by
  have h : 0 ≤ 1 - s := sub_nonneg.mpr hs.le
  have hmean := MathlibExt.Probability.pgf_poissonMeasure r.toNNReal (1 - s)
  change (∫ k, fitness s k ∂poissonMeasure r.toNNReal) = _ at hmean
  refine Measure.ext_iff_singleton.mpr fun k => ?_
  rw [select, hmean, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    poissonMeasure_singleton, poissonMeasure_singleton, fitness, Real.coe_toNNReal _ hr,
    Real.coe_toNNReal _ (mul_nonneg h hr), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -((1 - s) * r) = -r - r * (1 - s - 1) by ring, Real.exp_sub, mul_pow]
  ring

section Trajectory

variable (U s r : ℝ) (hU : 0 ≤ U) (hs : 0 < s) (hs₁ : s < 1) (hr : 0 ≤ r)
  (μ : Measure ℕ) (hμ : μ.map (Nat.cast : ℕ → ℝ) = (poissonProbMeasure r.toNNReal : Measure ℝ))

include hU hs hs₁ hr hμ

/-- **Poisson mutation load in every generation.** In an infinite asexual population with
fitness `(1 - s)^k`, `0 < s < 1`, and independent Poisson additions of mean `U ≥ 0` after
selection, suppose the initial count has Poisson law of mean `r ≥ 0`. At every census `t`
after mutation and before selection, the count has Poisson law of nonnegative mean
`m = U / s + (1 - s)^t * (r - U / s)`. This gives the law on natural numbers, its pushforward
to the reals, and its expectation. The scalar formula is `linStep_iterate`.

Source: derived here. -/
theorem poisson_mutation_trajectory (t : ℕ) :
    let m := U / s + (1 - s) ^ t * (r - U / s)
    let ν := (generation U s)^[t] μ
    0 ≤ m ∧ ν = poissonMeasure m.toNNReal ∧
      ν.map (Nat.cast : ℕ → ℝ) = (poissonProbMeasure m.toNNReal : Measure ℝ) ∧
      (∫ k, (k : ℝ) ∂ν) = m := by
  have law (n : ℕ) : 0 ≤ (linStep s U)^[n] r ∧
      (generation U s)^[n] μ = poissonMeasure ((linStep s U)^[n] r).toNNReal := by
    induction n with
    | zero => exact ⟨hr, (MeasurableEmbedding.natCast (α := ℝ)).map_injective hμ⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (generation U s), ih.2]
      have hmul := mul_nonneg (sub_nonneg.mpr hs₁.le) ih.1
      refine ⟨add_nonneg hmul hU, ?_⟩
      rw [generation, select_poissonMeasure _ _ hs₁ ih.1]
      exact (poissonMeasure_conv_poissonMeasure _ _).trans
        (congrArg poissonMeasure (Real.toNNReal_add hmul hU).symm)
  obtain ⟨hm, hν⟩ := law t
  rw [linStep_iterate hs.ne'] at hm hν
  refine ⟨hm, hν, ?_, ?_⟩
  · rw [hν]
    rfl
  · rw [hν, integral_natCast_poissonMeasure, Real.coe_toNNReal _ hm]

/-- **Mean fitness.** For `0 < s < 1`, Poisson mutation mean `U ≥ 0` and a Poisson initial
count of mean `r ≥ 0`, mean fitness after `t` generations is `exp (-s * m)` at the closed-form
mean `m`. This evaluates `MathlibExt.Probability.pgf_poissonMeasure` on the trajectory. -/
theorem poisson_mutation_mean_fitness (t : ℕ) :
    let m := U / s + (1 - s) ^ t * (r - U / s)
    (∫ k, fitness s k ∂(generation U s)^[t] μ) = Real.exp (-s * m) := by
  intro m
  obtain ⟨hm, hν, -⟩ := poisson_mutation_trajectory U s r hU hs hs₁ hr μ hμ t
  rw [hν]
  refine (MathlibExt.Probability.pgf_poissonMeasure m.toNNReal (1 - s)).trans ?_
  rw [Real.coe_toNNReal _ hm]
  congr 1
  ring

/-- **Recursion for the actual means.** If `0 < s < 1`, `U ≥ 0` and the initial mutation
count has Poisson law of mean `r ≥ 0`, its mean starts at `r` and each generation multiplies
the previous mean by `1 - s` and adds `U`. This is the mean formula of
`poisson_mutation_trajectory` in recursive form, via `linStep_iterate`. -/
theorem poisson_mutation_mean_recurrence :
    let m := fun t : ℕ => ∫ k, (k : ℝ) ∂(generation U s)^[t] μ
    m 0 = r ∧ ∀ t, m (t + 1) = (1 - s) * m t + U := by
  intro m
  have hm (t : ℕ) : m t = (linStep s U)^[t] r := by
    rw [linStep_iterate hs.ne']
    exact (poisson_mutation_trajectory U s r hU hs hs₁ hr μ hμ t).2.2.2
  refine ⟨hm 0, fun t => ?_⟩
  rw [hm, hm, Function.iterate_succ_apply', linStep]

end Trajectory

/-- **Poisson equilibrium through all generations.** If `U > 0`, `0 < s < 1`, and the initial
count law is Poisson of mean `U / s`, it stays unchanged at every census. This iterates the
fixed point of `poisson_mutation_selection_equilibrium` using `Function.iterate_fixed`. -/
theorem poisson_mutation_equilibrium_iterate (U s : ℝ) (hU : 0 < U) (hs : 0 < s) (hs₁ : s < 1)
    (μ : Measure ℕ) (hμ : μ.map (Nat.cast : ℕ → ℝ) =
      (poissonProbMeasure (U / s).toNNReal : Measure ℝ)) (t : ℕ) :
    (generation U s)^[t] μ = μ := by
  have h : μ = poissonMeasure (U / s).toNNReal :=
    (MeasurableEmbedding.natCast (α := ℝ)).map_injective hμ
  have : IsProbabilityMeasure μ := by rw [h]; infer_instance
  exact Function.iterate_fixed (poisson_mutation_selection_equilibrium U s hU hs hs₁ μ hμ).2.2.2.1 t

end Domains.Biology.PopulationGenetics
