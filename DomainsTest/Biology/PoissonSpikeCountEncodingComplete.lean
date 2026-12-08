/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PoissonSpikeCountEncodingComplete
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Independence.Process.Basic

/-!
# Tests for `Domains.Biology.PoissonSpikeCountEncodingComplete`

Positive test on two independent Poisson channels with concrete exposures and firing rates,
plus a genuine negative boundary test showing that dropping independence (`hIndependent`)
with perfectly correlated channels breaks the product likelihood formula.
-/

namespace DomainsTest.Biology.PoissonSpikeCountEncodingComplete

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.Statistics.PoissonLikelihood
open WantedExt.Biology.PoissonSpikeCountEncodingWanted
open scoped NNReal

/-- Positive test: two independent Poisson channels (`Δ = ![1, 2]`, `r = ![2, 1]`) at observed
counts `n = ![1, 0]` have exact joint probability `2 * exp (-4)`. -/
example :
    let Δ : Fin 2 → ℝ≥0 := ![1, 2]
    let r : Unit → Fin 2 → ℝ≥0 := fun _ => ![2, 1]
    let P : Unit → Measure (Fin 2 → ℕ) := fun s => Measure.pi fun i => poissonMeasure (Δ i * r s i)
    (P ()).real {ω | ∀ i, ω i = ![1, 0] i} = 2 * exp (-4) := by
  intro Δ r P
  have hΔ : ∀ i, 0 < Δ i := by intro i; fin_cases i <;> simp [Δ]
  have hr : ∀ s i, 0 < r s i := by intro s i; fin_cases i <;> simp [r]
  have hPoisson : ∀ s i, HasLaw (fun ω : Fin 2 → ℕ => ω i)
      (poissonMeasure (Δ i * r s i)) (P s) := fun s i =>
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq :=
        (MeasureTheory.measurePreserving_eval (fun j => poissonMeasure (Δ j * r s j)) i).map_eq }
  have hInd : ∀ s, iIndepFun (fun i (ω : Fin 2 → ℕ) => ω i) (P s) := fun s =>
    ProbabilityTheory.iIndepFun_pi fun i => aemeasurable_id
  have hmain := poisson_spike_count_likelihood Unit (Fin 2) (Fin 2 → ℕ) P Δ r hΔ hr
    (fun _ i ω => ω i) hPoisson hInd () ![1, 0]
  rw [hmain, Fin.prod_univ_two]
  simp only [Δ, r, poissonLik, Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_one,
    NNReal.coe_ofNat, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, pow_one, pow_zero,
    div_one, mul_one, one_mul]
  rw [mul_right_comm, ← Real.exp_add]
  ring_nf

/-- Genuine negative boundary test: dropping `hIndependent` with two identically coupled
`Poisson(1)` channels (`N () i ω = ω`) satisfies `hΔ`, `hr`, and `hPoisson`, yet at
`n = ![0, 0]` the joint probability is `exp (-1) ≠ exp (-2) = ∏ i, poissonLik 1 0`. -/
example :
    let P : Unit → Measure ℕ := fun _ => poissonMeasure 1
    let N : Unit → Fin 2 → ℕ → ℕ := fun _ _ ω => ω
    (∀ s i, HasLaw (N s i) (poissonMeasure ((1 : ℝ≥0) * 1)) (P s)) ∧
      (P ()).real {ω | ∀ i, N () i ω = (![0, 0] : Fin 2 → ℕ) i} ≠
        ∏ i : Fin 2, poissonLik (((1 : ℝ≥0) : ℝ) * ((1 : ℝ≥0) : ℝ)) ((![0, 0] : Fin 2 → ℕ) i) := by
  intro P N
  refine ⟨fun s i => ?_, ?_⟩
  · simp [P, N]
  · have hset : {ω : ℕ | ∀ i : Fin 2, N () i ω = (![0, 0] : Fin 2 → ℕ) i} = {0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, N]
      constructor
      · intro h; simpa using h 0
      · rintro rfl i; fin_cases i <;> rfl
    rw [hset, show P () = poissonMeasure 1 from rfl, poissonMeasure_real_singleton,
      Fin.prod_univ_two]
    simp only [poissonLik, NNReal.coe_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← Real.exp_add]
    intro h
    have := Real.exp_injective h
    linarith

end DomainsTest.Biology.PoissonSpikeCountEncodingComplete
