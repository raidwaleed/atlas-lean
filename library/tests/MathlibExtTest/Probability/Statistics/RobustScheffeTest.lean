/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.RobustScheffeTest

@[expose] public section

/-!
# Tests for the robust Scheffé test

* Scheffé's identity for two Dirac laws on `Bool`.
* The test applied to an independent sample from `q₀` itself (`p = q₀`, `γ = d_TV(q₀, q₁)/2`):
  it favours `q₁` with probability at most `exp (-2 n (d_TV(q₀, q₁)/2)²)`.
* The closeness hypothesis cannot be dropped: for `q₀ = δ_true`, `q₁ = δ_false`, one
  observation drawn from `p = δ_false` and `γ = 1/2`, every other hypothesis holds, the test
  favours `q₁` with probability `1`, and `exp (-2 · 1 · (1/2)²) < 1`.
-/

open MeasureTheory ProbabilityTheory Real
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.Probability.Statistics.RobustScheffeTest

namespace MathlibExtTest.Probability.Statistics.RobustScheffeTest

/-- Scheffé's identity for `δ_true` and `δ_false` on `Bool`. -/
example : totalVariationDist (Measure.dirac true) (Measure.dirac false) =
    (Measure.dirac true : Measure Bool).real
        {x | (Measure.dirac false : Measure Bool).real {x} <
          (Measure.dirac true : Measure Bool).real {x}} -
      (Measure.dirac false : Measure Bool).real
        {x | (Measure.dirac false : Measure Bool).real {x} <
          (Measure.dirac true : Measure Bool).real {x}} :=
  totalVariationDist_eq_measureReal_sub_measureReal _ _

/-- Data drawn from `q₀` itself: with `γ = d_TV(q₀, q₁)/2` the closeness hypothesis holds since
`d_TV(q₀, q₀) = 0`. -/
example {X Ω : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω] {P : Measure Ω} (q₀ q₁ : Measure X) [IsProbabilityMeasure q₀]
    [IsProbabilityMeasure q₁] {A : Set X} (hA : A = {x | q₁.real {x} < q₀.real {x}})
    {n : ℕ} {Y : Fin n → Ω → X} (h_indep : iIndepFun Y P) (h_law : ∀ i, HasLaw (Y i) q₀ P) :
    P.real {ω | ({i | Y i ω ∈ A}.ncard : ℝ) / n < (q₀.real A + q₁.real A) / 2} ≤
      exp (-2 * n * (totalVariationDist q₀ q₁ / 2) ^ 2) :=
  scheffeTest_error_le q₀ q₁ q₀ hA h_indep h_law
    (div_nonneg totalVariationDist_nonneg zero_le_two)
    (by rw [totalVariationDist_self, zero_add])

/-- The closeness hypothesis `d_TV(p, q₀) + γ ≤ d_TV(q₀, q₁)/2` cannot be dropped. Take
`q₀ = δ_true`, `q₁ = δ_false` (Scheffé set `{true}`), one observation `Y = id` on
`(Bool, δ_false)`, so `p = δ_false`, and `γ = 1/2`. Independence and the law hold, but the test
favours `q₁` with probability `1 > exp (-2 · 1 · (1/2)²)`. -/
example :
    let A : Set Bool := {x | (Measure.dirac false : Measure Bool).real {x} <
      (Measure.dirac true : Measure Bool).real {x}}
    iIndepFun (fun (_ : Fin 1) (ω : Bool) => ω) (Measure.dirac false) ∧
      (∀ _ : Fin 1, HasLaw (fun ω : Bool => ω) (Measure.dirac false) (Measure.dirac false)) ∧
      (Measure.dirac false : Measure Bool).real
          {ω | ({_i : Fin 1 | ω ∈ A}.ncard : ℝ) / (1 : ℕ) <
            ((Measure.dirac true : Measure Bool).real A +
              (Measure.dirac false : Measure Bool).real A) / 2} = 1 ∧
      exp (-2 * (1 : ℕ) * (1 / 2 : ℝ) ^ 2) < 1 := by
  intro A
  have hA : A = {true} := by
    ext x
    cases x <;> simp [A, measureReal_def]
  refine ⟨iIndepFun.of_subsingleton, fun _ => ⟨measurable_id.aemeasurable, Measure.map_id'⟩,
    ?_, ?_⟩
  · rw [hA, measureReal_def, Measure.dirac_apply_of_mem]
    · rfl
    · simp [measureReal_def]
  · exact exp_lt_one_iff.mpr (by norm_num)

end MathlibExtTest.Probability.Statistics.RobustScheffeTest
