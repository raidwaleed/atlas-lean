/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ExpectedValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Checks for the expected value of a real random variable
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExtTest.Probability.ExpectedValue

section

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {m m' : EReal} {P : Measure Ω}

-- The definition written out with `X⁺ = max X 0` and `X⁻ = max (-X) 0`.
example : HasExpectedValue X m P ↔ IsProbabilityMeasure P ∧ Measurable X ∧
    (∫⁻ ω, ENNReal.ofReal (max (X ω) 0) ∂P < ∞ ∨ ∫⁻ ω, ENNReal.ofReal (max (-X ω) 0) ∂P < ∞) ∧
    m = ((∫⁻ ω, ENNReal.ofReal (max (X ω) 0) ∂P : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, ENNReal.ofReal (max (-X ω) 0) ∂P : ℝ≥0∞) : EReal) := by
  have hX : Measurable (fun ω ↦ (X ω : EReal)) ↔ Measurable X :=
    EReal.measurableEmbedding_coe.measurable_comp_iff
  simp [HasExpectedValue, HasExtendedLebesgueIntegral, hX, ← EReal.coe_neg, lt_top_iff_ne_top]

-- A random variable has at most one expected value.
example (h : HasExpectedValue X m P) (h' : HasExpectedValue X m' P) : m = m' := h.2.unique h'.2

-- The measure has to be a probability measure.
example : ¬ HasExpectedValue X m 0 := fun h ↦ by simpa using h.1.measure_univ

end

-- The mean of a fair die is `7 / 2`.
example : HasExpectedValue (fun k : Fin 6 ↦ (k : ℝ) + 1) ((7 / 2 : ℝ) : EReal)
    ((6⁻¹ : ℝ≥0∞) • .count) := by
  have : IsProbabilityMeasure ((6⁻¹ : ℝ≥0∞) • .count : Measure (Fin 6)) :=
    ⟨by simp [ENNReal.inv_mul_cancel]⟩
  refine hasExpectedValue_coe_iff.2 ⟨measurable_of_finite _, .of_finite, ?_⟩
  simp [integral_smul_measure, integral_count, Fin.sum_univ_succ]
  norm_num

/-- The number of heads before the first tail in fair coin tosses. -/
private noncomputable def coin : Measure ℕ :=
  .sum fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • .dirac n

private lemma lintegral_coin (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂coin = ∑' n, 2⁻¹ ^ (n + 1) * f n := by
  simp [coin, lintegral_sum_measure, lintegral_smul_measure]

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin :=
  ⟨by simpa [ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel] using lintegral_coin 1⟩

-- If `f n = 2 ^ (n + 1)` at the infinitely many outcomes `n = g k`, then the positive part of `f`
-- has an infinite integral.
private lemma lintegral_coin_eq_top {f : ℕ → ℝ} {g : ℕ → ℕ} (hg : Function.Injective g)
    (h : ∀ k, f (g k) = 2 ^ (g k + 1)) : ∫⁻ n, ENNReal.ofReal (f n) ∂coin = ∞ := by
  rw [lintegral_coin]
  refine top_unique (le_trans ?_ (tsum_comp_le_tsum_of_injective hg _))
  simp [h, ENNReal.ofReal_pow, ← mul_pow, ENNReal.inv_mul_cancel]

-- The St. Petersburg payoff `2 ^ (n + 1)` has the expected value `∞`.
example : HasExpectedValue (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1)) ⊤ coin := by
  refine (hasExpectedValue_iff_of_nonneg (.of_forall fun n ↦ by positivity)).2 ⟨.of_discrete, ?_⟩
  rw [lintegral_coin_eq_top Function.injective_id fun _ ↦ rfl, EReal.coe_ennreal_top]

-- Its opposite has the expected value `-∞`.
example : HasExpectedValue (fun n : ℕ ↦ -(2 : ℝ) ^ (n + 1)) ⊥ coin := by
  refine ⟨inferInstance, .of_discrete, .inl (by simp), ?_⟩
  have h : ∫⁻ n, ENNReal.ofReal (-(-(2 : ℝ) ^ (n + 1))) ∂coin = ∞ :=
    lintegral_coin_eq_top Function.injective_id fun _ ↦ neg_neg _
  exact (EReal.sub_top _).symm.trans (by rw [← EReal.coe_ennreal_top, ← h]; rfl)

-- With alternating signs, both parts have an infinite integral and there is no expected value.
example (m : EReal) : ¬ HasExpectedValue (fun n : ℕ ↦ (-2 : ℝ) ^ (n + 1)) m coin := by
  rintro ⟨-, -, h | h, -⟩
  · exact h (lintegral_coin_eq_top (g := fun k ↦ 2 * k + 1) (fun _ _ h ↦ by simpa using h)
      fun k ↦ Even.neg_pow ⟨k + 1, by ring⟩ 2)
  · exact h (lintegral_coin_eq_top (f := fun n ↦ -(-2) ^ (n + 1)) (g := fun k ↦ 2 * k)
      (fun _ _ h ↦ by simpa using h) fun k ↦ by rw [Odd.neg_pow ⟨k, rfl⟩, neg_neg])

end MathlibExtTest.Probability.ExpectedValue
