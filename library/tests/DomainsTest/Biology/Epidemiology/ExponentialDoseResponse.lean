/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ExponentialDoseResponse

/-!
# Tests for the exponential dose–response

* For `P n = exp (-n)`, the constant `α = 1` satisfies `P n = exp (-(α * n))` for every `n ≥ 0`,
  and the dose `log 2` has infection probability `1 - P (log 2) = 1 / 2`. The proof takes the
  constant from `exponentialDoseResponse`.
* For `P 0 = 1` and `P n = 0` at every `n ≠ 0`, `P` is nonincreasing on `[0, ∞)` and
  `P (n₁ + n₂) = P n₁ * P n₂` for all `n₁, n₂ ≥ 0`, but no real `α` gives
  `P n = exp (-(α * n))` for every `n ≥ 0`: the hypothesis that `P n₀ > 0` for some `n₀ > 0`
  cannot be dropped.
-/

open Set Domains.Biology.Epidemiology.ExponentialDoseResponse

/-- For `P n = exp (-n)`, the constant `α = 1` gives `P n = exp (-(α * n))` for every `n ≥ 0`, and
the dose `log 2` has infection probability one half. -/
example : (∃ α : ℝ, α = 1 ∧ ∀ n, 0 ≤ n → Real.exp (-n) = Real.exp (-(α * n))) ∧
    1 - Real.exp (-Real.log 2) = 1 / 2 := by
  have hanti : AntitoneOn (fun n : ℝ => Real.exp (-n)) (Ici 0) :=
    fun a _ b _ hab => Real.exp_le_exp.2 (neg_le_neg hab)
  obtain ⟨α, -, h1, -⟩ := exponentialDoseResponse.{0} hanti (by simp) ⟨1, one_pos, Real.exp_pos _⟩
    (fun a b _ _ => by simp only [neg_add, Real.exp_add])
  refine ⟨⟨α, ?_, fun n hn => (h1 n hn).1⟩, ?_⟩
  · have := (h1 1 zero_le_one).1
    rw [mul_one] at this
    linarith [Real.exp_injective this]
  · rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num

/-- The escape probability that is `1` at dose `0` and `0` at every other dose is nonincreasing
on `[0, ∞)` and multiplicative on doses `n₁, n₂ ≥ 0`, and it is not `exp (-(α * n))` for
`n ≥ 0` for any real `α`. -/
example : AntitoneOn (fun n : ℝ => if n = 0 then (1 : ℝ) else 0) (Ici 0) ∧
    (∀ n₁ n₂ : ℝ, 0 ≤ n₁ → 0 ≤ n₂ →
      (if n₁ + n₂ = 0 then (1 : ℝ) else 0) =
        (if n₁ = 0 then (1 : ℝ) else 0) * (if n₂ = 0 then (1 : ℝ) else 0)) ∧
    ¬ ∃ α : ℝ, ∀ n, 0 ≤ n → (if n = 0 then (1 : ℝ) else 0) = Real.exp (-(α * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases hb0 : b = 0
    · have : a = 0 := le_antisymm (hb0 ▸ hab) ha
      simp [this, hb0]
    · simp only [hb0, ↓reduceIte]
      split_ifs <;> norm_num
  · intro a b ha hb
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · simp [ha0, hb0]
    · simp [ha0, hb0]
    · simp [ha0, hb0]
    · have : a + b ≠ 0 := by
        intro h
        exact ha0 (by linarith [lt_of_le_of_ne hb (Ne.symm hb0)])
      simp [ha0, hb0, this]
  · rintro ⟨α, hα⟩
    have := hα 1 zero_le_one
    simp only [one_ne_zero, ↓reduceIte] at this
    exact (Real.exp_pos _).ne' this.symm
