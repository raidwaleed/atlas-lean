/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal derivatives of Fibonacci and Lucas polynomials
-/

open Polynomial

namespace MathlibExt

/-- Let `F` and `L` be polynomial sequences over `ℚ` with initial pairs `(0, 1)` and `(2, X)`
and common recurrence `P (i + 2) = X * P (i + 1) + P i`. For every natural `n`, the formal
derivatives satisfy `Lₙ' = n Fₙ` and `(X² + 4) Fₙ' = n Lₙ - X Fₙ`. The latter identity holds
as a polynomial equality, even at the complex zeros of `X² + 4`. -/
public theorem lucas_fibonacci_derivative_identities (F L : ℕ → ℚ[X])
    (hF₀ : F 0 = 0) (hF₁ : F 1 = 1) (hL₀ : L 0 = 2) (hL₁ : L 1 = X)
    (hF : ∀ i, F (i + 2) = X * F (i + 1) + F i)
    (hL : ∀ i, L (i + 2) = X * L (i + 1) + L i) (n : ℕ) :
    derivative (L n) = (n : ℚ[X]) * F n ∧
      (X ^ 2 + 4) * derivative (F n) = (n : ℚ[X]) * L n - X * F n := by
  have hpair (i : ℕ) : L i = 2 * F (i + 1) - X * F i ∧
      L (i + 1) = X * F (i + 1) + 2 * F i := by
    induction i with
    | zero => simp [hF₀, hF₁, hL₀, hL₁]
    | succ i ih =>
      rw [hL i, hF i, ih.2, ih.1]
      constructor <;> ring
  induction n using Nat.twoStepInduction with
  | zero => simp [hF₀, hL₀]
  | one => simp [hF₁, hL₁]
  | more n ih₀ ih₁ =>
    rw [hL n, hF n]
    simp only [derivative_add, derivative_mul, derivative_X, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at ih₁ ⊢
    obtain ⟨h₀, h₁⟩ := hpair n
    constructor
    · linear_combination ih₀.1 + X * ih₁.1 + h₁
    · linear_combination ih₀.2 + X * ih₁.2 - X * h₁ - 2 * h₀

end MathlibExt
