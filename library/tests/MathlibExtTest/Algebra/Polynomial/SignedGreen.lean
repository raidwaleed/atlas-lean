/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.SignedGreen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Short prefixes and signed weights in the discrete Green identity -/

open MathlibExt Polynomial

-- A nonconstant denominator distinguishes the two adjacent values, even at the first step.
example (h : ℕ → ℝ) :
    let Q : ℝ[X] := X + 1
    let e := fun (p : ℝ[X]) (x : ℕ) ↦ p.eval (x : ℝ)
    let w := fun x : ℕ ↦ (-2 : ℝ) ^ x / ((x.factorial : ℝ) * e Q x * e Q (x + 1))
    let L := fun (p : ℝ[X]) (x : ℕ) ↦ -(-2 : ℝ) * e Q x / e Q (x + 1) * e p (x + 1) +
      h x * e p x + (if x = 0 then 0 else -(x : ℝ) * e Q (x + 1) / e Q x * e p (x - 1))
    let S := fun n ↦ ∑ x ∈ Finset.range n, w x * (L X x * e 1 x - e X x * L 1 x)
    S 0 = 0 ∧ S 1 = 1 / 2 ∧ S 2 = -4 / 9 := by
  intro Q e w L S
  have hQ (x : ℕ) : Q.eval (x : ℝ) ≠ 0 := by simp only [Q, eval_add, eval_X, eval_one]; positivity
  have hf := (signed_discrete_green_orthogonal (-2) Q h X 1 (by norm_num) hQ).1
  refine ⟨by simp [S], (hf 0).trans ?_, (hf 1).trans ?_⟩ <;> norm_num [Q, Nat.factorial]

-- With alternating factorial weights, X + 1 and 1 have eigenvalues 1 and 0.
example : (∑' n : ℕ, (-1 : ℝ) ^ n / n.factorial * (n + 1)) = 0 := by
  have h := (signed_discrete_green_orthogonal (-1) 1 (fun x ↦ x - 1) (X + 1) 1
    (by norm_num) (by simp)).2.2.2 1 0 one_ne_zero
  simp only [eval_one, eval_add, eval_X, mul_one] at h
  apply h <;> intro x <;> cases x <;> simp <;> ring
