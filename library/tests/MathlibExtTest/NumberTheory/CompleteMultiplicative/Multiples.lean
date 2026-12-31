/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CompleteMultiplicative.Multiples
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum

/-! # Real cutoffs for sums over positive multiples -/

open MathlibExt Finset

-- The multiples of three up to 8.5 are 3 and 6.
example :
    let S := (Icc 1 ⌊(17 / 2 : ℝ)⌋₊).filter (fun n ↦ 3 ∣ n)
    (∑ n ∈ S, (n : ℂ)) = 9 ∧ S.card = 2 := by
  have h := sum_multiples_real_cutoff (fun n ↦ (n : ℂ)) (17 / 2) 3
    (fun _ _ _ _ ↦ Nat.cast_mul _ _) (by norm_num) (by decide)
  have hq : ⌊(17 / 2 : ℝ) / ↑(3 : ℕ)⌋₊ = 2 := by rw [Nat.floor_eq_iff] <;> norm_num
  have hs : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  refine ⟨h.1.trans ?_, h.2.trans hq⟩
  simp only [hq, hs]
  rw [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton]
  norm_num

-- Here f(0) is nonzero, f(1) is zero, and x is smaller than the divisor.
example :
    let f := fun n : ℕ ↦ if n = 0 then (7 : ℂ) else 0
    let S := (Icc 1 ⌊(2 : ℝ)⌋₊).filter (fun n ↦ 3 ∣ n)
    (∑ n ∈ S, f n) = 0 ∧ S.card = 0 := by
  intro f S
  have h := sum_multiples_real_cutoff f 2 3 (by
    intro m n hm hn
    simp [f, Nat.ne_of_gt hm, Nat.ne_of_gt hn]) (by norm_num) (by decide)
  refine ⟨h.1.trans (by simp [f]), h.2.trans ?_⟩
  rw [Nat.floor_eq_zero]
  norm_num
