/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianDerangementFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Specializations of the signed derangement sum with separated first points -/

open MetaMathlibExt Polynomial

-- With no separated points only the top term survives, leaving a sum over all derangements.
example (n : ℕ) :
    (X - 1 : ℤ[X]) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        IsRAssociatedCyclePerm 1 n σ), X ^ excedanceCount n σ * (-1) ^ cycleQuotientCount σ =
      X - X ^ n := by
  have h := derangement_firstPoints_excedance_cycle_sum_neg_succ n 0
  have hf (σ : Equiv.Perm (Fin n)) : FirstPointsInDistinctCycles 0 n σ :=
    fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  rw [Finset.sum_eq_single n] at h
  · simpa [hf] using h
  · intro l hl hln
    have hl' := Finset.mem_range.mp hl
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n - l ≠ 0 by omega)
    simp [hk]
  · simp

-- The value at `x = 2` for four points, one of them distinguished.
example : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 + 1)) =>
      IsRAssociatedCyclePerm 1 (3 + 1) σ ∧ FirstPointsInDistinctCycles 1 (3 + 1) σ),
    (2 : ℤ) ^ excedanceCount (3 + 1) σ * (-2) ^ cycleQuotientCount σ = -4 := by
  have h := congrArg (eval (2 : ℤ)) (derangement_firstPoints_excedance_cycle_sum_neg_succ 3 1)
  simpa [eval_finsetSum, Finset.sum_range_succ, Finset.Nat.antidiagonalTuple_one,
    Finset.filter_singleton] using h

-- Two distinguished points among four: both derangements are products of two transpositions.
example : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 + 2)) =>
      IsRAssociatedCyclePerm 1 (2 + 2) σ ∧ FirstPointsInDistinctCycles 2 (2 + 2) σ),
    (3 : ℤ) ^ excedanceCount (2 + 2) σ * (-3) ^ cycleQuotientCount σ = 162 := by
  have h := congrArg (eval (3 : ℤ)) (derangement_firstPoints_excedance_cycle_sum_neg_succ 2 2)
  have h2 : (Finset.Nat.antidiagonalTuple 2 2).filter (fun i => ∀ j, 1 ≤ i j) =
      {![1, 1]} := by decide
  have h1 : (Finset.Nat.antidiagonalTuple 2 1).filter (fun i => ∀ j, 1 ≤ i j) = ∅ := by decide
  have h0 : (Finset.Nat.antidiagonalTuple 2 0).filter (fun i => ∀ j, 1 ≤ i j) = ∅ := by decide
  have hm : Nat.multinomial Finset.univ ![1, 1] = 2 := by decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h2, h1, h0] at h
  simp only [Finset.sum_singleton, Finset.sum_empty, hm, Fin.prod_univ_two] at h
  simp only [eval_finsetSum, eval_mul, eval_add, eval_sub, eval_neg, eval_pow, eval_X, eval_one,
    eval_natCast, eval_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  norm_num at h
  linarith
