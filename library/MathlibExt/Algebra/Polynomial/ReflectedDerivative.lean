/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# The reflected derivative of a self-inversive polynomial
-/

open Polynomial
open scoped ComplexConjugate

namespace MathlibExt

/-- Let `p` have positive degree `n` and coefficients `aₖ` satisfying
`aₙ₋ₖ = ω * conj aₖ` for a fixed `ω` of norm one. Its reflected derivative `Q` is the
conjugate of the derivative at `1 / conj z` times `z^(n-1)` for nonzero `z`. At every `z`,
`ω * Q z = n * p(z) - z * p'(z)`. In particular `Q 0 = n * conj aₙ` is nonzero. -/
public theorem reflected_derivative_reciprocal_formula (p : ℂ[X]) (ω : ℂ) :
    let n := p.natDegree
    1 ≤ n → ‖ω‖ = 1 → (∀ k ≤ n, p.coeff (n - k) = ω * conj (p.coeff k)) →
    let Q := fun z : ℂ => ∑ k ∈ Finset.Icc 1 n, (k : ℂ) * conj (p.coeff k) * z ^ (n - k)
    (∀ z : ℂ, z ≠ 0 → Q z = z ^ (n - 1) * conj (p.derivative.eval (1 / conj z))) ∧
      (∀ z : ℂ, ω * Q z = n * p.eval z - z * p.derivative.eval z) ∧
      Q 0 = n * conj (p.coeff n) ∧ Q 0 ≠ 0 := by
  intro n hn hω hsymm Q
  have hd (z : ℂ) : p.derivative.eval z =
      ∑ k ∈ Finset.range (n + 1), p.coeff k * (k : ℂ) * z ^ (k - 1) := by
    rw [derivative_eval, sum_over_range _ (by intro k; simp)]
  have hQ (z : ℂ) : Q z =
      ∑ k ∈ Finset.range (n + 1), (k : ℂ) * conj (p.coeff k) * z ^ (n - k) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc]
    simp [Q]
  -- Reverse the coefficient sum without dividing by the evaluation point.
  have hcomb (z : ℂ) : ω * Q z = n * p.eval z - z * p.derivative.eval z := by
    rw [hQ, ← Finset.sum_range_reflect, hd,
      eval_eq_sum_range' (p := p) (n := n + 1) (Nat.lt_succ_self n)]
    simp only [Nat.add_sub_cancel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have ha := hsymm (n - i) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hin] at ha
    rw [Nat.sub_sub_self hin, Nat.cast_sub hin, ← mul_assoc ω, mul_left_comm ω, ← ha]
    by_cases h : i = 0
    · simp [h]
    rw [mul_left_comm z _ (z ^ (i - 1)), mul_pow_sub_one h]
    ring
  have hzero : Q 0 = n * conj (p.coeff n) := by
    have ha := hsymm n le_rfl
    rw [Nat.sub_self] at ha
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (hω.trans_ne one_ne_zero))
    rw [hcomb, zero_mul, sub_zero, ← coeff_zero_eq_eval_zero, ha, mul_left_comm]
  refine ⟨?_, hcomb, hzero, ?_⟩
  · intro z hz
    rw [hQ, hd, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : k = 0
    · simp [h]
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show n - k = n - 1 - (k - 1) by omega, pow_sub₀ z hz (Nat.sub_le_sub_right hkn 1),
      map_mul, map_mul, map_natCast, map_pow, one_div, Complex.conj_inv,
      starRingEnd_self_apply, inv_pow]
    ring
  · have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
    rw [hzero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
      ((map_ne_zero conj).mpr (leadingCoeff_ne_zero.mpr hp))

end MathlibExt
