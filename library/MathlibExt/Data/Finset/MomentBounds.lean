/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from eth/proof/networks/Groundwork/Net/Colouring.lean in
https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5.
Modifications (c) 2026 Meta Platforms, Inc. and affiliates:
generalize the source's finite-type moment bounds to arbitrary finite sets.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# Finite count bounds from moments

Denominator-cleared first- and second-moment identities bound the number of
elements of a finite set on which a function meets or exceeds a threshold. All forms
remain valid when the finite set or any denominator-clearing factor is zero.
-/

@[expose] public section

namespace Finset

/-- The number of points where a function is at least a nonnegative threshold,
times the threshold squared, is at most the sum of squares. -/
theorem card_filter_mul_sq_le_sum_sq {Ω : Type*} (S : Finset Ω) (f : Ω → ℤ)
    (s : ℤ) (hs : 0 ≤ s) :
    ((S.filter fun x => s ≤ f x).card : ℤ) * s ^ 2 ≤ ∑ x ∈ S, f x ^ 2 := by
  rw [← nsmul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun x hx => pow_le_pow_left₀ hs (mem_filter.1 hx).2 2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)

/-- A denominator-cleared finite count bound from first and second moments.

Neither the finite set nor `A`, `t`, or `s` is required to be nonzero. -/
theorem card_filter_mul_sq_le_of_moments {Ω : Type*} (S : Finset Ω) (Y : Ω → ℕ)
    (A m V t s : ℕ)
    (S1 : (∑ x ∈ S, Y x) * A = S.card * m)
    (S2 : (∑ x ∈ S, Y x ^ 2) * A ^ 2 ≤ S.card * m ^ 2 + V) :
    (S.filter fun x => t * m + s ≤ t * (A * Y x)).card * s ^ 2 ≤ t ^ 2 * V := by
  have hc := card_filter_mul_sq_le_sum_sq S
    (fun x => (t : ℤ) * (A * Y x) - t * m) s (by positivity)
  simp only [le_sub_iff_add_le', sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_mul, sum_const, nsmul_eq_mul] at hc
  zify at S1 S2 ⊢
  linarith [mul_le_mul_of_nonneg_left S2 (sq_nonneg (t : ℤ)), congr($S1 * (t ^ 2 * m))]

/-- `card_filter_mul_sq_le_sum_sq` specialized to the universal finset. -/
theorem card_filter_mul_sq_le_sum_sq_univ {Ω : Type*} [Fintype Ω]
    (f : Ω → ℤ) (s : ℤ) (hs : 0 ≤ s) :
    (#{x : Ω | s ≤ f x} : ℤ) * s ^ 2 ≤ ∑ x, f x ^ 2 := by
  simpa only using card_filter_mul_sq_le_sum_sq (univ : Finset Ω) f s hs

/-- `card_filter_mul_sq_le_of_moments` specialized to the universal finset. -/
theorem card_filter_mul_sq_le_of_moments_univ {Ω : Type*} [Fintype Ω]
    (Y : Ω → ℕ) (A m V t s : ℕ)
    (S1 : (∑ x, Y x) * A = Fintype.card Ω * m)
    (S2 : (∑ x, Y x ^ 2) * A ^ 2 ≤ Fintype.card Ω * m ^ 2 + V) :
    #{x : Ω | t * m + s ≤ t * (A * Y x)} * s ^ 2 ≤ t ^ 2 * V := by
  simpa only [card_univ] using
    card_filter_mul_sq_le_of_moments (univ : Finset Ω) Y A m V t s S1 S2

end Finset
