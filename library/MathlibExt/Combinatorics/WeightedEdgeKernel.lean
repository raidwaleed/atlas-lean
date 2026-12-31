/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Modifications copyright (c) Meta Platforms, Inc. and affiliates.
Licensed under the license found in the LICENSE file in the root directory.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted pairs with shared endpoints

Nonnegative symmetric matrix weights with row sums at most `P` give incident weight at most
`4 * P`. A kernel supported on incident pairs, bounded above by `m ≥ 0`, then gives a quadratic
bound `4 * P * totalWeight * m`. Kernel values may be negative and nonsymmetric.

The Nat/Int specialization strengthens `Variance.StHence` from
[`anthropics/formal-math`](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5),
commit `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`:
`eth/proof/networks/Variance/Defs.lean` (`StHence`) and
`eth/proof/networks/Variance/Var.lean` (`stHence`). It requires the kernel bound
only on the distinct-pair domain of the sum, rather than on every entry.
-/

@[expose] public section

namespace Matrix

open Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma incident_indicator_le (x : R) (hx : 0 ≤ x) (A B C D : Prop)
    [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (if A ∨ B ∨ C ∨ D then x else 0) ≤
      (if A then x else 0) + (if B then x else 0) +
        (if C then x else 0) + (if D then x else 0) := by
  split_ifs <;> simp_all [le_add_iff_nonneg_left, add_nonneg]

/-- Pairs sharing an endpoint with a fixed pair have total weight at most `4 * P`.
Loops are permitted. Symmetry bounds the two column fibers by the same row bound. -/
theorem sum_weights_shared_endpoint_le (c : Matrix ι ι R) (P : R)
    (hc : ∀ a b, 0 ≤ c a b) (hs : ∀ a b, c a b = c b a)
    (hP : ∀ a, ∑ b, c a b ≤ P) (p : ι × ι) :
    (∑ q ∈ (univ.filter fun q : ι × ι =>
      q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2), c q.1 q.2) ≤ 4 * P := by
  rw [sum_filter]
  calc
    _ ≤ ∑ q : ι × ι,
        ((if q.1 = p.1 then c q.1 q.2 else 0) +
          (if q.1 = p.2 then c q.1 q.2 else 0) +
          (if q.2 = p.1 then c q.1 q.2 else 0) +
          (if q.2 = p.2 then c q.1 q.2 else 0)) :=
      sum_le_sum fun q _ => incident_indicator_le _ (hc _ _) _ _ _ _
    _ = (∑ b, c p.1 b) + (∑ b, c p.2 b) +
        (∑ a, c a p.1) + (∑ a, c a p.2) := by
      simp [sum_add_distrib, Fintype.sum_prod_type_right]
    _ ≤ P + P + P + P := by
      have hcol (v : ι) : ∑ a, c a v ≤ P := by
        simpa only [hs] using hP v
      exact add_le_add (add_le_add (add_le_add (hP _) (hP _)) (hcol _)) (hcol _)
    _ = 4 * P := by ring

omit [DecidableEq ι] in
private lemma sum_kernel_row_le (c : Matrix ι ι R) (P : R)
    (hc : ∀ a b, 0 ≤ c a b) (hs : ∀ a b, c a b = c b a)
    (hP : ∀ a, ∑ b, c a b ≤ P) (κ : Matrix (ι × ι) (ι × ι) R)
    (m : R) (hm : 0 ≤ m) (h1 : ∀ p q, κ p q ≤ m)
    (h0 : ∀ p q, q.1 ≠ p.1 → q.1 ≠ p.2 → q.2 ≠ p.1 → q.2 ≠ p.2 → κ p q = 0)
    (p : ι × ι) :
    (∑ q : ι × ι, c p.1 p.2 * c q.1 q.2 * κ p q) ≤ c p.1 p.2 * (4 * P * m) := by
  classical
  let S := univ.filter fun q : ι × ι =>
    q.1 = p.1 ∨ q.1 = p.2 ∨ q.2 = p.1 ∨ q.2 = p.2
  calc
    _ = ∑ q ∈ S, c p.1 p.2 * c q.1 q.2 * κ p q := by
      refine (sum_filter_of_ne fun q _ hn => ?_).symm
      by_contra h
      simp only [not_or] at h
      exact hn (mul_eq_zero_of_right _ (h0 p q h.1 h.2.1 h.2.2.1 h.2.2.2))
    _ ≤ ∑ q ∈ S, c p.1 p.2 * c q.1 q.2 * m :=
      sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (h1 p q) (mul_nonneg (hc _ _) (hc _ _))
    _ = c p.1 p.2 * ((∑ q ∈ S, c q.1 q.2) * m) := by
      rw [sum_mul, mul_sum]
      simp only [mul_assoc]
    _ ≤ c p.1 p.2 * (4 * P * m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_weights_shared_endpoint_le c P hc hs hP p) hm)
        (hc _ _)

set_option linter.unusedDecidableInType false in
set_option linter.unusedSectionVars false in
omit [DecidableEq ι] in
/-- A kernel vanishing on pairs with no common endpoint has weighted quadratic sum at most
`4 * P * totalWeight * m`. Neither nonnegativity nor symmetry of the kernel is required;
diagonal weights are permitted, and no separate nonnegativity assumption on `P` is needed. -/
theorem sum_mul_mul_kernel_le (c : Matrix ι ι R) (P : R)
    (hc : ∀ a b, 0 ≤ c a b) (hs : ∀ a b, c a b = c b a)
    (hP : ∀ a, ∑ b, c a b ≤ P) (κ : Matrix (ι × ι) (ι × ι) R)
    (m : R) (hm : 0 ≤ m) (h1 : ∀ p q, κ p q ≤ m)
    (h0 : ∀ p q, q.1 ≠ p.1 → q.1 ≠ p.2 → q.2 ≠ p.1 → q.2 ≠ p.2 → κ p q = 0) :
    (∑ p : ι × ι, ∑ q : ι × ι, c p.1 p.2 * c q.1 q.2 * κ p q) ≤
      4 * P * (∑ a, ∑ b, c a b) * m := by
  calc
    _ ≤ ∑ p : ι × ι, c p.1 p.2 * (4 * P * m) :=
      sum_le_sum fun p _ => sum_kernel_row_le c P hc hs hP κ m hm h1 h0 p
    _ = 4 * P * (∑ a, ∑ b, c a b) * m := by
      rw [← sum_mul, Fintype.sum_prod_type]
      ring

private def offDiagonalWeights {g : ℕ} (c : Matrix (Fin g) (Fin g) ℕ) :
    Matrix (Fin g) (Fin g) ℤ := fun a b => if a = b then 0 else (c a b : ℤ)

private lemma sum_offDiagonalWeights {g : ℕ} (c : Matrix (Fin g) (Fin g) ℕ) (a : Fin g) :
    (∑ b, offDiagonalWeights c a b) = ((∑ b ∈ univ.erase a, c a b : ℕ) : ℤ) := by
  rw [Nat.cast_sum, ← filter_ne, sum_filter]
  simp only [offDiagonalWeights, ne_eq, ite_not]

private def orderedKernel {g : ℕ}
    (κ : Matrix (Fin g × Fin g) (Fin g × Fin g) ℤ) :
    Matrix (Fin g × Fin g) (Fin g × Fin g) ℤ := fun p q =>
  if p.1 ≠ p.2 ∧ q.1 ≠ q.2 then κ p q else 0

private lemma sum_orderedKernel {g : ℕ} (c : Matrix (Fin g) (Fin g) ℕ)
    (κ : Matrix (Fin g × Fin g) (Fin g × Fin g) ℤ) :
    (∑ p : Fin g × Fin g, ∑ q : Fin g × Fin g,
      offDiagonalWeights c p.1 p.2 * offDiagonalWeights c q.1 q.2 * orderedKernel κ p q) =
      ∑ p ∈ (univ.filter fun p : Fin g × Fin g => p.1 ≠ p.2),
        ∑ q ∈ (univ.filter fun q : Fin g × Fin g => q.1 ≠ q.2),
          (c p.1 p.2 : ℤ) * (c q.1 q.2 : ℤ) * κ p q := by
  simp only [sum_filter, ite_sum_zero]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
    simp [orderedKernel, hp, hq]
  simp [offDiagonalWeights, hp, hq]

/-- The `Variance.StHence` bound with the kernel hypothesis restricted to distinct pairs:
natural weights on `Fin g`, integer kernel, and row sums over erased diagonals.
Diagonal weights and kernel entries outside the distinct-pair domain are arbitrary.
The four inequalities in `h0` are precisely the negation of the source `Meets` disjunction.
The proof zeroes diagonal weights and masks the kernel outside the distinct-pair domain;
it does not extend a signed sum by adding unmasked terms. -/
theorem sum_ordered_nat_int_kernel_le (g P : ℕ) (c : Matrix (Fin g) (Fin g) ℕ)
    (hs : ∀ a b, c a b = c b a) (hP : ∀ a, ∑ b ∈ univ.erase a, c a b ≤ P)
    (κ : Matrix (Fin g × Fin g) (Fin g × Fin g) ℤ) (m : ℤ) (hm : 0 ≤ m)
    (h0 : ∀ p ∈ (univ.filter fun p : Fin g × Fin g => p.1 ≠ p.2),
      ∀ q ∈ (univ.filter fun q : Fin g × Fin g => q.1 ≠ q.2),
        q.1 ≠ p.1 → q.1 ≠ p.2 → q.2 ≠ p.1 → q.2 ≠ p.2 → κ p q = 0)
    (h1 : ∀ p ∈ (univ.filter fun p : Fin g × Fin g => p.1 ≠ p.2),
      ∀ q ∈ (univ.filter fun q : Fin g × Fin g => q.1 ≠ q.2), κ p q ≤ m) :
    (∑ p ∈ (univ.filter fun p : Fin g × Fin g => p.1 ≠ p.2),
      ∑ q ∈ (univ.filter fun q : Fin g × Fin g => q.1 ≠ q.2),
        (c p.1 p.2 : ℤ) * (c q.1 q.2 : ℤ) * κ p q) ≤
      ((4 * P * (∑ a, ∑ b ∈ univ.erase a, c a b) : ℕ) : ℤ) * m := by
  have hd (a b) : 0 ≤ offDiagonalWeights c a b := by
    unfold offDiagonalWeights
    split_ifs <;> positivity
  have hds (a b) : offDiagonalWeights c a b = offDiagonalWeights c b a := by
    simp only [offDiagonalWeights, hs a b, eq_comm]
  have hdP (a) : ∑ b, offDiagonalWeights c a b ≤ (P : ℤ) := by
    rw [sum_offDiagonalWeights]
    exact Int.ofNat_le.mpr (hP a)
  simp only [mem_filter, mem_univ, true_and] at h0 h1
  have hk1 (p q) : orderedKernel κ p q ≤ m := by
    unfold orderedKernel
    split_ifs with h
    · exact h1 p h.1 q h.2
    · exact hm
  have hk0 : ∀ p q, q.1 ≠ p.1 → q.1 ≠ p.2 → q.2 ≠ p.1 → q.2 ≠ p.2 →
      orderedKernel κ p q = 0 := by
    intro p q h₁ h₂ h₃ h₄
    rw [orderedKernel, ite_eq_right_iff]
    exact fun h => h0 p h.1 q h.2 h₁ h₂ h₃ h₄
  have H := sum_mul_mul_kernel_le (offDiagonalWeights c) (P : ℤ)
    hd hds hdP (orderedKernel κ) m hm hk1 hk0
  rw [sum_orderedKernel] at H
  simpa only [sum_offDiagonalWeights, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using H

end Matrix
