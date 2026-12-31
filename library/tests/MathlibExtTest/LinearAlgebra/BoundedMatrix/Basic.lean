/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.BoundedMatrix.Basic
import Mathlib.Data.Int.Interval

/-!
# Tests: matrices of bounded propagation over a metric space
-/

open MathlibExt.LinearAlgebra.BoundedMatrix

namespace MathlibExtTest.LinearAlgebra.BoundedMatrix.Basic

/-- The integers are a locally finite family of points of the real line. -/
example : LocallyFiniteFamily fun i : ℤ ↦ (i : ℝ) := by
  intro x r
  refine (Set.finite_Icc ⌈x - r⌉ ⌊x + r⌋).subset fun i hi ↦ ?_
  have h : |(i : ℝ) - x| ≤ r := hi
  rw [abs_le] at h
  exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

/-- The shift by one step along the integers in the real line is a bounded unit. -/
example : IsBoundedUnit (fun i : ℤ ↦ (i : ℝ))
    (fun i j ↦ if j = i + 1 then 1 else 0 : Matrix ℤ ℤ ℤ) := by
  refine ⟨⟨1, fun i j h ↦ ?_⟩, fun i j ↦ if i = j + 1 then 1 else 0, ⟨1, fun i j h ↦ ?_⟩, ?_, ?_⟩
  · obtain rfl : j = i + 1 := by by_contra h'; simp [h'] at h
    simp [Real.dist_eq]
  · obtain rfl : i = j + 1 := by by_contra h'; simp [h'] at h
    simp [Real.dist_eq]
  · ext i j
    refine (finsum_eq_single _ (i + 1) fun k hk ↦ by simp [hk]).trans ?_
    simp [Matrix.one_apply]
  · ext i j
    refine (finsum_eq_single _ (i - 1) fun k hk ↦ by simp [show i ≠ k + 1 by omega]).trans ?_
    simp [Matrix.one_apply, eq_comm]

/-- Over two copies of a locally finite family, the block matrix with rows $(0,1)$ and $(-1,0)$
is a product of bounded elementary matrices. -/
example {X ι R : Type*} [PseudoMetricSpace X] [DecidableEq ι] [Ring R] {p : ι → X}
    (hp : LocallyFiniteFamily p) :
    IsElementaryProduct (Sum.elim p p) (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) R) :=
  isElementaryProduct_fromBlocks_inverse hp hp (isBoundedMatrix_one p) (isBoundedMatrix_one p)
    (bmul_one 1) (bmul_one 1)

/-- The product need not be associative for matrices with infinite rows: for a row `A` and a column
`C` of ones, and a suitable matrix `B` with two nonzero entries in each column, `(A * B) * C` is `0`
but `A * (B * C)` is `1`. -/
example : ∃ (A : Matrix Unit ℕ ℤ) (B : Matrix ℕ ℕ ℤ) (C : Matrix ℕ Unit ℤ),
    bmul (bmul A B) C = 0 ∧ bmul A (bmul B C) = 1 := by
  refine ⟨fun _ _ ↦ 1, fun k m ↦ (if k = m then 1 else 0) - if k = m + 1 then 1 else 0,
    fun _ _ ↦ 1, ?_, ?_⟩
  · have h (i : Unit) (m : ℕ) : bmul (fun (_ : Unit) (_ : ℕ) ↦ (1 : ℤ))
        (fun k m ↦ (if k = m then 1 else 0) - if k = m + 1 then 1 else 0) i m = 0 := by
      refine (finsum_eq_sum_of_support_subset (s := {m, m + 1}) _ fun k hk ↦ ?_).trans ?_
      rotate_left
      · simp
      · by_contra h
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h
        exact hk (by simp [h.1, h.2])
    ext i j
    exact finsum_eq_zero_of_forall_eq_zero fun m ↦ by rw [h, zero_mul]
  · have h (k : ℕ) (j : Unit) : bmul (fun k m : ℕ ↦
        (if k = m then 1 else 0) - if k = m + 1 then 1 else 0) (fun _ _ ↦ (1 : ℤ)) k j =
        if k = 0 then 1 else 0 := by
      refine (finsum_eq_sum_of_support_subset (s := {k, k - 1}) _ fun m hm ↦ ?_).trans ?_
      rotate_left
      · rcases k with _ | k
        · simp
        · rw [Finset.sum_pair (by omega)]
          simp
      · by_contra h
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h
        exact hm (by simp [Ne.symm h.1, show k ≠ m + 1 by omega])
    ext i j
    refine (finsum_eq_single _ 0 fun k hk ↦ by rw [h, ite_eq_right hk, mul_zero]).trans ?_
    rw [h]
    simp

/-- A genuinely infinite sum of nonzero products contributes zero to `bmul`. -/
example : bmul (fun _ _ ↦ 1 : Matrix Unit ℕ ℤ) (fun _ _ ↦ 1 : Matrix ℕ Unit ℤ) = 0 := by
  ext i j
  exact finsum_of_infinite_support (by simpa [Function.support] using Set.infinite_univ)

end MathlibExtTest.LinearAlgebra.BoundedMatrix.Basic
