/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.GodunovOrderBarrier
import Mathlib.Tactic

/-!
# Tests for Godunov's order barrier

* The first-order upwind scheme `U_j ↦ ν U_{j-1} + (1 - ν) U_j` with `0 ≤ ν ≤ 1` preserves
  monotonicity, and its second moment is `ν`, which equals `ν ^ 2` only for `ν = 0` or `ν = 1`.
* The exact shift by an integer `k` satisfies the moment conditions with `ν = k` and preserves
  monotonicity; the barrier recovers the shift.
* The Lax–Wendroff scheme at `ν = 1/2` satisfies the three moment conditions but not
  monotonicity preservation, so the monotonicity hypothesis cannot be dropped from the barrier,
  whose conclusion would force `ν` to be an integer.
-/

namespace MathlibExtTest.Analysis.Numerical.GodunovOrderBarrier

open Finset MathlibExt.Analysis.Numerical.GodunovOrderBarrier

private lemma Icc_one : Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide

/-- Upwind coefficients for Courant number `ν`: `c (-1) = ν`, `c 0 = 1 - ν`, all others `0`. -/
private def upwind (ν : ℝ) (m : ℤ) : ℝ :=
  if m = -1 then ν else if m = 0 then 1 - ν else 0

/-- The upwind scheme with `0 ≤ ν ≤ 1` maps nondecreasing sequences to nondecreasing sequences. -/
example (ν : ℝ) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (U : ℤ → ℝ) (hU : Monotone U) :
    Monotone (linearStep 1 (upwind ν) U) := by
  refine (monotone_linearStep_iff 1 (upwind ν)).2 ?_ U hU
  intro m _
  unfold upwind
  split_ifs <;> linarith

/-- The upwind scheme has total weight `1`, first moment `-ν` and second moment `ν`. -/
example (ν : ℝ) :
    ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), upwind ν m = 1 ∧
      ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), (m : ℝ) * upwind ν m = -ν ∧
      ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), (m : ℝ) ^ 2 * upwind ν m = ν := by
  rw [Icc_one]
  simp [upwind]

/-- Coefficients of the shift `U_j ↦ U_{j - k}`. -/
private def shiftCoeff (k : ℤ) (m : ℤ) : ℝ := if m = -k then 1 else 0

/-- The barrier applied to the exact shift by `k` with radius `|k|`: it recovers the shift. -/
example (k : ℤ) (U : ℤ → ℝ) (j : ℤ) : linearStep k.natAbs (shiftCoeff k) U j = U (j - k) := by
  have hmem : -k ∈ Icc (-(k.natAbs : ℤ)) k.natAbs := by
    rw [mem_Icc]; constructor <;> omega
  have hsum : ∀ g : ℤ → ℝ,
      ∑ m ∈ Icc (-(k.natAbs : ℤ)) k.natAbs, g m * shiftCoeff k m = g (-k) := by
    intro g
    simp only [shiftCoeff, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [hmem, ↓reduceIte]
  have h0 := hsum (fun _ => 1)
  have h1 := hsum (fun m => (m : ℝ))
  have h2 := hsum (fun m => (m : ℝ) ^ 2)
  simp only [one_mul, Int.cast_neg] at h0 h1 h2
  have hmono : ∀ V : ℤ → ℝ, Monotone V → Monotone (linearStep k.natAbs (shiftCoeff k) V) := by
    refine (monotone_linearStep_iff _ _).2 ?_
    intro m _
    unfold shiftCoeff
    split_ifs <;> norm_num
  obtain ⟨k', hk', _, _, hshift⟩ :=
    godunov_order_barrier k.natAbs (shiftCoeff k) (k : ℝ) h0 h1 (by rw [h2]; ring) hmono
  have : k' = k := by exact_mod_cast hk'.symm
  rw [hshift, this]

/-- Lax–Wendroff coefficients at Courant number `1/2`: `3/8`, `3/4`, `-1/8` at `m = -1, 0, 1`. -/
private noncomputable def laxWendroffHalf (m : ℤ) : ℝ :=
  if m = -1 then 3 / 8 else if m = 0 then 3 / 4 else if m = 1 then -1 / 8 else 0

/-- Lax–Wendroff at `ν = 1/2` satisfies the three moment conditions of the barrier. -/
example :
    ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), laxWendroffHalf m = 1 ∧
      ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), (m : ℝ) * laxWendroffHalf m = -(1 / 2) ∧
      ∑ m ∈ Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), (m : ℝ) ^ 2 * laxWendroffHalf m = (1 / 2) ^ 2 := by
  rw [Icc_one]
  norm_num [laxWendroffHalf]

/-- The monotonicity hypothesis cannot be dropped: Lax–Wendroff at `ν = 1/2` maps some
nondecreasing sequence to one that is not nondecreasing. -/
example : ¬ ∀ U : ℤ → ℝ, Monotone U → Monotone (linearStep 1 laxWendroffHalf U) := by
  rw [monotone_linearStep_iff]
  intro h
  have := h 1 (by decide)
  norm_num [laxWendroffHalf] at this

end MathlibExtTest.Analysis.Numerical.GodunovOrderBarrier
