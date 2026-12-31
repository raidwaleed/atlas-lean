/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AperiodicPrimitive
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for irreducible aperiodic matrices

* The chain on two states that moves from the first state to the second, and from the second
  state stays or moves back with probability $1/2$ each: it is irreducible and aperiodic (the
  second state returns in one step, the first in two and in three steps), hence primitive.
* The swap of two states is irreducible but not primitive: its powers are the identity and the
  swap, each with a zero entry, and the return times of a state are the even integers.

The examples assume nothing; every hypothesis is proved.
-/

namespace MathlibExtTest.Probability.MarkovChain.AperiodicPrimitive

open Matrix MathlibExt.Probability.AperiodicPrimitive

-- The chain that moves from `0` to `1`, and from `1` stays or moves back.
private noncomputable def walk : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1 / 2, 1 / 2]

-- The first powers of `walk`.
private theorem walk_sq : walk ^ 2 = !![1 / 2, 1 / 2; 1 / 4, 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [walk, sq, mul_apply, Fin.sum_univ_two]

private theorem walk_cube : walk ^ 3 = !![1 / 4, 3 / 4; 3 / 8, 5 / 8] := by
  rw [pow_succ, walk_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [walk, mul_apply, Fin.sum_univ_two]

/-- The chain that moves from the first state to the second, and from the second stays or moves
back with probability $1/2$ each, is primitive. -/
example : walk.IsPrimitive := by
  refine isPrimitive_of_irreducible_of_aperiodic (fun i j ↦ ?_) (fun i j ↦ ⟨2, ?_⟩) fun i ↦ ?_
  · fin_cases i <;> fin_cases j <;> norm_num [walk]
  · rw [walk_sq]
    fin_cases i <;> fin_cases j <;> norm_num
  · have h2 : 2 ∈ {n | 1 ≤ n ∧ 0 < (walk ^ n) i i} := ⟨by norm_num, by
      rw [walk_sq]; fin_cases i <;> norm_num⟩
    have h3 : 3 ∈ {n | 1 ≤ n ∧ 0 < (walk ^ n) i i} := ⟨by norm_num, by
      rw [walk_cube]; fin_cases i <;> norm_num⟩
    have d2 := Nat.setGcd_dvd_of_mem h2
    have d3 := Nat.setGcd_dvd_of_mem h3
    exact Nat.dvd_one.1 (by simpa using Nat.dvd_sub d3 d2)

-- The swap of two states.
private noncomputable def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

-- The powers of the swap alternate between the identity and the swap.
private theorem swap_pow (n : ℕ) : swap ^ (2 * n) = 1 ∧ swap ^ (2 * n + 1) = swap := by
  have h : swap ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [swap, sq, mul_apply, Fin.sum_univ_two]
  rw [pow_mul, h, one_pow, pow_succ, pow_mul, h, one_pow, one_mul]
  exact ⟨rfl, rfl⟩

/-- The swap of two states is irreducible (every state is reached in one or no step) and not
primitive. -/
example : (∀ i j, ∃ n : ℕ, 0 < (swap ^ n) i j) ∧ ¬ swap.IsPrimitive := by
  refine ⟨fun i j ↦ ?_, fun ⟨_, k, hk, hpos⟩ ↦ ?_⟩
  · by_cases h : i = j
    · exact ⟨0, by subst h; simp⟩
    · refine ⟨1, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [swap]
  · obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
    · have := hpos 0 1
      rw [(swap_pow n).1] at this
      simp at this
    · have := hpos 0 0
      rw [(swap_pow n).2] at this
      simp [swap] at this

end MathlibExtTest.Probability.MarkovChain.AperiodicPrimitive
