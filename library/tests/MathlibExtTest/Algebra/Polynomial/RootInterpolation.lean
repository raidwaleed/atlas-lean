/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.RootInterpolation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for interpolation of polynomial inverses
-/

open Polynomial Finset

-- For one node the omitted product is empty.
example {L : Type*} [Field L] (a : L) {G U : L[X]} (hg : G.eval a ≠ 0)
    (hu : U.degree < 1) (hd : X - C a ∣ U * G - 1) : U = C ((G.eval a)⁻¹) := by
  have h := simple_root_interpolation (s := fun _ : Fin 1 => a) (by decide)
    (Function.injective_of_subsingleton _) (monic_X_sub_C a) (natDegree_X_sub_C a)
    (fun _ => by simp) (fun _ => hg) (by simpa using hu) hd
  simpa using h.2.1

-- X is its own inverse modulo X² - 1 at the rational nodes 1 and -1.
example :
    let s : Fin 2 → ℚ := ![1, -1]
    (X : ℚ[X]) = ∑ i, C (((derivative (X * (X ^ 2 - C 1))).eval (s i))⁻¹) *
      ∏ j ∈ univ.erase i, (X - C (s j)) := by
  intro s
  have hs : Function.Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [s]
  refine (simple_root_interpolation (G := X) (U := X) (by decide) hs
    (monic_X_pow_sub_C 1 (by decide)) (natDegree_X_pow_sub_C 1) ?_ ?_ ?_ ?_).2.2
  · intro i
    fin_cases i <;> norm_num [s]
  · intro i
    fin_cases i <;> norm_num [s]
  · norm_num
  · simp [pow_two]
