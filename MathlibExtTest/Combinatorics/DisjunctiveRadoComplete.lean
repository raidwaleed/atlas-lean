/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DisjunctiveRadoComplete
import MathlibExt.Combinatorics.DisjunctiveRadoParity
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Combinatorics.DisjunctiveRadoComplete`
-/

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.DisjunctiveRadoComplete

open MathlibExt.Combinatorics.DisjunctiveRadoWanted

/-- Positive test for `isLeast_disjRadoSet_single` in case (i) `m = 3`, `a = 3`, `c = -1`
(`a' = 3`, `R = (3 + 3) * (3 - (-1)) + 1 = 25`). -/
example : IsLeast (disjRadoSet 3 3 {(-1 : ℤ)}) 25 := by
  simpa using isLeast_disjRadoSet_single 3 3 (-1) (by omega) (by omega) rfl
    (Or.inl ⟨rfl, by norm_num⟩)

/-- Positive test for `isLeast_disjRadoSet_single` at the boundary `m = 3`, `a = 5`, `c = -5`
(`-5 * 2 / 2 = -5`, `R = (5 + 3) * (5 - (-5)) + 1 = 81`). -/
example : IsLeast (disjRadoSet 3 5 {(-5 : ℤ)}) 81 := by
  simpa using isLeast_disjRadoSet_single 5 3 (-5) (by omega) (by omega) rfl
    (Or.inl ⟨rfl, by norm_num⟩)

/-- Positive test for `isLeast_disjRadoSet_single` in case (ii) `m = 4`, `a = 4`, `c = -17`
(`a' = 5`, `-(5 + 3) * (4 - 2) = -16`, `R = 8 * 22 + 1 = 177`). -/
example : IsLeast (disjRadoSet 4 4 {(-17 : ℤ)}) 177 := by
  simpa using isLeast_disjRadoSet_single 4 4 (-17) (by omega) (by omega) rfl
    (Or.inr ⟨by omega, by norm_num⟩)

/-- Positive tests for `isLeast_disjRadoSet_pair` across all four cases (4a)–(4d)
with `a = 4`, `m = 4`, `a' = 5`, `c₁ = -17`. -/
example : IsLeast (disjRadoSet 4 4 {(-17 : ℤ), -22}) 177 := by
  have h := (isLeast_disjRadoSet_pair 4 4 (-17) (-22) (by omega) (by omega) rfl
    (by norm_num) (by norm_num)).1 (by norm_num)
  simpa using h

example : IsLeast (disjRadoSet 4 4 {(-17 : ℤ), -23}) 155 := by
  have h := (isLeast_disjRadoSet_pair 4 4 (-17) (-23) (by omega) (by omega) rfl
    (by norm_num) (by norm_num)).2.1 (by norm_num) (by norm_num)
  simpa using h

example : IsLeast (disjRadoSet 4 4 {(-17 : ℤ), -150}) 156 := by
  have h := (isLeast_disjRadoSet_pair 4 4 (-17) (-150) (by omega) (by omega) rfl
    (by norm_num) (by norm_num)).2.2.1 (by norm_num) (by norm_num)
  simpa using h

example : IsLeast (disjRadoSet 4 4 {(-17 : ℤ), -171}) 177 := by
  have h := (isLeast_disjRadoSet_pair 4 4 (-17) (-171) (by omega) (by omega) rfl
    (by norm_num) (by norm_num)).2.2.2 (by norm_num)
  simpa using h

/-- Negative boundary test for `isLeast_disjRadoSet_single`: when the parity hypothesis
`a % 2 = m % 2` fails (`a = 5`, `m = 4`, `c = -31`), all other hypotheses hold (`3 ≤ 5`,
`4 ≤ 4`, `-31 < -(6 + 3) * (5 - 2) = -27`), yet the stated formula fails because `disjRadoSet`
is empty by `not_radoGood_of_odd`. -/
example : ¬ IsLeast (disjRadoSet 4 5 {(-31 : ℤ)})
    ((((5 : ℤ) + 4 - 3 + 3) * ((5 : ℤ) + 4 - 3 - (-31)) + 1).toNat) := by
  intro h
  exact not_radoGood_of_odd 5 4 (-31) (by omega) (by omega) ⟨4, by norm_num⟩ ⟨-16, by norm_num⟩
    _ h.1.2

/-- Negative boundary test for `isLeast_disjRadoSet_pair` case (4a): at `a = 4`, `m = 4`,
`c₁ = -17`, `c₂ = -23`, all other hypotheses hold except `c₁ - a' ≤ c₂` (`-22 ≤ -23` fails),
and the (4a) formula `177` is strictly larger than the true least element `155` given by (4b). -/
example : ¬ IsLeast (disjRadoSet 4 4 {(-17 : ℤ), -23}) 177 := by
  intro h177
  have h155 : IsLeast (disjRadoSet 4 4 {(-17 : ℤ), -23}) 155 := by
    have h := (isLeast_disjRadoSet_pair 4 4 (-17) (-23) (by omega) (by omega) rfl
      (by norm_num) (by norm_num)).2.1 (by norm_num) (by norm_num)
    simpa using h
  have hle : 177 ≤ 155 := h177.2 h155.1
  omega

end MathlibExtTest.Combinatorics.DisjunctiveRadoComplete
