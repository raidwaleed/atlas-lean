/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphComplete
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdOneComponentIff
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff
import Mathlib.Tactic.NormNum

/-!
# Tests for remaining degree-2 exact covering system digraph theorems

Positive tests for each of the five theorems in
`MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphComplete`, plus negative boundary
tests showing the necessity of the oddness hypothesis in `ecsd_two_two_sub_cycles` and the
`|a₁ - a₂| ≠ 1` hypothesis in `negabinary_two_digits_complete_iff`.
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphComplete

open MetaMathlibExt

private theorem order_two_five : orderOf (2 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by decide)).mpr
  refine ⟨by decide, ?_⟩
  intro m hm hn
  have hc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hc with rfl | rfl | rfl <;> decide

/-! ### Positive tests for `ecsd_two_two_sub_cycles` -/

example : ecsdAdj ![2, 2] ![0, -(5 : ℤ)] 5 5 :=
  ((ecsd_two_two_sub_cycles 5 (by decide)).1 5).mpr (Or.inr rfl)

example : Relation.TransGen (ecsdAdj ![2, 2] ![0, -(5 : ℤ)]) 2 2 :=
  ((ecsd_two_two_sub_cycles 5 (by decide)).2.1 2).mpr (by decide)

example : IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(5 : ℤ)]) [1, 2, 4, 3] := by
  have h := (ecsd_two_two_sub_cycles 5 (by decide)).2.2.1
  convert h using 1
  norm_num [order_two_five, List.range_succ]

example : ∃ b : ℤ, 1 ≤ b ∧ b < 5 ∧ [1, 2, 4, 3] ~r
    (List.range (orderOf (2 : ZMod (5 / Int.gcd 5 b)))).map fun k => (b * 2 ^ k) % 5 := by
  have hcyc : IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(5 : ℤ)]) [1, 2, 4, 3] := by
    have h := (ecsd_two_two_sub_cycles 5 (by decide)).2.2.1
    convert h using 1
    norm_num [order_two_five, List.range_succ]
  exact (ecsd_two_two_sub_cycles 5 (by decide)).2.2.2.2.1 [1, 2, 4, 3] hcyc (by decide)

example : IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(5 : ℤ)]) [1, 2, 4, 3] ↔
    IsDigraphCycle (ecsdAdj ![2, 2] ![0, -(15 : ℤ)]) [3, 6, 12, 9] := by
  simpa using (ecsd_two_two_sub_cycles 15 (by decide)).2.2.2.2.2 5 3 (by decide) [1, 2, 4, 3]

/-! ### Positive test for `ecsd_neg_two_descendant_modEq` -/

example : (-18 : ℤ) ≡ (-2) ^ 3 * 2 + 1 * ((1 - (-2) ^ 3) / 3) [ZMOD |(1 : ℤ) - 6|] := by
  have h0 : IsKDescendant (ecsdAdj ![-2, -2] ![1, 6]) 0 2 2 := rfl
  have h1 : IsKDescendant (ecsdAdj ![-2, -2] ![1, 6]) 1 2 (-3) :=
    ⟨2, h0, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by omega))⟩
  have h2 : IsKDescendant (ecsdAdj ![-2, -2] ![1, 6]) 2 2 12 :=
    ⟨-3, h1, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))⟩
  have h3 : IsKDescendant (ecsdAdj ![-2, -2] ![1, 6]) 3 2 (-18) :=
    ⟨12, h2, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by omega))⟩
  exact ecsd_neg_two_descendant_modEq 1 6 2 (-18) 3 h3

/-! ### Positive tests for `ecsd_type_three_three_cyclic` -/

example : Relation.TransGen (ecsdAdj ![-2, -2] ![1, (8 : ℤ)]) 3 3 :=
  (ecsd_type_three_three_cyclic 8 (by decide) (by decide)).1 3 (Or.inl (by decide))

example : Relation.TransGen (ecsdAdj ![-2, -2] ![1, (-4 : ℤ)]) (-3) (-3) :=
  (ecsd_type_three_three_cyclic (-4) (by decide) (by decide)).1 (-3) (Or.inr (by decide))

example : ∃ lo hi : ℤ,
    IsDigraphCycle (ecsdAdj ![-2, -2] ![1, (8 : ℤ)]) [lo, hi] ∧
      lo ≡ hi [ZMOD |(8 : ℤ) - 1|] := by
  obtain ⟨lo, hi, _, _, _, hmod, hcyc, _⟩ :=
    (ecsd_type_three_three_cyclic 8 (by decide) (by decide)).2.2
  exact ⟨lo, hi, hcyc, hmod⟩

/-! ### Positive test for `negabinary_two_digits_complete_iff` -/

example : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 4) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j := by
  refine (negabinary_two_digits_complete_iff 1 4 (by norm_num)).mpr ?_
  exact ⟨⟨1, by norm_num⟩, by decide, by decide, by norm_num⟩

/-! ### Positive test for `ecsd_single_component_relIso` -/

example :
    Nonempty (ecsdAdj ![-2, -2] ![1, (4 : ℤ)] ≃r ecsdAdj ![2, -2] ![0, 1]) ∨
      ∃ a : ℤ, (a = 0 ∨ a = 2 ∨ a % 3 = 1) ∧
        Nonempty (ecsdAdj ![-2, -2] ![1, (4 : ℤ)] ≃r ecsdAdj ![-2, -2] ![1, a]) := by
  have hconn : ∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, (4 : ℤ)]) m n :=
    (ecsd_one_component_iff 4 (by decide)).mpr ⟨1, Or.inl (by norm_num)⟩
  exact ecsd_single_component_relIso (-2) (-2) 1 4 (Or.inr rfl) (Or.inr rfl) (by decide) hconn

/-! ### Negative boundary tests -/

/-- Boundary test for `negabinary_two_digits_complete_iff`: when `|a₁ - a₂| = 1` (excluded by
`h : |a₁ - a₂| ≠ 1`), the digits `{1, 2}` represent every integer, yet the RHS bound
`max |1| |2| ≤ 2 * |1 - 2| - 1` fails. -/
example :
    (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 2) ∧
      z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) ∧
    ¬ ((∃ m : ℕ, |(1 : ℤ) - 2| = 3 ^ m) ∧ ¬ (3 : ℤ) ∣ 1 ∧ ¬ (3 : ℤ) ∣ 2 ∧
      max |(1 : ℤ)| |(2 : ℤ)| ≤ 2 * |(1 : ℤ) - 2| - 1) := by
  refine ⟨(negabinary_digits_one_a_complete_iff 2).mpr ⟨0, Or.inl (by norm_num)⟩, ?_⟩
  rintro ⟨_, _, _, hle⟩
  norm_num at hle

/-- Boundary test for `ecsd_two_two_sub_cycles`: when `a = 2` is even (violating `ha : Odd a`),
the vertex `m = 1` satisfies `0 ≤ m ∧ m ≤ a`, yet `1` is not cyclic in `G(2n, 2n - 2)`. -/
example : (0 ≤ (1 : ℤ) ∧ (1 : ℤ) ≤ 2) ∧
    ¬ Relation.TransGen (ecsdAdj ![2, 2] ![0, -(2 : ℤ)]) 1 1 := by
  refine ⟨by decide, ?_⟩
  intro h
  have hinv : ∀ {x y : ℤ}, Relation.TransGen (ecsdAdj ![2, 2] ![0, -(2 : ℤ)]) x y →
      Even x → Even y := by
    intro x y hxy
    induction hxy with
    | single he =>
      intro _
      rcases (ecsdAdj_two _ _ _ _ _ _).mp he with rfl | rfl
      · exact ⟨x, by omega⟩
      · exact ⟨x - 1, by omega⟩
    | @tail b _ _ he _ =>
      intro _
      rcases (ecsdAdj_two _ _ _ _ _ _).mp he with rfl | rfl
      · exact ⟨b, by omega⟩
      · exact ⟨b - 1, by omega⟩
  obtain ⟨y, h1y, hy1⟩ := Relation.TransGen.head'_iff.mp h
  have hy_even : Even y := by
    rcases (ecsdAdj_two _ _ _ _ _ _).mp h1y with rfl | rfl
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  have h1_even : Even (1 : ℤ) := by
    rcases Relation.ReflTransGen.cases_head hy1 with rfl | ⟨z, hyz, hz1⟩
    · exact hy_even
    · exact hinv (Relation.TransGen.head' hyz hz1) hy_even
  exact (by decide : ¬ Even (1 : ℤ)) h1_even

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphComplete
