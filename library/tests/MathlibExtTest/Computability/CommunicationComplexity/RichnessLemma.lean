/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.RichnessLemma

namespace MathlibExt.TheoryOfComputation.RichnessLemmaWanted.Test

open MathlibExt.Computability.CommunicationComplexity

private def blockF (x y : Fin 4) : Bool := decide (x.val < 2 ∧ y.val < 2)

private def blockProto : Protocol (Fin 4) (Fin 4) :=
  .alice (fun x => decide (x.val < 2)) (.output false)
    (.bob (fun y => decide (y.val < 2)) (.output false) (.output true))

/-- Positive test for `richness_lemma_wanted`: the `4 × 4` upper-left `2 × 2` block function is
`(2, 2)`-rich and computed by a `[1, 1]`-protocol, yielding a `1`-rectangle `A × B` with
`2 ≤ A.ncard * 2` and `2 ≤ B.ncard * 4`. -/
example : ∃ (A : Set (Fin 4)) (B : Set (Fin 4)),
    IsOneRectangle blockF A B ∧ 2 ≤ A.ncard * 2 ^ 1 ∧ 2 ≤ B.ncard * 2 ^ (1 + 1) := by
  refine richness_lemma_wanted blockF 2 2 1 1 (by norm_num) ?_ blockProto ?_ ?_
  · unfold IsRich
    have h : {y : Fin 4 | 2 ≤ {x : Fin 4 | blockF x y = true}.ncard} = {0, 1} := by
      ext y
      fin_cases y <;> simp [blockF, Set.ncard_eq_toFinset_card'] <;> decide
    rw [h]
    simp
  · intro x y
    fin_cases x <;> fin_cases y <;> decide
  · intro x y
    fin_cases x <;> fin_cases y <;> decide

/-- Negative boundary test for `richness_lemma_wanted`: for the all-`false` function on
`Fin 2 × Fin 2` with `u = 1, v = 1, a = 1, b = 1`, which is computed by a `[1, 1]`-protocol
(`.output false`) but fails `IsRich`, no `1`-rectangle `A × B` satisfies `1 ≤ A.ncard * 2` and
`1 ≤ B.ncard * 4`. -/
example : ¬ ∃ (A : Set (Fin 2)) (B : Set (Fin 2)),
    IsOneRectangle (fun _ _ => false) A B ∧ 1 ≤ A.ncard * 2 ^ 1 ∧ 1 ≤ B.ncard * 2 ^ (1 + 1) := by
  rintro ⟨A, B, hrect, hA, hB⟩
  have hAnz : 0 < A.ncard := by omega
  have hBnz : 0 < B.ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).1 hAnz
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).1 hBnz
  have h := hrect (Set.mk_mem_prod hx hy)
  simp at h

end MathlibExt.TheoryOfComputation.RichnessLemmaWanted.Test
