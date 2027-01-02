/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Berge.Outcomes

/-! # The lower bounds on the numbers of pairs in a double split graph -/

namespace MathlibExtTest.BergeDoubleSplit

open SimpleGraph SimpleGraph.Berge SimpleGraph.Berge.Internal

private abbrev Pair := Fin 2 × Bool

-- Two edges on the left, two nonedges on the right. Reverse one of the four matchings.
private def matched (i j : Fin 2) (a b : Bool) : Prop :=
  if i = 1 ∧ j = 1 then a ≠ b else a = b

private def adj : Pair ⊕ Pair → Pair ⊕ Pair → Prop
  | .inl x, .inl y => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inr x, .inr y => x.1 ≠ y.1
  | .inl x, .inr y => matched x.1 y.1 x.2 y.2
  | .inr y, .inl x => matched x.1 y.1 x.2 y.2

private def graph : SimpleGraph (Pair ⊕ Pair) where
  Adj := adj
  symm := ⟨by rintro (x | x) (y | y) h <;> simp only [adj] at * <;> grind⟩
  loopless := ⟨by rintro (x | x) <;> simp [adj]⟩

private def flip : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

private theorem graph_doubleSplit : DoubleSplit graph := by
  refine ⟨2, 2, le_rfl, le_rfl, Equiv.refl _,
    fun i j => if i = 1 ∧ j = 1 then flip else Equiv.refl _,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, ?_⟩
  intro i j a b
  change matched i j a b ↔ (if i = 1 ∧ j = 1 then flip else Equiv.refl _) a = b
  unfold matched
  split <;> cases a <;> cases b <;> decide

-- As many colours as a largest clique has vertices suffice for this graph.
example : Tight graph := graph_doubleSplit.tight

-- A path on four vertices has the same pattern with just one pair on each side.
example : ¬DoubleSplit (pathGraph 4) := by
  rintro ⟨m, n, hm, hn, e, _⟩
  have size := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at size
  omega

end MathlibExtTest.BergeDoubleSplit
