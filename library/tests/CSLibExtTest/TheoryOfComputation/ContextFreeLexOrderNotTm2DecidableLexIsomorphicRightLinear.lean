/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinear

/-!
# Tests for isomorphism with the lexicographic order of a right-linear grammar

Every decidable predicate of pairs of grammars gives a wrong answer on some pair whose second
grammar is right-linear. Explicit pairs of right-linear grammars show that both answers occur:
$\{01\}$ and $\{1\}$ have isomorphic orders, $\{0\}$ and $\{0,1\}$ do not. The grammar
`S → 0S1 | ε` is not right-linear, so the wrong answer never has to be on a pair
with that second grammar. Without the condition on the second grammar the problem is undecidable
too.
-/

namespace CSLibExtTest.TheoryOfComputation
namespace ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinear

open Cslib.Decidability Cslib.Language EncodedCFG

/-- The grammar with one production `S → w` for each word `w` of a list. -/
private def words (l : List (List Bool)) : EncodedCFG Bool :=
  ⟨0, l.map fun w ↦ (0, w.map .inr)⟩

private theorem decodeRule_word (w : List Bool) :
    (decodeRule (0, w.map .inr)).output = w.map Symbol.terminal := by
  simp [decodeRule, decodeSymbol, Function.comp_def]

/-- The language of the words of a list. -/
private def listed (l : List (List Bool)) : Language Bool := {w | w ∈ l}

private theorem mem_words {l : List (List Bool)} {w : List Bool} :
    w ∈ (words l).language ↔ w ∈ l := by
  constructor
  · refine fun hw ↦ language_le_of_valuation (g := (words l).toCFG)
      (V := fun _ ↦ listed l) (fun r hr v hv ↦ ?_) hw
    obtain ⟨e, he, rfl⟩ := mem_toCFG_rules.1 hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
    rw [decodeRule_word, evalForm_map_terminal] at hv
    obtain rfl : v = u := hv
    exact hu
  · intro hw
    refine isValuation_languageFrom (g := (words l).toCFG) _
      (mem_toCFG_rules.2 ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, rfl⟩) ?_
    rw [decodeRule_word, evalForm_map_terminal]
    rfl

private theorem isRightLinear_words (l : List (List Bool)) : IsRightLinear (words l).toCFG := by
  intro r hr s hs
  obtain ⟨e, he, rfl⟩ := mem_toCFG_rules.1 hr
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
  rw [decodeRule_word] at hs
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.dropLast_subset _ hs)
  exact ⟨a, rfl⟩

/-- Two orders with one element each are isomorphic. -/
private theorem lexIsomorphic_words :
    LexIsomorphic (words [[false, true]]).language (words [[true]]).language := by
  refine lexIsomorphic_iff_exists_bijective_strictMono.2
    ⟨fun _ ↦ ⟨[true], mem_words.2 (by simp)⟩, ⟨fun x y _ ↦ ?_, fun y ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · exact Subtype.ext ((List.mem_singleton.1 (mem_words.1 x.2)).trans
      (List.mem_singleton.1 (mem_words.1 y.2)).symm)
  · exact ⟨⟨[false, true], mem_words.2 (by simp)⟩,
      Subtype.ext (List.mem_singleton.1 (mem_words.1 y.2)).symm⟩
  · exact absurd (Subtype.ext ((List.mem_singleton.1 (mem_words.1 x.2)).trans
      (List.mem_singleton.1 (mem_words.1 y.2)).symm)) hxy.ne

/-- An order with one element is not isomorphic to an order with two elements. -/
private theorem not_lexIsomorphic_words :
    ¬LexIsomorphic (words [[false]]).language (words [[false], [true]]).language := by
  rintro ⟨e⟩
  have h : e.symm ⟨[false], mem_words.2 (by simp)⟩ = e.symm ⟨[true], mem_words.2 (by simp)⟩ :=
    Subtype.ext ((List.mem_singleton.1 (mem_words.1 (e.symm _).2)).trans
      (List.mem_singleton.1 (mem_words.1 (e.symm _).2)).symm)
  simpa using congrArg Subtype.val (e.symm.injective h)

/-- The grammar `S → 0S1 | ε`. -/
private def matched : EncodedCFG Bool := ⟨0, [(0, [.inr false, .inl 0, .inr true]), (0, [])]⟩

private theorem not_isRightLinear_matched : ¬IsRightLinear matched.toCFG := by
  intro h
  obtain ⟨a, ha⟩ := h (decodeRule (0, [.inr false, .inl 0, .inr true]))
    (mem_toCFG_rules.2 ⟨_, by simp [matched], rfl⟩) (.nonterminal 0)
    (by simp [decodeRule, decodeSymbol])
  cases ha

/-- A decidable predicate of pairs is wrong on a pair whose second grammar is right-linear, hence
different from `matched`. -/
private theorem exists_wrong {q : EncodedCFG Bool × EncodedCFG Bool → Prop} (hq : TM2Decidable q) :
    ∃ g g' : EncodedCFG Bool, IsRightLinear g'.toCFG ∧ g' ≠ matched ∧
      ¬(q (g, g') ↔ LexIsomorphic g.language g'.language) := by
  by_contra! h
  exact not_tm2Decidable_lexIsomorphic_rightLinear ⟨q, hq, fun g g' hg' ↦
    h g g' hg' fun e ↦ not_isRightLinear_matched (e ▸ hg')⟩

/-- Equality of grammars is decidable, so it differs from isomorphism of the orders. -/
example : ∃ g g' : EncodedCFG Bool, IsRightLinear g'.toCFG ∧ g' ≠ matched ∧
    ¬(g = g' ↔ LexIsomorphic g.language g'.language) := by
  classical
  exact exists_wrong (q := fun p ↦ p.1 = p.2) (tm2Decidable_iff_computablePred.2
    ⟨inferInstance, (Primrec.eq (α := EncodedCFG Bool)).decide.to_comp⟩)

/-- An explicit pair on which equality of grammars is wrong. -/
example : IsRightLinear (words [[true]]).toCFG ∧
    ¬(words [[false, true]] = words [[true]] ↔
      LexIsomorphic (words [[false, true]]).language (words [[true]]).language) :=
  ⟨isRightLinear_words _, fun h ↦ by simpa [words] using h.2 lexIsomorphic_words⟩

/-- The predicate that always answers yes is wrong on an explicit pair. -/
example : IsRightLinear (words [[false], [true]]).toCFG ∧
    ¬(True ↔ LexIsomorphic (words [[false]]).language (words [[false], [true]]).language) :=
  ⟨isRightLinear_words _, fun h ↦ not_lexIsomorphic_words (h.1 trivial)⟩

/-- Isomorphism of the orders of two arbitrary context-free grammars is undecidable. -/
example : ¬TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦
    LexIsomorphic p.1.language p.2.language :=
  fun h ↦ not_tm2Decidable_lexIsomorphic_rightLinear ⟨_, h, fun _ _ _ ↦ Iff.rfl⟩

end ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinear
end CSLibExtTest.TheoryOfComputation
