/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.Closure
import CSLibExt.Computability.Decidability.ContextFree
import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDensePrefixGrammar
import Mathlib.Order.Interval.Set.Infinite

/-!
# Tests: density is undecidable on prefix grammars

The theorem is applied to decidable predicates. The predicate that always fails gives a prefix
grammar with a dense language, and "the language is infinite" gives a prefix grammar whose language
is infinite and not dense. The prefix grammar with the productions `S → 0` and `S → 1` has two
words and is not dense; a decidable predicate cannot be correct on all other prefix grammars
either.
-/

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDensePrefixGrammar

open Cslib.Decidability Cslib.Language

/-- Every decidable predicate gives a wrong answer about density on some prefix grammar. -/
private theorem exists_wrong_answer {q : EncodedCFG Bool → Prop} (hq : TM2Decidable q) :
    ∃ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG ∧ ¬(q g ↔ IsLexDense g.language) := by
  by_contra hne
  refine not_tm2Decidable_isLexDense_prefixGrammar ⟨q, hq, fun g hg ↦ ?_⟩
  by_contra h
  exact hne ⟨g, hg, h⟩

private theorem infinite_of_isLexDense {L : Language Bool} (h : IsLexDense L) : L.Infinite := by
  obtain ⟨⟨a, b, hab⟩, _⟩ := h
  have key : ∀ {a b : {w // w ∈ L}}, a < b → L.Infinite := fun hlt ↦
    Set.infinite_coe_iff.mp (Set.infinite_univ_iff.mp
      ((Set.Ioo_infinite hlt).mono (Set.subset_univ _)))
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key hlt
  · exact key hlt

/-- Some prefix grammar generates a dense language. -/
example : ∃ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG ∧ IsLexDense g.language := by
  obtain ⟨g, hg, h⟩ := exists_wrong_answer (q := fun _ ↦ False)
    (tm2Decidable_iff_computablePred.mpr (Computable.const false).computablePred)
  exact ⟨g, hg, by simpa using h⟩

/-- Some prefix grammar generates an infinite language that is not dense. -/
example : ∃ g : EncodedCFG Bool,
    IsPrefixGrammar g.toCFG ∧ g.language.Infinite ∧ ¬IsLexDense g.language := by
  obtain ⟨g, hg, h⟩ := exists_wrong_answer EncodedCFG.tm2Decidable_language_infinite
  by_cases hd : IsLexDense g.language
  · exact absurd (iff_of_true (infinite_of_isLexDense hd) hd) h
  · exact ⟨g, hg, by_contra fun hi ↦ h (iff_of_false hi hd), hd⟩

/-- The conjunction of being a prefix grammar and generating a dense language is undecidable. -/
example : ¬TM2Decidable fun g : EncodedCFG Bool ↦
    IsPrefixGrammar g.toCFG ∧ IsLexDense g.language :=
  fun h ↦ not_tm2Decidable_isLexDense_prefixGrammar ⟨_, h, fun _ hg ↦ and_iff_right hg⟩

/-- The grammar with the productions `S → 0` and `S → 1`. -/
private def twoWords : EncodedCFG Bool := ⟨0, [(0, [Sum.inr false]), (0, [Sum.inr true])]⟩

/-- The words `0` and `1`, for every nonterminal. -/
private def letters : ℕ → Language Bool := fun _ ↦ {w | w = [false] ∨ w = [true]}

private theorem mem_languageFrom_twoWords {A : ℕ} {w : List Bool}
    (hw : w ∈ languageFrom twoWords.toCFG A) : w = [false] ∨ w = [true] := by
  have hV : IsValuation twoWords.toCFG letters := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.mp hr
    simp only [twoWords, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · change evalForm letters ([false].map Symbol.terminal) ≤ _
      rw [evalForm_map_terminal]
      exact fun w hw ↦ Or.inl hw
    · change evalForm letters ([true].map Symbol.terminal) ≤ _
      rw [evalForm_map_terminal]
      exact fun w hw ↦ Or.inr hw
  have h := evalForm_le_of_derives hV (mem_languageFrom.mp hw)
  rw [evalForm_map_terminal] at h
  have hmem := h rfl
  simp only [evalForm_cons, evalSymbol_nonterminal, evalForm_nil, mul_one] at hmem
  exact hmem

private theorem mem_language_twoWords (b : Bool) : [b] ∈ twoWords.language := by
  refine isValuation_languageFrom (g := twoWords.toCFG) (EncodedCFG.decodeRule (0, [Sum.inr b]))
    (EncodedCFG.mem_toCFG_rules.mpr ⟨_, by cases b <;> simp [twoWords], rfl⟩) ?_
  simp only [EncodedCFG.decodeRule, EncodedCFG.decodeSymbol, List.map_cons, List.map_nil,
    evalForm_cons, evalForm_nil, evalSymbol_terminal, mul_one]
  exact rfl

private theorem isPrefixGrammar_twoWords : IsPrefixGrammar twoWords.toCFG := by
  intro A u hu v hv h
  rcases mem_languageFrom_twoWords hu with rfl | rfl <;>
    rcases mem_languageFrom_twoWords hv with rfl | rfl <;> simp_all

private theorem not_isLexDense_twoWords : ¬IsLexDense twoWords.language := by
  rintro ⟨-, hdense⟩
  obtain ⟨⟨w, hw⟩, h₁, h₂⟩ := hdense.dense ⟨_, mem_language_twoWords false⟩
    ⟨_, mem_language_twoWords true⟩ (Subtype.mk_lt_mk.mpr (by decide))
  rcases mem_languageFrom_twoWords hw with rfl | rfl
  · exact lt_irrefl _ h₁
  · exact lt_irrefl _ h₂

/-- Leaving out the prefix grammar `S → 0`, `S → 1` does not make the problem decidable. -/
example : ¬∃ q : EncodedCFG Bool → Prop, TM2Decidable q ∧
    ∀ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG → g ≠ twoWords →
      (q g ↔ IsLexDense g.language) := by
  rintro ⟨q, hq, h⟩
  have hne : TM2Decidable fun g : EncodedCFG Bool ↦ g ≠ twoWords :=
    tm2Decidable_iff_computablePred.mpr
      (Primrec.eq.comp Primrec.id (Primrec.const twoWords)).computablePred.not
  obtain ⟨g, hg, hwrong⟩ := exists_wrong_answer (hne.and hq)
  by_cases hgt : g = twoWords
  · subst hgt
    exact hwrong (iff_of_false (fun h ↦ h.1 rfl) not_isLexDense_twoWords)
  · exact hwrong ((and_iff_right hgt).trans (h g hg hgt))

/-- Every correct answer on the prefix grammar `S → 0`, `S → 1` is negative. -/
example {q : EncodedCFG Bool → Prop}
    (h : ∀ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG → (q g ↔ IsLexDense g.language)) :
    ¬q twoWords :=
  fun hq ↦ not_isLexDense_twoWords ((h _ isPrefixGrammar_twoWords).mp hq)

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDensePrefixGrammar
