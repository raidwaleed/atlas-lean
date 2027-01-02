/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.PCPBinary
import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsPrefixGrammar

set_option autoImplicit false

/-!
# Tests: being a prefix grammar is undecidable

`Cslib.Decidability.not_tm2Decidable_isPrefixGrammar` is applied to concrete decidable predicates of
encoded grammars, and two concrete grammars show both answers of the undecidable property.

* The grammar with the productions `0 → 1 0 1` (the terminal `1`, the nonterminal `0`, the terminal
  `1`) and `0 → 0` (the terminal `0`) generates only words of the form `1ⁿ01ⁿ`, so it is a prefix
  grammar.
* In a second grammar the start nonterminal generates only words in `{0}`, while a nonterminal that
  the start does not reach generates `0` and `01`. Its language is prefix-free, yet it is not a
  prefix grammar: the property concerns every nonterminal.
* A decidable predicate that is right on both grammars errs on a third one. So the first is not the
  only prefix grammar, and the second is not the only grammar that is not a prefix grammar.
* Having a word and a proper extension generated from one nonterminal is undecidable too.
-/

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsPrefixGrammar

open Cslib.Decidability Cslib.Language

/-! ### Two concrete grammars -/

/-- The grammar `0 → 1 0 1 | 0`, in which the inner `0` of the first production is the nonterminal
and that of the second production is the terminal. -/
private def nested : EncodedCFG Bool :=
  ⟨0, [(0, [.inr true, .inl 0, .inr true]), (0, [.inr false])]⟩

/-- The start nonterminal `0` generates only words in `{0}`; the unreachable nonterminal `1`
generates the words `0` and `01`. -/
private def hidden : EncodedCFG Bool :=
  ⟨0, [(0, [.inr false]), (1, [.inr false]), (1, [.inr false, .inr true])]⟩

private theorem languageFrom_le {g : EncodedCFG Bool} {V : ℕ → Language Bool}
    (hV : IsValuation g.toCFG V) (A : ℕ) : languageFrom g.toCFG A ≤ V A :=
  language_le_of_valuation (g := (⟨A, g.rules⟩ : EncodedCFG Bool).toCFG) hV

/-- The words `1ⁿ01ⁿ`. -/
private def nestedWords : Language Bool :=
  {w | ∃ n, w = List.replicate n true ++ false :: List.replicate n true}

private theorem isValuation_nested : IsValuation nested.toCFG fun _ ↦ nestedWords := by
  intro r hr w hw
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [nested, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_, rfl, _, ⟨_, ⟨n, rfl⟩, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    have h : List.replicate n true ++ [true] = true :: List.replicate n true := by
      rw [← List.replicate_succ', List.replicate_succ]
    exact ⟨n + 1, by simp [List.replicate_succ, h]⟩
  · obtain ⟨_, rfl, _, rfl, rfl⟩ := hw
    exact ⟨0, rfl⟩

/-- The first grammar is a prefix grammar. -/
private theorem isPrefixGrammar_nested : IsPrefixGrammar nested.toCFG := by
  refine fun A ↦ InformationTheory.IsPrefixFree.anti ?_ (languageFrom_le isValuation_nested A)
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨z, h⟩
  rw [List.append_assoc, List.cons_append] at h
  rw [(Post.eq_of_replicate_true_append h).1]

private theorem isValuation_hidden :
    IsValuation hidden.toCFG fun A ↦ if A = 0 then {[false]} else ⊤ := by
  intro r hr w hw
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [hidden, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨_, rfl, _, rfl, rfl⟩ := hw
    rfl
  · trivial
  · trivial

/-- The second grammar generates a prefix-free language. -/
private theorem isPrefixFree_language_hidden :
    InformationTheory.IsPrefixFree hidden.language := by
  intro x hx y hy _
  obtain rfl : x = [false] := languageFrom_le isValuation_hidden 0 hx
  obtain rfl : y = [false] := languageFrom_le isValuation_hidden 0 hy
  rfl

/-- The second grammar is not a prefix grammar. -/
private theorem not_isPrefixGrammar_hidden : ¬IsPrefixGrammar hidden.toCFG := by
  intro h
  have h₁ : [false] ∈ languageFrom hidden.toCFG 1 :=
    isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(1, [.inr false]),
      by simp [hidden], rfl⟩) ⟨[false], rfl, [], rfl, rfl⟩
  have h₂ : [false, true] ∈ languageFrom hidden.toCFG 1 :=
    isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(1, [.inr false, .inr true]),
      by simp [hidden], rfl⟩) ⟨[false], rfl, [true], ⟨[true], rfl, [], rfl, rfl⟩, rfl⟩
  simpa using h 1 _ h₁ _ h₂ ⟨[true], rfl⟩

/-- The converse of `Cslib.Language.IsPrefixGrammar.isPrefixFree_language` fails. -/
example : ∃ g : EncodedCFG Bool,
    InformationTheory.IsPrefixFree g.language ∧ ¬IsPrefixGrammar g.toCFG :=
  ⟨hidden, isPrefixFree_language_hidden, not_isPrefixGrammar_hidden⟩

/-! ### Decidable predicates err -/

/-- A decidable predicate errs on some grammar. -/
private theorem exists_error {q : EncodedCFG Bool → Prop} (hq : TM2Decidable q) :
    ∃ g, ¬(q g ↔ IsPrefixGrammar g.toCFG) := by
  by_contra! h
  obtain rfl : q = fun g ↦ IsPrefixGrammar g.toCFG := funext fun g ↦ propext (h g)
  exact not_tm2Decidable_isPrefixGrammar hq

private theorem tm2Decidable_eq (g₀ : EncodedCFG Bool) : TM2Decidable fun g ↦ g = g₀ := by
  obtain ⟨_, h⟩ := (Primrec.eq (α := EncodedCFG Bool)).comp Primrec.id (Primrec.const g₀)
  exact tm2Decidable_iff_computablePred.2 ⟨_, h.to_comp⟩

/-- The predicate that accepts only the first grammar is decidable and right on both concrete
grammars, so it errs on a third one, which is a prefix grammar. -/
example : ∃ g, g ≠ nested ∧ g ≠ hidden ∧ IsPrefixGrammar g.toCFG := by
  obtain ⟨g, hg⟩ := exists_error (tm2Decidable_eq nested)
  have hne : g ≠ nested := by
    rintro rfl
    exact hg (iff_of_true rfl isPrefixGrammar_nested)
  have h : IsPrefixGrammar g.toCFG := by simpa [hne] using hg
  refine ⟨g, hne, ?_, h⟩
  rintro rfl
  exact not_isPrefixGrammar_hidden h

/-- The predicate that rejects only the second grammar is decidable and right on both concrete
grammars, so it errs on a third one, which is not a prefix grammar. -/
example : ∃ g, g ≠ nested ∧ g ≠ hidden ∧ ¬IsPrefixGrammar g.toCFG := by
  obtain ⟨g, hg⟩ := exists_error (tm2Decidable_eq hidden).not
  have hne : g ≠ hidden := by
    rintro rfl
    exact hg (iff_of_false (fun h ↦ h rfl) not_isPrefixGrammar_hidden)
  have h : ¬IsPrefixGrammar g.toCFG := by simpa [hne] using hg
  refine ⟨g, ?_, hne, h⟩
  rintro rfl
  exact h isPrefixGrammar_nested

/-- Whether some nonterminal generates a word and a proper extension of it is undecidable. -/
example : ¬TM2Decidable fun g : EncodedCFG Bool ↦ ∃ A : ℕ, ∃ u ∈ languageFrom g.toCFG A,
    ∃ v ∈ languageFrom g.toCFG A, u <+: v ∧ u ≠ v := by
  intro h
  obtain ⟨g, hg⟩ := exists_error h.not
  refine hg ⟨fun h A u hu v hv huv ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    exact h ⟨A, u, hu, v, hv, huv, hne⟩
  · rintro ⟨A, u, hu, v, hv, huv, hne⟩
    exact hne (h A u hu v hv huv)

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsPrefixGrammar
