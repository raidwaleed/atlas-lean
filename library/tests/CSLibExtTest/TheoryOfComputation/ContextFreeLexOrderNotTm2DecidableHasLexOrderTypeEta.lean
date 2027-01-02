/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEta

/-!
# Tests: order type η of context-free lexicographic orders is undecidable

Three concrete encoded grammars over $\{0,1\}$ with infinite languages show the ways in which the
order type can be or fail to be $\eta$. The words ending with $1$ have order type $\eta$. With the
empty word added, the order is still dense but has a least element. With the words ending with $10$
added, the order is not dense. The theorem
`Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta` then shows that every machine-computed
function that answers correctly on the three grammars is wrong on a fourth one, that no machine
decides whether the language of a grammar is empty, has a least word, has a greatest word or has
two words with none of its words between them, and that no machine decides whether the
lexicographic order of a language is isomorphic to that of the words ending with $1$.
-/

set_option autoImplicit false

open Cslib.Language Cslib.Decidability Computability Encodable Turing

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEta

/-- The grammar $A \to 0A \mid 1A \mid 1$. -/
private def etaGrammar : EncodedCFG Bool :=
  ⟨0, [(0, [.inr false, .inl 0]), (0, [.inr true, .inl 0]), (0, [.inr true])]⟩

/-- The grammar $S \to \varepsilon \mid A$, $A \to 0A \mid 1A \mid 1$ with start nonterminal $S$. -/
private def leastGrammar : EncodedCFG Bool :=
  ⟨1, (1, []) :: (1, [.inl 0]) :: etaGrammar.rules⟩

/-- The grammar $A \to 0A \mid 1A \mid 1 \mid 10$. -/
private def gapGrammar : EncodedCFG Bool :=
  ⟨0, (0, [.inr true, .inr false]) :: etaGrammar.rules⟩

/-- The left-hand side of a production generates what its right-hand side generates. -/
private theorem mem_of_mem_rules {g : EncodedCFG Bool} {e : ℕ × List (ℕ ⊕ Bool)} (he : e ∈ g.rules)
    {w : List Bool}
    (hw : w ∈ evalForm (languageFrom g.toCFG) (e.2.map EncodedCFG.decodeSymbol)) :
    w ∈ languageFrom g.toCFG e.1 :=
  isValuation_languageFrom (g := g.toCFG) (EncodedCFG.decodeRule e)
    (EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw

/-- A grammar with the productions $A \to 0A \mid 1A \mid 1$ generates from $A$ every word that
ends with $1$. -/
private theorem concat_mem {g : EncodedCFG Bool} (hg : ∀ e ∈ etaGrammar.rules, e ∈ g.rules)
    (u : List Bool) : u ++ [true] ∈ languageFrom g.toCFG (0 : ℕ) := by
  induction u with
  | nil =>
    exact mem_of_mem_rules (e := (0, [.inr true])) (hg _ (by decide)) ⟨[true], rfl, [], rfl, rfl⟩
  | cons b u ih =>
    refine mem_of_mem_rules (e := (0, [.inr b, .inl 0])) (hg _ (by cases b <;> decide)) ?_
    exact ⟨[b], rfl, u ++ [true], ⟨u ++ [true], ih, [], rfl, List.append_nil _⟩, rfl⟩

/-- The words ending with $1$ for the nonterminal $0$ and these words together with $\varepsilon$
for the other nonterminals satisfy the productions of the first two grammars. -/
private theorem isValuation_leastGrammar : IsValuation leastGrammar.toCFG
    (fun n : ℕ ↦ {w | (n ≠ 0 ∧ w = []) ∨ ∃ u, w = u ++ [true]}) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [leastGrammar, etaGrammar, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · rintro _ rfl
    exact Or.inl ⟨by decide, rfl⟩
  · rintro _ ⟨_, ⟨h, -⟩ | ⟨u, rfl⟩, _, rfl, rfl⟩
    · exact absurd rfl h
    · exact Or.inr ⟨u, by simp⟩
  · rintro _ ⟨_, rfl, _, ⟨_, ⟨h, -⟩ | ⟨u, rfl⟩, _, rfl, rfl⟩, rfl⟩
    · exact absurd rfl h
    · exact Or.inr ⟨false :: u, by simp⟩
  · rintro _ ⟨_, rfl, _, ⟨_, ⟨h, -⟩ | ⟨u, rfl⟩, _, rfl, rfl⟩, rfl⟩
    · exact absurd rfl h
    · exact Or.inr ⟨true :: u, by simp⟩
  · rintro _ ⟨_, rfl, _, rfl, rfl⟩
    exact Or.inr ⟨[], rfl⟩

/-- The first grammar generates the words that end with $1$. -/
private theorem mem_etaGrammar {w : List Bool} :
    w ∈ etaGrammar.language ↔ ∃ u, w = u ++ [true] := by
  constructor
  · intro hw
    refine (language_le_of_valuation (g := etaGrammar.toCFG)
      (V := fun n : ℕ ↦ {w | (n ≠ 0 ∧ w = []) ∨ ∃ u, w = u ++ [true]}) (fun r hr ↦ ?_)
      hw).resolve_left fun h ↦ h.1 rfl
    obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
    exact isValuation_leastGrammar _ (EncodedCFG.mem_toCFG_rules.2
      ⟨e, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he), rfl⟩)
  · rintro ⟨u, rfl⟩
    exact concat_mem (fun _ he ↦ he) u

/-- The second grammar generates the empty word and the words that end with $1$. -/
private theorem mem_leastGrammar {w : List Bool} :
    w ∈ leastGrammar.language ↔ w = [] ∨ ∃ u, w = u ++ [true] := by
  constructor
  · intro hw
    exact (language_le_of_valuation isValuation_leastGrammar hw).imp_left And.right
  · rintro (rfl | ⟨u, rfl⟩)
    · exact mem_of_mem_rules (g := leastGrammar) (e := (1, [])) (by decide) rfl
    · exact mem_of_mem_rules (g := leastGrammar) (e := (1, [.inl 0])) (by decide)
        ⟨_, concat_mem (fun _ he ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) u, [], rfl,
          List.append_nil _⟩

/-- $0^{|z|+1}1$ is less than $z1$. -/
private theorem replicate_lt (z : List Bool) :
    List.replicate (z.length + 1) false ++ [true] < z ++ [true] := by
  induction z with
  | nil => decide
  | cons b z ih =>
    cases b with
    | true => exact List.cons_lt_cons_of_lt (by decide)
    | false => exact List.cons_lt_cons_self.2 ih

/-- Between any word and a greater word that ends with $1$ lies a word that ends with $1$. -/
private theorem exists_between_concat {u v : List Bool} (h : u < v ++ [true]) :
    ∃ w, u < w ++ [true] ∧ w ++ [true] < v ++ [true] := by
  rcases lex_lt_iff.1 h with ⟨z, hz, hv⟩ | ⟨x, y, z, a, b, hab, rfl, hv⟩
  · obtain ⟨z, c, rfl⟩ := List.eq_nil_or_concat z |>.resolve_left hz
    rw [List.concat_eq_append, ← List.append_assoc] at hv
    obtain ⟨rfl, hc⟩ := List.append_inj' hv rfl
    refine ⟨u ++ List.replicate (z.length + 1) false, ?_, ?_⟩
    · exact lex_lt_iff.2 (Or.inl ⟨List.replicate (z.length + 1) false ++ [true], by simp, by simp⟩)
    · rw [List.append_assoc, List.append_assoc]
      exact List.append_left_lt (replicate_lt z)
  · refine ⟨x ++ a :: y, lex_lt_iff.2 (Or.inl ⟨[true], by simp, rfl⟩), ?_⟩
    exact lex_lt_iff.2 (Or.inr ⟨x, y ++ [true], z, a, b, hab, by simp, hv⟩)

/-- The words that end with $1$ have order type $\eta$. -/
private theorem hasLexOrderTypeEta_etaGrammar : HasLexOrderTypeEta etaGrammar.language := by
  refine hasLexOrderTypeEta_iff.2
    ⟨⟨[true], mem_etaGrammar.2 ⟨[], rfl⟩⟩, inferInstance, ?_, ?_, ?_⟩
  · rintro u ⟨v, hv⟩ huv
    obtain ⟨v, rfl⟩ := mem_etaGrammar.1 hv
    obtain ⟨w, h₁, h₂⟩ := exists_between_concat huv
    exact ⟨⟨_, mem_etaGrammar.2 ⟨w, rfl⟩⟩, h₁, h₂⟩
  · rintro ⟨v, hv⟩
    obtain ⟨v, rfl⟩ := mem_etaGrammar.1 hv
    exact ⟨⟨_, mem_etaGrammar.2 ⟨_, rfl⟩⟩, replicate_lt v⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v ++ [true], mem_etaGrammar.2 ⟨v, rfl⟩⟩,
      lex_lt_iff.2 (Or.inl ⟨[true], by simp, rfl⟩)⟩

/-- With the empty word added, the order is dense but its type is not $\eta$: the empty word is the
least element. -/
private theorem leastGrammar_isLexDense_and_not_hasLexOrderTypeEta :
    IsLexDense leastGrammar.language ∧ ¬HasLexOrderTypeEta leastGrammar.language := by
  refine ⟨⟨⟨⟨[], mem_leastGrammar.2 (Or.inl rfl)⟩, ⟨[true], mem_leastGrammar.2 (Or.inr ⟨[], rfl⟩)⟩,
    fun h ↦ by simpa using congrArg Subtype.val h⟩, ⟨?_⟩⟩, fun h ↦ ?_⟩
  · rintro u ⟨v, hv⟩ huv
    rcases mem_leastGrammar.1 hv with rfl | ⟨v, rfl⟩
    · exact absurd huv (List.not_lt_nil _)
    · obtain ⟨w, h₁, h₂⟩ := exists_between_concat huv
      exact ⟨⟨_, mem_leastGrammar.2 (Or.inr ⟨w, rfl⟩)⟩, h₁, h₂⟩
  · obtain ⟨-, -, -, hmin, -⟩ := hasLexOrderTypeEta_iff.1 h
    obtain ⟨w, hw⟩ := hmin ⟨[], mem_leastGrammar.2 (Or.inl rfl)⟩
    exact List.not_lt_nil _ hw

/-- With $A \to 10$ added, the order type is not $\eta$: no word lies between $1$ and $10$. -/
private theorem not_hasLexOrderTypeEta_gapGrammar : ¬HasLexOrderTypeEta gapGrammar.language := by
  intro h
  have h₁ : [true] ∈ gapGrammar.language :=
    concat_mem (g := gapGrammar) (fun _ he ↦ List.mem_cons_of_mem _ he) []
  have h₂ : [true, false] ∈ gapGrammar.language :=
    mem_of_mem_rules (g := gapGrammar) (e := (0, [.inr true, .inr false])) (by decide)
      ⟨[true], rfl, [false], ⟨[false], rfl, [], rfl, rfl⟩, rfl⟩
  obtain ⟨⟨w, _⟩, hw₁, hw₂⟩ := h.isLexDense.2.dense ⟨_, h₁⟩ ⟨_, h₂⟩
    (by decide : [true] < [true, false])
  rw [Subtype.mk_lt_mk] at hw₁ hw₂
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · simp at hw₁
  · revert hw₁
    cases a <;> decide
  · revert hw₁ hw₂
    cases a <;> cases b <;> simp [List.cons_lt_cons_iff]

/-- A machine-computed function that answers correctly on the three grammars above is wrong on a
fourth grammar. -/
example (f : ℕ → ℕ) (hf : Nonempty (TM2Computable encodeNat encodeNat f))
    (heta : f (encode etaGrammar) = 1) (hleast : f (encode leastGrammar) ≠ 1)
    (hgap : f (encode gapGrammar) ≠ 1) :
    ∃ g : EncodedCFG Bool, g ≠ etaGrammar ∧ g ≠ leastGrammar ∧ g ≠ gapGrammar ∧
      ¬(f (encode g) = 1 ↔ HasLexOrderTypeEta g.language) := by
  by_contra! h
  refine not_tm2Decidable_hasLexOrderTypeEta ⟨f, hf, fun g ↦ ?_⟩
  by_cases h₁ : g = etaGrammar
  · subst h₁
    exact iff_of_true heta hasLexOrderTypeEta_etaGrammar
  by_cases h₂ : g = leastGrammar
  · subst h₂
    exact iff_of_false hleast leastGrammar_isLexDense_and_not_hasLexOrderTypeEta.2
  by_cases h₃ : g = gapGrammar
  · subst h₃
    exact iff_of_false hgap not_hasLexOrderTypeEta_gapGrammar
  exact h g h₁ h₂ h₃

/-- No machine decides whether $L(G)$ is empty, has a least word, has a greatest word or has two
words $u <_\ell v$ with no word of $L(G)$ between them. -/
example : ¬TM2Decidable fun g : EncodedCFG Bool ↦
    (∀ w, w ∉ g.language) ∨ (∃ u ∈ g.language, ∀ w ∈ g.language, ¬w < u) ∨
      (∃ u ∈ g.language, ∀ w ∈ g.language, ¬u < w) ∨
      ∃ u ∈ g.language, ∃ v ∈ g.language, u < v ∧ ∀ w ∈ g.language, u < w → ¬w < v := by
  intro h
  refine not_tm2Decidable_hasLexOrderTypeEta ?_
  convert h.not using 2 with g
  rw [hasLexOrderTypeEta_iff]
  push Not
  constructor
  · rintro ⟨⟨w, hw⟩, -, hd, hmin, hmax⟩
    refine ⟨⟨w, hw⟩, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu v hv huv ↦ ?_⟩
    · obtain ⟨⟨v, hv⟩, h⟩ := hmin ⟨u, hu⟩
      exact ⟨v, hv, h⟩
    · obtain ⟨⟨v, hv⟩, h⟩ := hmax ⟨u, hu⟩
      exact ⟨v, hv, h⟩
    · obtain ⟨⟨w, hw⟩, h₁, h₂⟩ := hd ⟨u, hu⟩ ⟨v, hv⟩ huv
      exact ⟨w, hw, h₁, h₂⟩
  · rintro ⟨⟨w, hw⟩, hmin, hmax, hd⟩
    refine ⟨⟨w, hw⟩, inferInstance, ?_, ?_, ?_⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      obtain ⟨w, hw, h₁, h₂⟩ := hd u hu v hv huv
      exact ⟨⟨w, hw⟩, h₁, h₂⟩
    · rintro ⟨u, hu⟩
      obtain ⟨v, hv, h⟩ := hmin u hu
      exact ⟨⟨v, hv⟩, h⟩
    · rintro ⟨u, hu⟩
      obtain ⟨v, hv, h⟩ := hmax u hu
      exact ⟨⟨v, hv⟩, h⟩

/-- No machine decides whether $(L(G), <_\ell)$ is isomorphic to the lexicographic order of the
words that end with $1$. -/
example : ¬TM2Decidable fun g : EncodedCFG Bool ↦
    LexIsomorphic g.language etaGrammar.language := by
  refine fun h ↦ not_tm2Decidable_hasLexOrderTypeEta ?_
  convert h using 2 with g
  exact ⟨fun hg ↦ hg.lexIsomorphic hasLexOrderTypeEta_etaGrammar,
    fun hg ↦ hg.hasLexOrderTypeEta_iff.2 hasLexOrderTypeEta_etaGrammar⟩

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEta
