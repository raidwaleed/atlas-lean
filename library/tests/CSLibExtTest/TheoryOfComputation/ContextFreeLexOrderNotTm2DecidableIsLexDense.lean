/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDense

/-!
# Tests: density of context-free lexicographic orders is undecidable

Two concrete encoded grammars over $\{0,1\}$ that differ by one production, both with infinite
languages, show that density depends on the grammar: the words ending with $1$ are densely ordered,
and adding the production $S \to 10$ puts $1$ and $10$ next to each other. The theorem
`Cslib.Decidability.not_tm2Decidable_isLexDense` then shows that every machine-computed function
that answers correctly on both grammars is wrong on a third one, and that no machine decides
whether the language of a grammar has at most one word or has two words with none of its words
between them.
-/

set_option autoImplicit false

open Cslib.Language Cslib.Decidability Computability Encodable Turing

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDense

/-- The grammar $S \to 0S \mid 1S \mid 1$. -/
private def denseGrammar : EncodedCFG Bool :=
  ⟨0, [(0, [.inr false, .inl 0]), (0, [.inr true, .inl 0]), (0, [.inr true])]⟩

/-- The grammar $S \to 0S \mid 1S \mid 1 \mid 10$. -/
private def gapGrammar : EncodedCFG Bool :=
  ⟨0, denseGrammar.rules ++ [(0, [.inr true, .inr false])]⟩

/-- A grammar with productions $S \to 0S$ and $S \to 1S$ generates $uv$ whenever it generates
$v$. -/
private theorem append_mem {g : EncodedCFG Bool}
    (h : ∀ b, (g.start, [.inr b, .inl g.start]) ∈ g.rules) {v : List Bool} (hv : v ∈ g.language)
    (u : List Bool) : u ++ v ∈ g.language := by
  induction u with
  | nil => exact hv
  | cons b u ih =>
    refine isValuation_languageFrom (g := g.toCFG)
      (EncodedCFG.decodeRule (g.start, [.inr b, .inl g.start]))
      (EncodedCFG.mem_toCFG_rules.2 ⟨_, h b, rfl⟩) (Language.mem_mul.2 ⟨[b], rfl, u ++ v, ?_, rfl⟩)
    exact Language.mem_mul.2 ⟨u ++ v, ih, [], rfl, List.append_nil _⟩

/-- A grammar with a production $S \to v$ for a word $v$ generates $v$. -/
private theorem mem_of_rule {g : EncodedCFG Bool} {v : List Bool}
    (h : (g.start, v.map .inr) ∈ g.rules) : v ∈ g.language := by
  refine isValuation_languageFrom (g := g.toCFG) (EncodedCFG.decodeRule (g.start, v.map .inr))
    (EncodedCFG.mem_toCFG_rules.2 ⟨_, h, rfl⟩) ?_
  have hd : (EncodedCFG.decodeRule (g.start, v.map .inr)).output = v.map Symbol.terminal := by
    simp [EncodedCFG.decodeRule, EncodedCFG.decodeSymbol]
  rw [hd, evalForm_map_terminal]
  rfl

/-- The grammar $S \to 0S \mid 1S \mid 1$ generates the words that end with $1$. -/
private theorem mem_denseGrammar {w : List Bool} :
    w ∈ denseGrammar.language ↔ ∃ u, w = u ++ [true] := by
  constructor
  · refine fun hw ↦ language_le_of_valuation (g := denseGrammar.toCFG)
      (V := fun _ ↦ {w | ∃ u, w = u ++ [true]}) ?_ hw
    intro r hr
    obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
    simp only [denseGrammar, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rintro _ ⟨_, rfl, _, ⟨_, ⟨u, rfl⟩, _, rfl, rfl⟩, rfl⟩
      exact ⟨false :: u, by simp⟩
    · rintro _ ⟨_, rfl, _, ⟨_, ⟨u, rfl⟩, _, rfl, rfl⟩, rfl⟩
      exact ⟨true :: u, by simp⟩
    · rintro _ ⟨_, rfl, _, rfl, rfl⟩
      exact ⟨[], rfl⟩
  · rintro ⟨u, rfl⟩
    exact append_mem (by decide) (mem_of_rule (by decide)) u

private theorem lt_append {u z : List Bool} (hz : z ≠ []) : u < u ++ z :=
  lex_lt_iff.2 (Or.inl ⟨z, hz, rfl⟩)

private theorem replicate_append_lt {z : List Bool} (s : List Bool) (hz : true ∈ z) :
    List.replicate z.length false ++ s < z := by
  induction z with
  | nil => simp at hz
  | cons b z ih =>
    cases b with
    | true => exact List.cons_lt_cons_of_lt (by decide)
    | false => exact List.cons_lt_cons_self.2 (ih (by simpa using hz))

/-- The words ending with $1$ are densely ordered. -/
private theorem isLexDense_denseGrammar : IsLexDense denseGrammar.language := by
  refine ⟨⟨⟨[true], mem_denseGrammar.2 ⟨[], rfl⟩⟩, ⟨[true, true], mem_denseGrammar.2 ⟨[true], rfl⟩⟩,
    fun h ↦ by simpa using congrArg Subtype.val h⟩, ⟨?_⟩⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
  rcases lex_lt_iff.1 (Subtype.mk_lt_mk.1 huv) with ⟨z, hz, rfl⟩ | ⟨x, y, z, a, b, hab, rfl, rfl⟩
  · have hz₁ : true ∈ z := by
      obtain ⟨t, ht⟩ := mem_denseGrammar.1 hv
      have := congrArg List.getLast? ht
      rw [List.getLast?_append_of_ne_nil _ hz, List.getLast?_concat] at this
      exact List.mem_of_getLast? this
    refine ⟨⟨u ++ (List.replicate z.length false ++ [true]),
      mem_denseGrammar.2 ⟨u ++ List.replicate z.length false, by simp⟩⟩, ?_, ?_⟩
    · exact Subtype.mk_lt_mk.2 (lt_append (by simp))
    · exact Subtype.mk_lt_mk.2 (List.append_left_lt (replicate_append_lt [true] hz₁))
  · refine ⟨⟨(x ++ a :: y) ++ [true], mem_denseGrammar.2 ⟨_, rfl⟩⟩, ?_, ?_⟩
    · exact Subtype.mk_lt_mk.2 (lt_append (by simp))
    · exact Subtype.mk_lt_mk.2
        (lex_lt_iff.2 (Or.inr ⟨x, y ++ [true], z, a, b, hab, by simp, rfl⟩))

/-- After adding $S \to 10$, the words $1 <_\ell 10$ have no word between them. -/
private theorem not_isLexDense_gapGrammar : ¬IsLexDense gapGrammar.language := by
  rintro ⟨-, h⟩
  obtain ⟨⟨w, _⟩, h₁, h₂⟩ := h.dense ⟨[true], mem_of_rule (by decide)⟩
    ⟨[true, false], mem_of_rule (by decide)⟩ (Subtype.mk_lt_mk.2 (by decide))
  rw [Subtype.mk_lt_mk] at h₁ h₂
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
  · simp at h₁
  · revert h₁
    cases a <;> decide
  · revert h₁ h₂
    cases a <;> cases b <;> simp [List.cons_lt_cons_iff]

/-- A machine-computed function that answers correctly on both grammars above, one with a dense
and one with a non-dense order, is wrong on a third grammar. -/
example (f : ℕ → ℕ) (hf : Nonempty (TM2Computable encodeNat encodeNat f))
    (hdense : f (encode denseGrammar) = 1) (hgap : f (encode gapGrammar) ≠ 1) :
    ∃ g : EncodedCFG Bool, g ≠ denseGrammar ∧ g ≠ gapGrammar ∧
      ¬(f (encode g) = 1 ↔ IsLexDense g.language) := by
  by_contra! h
  refine not_tm2Decidable_isLexDense ⟨f, hf, fun g ↦ ?_⟩
  by_cases h₁ : g = denseGrammar
  · subst h₁
    exact iff_of_true hdense isLexDense_denseGrammar
  · by_cases h₂ : g = gapGrammar
    · subst h₂
      exact iff_of_false hgap not_isLexDense_gapGrammar
    · exact h g h₁ h₂

/-- No machine decides whether $L(G)$ has at most one word or has two words $u <_\ell v$ with no
word of $L(G)$ between them. -/
example : ¬TM2Decidable fun g : EncodedCFG Bool ↦
    (∀ u ∈ g.language, ∀ v ∈ g.language, u = v) ∨
      ∃ u ∈ g.language, ∃ v ∈ g.language, u < v ∧ ∀ w ∈ g.language, u < w → ¬w < v := by
  intro h
  refine not_tm2Decidable_isLexDense ?_
  convert h.not using 2 with g
  constructor
  · rintro ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩, hd⟩ (h₁ | ⟨u, hu, v, hv, hlt, h₁⟩)
    · exact huv (Subtype.ext (h₁ u hu v hv))
    · obtain ⟨⟨w, hw⟩, hw₁, hw₂⟩ := hd.dense ⟨u, hu⟩ ⟨v, hv⟩ hlt
      exact h₁ w hw hw₁ hw₂
  · intro h₁
    push Not at h₁
    obtain ⟨⟨u, hu, v, hv, huv⟩, hd⟩ := h₁
    refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, fun h ↦ huv (congrArg Subtype.val h)⟩, ⟨?_⟩⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ hlt
    obtain ⟨w, hw, hw₁, hw₂⟩ := hd u hu v hv hlt
    exact ⟨⟨w, hw⟩, hw₁, hw₂⟩

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableIsLexDense
