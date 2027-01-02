/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.PCPBinary
import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinearPrefixGrammar

set_option autoImplicit false

/-!
# Tests: isomorphism with a right-linear grammar's lexicographic order on prefix grammars

`Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar` is applied to
concrete decidable predicates of pairs of grammars, and to weaker promises.

* Every decidable predicate errs on some pair that satisfies the promise.
* The constant predicates give both answers: some promised pair has isomorphic orders and some
  promised pair has nonisomorphic orders.
* The predicate "both grammars are equal" is decidable and sound, so it misses some promised pair of
  different grammars with isomorphic orders.
* The grammar `0 → 10 | 0` (with `0` also its nonterminal) and the grammar `0 → 0` form a promised
  pair with nonisomorphic orders. The predicate "the pair is not this one" is decidable and right on
  this pair, so it errs on another promised pair, whose orders are also nonisomorphic.
* Dropping "prefix" from the promise, or the promise altogether, keeps the problem undecidable, and
  so does asking for nonisomorphism.
-/

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinearPrefixGrammar

open Cslib.Decidability Cslib.Language

/-- The promise of the theorem: `g` is a prefix grammar and `g'` a right-linear prefix grammar. -/
private def Promise (g g' : EncodedCFG Bool) : Prop :=
  IsPrefixGrammar g.toCFG ∧ IsRightLinear g'.toCFG ∧ IsPrefixGrammar g'.toCFG

/-- A decidable predicate errs on some promised pair. -/
private theorem exists_error {q : EncodedCFG Bool × EncodedCFG Bool → Prop} (hq : TM2Decidable q) :
    ∃ g g', Promise g g' ∧ ¬(q (g, g') ↔ LexIsomorphic g.language g'.language) := by
  by_contra! h
  exact not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar
    ⟨q, hq, fun g g' h₁ h₂ h₃ ↦ h g g' ⟨h₁, h₂, h₃⟩⟩

private theorem tm2Decidable_const (p : Prop) :
    TM2Decidable fun _ : EncodedCFG Bool × EncodedCFG Bool ↦ p := by
  classical
  exact tm2Decidable_iff_computablePred.2
    (ComputablePred.computable_iff.2 ⟨fun _ ↦ decide p, Computable.const _, by simp⟩)

/-- Some promised pair has nonisomorphic orders. -/
example : ∃ g g', Promise g g' ∧ ¬LexIsomorphic g.language g'.language := by
  simpa using exists_error (tm2Decidable_const True)

/-- Some promised pair has isomorphic orders. -/
example : ∃ g g', Promise g g' ∧ LexIsomorphic g.language g'.language := by
  simpa using exists_error (tm2Decidable_const False)

private theorem tm2Decidable_eq :
    TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦ p.1 = p.2 := by
  obtain ⟨_, h⟩ := (Primrec.eq (α := EncodedCFG Bool)).comp Primrec.fst Primrec.snd
  exact tm2Decidable_iff_computablePred.2 ⟨_, h.to_comp⟩

/-- Equality of grammars is decidable and implies isomorphism, so some promised pair of different
grammars has isomorphic orders. -/
example : ∃ g g', Promise g g' ∧ g ≠ g' ∧ LexIsomorphic g.language g'.language := by
  obtain ⟨g, g', h, hne⟩ := exists_error tm2Decidable_eq
  refine ⟨g, g', h, ?_⟩
  by_cases hg : g = g'
  · subst hg
    exact absurd (iff_of_true rfl (LexIsomorphic.refl _)) hne
  · exact ⟨hg, by simpa [hg] using hne⟩

/-- Without "prefix" in the promise, the problem stays undecidable. -/
example : ¬∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
    ∀ g g' : EncodedCFG Bool, IsRightLinear g'.toCFG →
      (q (g, g') ↔ LexIsomorphic g.language g'.language) :=
  fun ⟨q, hq, h⟩ ↦ not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar
    ⟨q, hq, fun g g' _ h₂ _ ↦ h g g' h₂⟩

/-- Without a promise, the problem stays undecidable. -/
example : ¬TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦
    LexIsomorphic p.1.language p.2.language :=
  fun hq ↦ not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar
    ⟨_, hq, fun _ _ _ _ _ ↦ Iff.rfl⟩

/-- Nonisomorphism is undecidable on the same promise. -/
example : ¬∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
    ∀ g g' : EncodedCFG Bool, Promise g g' →
      (q (g, g') ↔ ¬LexIsomorphic g.language g'.language) :=
  fun ⟨_, hq, h⟩ ↦ not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar
    ⟨_, hq.not, fun g g' h₁ h₂ h₃ ↦ by rw [h g g' ⟨h₁, h₂, h₃⟩, not_not]⟩

/-! ### A concrete promised pair -/

/-- The grammar with the productions `0 → 1 0`, whose right-hand side is the terminal `1` and the
nonterminal `0`, and `0 → 0`, whose right-hand side is the terminal `0`. -/
private def unary : EncodedCFG Bool := ⟨0, [(0, [.inr true, .inl 0]), (0, [.inr false])]⟩

/-- The grammar with the production `0 → 0`, whose right-hand side is the terminal `0`. -/
private def single : EncodedCFG Bool := ⟨0, [(0, [.inr false])]⟩

private theorem languageFrom_le {g : EncodedCFG Bool} {V : ℕ → Language Bool}
    (hV : IsValuation g.toCFG V) (A : ℕ) : languageFrom g.toCFG A ≤ V A := by
  intro w hw
  have h := evalForm_le_of_derives hV hw
  rw [evalForm_map_terminal, evalForm_cons, evalForm_nil, mul_one] at h
  exact h rfl

/-- The words `1ⁿ0`. -/
private def unaryWords : Language Bool := {w | ∃ n, w = List.replicate n true ++ [false]}

private theorem isValuation_unary : IsValuation unary.toCFG fun _ ↦ unaryWords := by
  intro r hr w hw
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [unary, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_, rfl, _, ⟨_, ⟨n, rfl⟩, _, rfl, rfl⟩, rfl⟩ := hw
    exact ⟨n + 1, by simp [List.replicate_succ]⟩
  · obtain ⟨_, rfl, _, rfl, rfl⟩ := hw
    exact ⟨0, rfl⟩

private theorem isValuation_single : IsValuation single.toCFG fun _ ↦ {[false]} := by
  intro r hr w hw
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [single, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hw
  rfl

private theorem isPrefixFree_unaryWords : InformationTheory.IsPrefixFree unaryWords := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨z, h⟩
  rw [List.append_assoc] at h
  rw [(Post.eq_of_replicate_true_append h).1]

private theorem isPrefixFree_single :
    InformationTheory.IsPrefixFree ({[false]} : Language Bool) := by
  rintro _ rfl _ rfl -
  rfl

private theorem promise_unary_single : Promise unary single :=
  ⟨fun A ↦ isPrefixFree_unaryWords.anti (languageFrom_le isValuation_unary A),
    by unfold IsRightLinear; decide,
    fun A ↦ isPrefixFree_single.anti (languageFrom_le isValuation_single A)⟩

private theorem mem_language_unary : [false] ∈ unary.language ∧ [true, false] ∈ unary.language := by
  have h₀ : [false] ∈ languageFrom unary.toCFG 0 :=
    isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr false]),
      by simp [unary], rfl⟩) ⟨[false], rfl, [], rfl, rfl⟩
  exact ⟨h₀, isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2
    ⟨(0, [.inr true, .inl 0]), by simp [unary], rfl⟩)
      ⟨[true], rfl, [false], ⟨[false], h₀, [], rfl, rfl⟩, rfl⟩⟩

/-- The first grammar generates at least two distinct words, the second at most one. -/
private theorem not_lexIsomorphic_unary_single :
    ¬LexIsomorphic unary.language single.language := by
  rintro ⟨e⟩
  have hs : ∀ w : {w // w ∈ single.language}, w.1 = [false] := fun w ↦
    languageFrom_le isValuation_single 0 w.2
  have h : (⟨[false], mem_language_unary.1⟩ : {w // w ∈ unary.language}) =
      ⟨[true, false], mem_language_unary.2⟩ :=
    e.injective (Subtype.ext ((hs _).trans (hs _).symm))
  simp at h

private theorem tm2Decidable_ne (p₀ : EncodedCFG Bool × EncodedCFG Bool) :
    TM2Decidable fun p : EncodedCFG Bool × EncodedCFG Bool ↦ p ≠ p₀ := by
  obtain ⟨_, h⟩ := (Primrec.eq (α := EncodedCFG Bool × EncodedCFG Bool)).comp Primrec.id
    (Primrec.const p₀)
  exact (tm2Decidable_iff_computablePred.2 ⟨_, h.to_comp⟩).not

/-- The pair `(unary, single)` is not the only promised pair with nonisomorphic orders: the
predicate that singles it out is decidable and right on it, so it errs elsewhere. -/
example : ∃ g g', Promise g g' ∧ (g, g') ≠ (unary, single) ∧
    ¬LexIsomorphic g.language g'.language := by
  obtain ⟨g, g', h, hne⟩ := exists_error (tm2Decidable_ne (unary, single))
  by_cases hg : (g, g') = (unary, single)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact absurd (iff_of_false (fun h ↦ h rfl) not_lexIsomorphic_unary_single) hne
  · exact ⟨g, g', h, hg, by simpa [hg] using hne⟩

/-- On the concrete promised pair, a predicate that is right on the whole promise is false. -/
example {q : EncodedCFG Bool × EncodedCFG Bool → Prop}
    (h : ∀ g g', Promise g g' → (q (g, g') ↔ LexIsomorphic g.language g'.language)) :
    ¬q (unary, single) ∧ ¬TM2Decidable q :=
  ⟨fun hq ↦ not_lexIsomorphic_unary_single ((h _ _ promise_unary_single).1 hq),
    fun hq ↦ not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar
      ⟨q, hq, fun g g' h₁ h₂ h₃ ↦ h g g' ⟨h₁, h₂, h₃⟩⟩⟩

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableLexIsomorphicRightLinearPrefixGrammar
