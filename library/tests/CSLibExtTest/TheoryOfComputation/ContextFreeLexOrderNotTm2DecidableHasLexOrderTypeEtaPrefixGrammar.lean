/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.PCPBinary
import CSLibExt.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEtaPrefixGrammar

set_option autoImplicit false

/-!
# Tests: order type η of lexicographic orders on prefix grammars

`Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar` is applied to concrete
decidable predicates of grammars, and to weaker promises.

* Every decidable predicate errs on some prefix grammar.
* The grammar `eta` generates $\{00, 11\}^* 01$. It is a prefix grammar whose order has type $\eta$.
* The grammar `unary` generates $1^* 0$. It is a prefix grammar whose order does not have type
  $\eta$, since the word $0$ is the least one.
* The predicates "the grammar is `eta`" and "the grammar is not `unary`" are decidable and right on
  both grammars. So there is another prefix grammar whose order has type $\eta$, and another one
  whose order does not.
* Dropping the promise keeps the problem undecidable, and so does asking whether the order type is
  not $\eta$.
-/

namespace CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEtaPrefixGrammar

open Cslib.Decidability Cslib.Language

/-- A decidable predicate errs on some prefix grammar. -/
private theorem exists_error {q : EncodedCFG Bool → Prop} (hq : TM2Decidable q) :
    ∃ g, IsPrefixGrammar g.toCFG ∧ ¬(q g ↔ HasLexOrderTypeEta g.language) := by
  by_contra! h
  exact not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar ⟨q, hq, h⟩

/-! ### A prefix grammar whose order has type η -/

/-- The word of $\{00, 11\}^* 01$ that starts with the doubled letters of `r`. -/
private def word : List Bool → List Bool
  | [] => [false, true]
  | a :: r => a :: a :: word r

private theorem word_append_false_lt (r : List Bool) : word (r ++ [false]) < word r := by
  induction r with
  | nil => decide
  | cons a r ih => simpa [word, List.cons_lt_cons_iff] using ih

private theorem word_lt_append_true (r : List Bool) : word r < word (r ++ [true]) := by
  induction r with
  | nil => decide
  | cons a r ih => simpa [word, List.cons_lt_cons_iff] using ih

private theorem exists_word_between {r s : List Bool} (h : word r < word s) :
    ∃ t, word r < word t ∧ word t < word s := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => exact absurd h (lt_irrefl _)
    | cons c s =>
      cases c with
      | false => exact absurd h (by simp [word, List.cons_lt_cons_iff])
      | true => exact ⟨true :: (s ++ [false]), by simp [word, List.cons_lt_cons_iff],
          by simpa [word, List.cons_lt_cons_iff] using word_append_false_lt s⟩
  | cons a r ih =>
    cases s with
    | nil =>
      cases a with
      | true => exact absurd h (by simp [word, List.cons_lt_cons_iff])
      | false => exact ⟨false :: (r ++ [true]),
          by simpa [word, List.cons_lt_cons_iff] using word_lt_append_true r,
          by simp [word, List.cons_lt_cons_iff]⟩
    | cons c s =>
      by_cases hac : a = c
      · subst hac
        obtain ⟨t, h₁, h₂⟩ := ih (s := s) (by simpa [word, List.cons_lt_cons_iff] using h)
        exact ⟨a :: t, by simpa [word, List.cons_lt_cons_iff] using h₁,
          by simpa [word, List.cons_lt_cons_iff] using h₂⟩
      · refine ⟨[], ?_⟩
        cases a <;> cases c <;> simp_all [word, List.cons_lt_cons_iff]

private theorem word_eq_of_prefix {r s : List Bool} (h : word r <+: word s) : r = s := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons c s => cases c <;> simp [word] at h
  | cons a r ih =>
    cases s with
    | nil => cases a <;> simp [word] at h
    | cons c s =>
      simp only [word, List.cons_prefix_cons] at h
      rw [h.1, ih h.2.2]

/-- The grammar with the productions `S → 0 0 S`, `S → 1 1 S` and `S → 0 1`, where `S` is the
nonterminal `0`. -/
private def eta : EncodedCFG Bool :=
  ⟨0, [(0, [.inr false, .inr false, .inl 0]), (0, [.inr true, .inr true, .inl 0]),
    (0, [.inr false, .inr true])]⟩

private theorem isValuation_eta : IsValuation eta.toCFG fun _ ↦ {w | ∃ r, w = word r} := by
  intro r hr w hw
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [eta, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨false :: r, by simp [word]⟩
  · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨true :: r, by simp [word]⟩
  · obtain ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hw
    exact ⟨[], rfl⟩

private theorem languageFrom_le {g : EncodedCFG Bool} {L : Language Bool}
    (h : IsValuation g.toCFG fun _ ↦ L) (A : ℕ) : languageFrom g.toCFG A ≤ L := by
  intro w hw
  have h := evalForm_le_of_derives h hw
  rw [evalForm_map_terminal, evalForm_cons, evalForm_nil, mul_one] at h
  exact h rfl

private theorem isPrefixGrammar_eta : IsPrefixGrammar eta.toCFG := by
  refine fun A ↦ InformationTheory.IsPrefixFree.anti (S := {w | ∃ r, w = word r}) ?_
    (languageFrom_le isValuation_eta A)
  rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ h
  rw [word_eq_of_prefix h]

private theorem word_mem_eta (r : List Bool) : word r ∈ eta.language := by
  induction r with
  | nil =>
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr false, .inr true]),
      by simp [eta], rfl⟩) ⟨[false], rfl, [true], ⟨[true], rfl, [], rfl, rfl⟩, rfl⟩
  | cons a r ih =>
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr a, .inr a, .inl 0]),
      by cases a <;> simp [eta], rfl⟩)
        ⟨[a], rfl, _, ⟨[a], rfl, _, ⟨_, ih, [], rfl, rfl⟩, rfl⟩, by simp [word]⟩

private theorem hasLexOrderTypeEta_eta : HasLexOrderTypeEta eta.language := by
  have hmem : ∀ w : {w // w ∈ eta.language}, ∃ r, w = ⟨word r, word_mem_eta r⟩ := by
    rintro ⟨w, hw⟩
    obtain ⟨r, rfl⟩ := languageFrom_le isValuation_eta 0 hw
    exact ⟨r, rfl⟩
  refine hasLexOrderTypeEta_iff.2 ⟨⟨⟨_, word_mem_eta []⟩⟩, inferInstance, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨r, rfl⟩ := hmem a
    obtain ⟨s, rfl⟩ := hmem b
    obtain ⟨t, h₁, h₂⟩ := exists_word_between hab
    exact ⟨⟨_, word_mem_eta t⟩, h₁, h₂⟩
  · intro a
    obtain ⟨r, rfl⟩ := hmem a
    exact ⟨⟨_, word_mem_eta (r ++ [false])⟩, word_append_false_lt r⟩
  · intro a
    obtain ⟨r, rfl⟩ := hmem a
    exact ⟨⟨_, word_mem_eta (r ++ [true])⟩, word_lt_append_true r⟩

/-! ### A prefix grammar whose order does not have type η -/

/-- The words of $1^* 0$. -/
private def unaryWords : Language Bool := {w | ∃ n, w = List.replicate n true ++ [false]}

/-- The grammar with the productions `S → 1 S` and `S → 0`, where `S` is the nonterminal `0`. -/
private def unary : EncodedCFG Bool := ⟨0, [(0, [.inr true, .inl 0]), (0, [.inr false])]⟩

private theorem isValuation_unary : IsValuation unary.toCFG fun _ ↦ unaryWords := by
  intro r hr w hw
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [unary, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · obtain ⟨_, rfl, _, ⟨_, ⟨n, rfl⟩, _, rfl, rfl⟩, rfl⟩ := hw
    exact ⟨n + 1, by simp [List.replicate_succ]⟩
  · obtain ⟨_, rfl, _, rfl, rfl⟩ := hw
    exact ⟨0, rfl⟩

private theorem isPrefixGrammar_unary : IsPrefixGrammar unary.toCFG := by
  refine fun A ↦ InformationTheory.IsPrefixFree.anti (S := unaryWords) ?_
    (languageFrom_le isValuation_unary A)
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨z, h⟩
  rw [List.append_assoc] at h
  rw [(Post.eq_of_replicate_true_append h).1]

private theorem unary_mem (n : ℕ) : List.replicate n true ++ [false] ∈ unary.language := by
  induction n with
  | zero =>
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr false]),
      by simp [unary], rfl⟩) ⟨[false], rfl, [], rfl, rfl⟩
  | succ n ih =>
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨(0, [.inr true, .inl 0]),
      by simp [unary], rfl⟩) ⟨[true], rfl, _, ⟨_, ih, [], rfl, rfl⟩, by simp [List.replicate_succ]⟩

/-- The language of `unary` is infinite, so its order fails to have type η not for lack of words. -/
example : (unary.language : Set (List Bool)).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n ↦ List.replicate n true ++ [false])
    (fun m n h ↦ by simpa using congrArg List.length h) unary_mem

/-- The word `0` is the least word of `unary`. -/
private theorem not_hasLexOrderTypeEta_unary : ¬HasLexOrderTypeEta unary.language := by
  intro h
  obtain ⟨-, -, -, hmin, -⟩ := hasLexOrderTypeEta_iff.1 h
  obtain ⟨⟨w, hw⟩, hlt⟩ := hmin ⟨_, unary_mem 0⟩
  obtain ⟨n, rfl⟩ := languageFrom_le isValuation_unary 0 hw
  have hlt : List.replicate n true ++ [false] < [false] := hlt
  cases n with
  | zero => exact lt_irrefl _ hlt
  | succ n => exact absurd hlt (by simp [List.replicate_succ, List.cons_lt_cons_iff])

/-! ### The theorem on concrete predicates -/

private theorem tm2Decidable_eq (g₀ : EncodedCFG Bool) :
    TM2Decidable fun g : EncodedCFG Bool ↦ g = g₀ := by
  obtain ⟨_, h⟩ := (Primrec.eq (α := EncodedCFG Bool)).comp Primrec.id (Primrec.const g₀)
  exact tm2Decidable_iff_computablePred.2 ⟨_, h.to_comp⟩

/-- `eta` is not the only prefix grammar whose order has type η: the predicate that singles it out
is decidable and right on `eta`, so it errs elsewhere. -/
example : ∃ g, IsPrefixGrammar g.toCFG ∧ g ≠ eta ∧ HasLexOrderTypeEta g.language := by
  obtain ⟨g, h, hne⟩ := exists_error (tm2Decidable_eq eta)
  by_cases hg : g = eta
  · subst hg
    exact absurd (iff_of_true rfl hasLexOrderTypeEta_eta) hne
  · exact ⟨g, h, hg, by simpa [hg] using hne⟩

/-- `unary` is not the only prefix grammar whose order does not have type η: the predicate that
excludes only `unary` is decidable and right on `unary`, so it errs elsewhere. -/
example : ∃ g, IsPrefixGrammar g.toCFG ∧ g ≠ unary ∧ ¬HasLexOrderTypeEta g.language := by
  obtain ⟨g, h, hne⟩ := exists_error (tm2Decidable_eq unary).not
  by_cases hg : g = unary
  · subst hg
    exact absurd (iff_of_false (fun h ↦ h rfl) not_hasLexOrderTypeEta_unary) hne
  · exact ⟨g, h, hg, by simpa [hg] using hne⟩

/-- A predicate that is right on all prefix grammars accepts `eta`, rejects `unary` and is not
decidable. -/
example {q : EncodedCFG Bool → Prop}
    (h : ∀ g, IsPrefixGrammar g.toCFG → (q g ↔ HasLexOrderTypeEta g.language)) :
    q eta ∧ ¬q unary ∧ ¬TM2Decidable q :=
  ⟨(h _ isPrefixGrammar_eta).2 hasLexOrderTypeEta_eta,
    fun hq ↦ not_hasLexOrderTypeEta_unary ((h _ isPrefixGrammar_unary).1 hq),
    fun hq ↦ not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar ⟨q, hq, h⟩⟩

/-! ### Weaker promises and the complement -/

/-- Without a promise, the problem stays undecidable. -/
example : ¬TM2Decidable fun g : EncodedCFG Bool ↦ HasLexOrderTypeEta g.language :=
  fun hq ↦ not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar ⟨_, hq, fun _ _ ↦ Iff.rfl⟩

/-- When only the start nonterminal has to generate a prefix-free language, the problem stays
undecidable. -/
example : ¬∃ q : EncodedCFG Bool → Prop, TM2Decidable q ∧ ∀ g : EncodedCFG Bool,
    InformationTheory.IsPrefixFree g.language → (q g ↔ HasLexOrderTypeEta g.language) :=
  fun ⟨q, hq, h⟩ ↦ not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar
    ⟨q, hq, fun g hg ↦ h g hg.isPrefixFree_language⟩

/-- Whether the order type is not η is undecidable on prefix grammars. -/
example : ¬∃ q : EncodedCFG Bool → Prop, TM2Decidable q ∧
    ∀ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG → (q g ↔ ¬HasLexOrderTypeEta g.language) :=
  fun ⟨_, hq, h⟩ ↦ not_tm2Decidable_hasLexOrderTypeEta_prefixGrammar
    ⟨_, hq.not, fun g hg ↦ by rw [h g hg, not_not]⟩

end CSLibExtTest.TheoryOfComputation.ContextFreeLexOrderNotTm2DecidableHasLexOrderTypeEtaPrefixGrammar
