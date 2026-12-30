/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Languages.ContextFree.Encoded
public import CSLibExt.Computability.Languages.ContextFree.PrefixGrammar
public import CSLibExt.Computability.Languages.LexOrder
import CSLibExt.Computability.Decidability.CFGFiniteAlphabet

set_option autoImplicit false

/-!
# Density of lexicographic orders of context-free languages is undecidable

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, and $<_\ell$
is their lexicographic order (`Cslib.Language.lex_lt_iff`). A context-free grammar over $\{0,1\}$
is given to a machine as an encoded grammar (`Cslib.Language.EncodedCFG Bool`), and "no algorithm
decides" is stated with `Cslib.Decidability.TM2Decidable`.

## Main results

* `Cslib.Decidability.not_tm2Decidable_isLexDense`: it is undecidable whether $(L(G), <_\ell)$ is
  dense, for a context-free grammar $G$ over $\{0,1\}$.

## Proof

The proof reduces from the undecidable question whether two context-free grammars $G_1$ and $G_2$
over $\{0,1\}$ generate a common word (`Cslib.Decidability.not_tm2Decidable_overlap_bool`). Let
$c(b_1 \cdots b_n) = 1b_1 \cdots 1b_n$. A grammar computed from $G_1$ and $G_2$ generates
$$L = 0\{0,1\}^*1 \cup 1c(L(G_1))0\{0,1\}^*1 \cup 1c(L(G_2))0\{0,1\}^*10.$$
The words $0$ and $1c(x)0$ form a prefix-free set, so words of $L$ that start with different ones
of them differ at a letter inside them.

* If $x$ is a common word of $L(G_1)$ and $L(G_2)$, then $1c(x)01 <_\ell 1c(x)010$ are words of $L$
  with no binary word between them, so $(L, <_\ell)$ is not dense.
* If there is no common word, then $(L, <_\ell)$ is dense. It has at least two words because of
  $0\{0,1\}^*1$. Let $pus <_\ell p'u's'$ be words of $L$, where $p, p'$ are among the words $0$ and
  $1c(x)0$, and $s, s' \in \{1, 10\}$. If $p \ne p'$, then $puss$ lies between them. If $p = p'$,
  then $s = s'$, and the set $\{0,1\}^*s$ is densely ordered: when $us$ is not a prefix of $u's$,
  the word $uss$ lies between $us$ and $u's$, and when $u's = usz$, the word $us0^{|z|}s$ does,
  since $z$ has a letter $1$.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorem 3.3 and the definitions of Section 2, in the numbering of that version.
-/

namespace Cslib.Decidability

open Cslib.Language

/-! ### The language of blocks -/

/-- The code $b \mapsto 1b$ of a letter. -/
private def letterCode (b : Bool) : List Bool := [true, b]

/-- The blocks attached to two languages $L_1$ and $L_2$: the pairs $(0, 1)$, $(1x0, 1)$ for
$x \in L_1$ and $(1x0, 10)$ for $x \in L_2$. A block $(p, s)$ stands for the set of words $pus$. -/
private inductive IsBlock (L₁ L₂ : Language Bool) : List Bool → List Bool → Prop
  | base : IsBlock L₁ L₂ [false] [true]
  | left {x : List Bool} : x ∈ L₁ → IsBlock L₁ L₂ (true :: (x ++ [false])) [true]
  | right {x : List Bool} : x ∈ L₂ → IsBlock L₁ L₂ (true :: (x ++ [false])) [true, false]

/-- The language of all words $pus$, where $(p, s)$ is a block attached to $L_1$ and $L_2$ and $u$
is any word: $0\{0,1\}^*1 \cup 1 L_1 0\{0,1\}^*1 \cup 1 L_2 0\{0,1\}^*10$. -/
private def blockLanguage (L₁ L₂ : Language Bool) : Language Bool :=
  {w | ∃ p s u, IsBlock L₁ L₂ p s ∧ w = p ++ (u ++ s)}

private theorem IsBlock.suffix_eq {L₁ L₂ : Language Bool} {p s : List Bool}
    (h : IsBlock L₁ L₂ p s) : s = [true] ∨ s = [true, false] := by
  cases h <;> simp

/-- The letters $1b$ and the end marker $0$ form a prefix code: a word that starts with the code of
$x$ followed by $0$ determines $x$. -/
private theorem eq_of_code_append {x y a b : List Bool}
    (h : x.flatMap letterCode ++ false :: a = y.flatMap letterCode ++ false :: b) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [letterCode]
  | cons c x ih =>
    cases y with
    | nil => simp [letterCode] at h
    | cons d y =>
      simp only [List.flatMap_cons, letterCode, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      rw [h.1, ih h.2]

/-- The three kinds of blocks, as equations. -/
private theorem IsBlock.cases {L₁ L₂ : Language Bool} {p s : List Bool} (h : IsBlock L₁ L₂ p s) :
    (p = [false] ∧ s = [true]) ∨ (∃ x ∈ L₁, p = true :: (x ++ [false]) ∧ s = [true]) ∨
      ∃ x ∈ L₂, p = true :: (x ++ [false]) ∧ s = [true, false] := by
  cases h with
  | base => exact Or.inl ⟨rfl, rfl⟩
  | left hx => exact Or.inr (Or.inl ⟨_, hx, rfl, rfl⟩)
  | right hx => exact Or.inr (Or.inr ⟨_, hx, rfl, rfl⟩)

/-- For disjoint $L_1$ and $L_2$, the first component of a block determines the second one. -/
private theorem IsBlock.suffix_unique {L₁ L₂ : Language Bool} (hd : ¬∃ x, x ∈ L₁ ∧ x ∈ L₂)
    {p s s' : List Bool} (h : IsBlock L₁ L₂ p s) (h' : IsBlock L₁ L₂ p s') : s = s' := by
  rcases h.cases with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ <;>
    rcases h'.cases with ⟨hp, rfl⟩ | ⟨y, hy, hp, rfl⟩ | ⟨y, hy, hp, rfl⟩ <;>
    simp only [List.cons.injEq, List.append_cancel_right_eq, true_and, Bool.false_eq_true,
      Bool.true_eq_false, false_and] at hp <;>
    first
    | rfl
    | (subst hp; exact absurd ⟨_, hx, hy⟩ hd)
    | (subst hp; exact absurd ⟨_, hy, hx⟩ hd)

/-- First components of blocks attached to languages of code words form a prefix-free set. -/
private theorem isPrefixFree_setOf_isBlock {L₁ L₂ : Language Bool}
    (h₁ : ∀ x ∈ L₁, ∃ y : List Bool, x = y.flatMap letterCode)
    (h₂ : ∀ x ∈ L₂, ∃ y : List Bool, x = y.flatMap letterCode) :
    InformationTheory.IsPrefixFree {p | ∃ s, IsBlock L₁ L₂ p s} := by
  have key : ∀ {p s}, IsBlock L₁ L₂ p s →
      p = [false] ∨ ∃ y : List Bool, p = true :: (y.flatMap letterCode ++ [false]) := by
    intro p s h
    rcases h.cases with ⟨rfl, -⟩ | ⟨x, hx, rfl, -⟩ | ⟨x, hx, rfl, -⟩
    · exact Or.inl rfl
    · obtain ⟨y, rfl⟩ := h₁ x hx
      exact Or.inr ⟨y, rfl⟩
    · obtain ⟨y, rfl⟩ := h₂ x hx
      exact Or.inr ⟨y, rfl⟩
  rintro p ⟨s, h⟩ p' ⟨s', h'⟩ ⟨t, ht⟩
  rcases key h with rfl | ⟨x, rfl⟩ <;> rcases key h' with rfl | ⟨y, rfl⟩
  · rfl
  · simp at ht
  · simp at ht
  · simp only [List.cons_append, List.append_assoc, List.nil_append, List.cons.injEq,
      true_and] at ht
    rw [eq_of_code_append ht]

/-! ### Density inside one block -/

/-- For a word $z$ with a letter $1$ and any word $s$, $0^{|z|}s <_\ell z$. -/
private theorem replicate_append_lt {z s : List Bool} (hz : true ∈ z) :
    List.replicate z.length false ++ s < z := by
  induction z with
  | nil => simp at hz
  | cons a z ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.cons_lt_cons_iff]
    cases a with
    | true => exact Or.inl rfl
    | false => exact Or.inr ⟨rfl, ih (by simpa using hz)⟩

/-- If $us$ is a proper prefix of $u's$, where $s$ is $1$ or $10$, then the rest of $u's$ has a
letter $1$. -/
private theorem true_mem_of_append {s u u' z : List Bool} (hs : s = [true] ∨ s = [true, false])
    (hz : z ≠ []) (h : u' ++ s = u ++ s ++ z) : true ∈ z := by
  have h' : s.reverse ++ u'.reverse = z.reverse ++ (s.reverse ++ u.reverse) := by
    simpa using congrArg List.reverse h
  rw [← List.mem_reverse]
  have hz' : z.reverse ≠ [] := by simpa using hz
  generalize z.reverse = y at h' hz'
  rcases hs with rfl | rfl
  · cases y <;> simp_all
  · rcases y with _ | ⟨a, _ | ⟨b, y⟩⟩ <;> simp_all

/-- For $s$ equal to $1$ or $10$, the set $\{0,1\}^*s$ is densely ordered by $<_\ell$: between
$us <_\ell u's$ lies $us0^{|z|}s$ if $u's = usz$, and $uss$ otherwise. -/
private theorem exists_between_append {s u u' : List Bool} (hs : s = [true] ∨ s = [true, false])
    (h : u ++ s < u' ++ s) : ∃ v : List Bool, u ++ s < v ++ s ∧ v ++ s < u' ++ s := by
  have hne : s ≠ [] := by rcases hs with rfl | rfl <;> simp
  rcases lex_lt_iff.1 h with ⟨z, hz, hz'⟩ | ⟨x, y, z, a, b, hab, hu, hv⟩
  · refine ⟨u ++ s ++ List.replicate z.length false, ?_, ?_⟩
    · exact lex_lt_iff.2 (Or.inl ⟨List.replicate z.length false ++ s, by simp [hne], by simp⟩)
    · rw [hz', List.append_assoc (u ++ s)]
      exact List.append_left_lt (replicate_append_lt (true_mem_of_append hs hz hz'))
  · refine ⟨u ++ s, lex_lt_iff.2 (Or.inl ⟨s, hne, rfl⟩), ?_⟩
    exact lex_lt_iff.2 (Or.inr ⟨x, y ++ s, z, a, b, hab, by simp [hu], hv⟩)

/-! ### Density of the language of blocks -/

/-- No binary word lies strictly between $w1$ and $w10$. -/
private theorem not_between {w v : List Bool} (h₁ : w ++ [true] < v) (h₂ : v < w ++ [true, false]) :
    False := by
  induction w generalizing v with
  | nil =>
    rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩
    · simp at h₁
    · revert h₁
      cases a <;> decide
    · revert h₁ h₂
      cases a <;> cases b <;> simp [List.cons_lt_cons_iff]
  | cons c w ih =>
    cases v with
    | nil => simp at h₁
    | cons a v =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at h₁ h₂
      rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨h, h₂⟩
      · exact lt_asymm h₁ h₂
      · exact h₁.ne h.symm
      · exact lt_irrefl _ h₂
      · exact ih h₁ h₂

/-- For languages $L_1$ and $L_2$ of code words, the language of blocks attached to them is dense
in the lexicographic order exactly when $L_1$ and $L_2$ are disjoint. -/
private theorem isLexDense_blockLanguage_iff {L₁ L₂ : Language Bool}
    (h₁ : ∀ x ∈ L₁, ∃ y : List Bool, x = y.flatMap letterCode)
    (h₂ : ∀ x ∈ L₂, ∃ y : List Bool, x = y.flatMap letterCode) :
    IsLexDense (blockLanguage L₁ L₂) ↔ ¬∃ x, x ∈ L₁ ∧ x ∈ L₂ := by
  constructor
  · rintro ⟨-, hd⟩ ⟨x, hx₁, hx₂⟩
    have hlt : (true :: (x ++ [false])) ++ [true] < (true :: (x ++ [false])) ++ [true, false] :=
      lex_lt_iff.2 (Or.inl ⟨[false], by simp, by simp⟩)
    obtain ⟨⟨w, hw⟩, hw₁, hw₂⟩ := hd.dense
      ⟨_, _, _, [], IsBlock.left hx₁, rfl⟩ ⟨_, _, _, [], IsBlock.right hx₂, rfl⟩ hlt
    exact not_between hw₁ hw₂
  · intro hdisj
    refine ⟨⟨⟨[false, true], _, _, [], IsBlock.base, rfl⟩,
      ⟨[false, true, true], _, _, [true], IsBlock.base, rfl⟩,
      fun h ↦ by simpa using congrArg Subtype.val h⟩, ⟨?_⟩⟩
    rintro ⟨_, p, s, u, hb, rfl⟩ ⟨_, p', s', u', hb', rfl⟩ hlt
    change p ++ (u ++ s) < p' ++ (u' ++ s') at hlt
    by_cases hp : p = p'
    · subst hp
      obtain rfl : s = s' := hb.suffix_unique hdisj hb'
      obtain ⟨v, hv₁, hv₂⟩ := exists_between_append hb.suffix_eq ((List.append_left_lt_iff p).1 hlt)
      exact ⟨⟨p ++ (v ++ s), p, s, v, hb, rfl⟩, List.append_left_lt hv₁, List.append_left_lt hv₂⟩
    · refine ⟨⟨p ++ ((u ++ s) ++ s), p, s, u ++ s, hb, rfl⟩, ?_, ?_⟩
      · change p ++ (u ++ s) < p ++ ((u ++ s) ++ s)
        exact lex_lt_iff.2 (Or.inl ⟨s, by rcases hb.suffix_eq with rfl | rfl <;> simp, by simp⟩)
      · change p ++ ((u ++ s) ++ s) < p' ++ (u' ++ s')
        rcases lex_lt_iff.1 hlt with ⟨z, -, hz⟩ | ⟨x, y, z, a, b, hab, hu, hv⟩
        · have hfree := isPrefixFree_setOf_isBlock h₁ h₂
          have hpre : p <+: p' ++ (u' ++ s') := ⟨u ++ s ++ z, by rw [hz]; simp⟩
          rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append p' _) with h | h
          · exact absurd (hfree p ⟨s, hb⟩ p' ⟨s', hb'⟩ h) hp
          · exact absurd (hfree p' ⟨s', hb'⟩ p ⟨s, hb⟩ h).symm hp
        · refine lex_lt_iff.2 (Or.inr ⟨x, y ++ s, z, a, b, hab, ?_, hv⟩)
          have := congrArg (· ++ s) hu
          simpa using this

/-! ### A grammar for the language of blocks -/

/-- Renumbering the nonterminals of an encoded symbol by $n \mapsto 2n + k$. -/
private def shiftSymbol (k : ℕ) : ℕ ⊕ Bool → ℕ ⊕ Bool
  | .inl n => .inl (2 * n + k)
  | .inr b => .inr b

/-- Renumbering the nonterminals of an encoded production by $n \mapsto 2n + k$. -/
private def shiftRule (k : ℕ) (r : ℕ × List (ℕ ⊕ Bool)) : ℕ × List (ℕ ⊕ Bool) :=
  (2 * r.1 + k, r.2.map (shiftSymbol k))

/-- The grammar of the reduction, for encoded grammars $G_1$ and $G_2$ with start nonterminals
$S_1$ and $S_2$: the productions of $G_1$ and $G_2$, with nonterminals renumbered by
$n \mapsto 2n + 2$ and $n \mapsto 2n + 3$, together with $S \to 0R1 \mid 1 S_1 0R1 \mid 1 S_2 0R10$
and $R \to \varepsilon \mid 0R \mid 1R$. The start nonterminal $S$ has the number $0$ and $R$ the
number $1$. -/
private def blockGrammar (g₁ g₂ : EncodedCFG Bool) : EncodedCFG Bool :=
  ⟨0, [(0, [.inr false, .inl 1, .inr true]),
    (0, [.inr true, .inl (2 * g₁.start + 2), .inr false, .inl 1, .inr true]),
    (0, [.inr true, .inl (2 * g₂.start + 3), .inr false, .inl 1, .inr true, .inr false]),
    (1, []), (1, [.inr false, .inl 1]), (1, [.inr true, .inl 1])] ++
    (g₁.rules.map (shiftRule 2) ++ g₂.rules.map (shiftRule 3))⟩

/-- The intended languages of the nonterminals of the grammar of the reduction: the language of
blocks for $0$, all words for $1$, and the languages that $G_1$ and $G_2$ generate from $n$ for
$2n + 2$ and $2n + 3$. -/
private def blockVal (g₁ g₂ : EncodedCFG Bool) : ℕ → Language Bool
  | 0 => blockLanguage g₁.language g₂.language
  | 1 => ⊤
  | n + 2 => if n % 2 = 0 then languageFrom g₁.toCFG (n / 2) else languageFrom g₂.toCFG (n / 2)

private theorem blockVal_left (g₁ g₂ : EncodedCFG Bool) (n : ℕ) :
    blockVal g₁ g₂ (2 * n + 2) = languageFrom g₁.toCFG n := by
  simp [blockVal]

private theorem blockVal_right (g₁ g₂ : EncodedCFG Bool) (n : ℕ) :
    blockVal g₁ g₂ (2 * n + 3) = languageFrom g₂.toCFG n := by
  have h₁ : (2 * n + 1) % 2 ≠ 0 := by omega
  have h₂ : (2 * n + 1) / 2 = n := by omega
  change (if (2 * n + 1) % 2 = 0 then languageFrom g₁.toCFG ((2 * n + 1) / 2)
    else languageFrom g₂.toCFG ((2 * n + 1) / 2)) = _
  rw [ite_eq_right h₁, h₂]

private theorem decodeRule_shiftRule (k : ℕ) (r : ℕ × List (ℕ ⊕ Bool)) :
    EncodedCFG.decodeRule (shiftRule k r) = mapRule (2 * · + k) (EncodedCFG.decodeRule r) := by
  simp only [EncodedCFG.decodeRule, shiftRule, mapRule, List.map_map, ContextFreeRule.mk.injEq,
    true_and]
  exact List.map_congr_left fun a _ ↦ by cases a <;> rfl

/-- Membership in the interpretation of a form that starts with a terminal. -/
private theorem mem_evalForm_terminal {N : Type*} {V : N → Language Bool} {b : Bool}
    {u : List (Symbol Bool N)} {w : List Bool} :
    w ∈ evalForm V (Symbol.terminal b :: u) ↔ ∃ v ∈ evalForm V u, w = b :: v := by
  rw [evalForm_cons, Language.mem_mul]
  constructor
  · rintro ⟨_, rfl, v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨[b], rfl, v, hv, rfl⟩

/-- Membership in the interpretation of a form that starts with a nonterminal. -/
private theorem mem_evalForm_nonterminal {N : Type*} {V : N → Language Bool} {A : N}
    {u : List (Symbol Bool N)} {w : List Bool} :
    w ∈ evalForm V (Symbol.nonterminal A :: u) ↔ ∃ x ∈ V A, ∃ v ∈ evalForm V u, w = x ++ v := by
  rw [evalForm_cons, Language.mem_mul]
  simp only [evalSymbol_nonterminal, eq_comm]

/-- Every production of the grammar of the reduction is sound for the intended languages. -/
private theorem mem_blockVal_of_mem_evalForm (g₁ g₂ : EncodedCFG Bool)
    {e : ℕ × List (ℕ ⊕ Bool)} (he : e ∈ (blockGrammar g₁ g₂).rules) {w : List Bool}
    (hw : w ∈ evalForm (blockVal g₁ g₂) (EncodedCFG.decodeRule e).output) :
    w ∈ blockVal g₁ g₂ e.1 := by
  simp only [blockGrammar, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_map] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · simp only [EncodedCFG.decodeRule, List.map_cons, List.map_nil, EncodedCFG.decodeSymbol,
      mem_evalForm_terminal, mem_evalForm_nonterminal, evalForm_nil, Language.mem_one] at hw
    obtain ⟨_, ⟨u, -, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨_, _, u, IsBlock.base, rfl⟩
  · simp only [EncodedCFG.decodeRule, List.map_cons, List.map_nil, EncodedCFG.decodeSymbol,
      mem_evalForm_terminal, mem_evalForm_nonterminal, evalForm_nil, Language.mem_one,
      blockVal_left] at hw
    obtain ⟨_, ⟨x, hx, _, ⟨_, ⟨u, -, _, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨_, _, u, IsBlock.left hx, by simp⟩
  · simp only [EncodedCFG.decodeRule, List.map_cons, List.map_nil, EncodedCFG.decodeSymbol,
      mem_evalForm_terminal, mem_evalForm_nonterminal, evalForm_nil, Language.mem_one,
      blockVal_right] at hw
    obtain ⟨_, ⟨x, hx, _, ⟨_, ⟨u, -, _, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨_, _, u, IsBlock.right hx, by simp⟩
  · trivial
  · trivial
  · trivial
  · have hV : blockVal g₁ g₂ ∘ (2 * · + 2) = languageFrom g₁.toCFG :=
      funext fun n ↦ blockVal_left g₁ g₂ n
    rw [decodeRule_shiftRule, mapRule_output, evalForm_map, hV] at hw
    change w ∈ blockVal g₁ g₂ (2 * e.1 + 2)
    rw [blockVal_left]
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw
  · have hV : blockVal g₁ g₂ ∘ (2 * · + 3) = languageFrom g₂.toCFG :=
      funext fun n ↦ blockVal_right g₁ g₂ n
    rw [decodeRule_shiftRule, mapRule_output, evalForm_map, hV] at hw
    change w ∈ blockVal g₁ g₂ (2 * e.1 + 3)
    rw [blockVal_right]
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw

private theorem isValuation_blockVal (g₁ g₂ : EncodedCFG Bool) :
    IsValuation (blockGrammar g₁ g₂).toCFG (blockVal g₁ g₂) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  exact fun w hw ↦ mem_blockVal_of_mem_evalForm g₁ g₂ he hw

/-- In the grammar of the reduction, the left-hand side of a production generates every word that
its right-hand side generates. -/
private theorem mem_languageFrom_of_rule {g₁ g₂ : EncodedCFG Bool} {e : ℕ × List (ℕ ⊕ Bool)}
    (he : e ∈ (blockGrammar g₁ g₂).rules) {w : List Bool}
    (hw : w ∈ evalForm (languageFrom (blockGrammar g₁ g₂).toCFG)
      (e.2.map EncodedCFG.decodeSymbol)) :
    w ∈ languageFrom (blockGrammar g₁ g₂).toCFG e.1 :=
  isValuation_languageFrom (g := (blockGrammar g₁ g₂).toCFG) (EncodedCFG.decodeRule e)
    (EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw

/-- The nonterminal $1$ of the grammar of the reduction generates every word. -/
private theorem mem_languageFrom_one (g₁ g₂ : EncodedCFG Bool) (w : List Bool) :
    w ∈ languageFrom (blockGrammar g₁ g₂).toCFG (1 : ℕ) := by
  induction w with
  | nil => exact mem_languageFrom_of_rule (e := (1, [])) (by simp [blockGrammar]) rfl
  | cons b w ih =>
    refine mem_languageFrom_of_rule (e := (1, [.inr b, .inl 1])) (by
      cases b <;> simp [blockGrammar]) ?_
    exact mem_evalForm_terminal.2 ⟨w, mem_evalForm_nonterminal.2 ⟨w, ih, [], rfl, by simp⟩, rfl⟩

/-- If the productions of $G$, renumbered by $n \mapsto 2n + k$, are productions of the grammar of
the reduction, then the latter generates from $2n + k$ every word that $G$ generates from $n$. -/
private theorem mem_languageFrom_shift {g₁ g₂ g : EncodedCFG Bool} {k : ℕ}
    (hg : ∀ e ∈ g.rules, shiftRule k e ∈ (blockGrammar g₁ g₂).rules) {n : ℕ} {w : List Bool}
    (hw : w ∈ languageFrom g.toCFG n) :
    w ∈ languageFrom (blockGrammar g₁ g₂).toCFG (2 * n + k) := by
  have h := derives_map_of_forall_mem (g := g.toCFG) (G := (blockGrammar g₁ g₂).toCFG)
    (f := (2 * · + k)) (fun r hr ↦ by
      obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
      exact EncodedCFG.mem_toCFG_rules.2 ⟨_, hg e he, decodeRule_shiftRule k e⟩) hw
  simpa [List.map_map] using h

/-- The grammar of the reduction generates the language of blocks attached to the languages of the
two given grammars. -/
private theorem language_blockGrammar (g₁ g₂ : EncodedCFG Bool) :
    (blockGrammar g₁ g₂).language = blockLanguage g₁.language g₂.language := by
  refine le_antisymm (language_le_of_valuation (isValuation_blockVal g₁ g₂)) ?_
  rintro _ ⟨p, s, u, hb, rfl⟩
  change _ ∈ languageFrom (blockGrammar g₁ g₂).toCFG (0 : ℕ)
  have hu := mem_languageFrom_one g₁ g₂ u
  rcases hb.cases with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩
  · refine mem_languageFrom_of_rule (e := (0, [.inr false, .inl 1, .inr true]))
      (by simp [blockGrammar]) ?_
    exact mem_evalForm_terminal.2 ⟨_, mem_evalForm_nonterminal.2 ⟨u, hu, _,
      mem_evalForm_terminal.2 ⟨[], rfl, rfl⟩, rfl⟩, rfl⟩
  · have hx' := mem_languageFrom_shift (g₁ := g₁) (g₂ := g₂) (g := g₁) (k := 2)
      (fun e he ↦ List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem he))) hx
    refine mem_languageFrom_of_rule
      (e := (0, [.inr true, .inl (2 * g₁.start + 2), .inr false, .inl 1, .inr true]))
      (by simp [blockGrammar]) ?_
    exact mem_evalForm_terminal.2 ⟨_, mem_evalForm_nonterminal.2 ⟨x, hx', _,
      mem_evalForm_terminal.2 ⟨_, mem_evalForm_nonterminal.2 ⟨u, hu, _,
        mem_evalForm_terminal.2 ⟨[], rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, by simp⟩
  · have hx' := mem_languageFrom_shift (g₁ := g₁) (g₂ := g₂) (g := g₂) (k := 3)
      (fun e he ↦ List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem he))) hx
    refine mem_languageFrom_of_rule
      (e := (0, [.inr true, .inl (2 * g₂.start + 3), .inr false, .inl 1, .inr true, .inr false]))
      (by simp [blockGrammar]) ?_
    exact mem_evalForm_terminal.2 ⟨_, mem_evalForm_nonterminal.2 ⟨x, hx', _,
      mem_evalForm_terminal.2 ⟨_, mem_evalForm_nonterminal.2 ⟨u, hu, _,
        mem_evalForm_terminal.2 ⟨_, mem_evalForm_terminal.2 ⟨[], rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, by simp⟩

/-! ### The reduction -/

private theorem primrec_shiftRule (k : ℕ) : Primrec (shiftRule k) := by
  have hn : Primrec fun n : ℕ ↦ 2 * n + k :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const k)
  have hs : Primrec (shiftSymbol k) :=
    (Primrec.sumCasesOn Primrec.id (Primrec.sumInl.comp (hn.comp Primrec.snd)).to₂
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun s ↦ by cases s <;> rfl
  exact Primrec.pair (hn.comp Primrec.fst) (Primrec.list_map Primrec.snd (hs.comp Primrec.snd).to₂)

private theorem primrec_blockGrammar :
    Primrec fun g : EncodedCFG Bool × EncodedCFG Bool ↦ blockGrammar g.1 g.2 := by
  have hstart : ∀ k : ℕ, Primrec fun n : ℕ ↦ (Sum.inl (2 * n + k) : ℕ ⊕ Bool) := fun k ↦
    Primrec.sumInl.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const k))
  have h₁ : Primrec fun g : EncodedCFG Bool × EncodedCFG Bool ↦
      (Sum.inl (2 * g.1.start + 2) : ℕ ⊕ Bool) :=
    (hstart 2).comp (EncodedCFG.primrec_start.comp Primrec.fst)
  have h₂ : Primrec fun g : EncodedCFG Bool × EncodedCFG Bool ↦
      (Sum.inl (2 * g.2.start + 3) : ℕ ⊕ Bool) :=
    (hstart 3).comp (EncodedCFG.primrec_start.comp Primrec.snd)
  refine EncodedCFG.primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp ?_
    (Primrec.list_append.comp
      (Primrec.list_map (EncodedCFG.primrec_rules.comp Primrec.fst)
        ((primrec_shiftRule 2).comp Primrec.snd).to₂)
      (Primrec.list_map (EncodedCFG.primrec_rules.comp Primrec.snd)
        ((primrec_shiftRule 3).comp Primrec.snd).to₂)))
  exact Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
    (Primrec.pair (Primrec.const _) (Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp h₁ (Primrec.const _))))
    (Primrec.list_cons.comp (Primrec.pair (Primrec.const _) (Primrec.list_cons.comp
      (Primrec.const _) (Primrec.list_cons.comp h₂ (Primrec.const _)))) (Primrec.const _)))

/-- The computable map sending $(G_1, G_2)$ to the grammar of the reduction for the codes of $G_1$
and $G_2$ under $b \mapsto 1b$. -/
private def overlapGrammar (g : EncodedCFG Bool × EncodedCFG Bool) : EncodedCFG Bool :=
  blockGrammar (g.1.mapTerminals letterCode) (g.2.mapTerminals letterCode)

private theorem primrec_overlapGrammar : Primrec overlapGrammar := by
  have hc : Primrec letterCode := Primrec.dom_finite _
  exact primrec_blockGrammar.comp (Primrec.pair
    ((EncodedCFG.primrec_mapTerminals hc).comp Primrec.fst)
    ((EncodedCFG.primrec_mapTerminals hc).comp Primrec.snd))

private theorem lift_letterCode (x : List Bool) :
    _root_.Language.Hom.lift letterCode x = x.flatMap letterCode :=
  congrFun (_root_.Language.Hom.lift_eq_flatMap letterCode) x

private theorem lift_letterCode_injective :
    Function.Injective (_root_.Language.Hom.lift letterCode) := by
  intro x y h
  rw [lift_letterCode, lift_letterCode] at h
  exact eq_of_code_append (a := []) (b := []) (by rw [h])

/-- The grammar of the reduction has a dense lexicographic order exactly when the two given
grammars generate no common word. -/
private theorem isLexDense_overlapGrammar_iff (g : EncodedCFG Bool × EncodedCFG Bool) :
    IsLexDense (overlapGrammar g).language ↔ ¬∃ w, w ∈ g.1.language ∧ w ∈ g.2.language := by
  have hc : ∀ (g : EncodedCFG Bool), ∀ x ∈ (g.mapTerminals letterCode).language,
      ∃ y : List Bool, x = y.flatMap letterCode := fun g x hx ↦ by
    obtain ⟨u, -, rfl⟩ := (EncodedCFG.mem_language_mapTerminals letterCode g x).1 hx
    exact ⟨u, lift_letterCode u⟩
  rw [overlapGrammar, language_blockGrammar, isLexDense_blockLanguage_iff (hc _) (hc _),
    EncodedCFG.overlap_mapTerminals_iff letterCode lift_letterCode_injective]

/-- **Density of context-free lexicographic orders is undecidable.** Let words over $\{0,1\}$ be
lists of booleans, $0$ being false and $1$ being true, ordered lexicographically ($<_\ell$, with
$0 < 1$). No multi-stack Turing machine decides, for a context-free grammar $G$ over $\{0,1\}$ given
as an encoded grammar, with $L(G)$ the language that $G$ generates from its start nonterminal,
whether $(L(G), <_\ell)$ is dense: whether $L(G)$ has at least two words and between any two words
$u <_\ell v$ of $L(G)$ lies a third.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, in the numbering of that version. -/
public theorem not_tm2Decidable_isLexDense :
    ¬TM2Decidable fun g : EncodedCFG Bool ↦ IsLexDense g.language := by
  intro h
  have h' := tm2Decidable_of_manyOneReducible ⟨overlapGrammar, primrec_overlapGrammar.to_comp,
    fun g ↦ (isLexDense_overlapGrammar_iff g).symm⟩ h
  exact not_tm2Decidable_overlap_bool (by simpa only [not_not] using h'.not)

end Cslib.Decidability
