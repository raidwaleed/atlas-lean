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
import CSLibExt.Computability.Decidability.PCPApplications
import CSLibExt.Computability.Decidability.PCPBinary
import CSLibExt.Computability.Languages.ContextFree.TerminalCoding

set_option autoImplicit false

/-!
# Order type η of lexicographic orders of context-free languages is undecidable

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, and $<_\ell$
is their lexicographic order (`Cslib.Language.lex_lt_iff`). A context-free grammar over $\{0,1\}$
is given to a machine as an encoded grammar (`Cslib.Language.EncodedCFG Bool`), and "no algorithm
decides" is stated with `Cslib.Decidability.TM2Decidable`.

## Main results

* `Cslib.Decidability.not_tm2Decidable_hasLexOrderTypeEta`: it is undecidable whether the order
  type of $(L(G), <_\ell)$ is $\eta$, for a context-free grammar $G$ over $\{0,1\}$.

## Proof

The proof reduces from universality: for some finite alphabet $T$, it is undecidable whether a
context-free grammar $G$ over $T$ generates every word over $T$
(`Cslib.Decidability.exists_not_tm2Decidable_univ`). Number the letters of $T$ by distinct natural
numbers $n(a)$ and let $c(a_1 \cdots a_k) = 1^{n(a_1)+1}0 \cdots 1^{n(a_k)+1}0$. If a word starts
with $c(x)0$ and with $c(y)0$, then $x = y$. A grammar computed from $G$ generates
$$L = c(L(G))0\{0,1\}^*1 \cup c(T^*)0\{1, 11\}.$$

* If $L(G) = T^*$, then $L = c(T^*)0\{0,1\}^*1$, and $(L, <_\ell)$ has order type $\eta$, because it
  is a nonempty countable dense linear order without endpoints. A word $w$ of $L$ is less than
  $w1$, and $c(x)0u1$ is greater than $c(x)00^{|u|+1}1$. Let $w <_\ell w'$ be words of $L$. If $w$
  is not a prefix of $w'$, then $w1$ lies between them. If $w' = wz$, then $w0^{|z|}1$ does, since
  $z$ ends with $1$.
* If a word $x$ over $T$ is not in $L(G)$, then $c(x)01 <_\ell c(x)011$ are words of $L$. A word
  between them starts with $c(x)010$, so it is not in $L$. Hence $(L, <_\ell)$ is not dense, and its
  order type is not $\eta$.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorem 3.3 and the definitions of Section 2, in the numbering of that version.
-/

namespace Cslib.Decidability

open Cslib.Language Cslib.Decidability.Grammar Cslib.Decidability.Post

/-! ### The code of words over the alphabet of the given grammar -/

section Order

variable {T : Type} [Encodable T]

/-- The code $1^{n(a)+1}0$ of a letter $a$ with number $n(a)$. -/
private def letterCode : T → List Bool :=
  unaryCode fun a ↦ Encodable.encode a + 1

/-- The code $c(a_1 \cdots a_k) = 1^{n(a_1)+1}0 \cdots 1^{n(a_k)+1}0$ of a word. -/
private def wordCode (x : List T) : List Bool :=
  x.flatMap letterCode

/-- A word that starts with $c(x)0$ determines $x$. -/
private theorem eq_of_wordCode_append {x y : List T} {a b : List Bool}
    (h : wordCode x ++ false :: a = wordCode y ++ false :: b) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [wordCode, letterCode, unaryCode, List.replicate_succ]
  | cons c x ih =>
    cases y with
    | nil => simp [wordCode, letterCode, unaryCode, List.replicate_succ] at h
    | cons d y =>
      simp only [wordCode, letterCode, List.flatMap_cons, unaryCode, List.append_assoc,
        List.singleton_append] at h
      obtain ⟨hcd, hxy⟩ := eq_of_replicate_true_append h
      rw [Encodable.encode_injective (Nat.succ_injective hcd), ih hxy]

/-! ### The language of the reduction -/

/-- The language $c(M)0\{0,1\}^*1 \cup c(T^*)0\{1, 11\}$ attached to a language $M$ over $T$. -/
private def gapLanguage (M : Language T) : Language Bool :=
  {w | ∃ x u, (x ∈ M ∨ u = [] ∨ u = [true]) ∧ w = wordCode x ++ false :: (u ++ [true])}

/-- For a word $z$ with a letter $1$, $0^{|z|}1 <_\ell z$. -/
private theorem replicate_append_lt_of_mem {z : List Bool} (hz : true ∈ z) :
    List.replicate z.length false ++ [true] < z := by
  induction z with
  | nil => simp at hz
  | cons a z ih =>
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.cons_lt_cons_iff]
    cases a with
    | true => exact Or.inl rfl
    | false => exact Or.inr ⟨rfl, ih (by simpa using hz)⟩

/-- A word is less than each of its proper extensions. -/
private theorem lt_append_of_ne_nil {u z : List Bool} (hz : z ≠ []) : u < u ++ z :=
  lex_lt_iff.2 (Or.inl ⟨z, hz, rfl⟩)

/-- If $M$ contains every word, then the language attached to $M$ has order type $\eta$. -/
private theorem hasLexOrderTypeEta_gapLanguage {M : Language T} (hM : ∀ x, x ∈ M) :
    HasLexOrderTypeEta (gapLanguage M) := by
  have happend : ∀ w ∈ gapLanguage M, ∀ v, w ++ (v ++ [true]) ∈ gapLanguage M := by
    rintro _ ⟨x, u, -, rfl⟩ v
    exact ⟨x, u ++ true :: v, Or.inl (hM x), by simp⟩
  have hlast : ∀ w ∈ gapLanguage M, w.getLast? = some true := by
    rintro _ ⟨x, u, -, rfl⟩
    rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat]
  have : Nonempty {w // w ∈ gapLanguage M} := ⟨⟨_, [], [], Or.inl (hM _), rfl⟩⟩
  have : NoMaxOrder {w // w ∈ gapLanguage M} := ⟨fun ⟨w, hw⟩ ↦
    ⟨⟨w ++ ([] ++ [true]), happend w hw []⟩, lt_append_of_ne_nil (by simp)⟩⟩
  have : NoMinOrder {w // w ∈ gapLanguage M} := by
    refine ⟨?_⟩
    rintro ⟨_, x, u, hu, rfl⟩
    refine ⟨⟨_, x, List.replicate (u ++ [true]).length false, Or.inl (hM x), rfl⟩, ?_⟩
    change wordCode x ++ ([false] ++ _) < wordCode x ++ ([false] ++ _)
    exact List.append_left_lt (List.append_left_lt (replicate_append_lt_of_mem (by simp)))
  have : DenselyOrdered {w // w ∈ gapLanguage M} := by
    refine ⟨?_⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    rcases lex_lt_iff.1 (Subtype.mk_lt_mk.1 huv) with ⟨z, hz, rfl⟩ | ⟨x, y, z, a, b, hab, rfl, rfl⟩
    · have hmem : true ∈ z := List.mem_of_getLast? (by
        rw [← List.getLast?_append_of_ne_nil u hz]
        exact hlast _ hv)
      exact ⟨⟨u ++ (List.replicate z.length false ++ [true]), happend u hu _⟩,
        lt_append_of_ne_nil (by simp), List.append_left_lt (replicate_append_lt_of_mem hmem)⟩
    · exact ⟨⟨x ++ a :: y ++ ([] ++ [true]), happend _ hu []⟩, lt_append_of_ne_nil (by simp),
        lex_lt_iff.2 (Or.inr ⟨x, y ++ [true], z, a, b, hab, by simp, rfl⟩)⟩
  exact Order.iso_of_countable_dense _ _

/-- A word strictly between $p1$ and $p11$ starts with $p10$. -/
private theorem exists_eq_of_between {p v : List Bool} (h₁ : p ++ [true] < v)
    (h₂ : v < p ++ [true, true]) : ∃ t, v = p ++ true :: false :: t := by
  induction p generalizing v with
  | nil =>
    rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩
    · simp at h₁
    · exfalso
      revert h₁
      cases a <;> decide
    · revert h₁ h₂
      cases a <;> cases b <;> simp [List.cons_lt_cons_iff]
  | cons c p ih =>
    cases v with
    | nil => simp at h₁
    | cons a v =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at h₁ h₂
      rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨h, h₂⟩
      · exact absurd h₂ (lt_asymm h₁)
      · exact absurd h h₁.ne'
      · exact absurd h₂ (lt_irrefl _)
      · obtain ⟨t, rfl⟩ := ih h₁ h₂
        exact ⟨t, rfl⟩

/-- The language attached to $M$ has order type $\eta$ exactly when $M$ contains every word. -/
private theorem hasLexOrderTypeEta_gapLanguage_iff {M : Language T} :
    HasLexOrderTypeEta (gapLanguage M) ↔ ∀ x, x ∈ M := by
  refine ⟨fun h x ↦ ?_, hasLexOrderTypeEta_gapLanguage⟩
  have hd := h.isLexDense.2
  obtain ⟨⟨_, y, u, hy, rfl⟩, h₁, h₂⟩ := hd.dense
    (⟨_, x, [], Or.inr (Or.inl rfl), rfl⟩ : {w // w ∈ gapLanguage M})
    ⟨_, x, [true], Or.inr (Or.inr rfl), rfl⟩
    (List.append_left_lt (by decide : [false, true] < [false, true, true]))
  obtain ⟨t, ht⟩ := exists_eq_of_between (p := wordCode x ++ [false])
    (v := wordCode y ++ false :: (u ++ [true])) (by simpa using Subtype.mk_lt_mk.1 h₁)
    (by simpa using Subtype.mk_lt_mk.1 h₂)
  rw [List.append_assoc, List.singleton_append] at ht
  obtain rfl := eq_of_wordCode_append ht
  rcases hy with hy | rfl | rfl
  · exact hy
  · simp at ht
  · simp at ht

end Order

/-! ### A grammar for the language of the reduction -/

/-- The words that the coded grammar generates from its start nonterminal are the codes of the
words of $L(G)$. -/
private theorem mem_languageFrom_start_iff {T : Type} [Encodable T] [DecidableEq T]
    (g : EncodedCFG T) {w : List Bool} :
    w ∈ languageFrom (g.mapTerminals letterCode).toCFG g.start ↔
      ∃ x ∈ g.language, w = wordCode x := by
  refine (EncodedCFG.mem_language_mapTerminals letterCode g w).trans ?_
  simp only [_root_.Language.Hom.lift_eq_flatMap, wordCode, eq_comm]

section Grammar

variable {T : Type} [Fintype T] [Encodable T]

/-- Renumbering the nonterminals of an encoded production by $n \mapsto n + 3$. -/
private def shiftRule (r : ℕ × List (ℕ ⊕ Bool)) : ℕ × List (ℕ ⊕ Bool) :=
  (r.1 + 3, r.2.map (Sum.map (· + 3) id))

variable (T) in
/-- The productions $S \to N0R1 \mid C01 \mid C011$, $R \to \varepsilon \mid 0R \mid 1R$,
$C \to \varepsilon$ and $C \to c(a)C$ for $a \in T$. The nonterminals $S$, $R$ and $C$ have the
numbers $0$, $1$ and $2$, and $N$ has the number $s + 3$. -/
private noncomputable def frameRules (s : ℕ) : List (ℕ × List (ℕ ⊕ Bool)) :=
  (0, [.inl (s + 3), .inr false, .inl 1, .inr true]) ::
    ([(0, [.inl 2, .inr false, .inr true]), (0, [.inl 2, .inr false, .inr true, .inr true]),
      (1, []), (1, [.inr false, .inl 1]), (1, [.inr true, .inl 1]), (2, [])] ++
    (Finset.univ : Finset T).toList.map fun a ↦ (2, (letterCode a).map Sum.inr ++ [Sum.inl 2]))

/-- The grammar of the reduction, for an encoded grammar $G$ over $T$ with start nonterminal $s$:
the productions $S \to N0R1 \mid C01 \mid C011$, $R \to \varepsilon \mid 0R \mid 1R$,
$C \to \varepsilon$ and $C \to c(a)C$ for $a \in T$, together with the productions of $G$ with its
letters replaced by their codes and its nonterminals renumbered by $n \mapsto n + 3$, so that $N$
is the start nonterminal of $G$. -/
private noncomputable def gapGrammar (g : EncodedCFG T) : EncodedCFG Bool :=
  ⟨0, frameRules T g.start ++ (g.mapTerminals letterCode).rules.map shiftRule⟩

/-- The intended languages of the nonterminals of the grammar of the reduction: the language
attached to $L(G)$ for $0$, all words for $1$, the codes of words over $T$ for $2$, and the
language that the coded grammar generates from $n$ for $n + 3$. -/
private def gapVal [DecidableEq T] (g : EncodedCFG T) : ℕ → Language Bool
  | 0 => gapLanguage g.language
  | 1 => ⊤
  | 2 => {w | ∃ x : List T, w = wordCode x}
  | n + 3 => languageFrom (g.mapTerminals letterCode).toCFG n

private theorem decodeRule_shiftRule (r : ℕ × List (ℕ ⊕ Bool)) :
    EncodedCFG.decodeRule (shiftRule r) = mapRule (· + 3) (EncodedCFG.decodeRule r) := by
  simp only [EncodedCFG.decodeRule, shiftRule, mapRule, List.map_map, ContextFreeRule.mk.injEq,
    true_and]
  exact List.map_congr_left fun a _ ↦ by cases a <;> rfl

/-- Every production of the grammar of the reduction is sound for the intended languages. -/
private theorem isValuation_gapVal [DecidableEq T] (g : EncodedCFG T) :
    IsValuation (gapGrammar g).toCFG (gapVal g) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  intro w hw
  simp only [gapGrammar, frameRules, List.cons_append, List.nil_append, List.mem_cons,
    List.mem_append, List.mem_map] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨a, -, rfl⟩ | ⟨e, he, rfl⟩
  · obtain ⟨y, hy, u, -, rfl⟩ := (mem_evalForm_two (u := []) (v := [false]) (x := [true])).1 hw
    obtain ⟨x, hx, rfl⟩ := (mem_languageFrom_start_iff g).1 hy
    exact ⟨x, u, Or.inl hx, by simp⟩
  · obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := (mem_evalForm_one (u := []) (v := [false, true])).1 hw
    exact ⟨x, [], Or.inr (Or.inl rfl), rfl⟩
  · obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := (mem_evalForm_one (u := []) (v := [false, true, true])).1 hw
    exact ⟨x, [true], Or.inr (Or.inr rfl), rfl⟩
  · trivial
  · trivial
  · trivial
  · exact ⟨[], hw⟩
  · have hform : (EncodedCFG.decodeRule (2, (letterCode a).map Sum.inr ++ [Sum.inl 2])).output =
        (letterCode a).map Symbol.terminal ++ Symbol.nonterminal 2 :: [].map Symbol.terminal := by
      simp [EncodedCFG.decodeRule, EncodedCFG.decodeSymbol]
    rw [hform] at hw
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := mem_evalForm_one.1 hw
    exact ⟨a :: x, by simp [wordCode]⟩
  · rw [decodeRule_shiftRule, mapRule_output, evalForm_map] at hw
    exact isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw

/-- In the grammar of the reduction, the left-hand side of a production generates every word that
its right-hand side generates. -/
private theorem mem_languageFrom_of_mem_rules {g : EncodedCFG T} {e : ℕ × List (ℕ ⊕ Bool)}
    (he : e ∈ (gapGrammar g).rules) {w : List Bool}
    (hw : w ∈ evalForm (languageFrom (gapGrammar g).toCFG) (e.2.map EncodedCFG.decodeSymbol)) :
    w ∈ languageFrom (gapGrammar g).toCFG e.1 :=
  isValuation_languageFrom (g := (gapGrammar g).toCFG) (EncodedCFG.decodeRule e)
    (EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw

/-- The nonterminal $1$ of the grammar of the reduction generates every word. -/
private theorem mem_languageFrom_one (g : EncodedCFG T) (w : List Bool) :
    w ∈ languageFrom (gapGrammar g).toCFG (1 : ℕ) := by
  induction w with
  | nil => exact mem_languageFrom_of_mem_rules (e := (1, [])) (by simp [gapGrammar, frameRules]) rfl
  | cons b w ih =>
    refine mem_languageFrom_of_mem_rules (e := (1, [.inr b, .inl 1])) (by
      cases b <;> simp [gapGrammar, frameRules]) ?_
    exact (mem_evalForm_one (u := [b]) (v := [])).2 ⟨w, ih, by simp⟩

/-- The nonterminal $2$ of the grammar of the reduction generates the code of every word. -/
private theorem wordCode_mem_languageFrom_two (g : EncodedCFG T) (x : List T) :
    wordCode x ∈ languageFrom (gapGrammar g).toCFG (2 : ℕ) := by
  induction x with
  | nil => exact mem_languageFrom_of_mem_rules (e := (2, [])) (by simp [gapGrammar, frameRules]) rfl
  | cons a x ih =>
    refine mem_languageFrom_of_mem_rules (e := (2, (letterCode a).map Sum.inr ++ [Sum.inl 2]))
      (by simp [gapGrammar, frameRules]) ?_
    have hform : ((letterCode a).map Sum.inr ++ [Sum.inl 2]).map EncodedCFG.decodeSymbol =
        (letterCode a).map Symbol.terminal ++ Symbol.nonterminal 2 :: [].map Symbol.terminal := by
      simp [EncodedCFG.decodeSymbol]
    rw [hform]
    exact mem_evalForm_one.2 ⟨_, ih, by simp [wordCode]⟩

/-- The nonterminal $s + 3$ of the grammar of the reduction, for the start nonterminal $s$ of $G$,
generates the code of every word of $L(G)$. -/
private theorem wordCode_mem_languageFrom_start [DecidableEq T] (g : EncodedCFG T)
    {x : List T} (hx : x ∈ g.language) :
    wordCode x ∈ languageFrom (gapGrammar g).toCFG (g.start + 3) := by
  have h := derives_map_of_forall_mem (g := (g.mapTerminals letterCode).toCFG)
    (G := (gapGrammar g).toCFG) (f := (· + 3)) (fun r hr ↦ by
      obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
      exact EncodedCFG.mem_toCFG_rules.2 ⟨_, List.mem_append_right _ (List.mem_map_of_mem he),
        decodeRule_shiftRule e⟩) ((mem_languageFrom_start_iff g).2 ⟨x, hx, rfl⟩)
  simpa [List.map_map] using h

/-- The grammar of the reduction generates the language attached to $L(G)$. -/
private theorem language_gapGrammar [DecidableEq T] (g : EncodedCFG T) :
    (gapGrammar g).language = gapLanguage g.language := by
  refine le_antisymm (language_le_of_valuation (isValuation_gapVal g)) ?_
  rintro _ ⟨x, u, hx | rfl | rfl, rfl⟩
  · refine mem_languageFrom_of_mem_rules
      (e := (0, [.inl (g.start + 3), .inr false, .inl 1, .inr true]))
      (by simp [gapGrammar, frameRules]) ?_
    exact (mem_evalForm_two (u := []) (v := [false]) (x := [true])).2
      ⟨_, wordCode_mem_languageFrom_start g hx, u, mem_languageFrom_one g u, by simp⟩
  · refine mem_languageFrom_of_mem_rules (e := (0, [.inl 2, .inr false, .inr true]))
      (by simp [gapGrammar, frameRules]) ?_
    exact (mem_evalForm_one (u := []) (v := [false, true])).2
      ⟨_, wordCode_mem_languageFrom_two g x, rfl⟩
  · refine mem_languageFrom_of_mem_rules (e := (0, [.inl 2, .inr false, .inr true, .inr true]))
      (by simp [gapGrammar, frameRules]) ?_
    exact (mem_evalForm_one (u := []) (v := [false, true, true])).2
      ⟨_, wordCode_mem_languageFrom_two g x, rfl⟩

end Grammar

/-! ### The reduction -/

private theorem primrec_shiftRule : Primrec shiftRule := by
  have hn : Primrec fun n : ℕ ↦ n + 3 := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
  have hs : Primrec (Sum.map (· + 3) id : ℕ ⊕ Bool → ℕ ⊕ Bool) :=
    (Primrec.sumCasesOn Primrec.id (Primrec.sumInl.comp (hn.comp Primrec.snd)).to₂
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun s ↦ by cases s <;> rfl
  exact Primrec.pair (hn.comp Primrec.fst) (Primrec.list_map Primrec.snd (hs.comp Primrec.snd).to₂)

private theorem primrec_gapGrammar {T : Type} [Fintype T] [Primcodable T] :
    Primrec (gapGrammar (T := T)) := by
  have hcode : Primrec (letterCode (T := T)) := Primrec.dom_finite _
  have hstart : Primrec fun n : ℕ ↦ (Sum.inl (n + 3) : ℕ ⊕ Bool) :=
    Primrec.sumInl.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 3))
  have hframe : Primrec (frameRules T) := Primrec.list_cons.comp
    (Primrec.pair (Primrec.const 0) (Primrec.list_cons.comp hstart (Primrec.const _)))
    (Primrec.const _)
  exact EncodedCFG.primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp
    (hframe.comp EncodedCFG.primrec_start)
    (Primrec.list_map (EncodedCFG.primrec_rules.comp (EncodedCFG.primrec_mapTerminals hcode))
      (primrec_shiftRule.comp Primrec.snd).to₂))

/-- **Order type η of context-free lexicographic orders is undecidable.** Let words over $\{0,1\}$
be lists of booleans, $0$ being false and $1$ being true, ordered lexicographically ($<_\ell$, with
$0 < 1$). No multi-stack Turing machine decides, for a context-free grammar $G$ over $\{0,1\}$ given
as an encoded grammar, with $L(G)$ the language that $G$ generates from its start nonterminal,
whether the order type of $(L(G), <_\ell)$ is $\eta$, the order type of the rationals: whether
$(L(G), <_\ell)$ is isomorphic to $(\mathbb{Q}, <)$.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, in the numbering of that version. -/
public theorem not_tm2Decidable_hasLexOrderTypeEta :
    ¬TM2Decidable fun g : EncodedCFG Bool ↦ HasLexOrderTypeEta g.language := by
  obtain ⟨T, _, _, _, h⟩ := exists_not_tm2Decidable_univ
  refine fun hd ↦ h (tm2Decidable_of_manyOneReducible
    ⟨gapGrammar, primrec_gapGrammar.to_comp, fun g ↦ ?_⟩ hd)
  rw [language_gapGrammar, hasLexOrderTypeEta_gapLanguage_iff]

end Cslib.Decidability
