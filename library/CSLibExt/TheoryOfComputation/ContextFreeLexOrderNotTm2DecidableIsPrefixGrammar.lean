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
# Being a prefix grammar is undecidable

A context-free grammar is a prefix grammar if the language generated from each nonterminal is
prefix-free (`Cslib.Language.IsPrefixGrammar`). This module proves that no multi-stack Turing
machine decides whether an encoded context-free grammar over $\{0,1\}$ is a prefix grammar.

The proof reduces the complement of the Post correspondence problem over $\{0,1\}$
(`Cslib.Decidability.not_tm2Decidable_pcp_bool`). Let $P$ be a list of dominoes
$(u_0, v_0), \dots, (u_{k-1}, v_{k-1})$. From $P$ one computes a grammar whose terminals are the
letters $0, 1$, a marker $\#$ and an index letter $\hat\imath$ for each natural number $i$, with
start nonterminal $S$, nonterminals $A$ and $B$, and the productions
$$S \to A\# \mid B\#\#, \qquad A \to \hat\imath A u_i \mid \hat\imath \# u_i, \qquad
B \to \hat\imath B v_i \mid \hat\imath \# v_i \qquad (i < k).$$

* The nonterminal $A$ generates the words $\hat\imath_1 \cdots \hat\imath_n \# u_{i_n} \cdots
  u_{i_1}$ for nonempty index sequences $i_1, \dots, i_n$, and $B$ generates the words with $v$ in
  place of $u$. The part before the marker determines the rest, so both languages are prefix-free.
* If $i_n, \dots, i_1$ is a solution of $P$, then $A$ and $B$ generate a common word $x$, and $S$
  generates $x\#$ and its proper extension $x\#\#$, so the grammar is not a prefix grammar.
* If $P$ has no solution, no word $x\#$ generated through $A$ and no word $y\#\#$ generated through
  $B$ are comparable for the prefix order, so the grammar is a prefix grammar.

The terminals are then coded over $\{0,1\}$ by `Cslib.Decidability.Grammar.binaryCFG`, a unary code
whose homomorphism preserves and reflects prefixes, so that the coded grammar is a prefix grammar
exactly when the original one is.

## Main results

* `Cslib.Decidability.not_tm2Decidable_isPrefixGrammar`: the statement above.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>.
-/

namespace Cslib.Decidability

open Cslib.Language Grammar Post EncodedCFG

section Coding

/-! ### Coding the terminals over the binary alphabet -/

/-- The homomorphism of the unary code of an injective indexing reflects prefixes. -/
private theorem prefix_of_flatMap_unaryCode {α : Type*} {e : α → ℕ} (he : Function.Injective e) :
    ∀ {u v : List α}, u.flatMap (unaryCode e) <+: v.flatMap (unaryCode e) → u <+: v
  | [], _, _ => List.nil_prefix
  | a :: u, [], h => by simp [unaryCode] at h
  | a :: u, b :: v, ⟨z, h⟩ => by
    simp only [List.flatMap_cons, unaryCode, List.append_assoc, List.singleton_append] at h
    obtain ⟨hab, h⟩ := eq_of_replicate_true_append h
    exact List.cons_prefix_cons.2 ⟨he hab, prefix_of_flatMap_unaryCode he ⟨z, h⟩⟩

/-- Every nonterminal of the coded grammar generates the coded words of its original language. -/
private theorem languageFrom_binaryCFG (g : EncodedCFG (Bool ⊕ ℕ)) (A : ℕ) :
    languageFrom (binaryCFG g).toCFG A =
      (languageFrom g.toCFG A).image (List.flatMap (unaryCode boolNatIndex)) :=
  language_binaryCFG ⟨A, g.rules⟩

private theorem isPrefixGrammar_binaryCFG_iff (g : EncodedCFG (Bool ⊕ ℕ)) :
    IsPrefixGrammar (binaryCFG g).toCFG ↔ IsPrefixGrammar g.toCFG := by
  constructor
  · intro h A x hx y hy hxy
    have hcode : ∀ z ∈ languageFrom g.toCFG A,
        z.flatMap (unaryCode boolNatIndex) ∈ languageFrom (binaryCFG g).toCFG A := fun z hz ↦ by
      rw [languageFrom_binaryCFG]
      exact ⟨z, hz, rfl⟩
    refine unaryHom_injective boolNatIndex_injective (h A _ (hcode x hx) _ (hcode y hy) ?_)
    obtain ⟨z, rfl⟩ := hxy
    exact ⟨z.flatMap (unaryCode boolNatIndex), List.flatMap_append.symm⟩
  · intro h A x hx y hy hxy
    rw [languageFrom_binaryCFG] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    rw [h A x hx y hy (prefix_of_flatMap_unaryCode boolNatIndex_injective hxy)]

end Coding

section Productions

/-! ### The grammar of a Post correspondence instance

Of the terminals `Bool ⊕ ℕ`, `.inl b` is the letter `b`, `.inr 0` is the marker `#`, and
`.inr (i + 1)` is the index letter of `i`. -/

variable {side : Domino Bool → List Bool} {A : ℕ} {P : List (Domino Bool)}

/-- The encoded production `A → pre s post`, for words `pre` and `post` and a symbol `s`. -/
private def production (A : ℕ) (pre : List (Bool ⊕ ℕ)) (s : ℕ ⊕ (Bool ⊕ ℕ))
    (post : List (Bool ⊕ ℕ)) : ℕ × List (ℕ ⊕ (Bool ⊕ ℕ)) :=
  (A, pre.map .inr ++ s :: post.map .inr)

/-- The productions `A → i A wᵢ` and `A → i # wᵢ` for the indices `i` of `P`, where `wᵢ` is the word
that `side` selects from the domino `i`. -/
private def keyRules (side : Domino Bool → List Bool) (A : ℕ) (P : List (Domino Bool)) :
    List (ℕ × List (ℕ ⊕ (Bool ⊕ ℕ))) :=
  (List.range P.length).flatMap fun i ↦ [.inl A, .inr (.inr 0)].map fun s ↦
    production A [.inr (i + 1)] s ((side (domino P i)).map .inl)

/-- The grammar of the instance `P`, with start nonterminal `0`: the productions `0 → 1 #` and
`0 → 2 # #`, and those of the nonterminals `1` for the top words and `2` for the bottom words. -/
private def markedGrammar (P : List (Domino Bool)) : EncodedCFG (Bool ⊕ ℕ) :=
  ⟨0, production 0 [] (.inl 1) [.inr 0] :: production 0 [] (.inl 2) [.inr 0, .inr 0] ::
    (keyRules Prod.fst 1 P ++ keyRules Prod.snd 2 P)⟩

private theorem mem_keyRules {e : ℕ × List (ℕ ⊕ (Bool ⊕ ℕ))} :
    e ∈ keyRules side A P ↔ ∃ i < P.length, ∃ s, (s = .inl A ∨ s = .inr (.inr 0)) ∧
      e = production A [.inr (i + 1)] s ((side (domino P i)).map .inl) := by
  simp [keyRules]

private theorem primrec_keyRules (hside : Primrec side) (A : ℕ) :
    Primrec (keyRules side A) := by
  have hword : Primrec₂ fun (P : List (Domino Bool)) (i : ℕ) ↦
      ((side (domino P i)).map .inl).map (.inr : Bool ⊕ ℕ → ℕ ⊕ (Bool ⊕ ℕ)) :=
    Primrec.list_map (Primrec.list_map (hside.comp (Primrec.list_getD _))
      (Primrec.sumInl.comp Primrec.snd).to₂) (Primrec.sumInr.comp Primrec.snd).to₂
  have hindex : Primrec₂ fun (_ : List (Domino Bool)) (i : ℕ) ↦
      (.inr (.inr (i + 1)) : ℕ ⊕ (Bool ⊕ ℕ)) :=
    Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.succ.comp Primrec.snd))
  have hsnd : Primrec fun p : (List (Domino Bool) × ℕ) × (ℕ ⊕ (Bool ⊕ ℕ)) ↦ p.1.2 :=
    Primrec.snd.comp Primrec.fst
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
    (Primrec.list_map (Primrec.const _) (Primrec.pair (Primrec.const A)
      (Primrec.list_cons.comp (hindex.comp (Primrec.fst.comp Primrec.fst) hsnd)
        (Primrec.list_cons.comp Primrec.snd
          (hword.comp (Primrec.fst.comp Primrec.fst) hsnd)))).to₂).to₂

private theorem primrec_markedGrammar : Primrec markedGrammar :=
  primrec₂_mk.comp (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
      (primrec_keyRules Primrec.fst 1) (primrec_keyRules Primrec.snd 2))))

/-- A production `A → pre s post` denotes the words of `s` between `pre` and `post`. -/
private theorem mem_evalForm_production {V : ℕ → Language (Bool ⊕ ℕ)} {pre post w : List (Bool ⊕ ℕ)}
    {s : ℕ ⊕ (Bool ⊕ ℕ)} : w ∈ evalForm V (decodeRule (production A pre s post)).output ↔
      ∃ x ∈ evalSymbol V (decodeSymbol s), w = pre ++ (x ++ post) := by
  have h : (decodeRule (production A pre s post)).output =
      pre.map Symbol.terminal ++ decodeSymbol s :: post.map Symbol.terminal := by
    simp [decodeRule, production, decodeSymbol, Function.comp_def]
  rw [h, evalForm_append, evalForm_cons, evalForm_map_terminal, evalForm_map_terminal]
  constructor
  · rintro ⟨_, rfl, _, ⟨x, hx, _, rfl, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, rfl, _, ⟨x, hx, _, rfl, rfl⟩, rfl⟩

private theorem mem_languageFrom_of_production {g : EncodedCFG (Bool ⊕ ℕ)}
    {pre post x : List (Bool ⊕ ℕ)} {s : ℕ ⊕ (Bool ⊕ ℕ)} (h : production A pre s post ∈ g.rules)
    (hx : x ∈ evalSymbol (languageFrom g.toCFG) (decodeSymbol s)) :
    pre ++ (x ++ post) ∈ languageFrom g.toCFG A :=
  isValuation_languageFrom _ (mem_toCFG_rules.2 ⟨_, h, rfl⟩)
    (mem_evalForm_production.2 ⟨x, hx, rfl⟩)

end Productions

section Words

/-! ### The words of the grammar -/

variable {side side' : Domino Bool → List Bool} {A : ℕ} {P : List (Domino Bool)}

/-- The key of an index sequence `i₁, …, iₙ`: its index letters, the marker, and the word that the
reversed sequence spells with the words that `side` selects. -/
private def keyWord (side : Domino Bool → List Bool) (P : List (Domino Bool)) (is : List ℕ) :
    List (Bool ⊕ ℕ) :=
  is.map (fun i ↦ .inr (i + 1)) ++ .inr 0 :: (flat side P is.reverse).map .inl

private theorem keyWord_cons (i : ℕ) (is : List ℕ) : keyWord side P (i :: is) =
    [.inr (i + 1)] ++ (keyWord side P is ++ (side (domino P i)).map .inl) := by
  simp [keyWord, flat]

/-- A word is split at its first marker in only one way. -/
private theorem split_at_marker {u v x y : List (Bool ⊕ ℕ)} (hu : .inr 0 ∉ u) (hv : .inr 0 ∉ v)
    (h : u ++ .inr 0 :: x = v ++ .inr 0 :: y) : u = v ∧ x = y := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons b v => exact absurd (List.mem_cons.2 (Or.inl (List.cons.inj h).1)) hv
  | cons a u ih =>
    cases v with
    | nil => exact absurd (List.mem_cons.2 (Or.inl (List.cons.inj h).1.symm)) hu
    | cons b v =>
      simp only [List.mem_cons, not_or] at hu hv
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih hu.2 hv.2 h.2
      exact ⟨by rw [h.1], rfl⟩

private theorem keyWord_split {is js : List ℕ} {x y : List (Bool ⊕ ℕ)}
    (h : keyWord side P is ++ x = keyWord side' P js ++ y) :
    is = js ∧ (flat side P is.reverse).map .inl ++ x = (flat side' P js.reverse).map .inl ++ y := by
  simp only [keyWord, List.append_assoc, List.cons_append] at h
  obtain ⟨h₁, h₂⟩ := split_at_marker (by simp) (by simp) h
  exact ⟨List.map_injective_iff.2 (fun i j hij ↦ by simpa using hij) h₁, h₂⟩

/-- The keys of the nonempty index sequences of `P`. -/
private def keys (side : Domino Bool → List Bool) (P : List (Domino Bool)) : Language (Bool ⊕ ℕ) :=
  {w | ∃ is : List ℕ, is ≠ [] ∧ (∀ i ∈ is, i < P.length) ∧ w = keyWord side P is}

/-- Upper bounds for the languages generated from the nonterminals of `markedGrammar P`. -/
private def markedBound (P : List (Domino Bool)) : ℕ → Language (Bool ⊕ ℕ)
  | 0 => {w | (∃ x ∈ keys Prod.fst P, w = [] ++ (x ++ [.inr 0])) ∨
      ∃ x ∈ keys Prod.snd P, w = [] ++ (x ++ [.inr 0, .inr 0])}
  | 1 => keys Prod.fst P
  | 2 => keys Prod.snd P
  | _ => 0

private theorem keyRules_sound {V : ℕ → Language (Bool ⊕ ℕ)} (hV : V A = keys side P)
    {e : ℕ × List (ℕ ⊕ (Bool ⊕ ℕ))} (he : e ∈ keyRules side A P) :
    evalForm V (decodeRule e).output ≤ V e.1 := by
  intro w hw
  obtain ⟨i, hi, s, hs, rfl⟩ := mem_keyRules.1 he
  obtain ⟨x, hx, rfl⟩ := mem_evalForm_production.1 hw
  change _ ∈ V A
  rw [hV]
  rcases hs with rfl | rfl
  · change x ∈ V A at hx
    rw [hV] at hx
    obtain ⟨is, -, his, rfl⟩ := hx
    exact ⟨i :: is, by simp, by simpa using ⟨hi, his⟩, (keyWord_cons i is).symm⟩
  · obtain rfl : x = [.inr 0] := hx
    exact ⟨[i], by simp, by simpa using hi, by simp [keyWord, flat]⟩

private theorem languageFrom_markedGrammar_le (P : List (Domino Bool)) (A : ℕ) :
    languageFrom (markedGrammar P).toCFG A ≤ markedBound P A := by
  refine language_le_of_valuation (g := (⟨A, (markedGrammar P).rules⟩ : EncodedCFG _).toCFG)
    (V := markedBound P) fun r hr ↦ ?_
  obtain ⟨e, he, rfl⟩ := mem_toCFG_rules.1 hr
  simp only [markedGrammar, List.mem_cons, List.mem_append] at he
  rcases he with rfl | rfl | he | he
  · exact fun w hw ↦ Or.inl (mem_evalForm_production.1 hw)
  · exact fun w hw ↦ Or.inr (mem_evalForm_production.1 hw)
  · exact keyRules_sound rfl he
  · exact keyRules_sound rfl he

private theorem keyWord_mem {g : EncodedCFG (Bool ⊕ ℕ)}
    (hg : ∀ e ∈ keyRules side A P, e ∈ g.rules) : ∀ {is : List ℕ}, is ≠ [] →
      (∀ i ∈ is, i < P.length) → keyWord side P is ∈ languageFrom g.toCFG A
  | [], h, _ => absurd rfl h
  | [i], _, h => by
    simpa [keyWord, flat] using mem_languageFrom_of_production (x := [.inr 0])
      (hg _ (mem_keyRules.2 ⟨i, h i (by simp), _, Or.inr rfl, rfl⟩)) rfl
  | i :: j :: is, _, h => by
    rw [keyWord_cons]
    exact mem_languageFrom_of_production
      (hg _ (mem_keyRules.2 ⟨i, h i (by simp), _, Or.inl rfl, rfl⟩))
      (keyWord_mem hg (List.cons_ne_nil j is) fun k hk ↦ h k (List.mem_cons_of_mem i hk))

/-- An instance is solvable exactly when some nonempty sequence of its indices spells the same word
on both sides. -/
private theorem pcp_iff_exists_flat_eq (P : List (Domino Bool)) :
    PCP P ↔ ∃ is : List ℕ, is ≠ [] ∧ (∀ i ∈ is, i < P.length) ∧
      flat Prod.fst P is = flat Prod.snd P is := by
  rw [pcp_iff_exists_mem_inter]
  simp only [mem_language_sideGrammar]
  constructor
  · rintro ⟨w, ⟨is, hne, his, rfl⟩, js, -, -, h⟩
    obtain ⟨hflat, hrev⟩ := eq_of_map_inl_append_map_inr h
    obtain rfl := List.reverse_injective hrev
    exact ⟨is, hne, his, hflat⟩
  · rintro ⟨is, hne, his, h⟩
    exact ⟨_, ⟨is, hne, his, rfl⟩, is, hne, his, by rw [sideWord, sideWord, h]⟩

/-- Without a solution, the top and bottom words that a nonempty index sequence spells, each
followed by a marker and any word, are different. -/
private theorem no_common_extension (hP : ¬PCP P) {is : List ℕ} (hne : is ≠ [])
    (his : ∀ i ∈ is, i < P.length) {x y : List (Bool ⊕ ℕ)} :
    (flat Prod.fst P is.reverse).map .inl ++ .inr 0 :: x ≠
      (flat Prod.snd P is.reverse).map .inl ++ .inr 0 :: y := by
  intro h
  refine hP ((pcp_iff_exists_flat_eq P).2 ⟨is.reverse, by simpa using hne, by simpa using his, ?_⟩)
  exact List.map_injective_iff.2 Sum.inl_injective (split_at_marker (by simp) (by simp) h).1

private theorem isPrefixFree_keys : InformationTheory.IsPrefixFree (keys side P) := by
  rintro _ ⟨is, -, -, rfl⟩ _ ⟨js, -, -, rfl⟩ ⟨z, hz⟩
  rw [(keyWord_split (hz.trans (List.append_nil _).symm)).1]

private theorem isPrefixFree_markedBound (hP : ¬PCP P) :
    ∀ A, InformationTheory.IsPrefixFree (markedBound P A)
  | 0 => by
    rintro _ (⟨_, ⟨is, hne, his, rfl⟩, rfl⟩ | ⟨_, ⟨is, hne, his, rfl⟩, rfl⟩)
      _ (⟨_, ⟨js, -, -, rfl⟩, rfl⟩ | ⟨_, ⟨js, -, -, rfl⟩, rfl⟩) ⟨z, hz⟩ <;>
      simp only [List.nil_append, List.append_assoc] at hz <;>
      obtain ⟨rfl, h⟩ := keyWord_split hz
    · rfl
    · exact absurd h (no_common_extension hP hne his)
    · exact absurd h.symm (no_common_extension hP hne his)
    · rfl
  | 1 => isPrefixFree_keys
  | 2 => isPrefixFree_keys
  | _ + 3 => fun _ hx ↦ hx.elim

private theorem isPrefixGrammar_markedGrammar_iff (P : List (Domino Bool)) :
    IsPrefixGrammar (markedGrammar P).toCFG ↔ ¬PCP P := by
  constructor
  · intro h hP
    obtain ⟨is, hne, his, hflat⟩ := (pcp_iff_exists_flat_eq P).1 hP
    have hne' : is.reverse ≠ [] := by simpa using hne
    have his' : ∀ i ∈ is.reverse, i < P.length := by simpa using his
    have h₁ : keyWord Prod.fst P is.reverse ∈ languageFrom (markedGrammar P).toCFG 1 :=
      keyWord_mem (fun e he ↦ by simp [markedGrammar, he]) hne' his'
    have h₂ : keyWord Prod.snd P is.reverse ∈ languageFrom (markedGrammar P).toCFG 2 :=
      keyWord_mem (fun e he ↦ by simp [markedGrammar, he]) hne' his'
    have hkey : keyWord Prod.fst P is.reverse = keyWord Prod.snd P is.reverse := by
      simp [keyWord, hflat]
    rw [← hkey] at h₂
    have h₃ := mem_languageFrom_of_production (g := markedGrammar P) (A := 0) (pre := [])
      (s := .inl 1) (post := [.inr 0]) (by simp [markedGrammar]) h₁
    have h₄ := mem_languageFrom_of_production (g := markedGrammar P) (A := 0) (pre := [])
      (s := .inl 2) (post := [.inr 0, .inr 0]) (by simp [markedGrammar]) h₂
    simpa using h 0 _ h₃ _ h₄ ⟨[.inr 0], by simp⟩
  · intro hP A
    exact (isPrefixFree_markedBound hP A).anti (languageFrom_markedGrammar_le P A)

end Words

/-- **Being a prefix grammar is undecidable.** No multi-stack Turing machine decides, for a
context-free grammar $G$ over $\{0,1\}$ given as an encoded grammar, whether $G$ is a prefix
grammar: whether, for every nonterminal $A$ of $G$, the language generated from $A$ is prefix-free.
The nonterminals of an encoded grammar are all the natural numbers; one without productions
generates the empty language, which is prefix-free.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Remark 2.1, in the numbering of that version. The source
credits the result to Boasson, names no alphabet and does not prove it. -/
public theorem not_tm2Decidable_isPrefixGrammar :
    ¬TM2Decidable fun g : EncodedCFG Bool ↦ IsPrefixGrammar g.toCFG :=
  fun h ↦ not_tm2Decidable_pcp_bool (tm2Decidable_of_manyOneReducible
    ⟨fun P ↦ binaryCFG (markedGrammar P),
      (primrec_binaryCFG.comp primrec_markedGrammar).to_comp, fun P ↦ by
        rw [isPrefixGrammar_binaryCFG_iff, isPrefixGrammar_markedGrammar_iff, not_not]⟩ h.not)

end Cslib.Decidability
