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
# Isomorphism with a right-linear grammar's lexicographic order is undecidable on prefix grammars

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, ordered
lexicographically (`Cslib.Language.lex_lt_iff`). This module proves that no predicate decided by a
multi-stack Turing machine tells, for every pair of encoded grammars $G, G'$ such that $G$ is a
prefix grammar and $G'$ is a right-linear prefix grammar, whether $L(G)$ and $L(G')$ have
isomorphic lexicographic orders.

The proof reduces the complement of the Post correspondence problem over $\{0,1\}$
(`Cslib.Decidability.not_tm2Decidable_pcp_bool`). The grammar $G'$ is fixed: it generates
$\{00, 11\}^* 010$, whose lexicographic order has type $\eta$. From a list $P$ of dominoes
$(u_0, v_0), \dots, (u_{k-1}, v_{k-1})$ one computes a prefix grammar $G$ as follows.

* The key of an index sequence $i_1, \dots, i_n$ on one side, top or bottom, consists of the unary
  codes $1^{i_1+1}0 \cdots 1^{i_n+1}0$, a separator $0$, the reversal of the word that the sequence
  spells on that side with every letter doubled, and the end marker $01$.
* $L(G)$ consists of the keys of all index sequences on the top side, each followed by a word of
  $\{00, 11\}^* 010$, and the keys of all nonempty index sequences on the bottom side, each
  followed by a word of the same language with its word $010$ replaced by $011$.

The keys form a prefix-free set, and a key arises in both ways exactly when its index sequence is
a solution of $P$. If $P$ has no solution, each key is followed by a dense order without endpoints,
so the order of $L(G)$ has type $\eta$. If $x$ is the key of a solution, no word of $L(G)$ lies
strictly between $x010$ and $x011$, so the order of $L(G)$ is not dense.

## Main results

* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar`: the statement
  above.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorem 3.4 and the definitions of Section 2, in the numbering of that version.
-/

namespace Cslib.Decidability

open Cslib.Language

section Order

/-! ### Words and their lexicographic order -/

private theorem append_lt_append_left_iff (x : List Bool) {u v : List Bool} :
    x ++ u < x ++ v ↔ u < v := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [ih]

/-- If neither of `x` and `y` is a prefix of the other, words extending them compare as they do. -/
private theorem append_lt_append_iff_of_not_prefix {x y : List Bool} (hxy : ¬x <+: y)
    (hyx : ¬y <+: x) (u v : List Bool) : x ++ u < y ++ v ↔ x < y := by
  induction x generalizing y with
  | nil => exact absurd List.nil_prefix hxy
  | cons a x ih =>
    cases y with
    | nil => exact absurd List.nil_prefix hyx
    | cons b y =>
      by_cases hab : a = b
      · subst hab
        simp only [List.cons_prefix_cons, true_and] at hxy hyx
        simp [ih hxy hyx]
      · simp [List.cons_lt_cons_iff, hab]

/-- A word strictly between `p0` and `p1` has the prefix `p0`. -/
private theorem prefix_of_between {p w : List Bool} (h₀ : p ++ [false] < w)
    (h₁ : w < p ++ [true]) : p ++ [false] <+: w := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => simp at h₀
    | cons b w => cases b <;> simp_all [List.cons_lt_cons_iff]
  | cons a p ih =>
    cases w with
    | nil => simp at h₀
    | cons b w =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at h₀ h₁
      rcases h₀ with h₀ | ⟨rfl, h₀⟩
      · rcases h₁ with h₁ | ⟨rfl, -⟩
        · exact absurd (h₀.trans h₁) (lt_irrefl _)
        · exact absurd h₀ (lt_irrefl _)
      · rcases h₁ with h₁ | ⟨-, h₁⟩
        · exact absurd h₁ (lt_irrefl _)
        · simpa using ih h₀ h₁

/-- `L` is nonempty and, in the lexicographic order, dense without endpoints. -/
private def IsEta (L : Language Bool) : Prop :=
  (∃ w, w ∈ L) ∧ (∀ a ∈ L, ∃ b ∈ L, b < a) ∧ (∀ a ∈ L, ∃ b ∈ L, a < b) ∧
    ∀ a ∈ L, ∀ b ∈ L, a < b → ∃ c ∈ L, a < c ∧ c < b

private theorem isEta_iff {L : Language Bool} : IsEta L ↔ HasLexOrderTypeEta L := by
  rw [hasLexOrderTypeEta_iff]
  constructor
  · rintro ⟨⟨w, hw⟩, hmin, hmax, hdense⟩
    refine ⟨⟨⟨w, hw⟩⟩, inferInstance, ?_, ?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      obtain ⟨c, hc, h₁, h₂⟩ := hdense a ha b hb hab
      exact ⟨⟨c, hc⟩, h₁, h₂⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, h⟩ := hmin a ha
      exact ⟨⟨b, hb⟩, h⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, h⟩ := hmax a ha
      exact ⟨⟨b, hb⟩, h⟩
  · rintro ⟨⟨w⟩, -, hdense, hmin, hmax⟩
    refine ⟨⟨w.1, w.2⟩, fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · obtain ⟨b, h⟩ := hmin ⟨a, ha⟩
      exact ⟨b.1, b.2, h⟩
    · obtain ⟨b, h⟩ := hmax ⟨a, ha⟩
      exact ⟨b.1, b.2, h⟩
    · obtain ⟨c, h₁, h₂⟩ := hdense (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
      exact ⟨c.1, c.2, h₁, h₂⟩

end Order

section Blocks

/-! ### Doubled letters and blocks -/

/-- The word `r` with every letter doubled. -/
private def dbl (r : List Bool) : List Bool := r.flatMap fun b ↦ [b, b]

@[simp] private theorem dbl_nil : dbl [] = [] := rfl

@[simp] private theorem dbl_cons (b : Bool) (r : List Bool) : dbl (b :: r) = b :: b :: dbl r := rfl

@[simp] private theorem dbl_append (r s : List Bool) : dbl (r ++ s) = dbl r ++ dbl s :=
  List.flatMap_append

private theorem dbl_decode {r s x y : List Bool}
    (h : dbl r ++ false :: true :: x = dbl s ++ false :: true :: y) : r = s ∧ x = y := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => simpa using h
    | cons b s => cases b <;> simp at h
  | cons a r ih =>
    cases s with
    | nil => cases a <;> simp at h
    | cons b s =>
      simp only [dbl_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- The block of `r`: the doubled `r`, then `010`, except that the block of the empty word ends in
the bit `b`. -/
private def block (b : Bool) (r : List Bool) : List Bool :=
  dbl r ++ [false, true, b && r.isEmpty]

private theorem block_cons (b a : Bool) (r : List Bool) :
    block b (a :: r) = a :: a :: block false r := by
  simp [block]

private theorem exists_block_lt (b : Bool) (r : List Bool) : ∃ s, block b s < block b r :=
  ⟨r ++ [false], by
    simp [block, List.cons_lt_cons_iff]⟩

private theorem exists_lt_block (b : Bool) (r : List Bool) : ∃ s, block b r < block b s :=
  ⟨r ++ [true], by
    simp [block, List.cons_lt_cons_iff]⟩

private theorem exists_block_between {b : Bool} {r s : List Bool} (h : block b r < block b s) :
    ∃ t, block b r < block b t ∧ block b t < block b s := by
  induction r generalizing b s with
  | nil =>
    cases s with
    | nil => exact absurd h (lt_irrefl _)
    | cons c s =>
      cases c with
      | false => exact absurd h (by simp [block, List.cons_lt_cons_iff])
      | true =>
        obtain ⟨t, ht⟩ := exists_block_lt false s
        exact ⟨true :: t, by simp [block, List.cons_lt_cons_iff],
          by simpa [block_cons, List.cons_lt_cons_iff] using ht⟩
  | cons a r ih =>
    cases s with
    | nil =>
      cases a with
      | true => exact absurd h (by simp [block, List.cons_lt_cons_iff])
      | false =>
        obtain ⟨t, ht⟩ := exists_lt_block false r
        exact ⟨false :: t, by simpa [block_cons, List.cons_lt_cons_iff] using ht,
          by simp [block, List.cons_lt_cons_iff]⟩
    | cons c s =>
      by_cases hac : a = c
      · subst hac
        obtain ⟨t, h₁, h₂⟩ := ih (b := false) (s := s)
          (by simpa [block_cons, List.cons_lt_cons_iff] using h)
        exact ⟨a :: t, by simpa [block_cons, List.cons_lt_cons_iff] using h₁,
          by simpa [block_cons, List.cons_lt_cons_iff] using h₂⟩
      · refine ⟨[], ?_⟩
        cases a <;> cases c <;> simp_all [block, List.cons_lt_cons_iff]

/-- All blocks for the bit `b`. -/
private def blocks (b : Bool) : Language Bool := {w | ∃ r, w = block b r}

/-- The words `x` followed by a block for the bit `b`, for the pairs `(x, b)` in `K`. -/
private def sumLang (K : Set (List Bool × Bool)) : Language Bool :=
  {w | ∃ p ∈ K, ∃ r, w = p.1 ++ block p.2 r}

private theorem isEta_sumLang {K : Set (List Bool × Bool)} (hne : K.Nonempty)
    (hK : ∀ p ∈ K, ∀ q ∈ K, p.1 <+: q.1 → p = q) : IsEta (sumLang K) := by
  obtain ⟨p₀, hp₀⟩ := hne
  refine ⟨⟨_, p₀, hp₀, [], rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, r, rfl⟩
    obtain ⟨s, hs⟩ := exists_block_lt p.2 r
    exact ⟨_, ⟨p, hp, s, rfl⟩, (append_lt_append_left_iff _).2 hs⟩
  · rintro _ ⟨p, hp, r, rfl⟩
    obtain ⟨s, hs⟩ := exists_lt_block p.2 r
    exact ⟨_, ⟨p, hp, s, rfl⟩, (append_lt_append_left_iff _).2 hs⟩
  · rintro _ ⟨p, hp, r, rfl⟩ _ ⟨q, hq, s, rfl⟩ h
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨t, h₁, h₂⟩ := exists_block_between ((append_lt_append_left_iff _).1 h)
      exact ⟨_, ⟨p, hp, t, rfl⟩, (append_lt_append_left_iff _).2 h₁,
        (append_lt_append_left_iff _).2 h₂⟩
    · have hn : ¬p.1 <+: q.1 := fun h ↦ hpq (hK p hp q hq h)
      have hn' : ¬q.1 <+: p.1 := fun h ↦ hpq (hK q hq p hp h).symm
      obtain ⟨t, ht⟩ := exists_lt_block p.2 r
      exact ⟨_, ⟨p, hp, t, rfl⟩, (append_lt_append_left_iff _).2 ht,
        (append_lt_append_iff_of_not_prefix hn hn' _ _).2
          ((append_lt_append_iff_of_not_prefix hn hn' _ _).1 h)⟩

private theorem isPrefixFree_sumLang {K : Set (List Bool × Bool)}
    (hK : ∀ p ∈ K, ∀ q ∈ K, ∀ u v, p.1 ++ u = q.1 ++ v → p.1 = q.1 ∧ u = v) :
    InformationTheory.IsPrefixFree (sumLang K) := by
  rintro _ ⟨p, hp, r, rfl⟩ _ ⟨q, hq, s, rfl⟩ ⟨z, hz⟩
  rw [List.append_assoc] at hz
  obtain ⟨hpq, h⟩ := hK p hp q hq _ _ hz
  simp only [block, List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨rfl, h⟩ := dbl_decode h
  simp only [List.cons.injEq] at h
  rw [hpq, block, block, h.1]

private theorem isPrefixFree_blocks (b : Bool) : InformationTheory.IsPrefixFree (blocks b) := by
  refine (isPrefixFree_sumLang (K := {([], b)}) ?_).anti ?_
  · rintro p hp q hq u v h
    obtain rfl := Set.mem_singleton_iff.1 hp
    obtain rfl := Set.mem_singleton_iff.1 hq
    exact ⟨rfl, h⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl, r, rfl⟩

private theorem isEta_blocks : IsEta (blocks false) := by
  have h : sumLang {([], false)} = blocks false := by
    ext w
    constructor
    · rintro ⟨p, hp, r, rfl⟩
      obtain rfl := Set.mem_singleton_iff.1 hp
      exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨_, rfl, r, rfl⟩
  rw [← h]
  refine isEta_sumLang (Set.singleton_nonempty _) fun p hp q hq _ ↦ ?_
  rw [Set.mem_singleton_iff.1 hp, Set.mem_singleton_iff.1 hq]

/-- If `sumLang K` is prefix-free and both bits occur with `x` in `K`, then the words `x010` and
`x011` of `sumLang K` have no word of it between them. -/
private theorem not_isEta_sumLang {K : Set (List Bool × Bool)}
    (hK : InformationTheory.IsPrefixFree (sumLang K)) {x : List Bool} (h₀ : (x, false) ∈ K)
    (h₁ : (x, true) ∈ K) : ¬IsEta (sumLang K) := by
  rintro ⟨-, -, -, hdense⟩
  have hx₀ : x ++ [false, true] ++ [false] ∈ sumLang K := ⟨_, h₀, [], by simp [block]⟩
  have hx₁ : x ++ [false, true] ++ [true] ∈ sumLang K := ⟨_, h₁, [], by simp [block]⟩
  obtain ⟨c, hc, h₂, h₃⟩ := hdense _ hx₀ _ hx₁
    ((append_lt_append_left_iff _).2 (by simp [List.cons_lt_cons_iff]))
  exact h₂.ne (hK _ hx₀ _ hc (prefix_of_between h₂ h₃))

end Blocks

section Keys

/-! ### Index sequences and their keys -/

open Post Grammar

variable {side side' : Domino Bool → List Bool} {P : List (Domino Bool)}

/-- The code of an index sequence, `0`, and the doubled reversal of the letters it spells. -/
private def sideKey (side : Domino Bool → List Bool) (P : List (Domino Bool)) (is : List ℕ) :
    List Bool :=
  is.flatMap (unaryCode Nat.succ) ++ false :: dbl (flat side P is).reverse

private theorem sideKey_cons (i : ℕ) (is : List ℕ) :
    sideKey side P (i :: is) =
      unaryCode Nat.succ i ++ (sideKey side P is ++ dbl (side (domino P i)).reverse) := by
  simp [sideKey, flat]

private theorem index_decode {is js : List ℕ} {x y : List Bool}
    (h : is.flatMap (unaryCode Nat.succ) ++ false :: x =
      js.flatMap (unaryCode Nat.succ) ++ false :: y) : is = js ∧ x = y := by
  induction is generalizing js with
  | nil =>
    cases js with
    | nil => simpa using h
    | cons j js => simp [unaryCode, List.replicate_succ] at h
  | cons i is ih =>
    cases js with
    | nil => simp [unaryCode, List.replicate_succ] at h
    | cons j js =>
      simp only [List.flatMap_cons, unaryCode, List.append_assoc, List.singleton_append] at h
      obtain ⟨hij, h⟩ := eq_of_replicate_true_append h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨by rw [Nat.succ_injective hij], rfl⟩

private theorem sideKey_decode {is js : List ℕ} {x y : List Bool}
    (h : sideKey side P is ++ false :: true :: x = sideKey side' P js ++ false :: true :: y) :
    is = js ∧ flat side P is = flat side' P js ∧ x = y := by
  simp only [sideKey, List.append_assoc, List.cons_append] at h
  obtain ⟨rfl, h⟩ := index_decode h
  obtain ⟨h', rfl⟩ := dbl_decode h
  exact ⟨rfl, List.reverse_injective h', rfl⟩

private theorem isPrefixFree_sideKey (S : Set (List ℕ)) :
    InformationTheory.IsPrefixFree {w | ∃ is ∈ S, w = sideKey side P is} := by
  rintro _ ⟨is, -, rfl⟩ _ ⟨js, -, rfl⟩ ⟨z, h⟩
  simp only [sideKey, List.append_assoc, List.cons_append] at h
  rw [(index_decode h).1]

/-- The index sequences of `P`. -/
private def indices (P : List (Domino Bool)) : Set (List ℕ) := {is | ∀ i ∈ is, i < P.length}

/-- The nonempty index sequences of `P`. -/
private def indices₁ (P : List (Domino Bool)) : Set (List ℕ) := {is ∈ indices P | is ≠ []}

/-- The marked keys, each with the end marker `01`: those of the top words of all index sequences,
with the bit `0`, and those of the bottom words of the nonempty ones, with the bit `1`. -/
private def keys (P : List (Domino Bool)) : Set (List Bool × Bool) :=
  {p | (∃ is ∈ indices P, p = (sideKey Prod.fst P is ++ [false, true], false)) ∨
    ∃ is ∈ indices₁ P, p = (sideKey Prod.snd P is ++ [false, true], true)}

private theorem keys_decode {p q : List Bool × Bool} (hp : p ∈ keys P) (hq : q ∈ keys P)
    {u v : List Bool} (h : p.1 ++ u = q.1 ++ v) : p.1 = q.1 ∧ u = v := by
  rcases hp with ⟨is, -, rfl⟩ | ⟨is, -, rfl⟩ <;> rcases hq with ⟨js, -, rfl⟩ | ⟨js, -, rfl⟩ <;>
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨rfl, h', rfl⟩ := sideKey_decode h
    exact ⟨by simp only [sideKey, h'], rfl⟩

private theorem pcp_of_flat_eq {is : List ℕ} (his : is ∈ indices₁ P)
    (h : flat Prod.fst P is = flat Prod.snd P is) : PCP P := by
  refine ⟨is.map (domino P), by simpa using his.2, fun d hd ↦ ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hd
    exact domino_mem (his.1 i hi)
  · simpa [flat_eq, top, bottom] using h

private theorem keys_injective (hP : ¬PCP P) {p q : List Bool × Bool} (hp : p ∈ keys P)
    (hq : q ∈ keys P) (h : p.1 <+: q.1) : p = q := by
  obtain ⟨z, hz⟩ := h
  have h := (keys_decode hp hq (hz.trans (List.append_nil _).symm)).1
  rcases hp with ⟨is, -, rfl⟩ | ⟨is, his, rfl⟩ <;> rcases hq with ⟨js, hjs, rfl⟩ | ⟨js, hjs, rfl⟩
  · exact Prod.ext h rfl
  · obtain ⟨rfl, h', -⟩ := sideKey_decode h
    exact absurd (pcp_of_flat_eq hjs h') hP
  · obtain ⟨rfl, h', -⟩ := sideKey_decode h
    exact absurd (pcp_of_flat_eq his h'.symm) hP
  · exact Prod.ext h rfl

private theorem isEta_keys_iff : IsEta (sumLang (keys P)) ↔ ¬PCP P := by
  constructor
  · rintro h ⟨s, hne, hmem, hs⟩
    obtain ⟨is, hlt, rfl⟩ := exists_indices hmem
    have hflat : flat Prod.fst P is = flat Prod.snd P is := by
      simpa only [flat_eq, top, bottom] using hs
    refine not_isEta_sumLang (x := sideKey Prod.fst P is ++ [false, true])
      (isPrefixFree_sumLang fun p hp q hq u v ↦ keys_decode hp hq) (Or.inl ⟨is, hlt, rfl⟩)
      (Or.inr ⟨is, ⟨hlt, by simpa using hne⟩, ?_⟩) h
    simp only [sideKey, hflat]
  · intro hP
    refine isEta_sumLang ⟨_, Or.inl ⟨[], ?_, rfl⟩⟩ fun p hp q hq ↦ keys_injective hP hp hq
    simp [indices]

end Keys

section Grammars

/-! ### The grammars -/

open Post Grammar EncodedCFG

/-- The productions `N₃ → 00 N₃ | 11 N₃ | 010`, with `N₃` the nonterminal `3`, which generate the
blocks for the bit `0`. -/
private def etaRules : List (ℕ × List (ℕ ⊕ Bool)) :=
  [(3, [.inr false, .inr false, .inl 3]), (3, [.inr true, .inr true, .inl 3]),
    (3, [.inr false, .inr true, .inr false])]

/-- The right-linear grammar of the blocks for the bit `0`. -/
private def etaGrammar : EncodedCFG Bool := ⟨3, etaRules⟩

/-- Further productions that do not depend on the instance, with `Nⱼ` the nonterminal `j`:
`N₀ → N₁ 01 N₃ | N₂ 01 N₄`, `N₁ → 0` and `N₄ → 00 N₃ | 11 N₃ | 011`. -/
private def fixedRules : List (ℕ × List (ℕ ⊕ Bool)) :=
  [(0, [.inl 1, .inr false, .inr true, .inl 3]), (0, [.inl 2, .inr false, .inr true, .inl 4]),
    (1, [.inr false]), (4, [.inr false, .inr false, .inl 3]), (4, [.inr true, .inr true, .inl 3]),
    (4, [.inr false, .inr true, .inr true])]

/-- The productions `A → cᵢ A tᵢ | cᵢ 0 tᵢ`, with `cᵢ` the code of the index `i` and `tᵢ` the
doubled reversal of the word that `side` selects from the domino `i`. -/
private def keyRules (side : Domino Bool → List Bool) (A : ℕ) (P : List (Domino Bool)) :
    List (ℕ × List (ℕ ⊕ Bool)) :=
  (List.range P.length).flatMap fun i ↦
    [.inl A, .inr false].map fun s ↦
      (A, (unaryCode Nat.succ i).map .inr ++ s :: (dbl (side (domino P i)).reverse).map .inr)

/-- The prefix grammar of a Post correspondence instance. The start nonterminal `0` appends `01`,
`1` and `2` generate unmarked key bodies of the top and bottom words, and `3` and `4` generate the
blocks for the bits `0` and `1`. -/
private def pcpGrammar (P : List (Domino Bool)) : EncodedCFG Bool :=
  ⟨0, etaRules ++ fixedRules ++ (keyRules Prod.fst 1 P ++ keyRules Prod.snd 2 P)⟩

private theorem mem_keyRules {side : Domino Bool → List Bool} {A : ℕ} {P : List (Domino Bool)}
    {e : ℕ × List (ℕ ⊕ Bool)} : e ∈ keyRules side A P ↔ ∃ i < P.length,
      ∃ s ∈ ([.inl A, .inr false] : List (ℕ ⊕ Bool)), e = (A, (unaryCode Nat.succ i).map .inr ++
        s :: (dbl (side (domino P i)).reverse).map .inr) := by
  simp only [keyRules, List.mem_flatMap, List.mem_range, List.mem_map, eq_comm]

private theorem primrec_keyRules {side : Domino Bool → List Bool} (hside : Primrec side) (A : ℕ) :
    Primrec (keyRules side A) := by
  have hdbl : Primrec dbl := Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite fun b : Bool ↦ [b, b]).comp Primrec.snd).to₂
  have hinr : Primrec₂ fun (_ : (List (Domino Bool) × ℕ) × (ℕ ⊕ Bool)) (b : Bool) ↦
      (.inr b : ℕ ⊕ Bool) := (Primrec.sumInr.comp Primrec.snd).to₂
  have hcode : Primrec fun p : (List (Domino Bool) × ℕ) × (ℕ ⊕ Bool) ↦ unaryCode Nat.succ p.1.2 :=
    (primrec_unaryCode Primrec.succ).comp (Primrec.snd.comp Primrec.fst)
  have htail : Primrec fun p : (List (Domino Bool) × ℕ) × (ℕ ⊕ Bool) ↦
      dbl (side (domino p.1.1 p.1.2)).reverse :=
    hdbl.comp (Primrec.list_reverse.comp (hside.comp
      ((Primrec.list_getD (([], []) : Domino Bool)).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst))))
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
    (Primrec.list_map (Primrec.const _) (Primrec.pair (Primrec.const A)
      (Primrec.list_append.comp (Primrec.list_map hcode hinr)
        (Primrec.list_cons.comp Primrec.snd (Primrec.list_map htail hinr)))).to₂).to₂

private theorem primrec_pcpGrammar : Primrec pcpGrammar :=
  primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp (Primrec.const _)
    (Primrec.list_append.comp (primrec_keyRules Primrec.fst 1) (primrec_keyRules Primrec.snd 2)))

/-! ### The languages of the grammars -/

section Forms

variable {V : ℕ → Language Bool} {w : List Bool} {u : List (ℕ ⊕ Bool)}

/-- The interpretation of an encoded sentential form. -/
private def evalCode (V : ℕ → Language Bool) (u : List (ℕ ⊕ Bool)) : Language Bool :=
  evalForm V (u.map decodeSymbol)

/-- Every production in `R` is sound under the assignment `V` of languages to nonterminals. -/
private def Sound (V : ℕ → Language Bool) (R : List (ℕ × List (ℕ ⊕ Bool))) : Prop :=
  ∀ e ∈ R, ∀ w ∈ evalCode V e.2, w ∈ V e.1

private theorem mem_evalCode_nil : w ∈ evalCode V [] ↔ w = [] := Iff.rfl

private theorem mem_evalCode_inr {a : Bool} :
    w ∈ evalCode V (.inr a :: u) ↔ ∃ v ∈ evalCode V u, w = a :: v := by
  constructor
  · rintro ⟨_, rfl, v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨[a], rfl, v, hv, rfl⟩

private theorem mem_evalCode_inl {A : ℕ} :
    w ∈ evalCode V (.inl A :: u) ↔ ∃ x ∈ V A, ∃ v ∈ evalCode V u, w = x ++ v := by
  constructor
  · rintro ⟨x, hx, v, hv, rfl⟩
    exact ⟨x, hx, v, hv, rfl⟩
  · rintro ⟨x, hx, v, hv, rfl⟩
    exact ⟨x, hx, v, hv, rfl⟩

private theorem mem_evalCode_map_append {c : List Bool} :
    w ∈ evalCode V (c.map .inr ++ u) ↔ ∃ v ∈ evalCode V u, w = c ++ v := by
  induction c generalizing w with
  | nil => simp
  | cons a c ih => simp [mem_evalCode_inr, ih]

private theorem mem_evalCode_map {c : List Bool} : w ∈ evalCode V (c.map .inr) ↔ w = c := by
  have h := mem_evalCode_map_append (V := V) (w := w) (u := []) (c := c)
  simpa [mem_evalCode_nil] using h

private theorem languageFrom_le {g : EncodedCFG Bool} (h : Sound V g.rules) (A : ℕ) :
    languageFrom g.toCFG A ≤ V A := by
  have hV : IsValuation g.toCFG V := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := mem_toCFG_rules.1 hr
    exact h e he
  intro w hw
  have h := evalForm_le_of_derives hV hw
  rw [evalForm_map_terminal, evalForm_cons, evalForm_nil, mul_one] at h
  exact h rfl

private theorem mem_languageFrom_of_rule {g : EncodedCFG Bool} {e : ℕ × List (ℕ ⊕ Bool)}
    (he : e ∈ g.rules) (hw : w ∈ evalCode (languageFrom g.toCFG) e.2) :
    w ∈ languageFrom g.toCFG e.1 :=
  isValuation_languageFrom _ (mem_toCFG_rules.2 ⟨e, he, rfl⟩) hw

end Forms

private theorem etaRules_sound {V : ℕ → Language Bool} (h₃ : V 3 = blocks false) :
    Sound V etaRules := by
  intro e he w hw
  simp only [etaRules, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rw [h₃] <;>
    simp only [mem_evalCode_inr, mem_evalCode_inl, mem_evalCode_nil, h₃] at hw
  · obtain ⟨_, ⟨_, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨false :: r, by simp [block]⟩
  · obtain ⟨_, ⟨_, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨true :: r, by simp [block]⟩
  · obtain ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨[], rfl⟩

private theorem block_mem {g : EncodedCFG Bool} (hg : ∀ e ∈ etaRules, e ∈ g.rules)
    (r : List Bool) : block false r ∈ languageFrom g.toCFG 3 := by
  induction r with
  | nil =>
    refine mem_languageFrom_of_rule (hg (3, [.inr false, .inr true, .inr false])
      (by simp [etaRules])) ?_
    simp [mem_evalCode_inr, mem_evalCode_nil, block]
  | cons a r ih =>
    refine mem_languageFrom_of_rule (hg (3, [.inr a, .inr a, .inl 3])
      (by cases a <;> simp [etaRules])) ?_
    simp only [mem_evalCode_inr, mem_evalCode_inl, mem_evalCode_nil]
    exact ⟨_, ⟨_, ⟨_, ih, _, rfl, rfl⟩, rfl⟩, by simp [block_cons]⟩

/-- Upper bounds for the languages generated from the nonterminals of `etaGrammar`. -/
private def etaVal : ℕ → Language Bool
  | 3 => blocks false
  | _ => 0

private theorem isPrefixFree_zero : InformationTheory.IsPrefixFree (0 : Language Bool) :=
  fun _ hx ↦ hx.elim

private theorem isPrefixGrammar_etaGrammar : IsPrefixGrammar etaGrammar.toCFG := by
  intro A
  refine InformationTheory.IsPrefixFree.anti (S := etaVal A) ?_
    (languageFrom_le (etaRules_sound rfl) A)
  unfold etaVal
  split
  · exact isPrefixFree_blocks false
  · exact isPrefixFree_zero

private theorem isRightLinear_etaGrammar : IsRightLinear etaGrammar.toCFG := by
  unfold IsRightLinear
  decide

private theorem hasLexOrderTypeEta_etaGrammar : HasLexOrderTypeEta etaGrammar.language := by
  have h : etaGrammar.language = blocks false :=
    le_antisymm (languageFrom_le (V := etaVal) (etaRules_sound rfl) 3)
      (by rintro _ ⟨r, rfl⟩; exact block_mem (g := etaGrammar) (fun _ he ↦ he) r)
  rw [h, ← isEta_iff]
  exact isEta_blocks

/-- The unmarked key bodies of the index sequences in `S`, as a language. -/
private def keyLang (side : Domino Bool → List Bool) (P : List (Domino Bool)) (S : Set (List ℕ)) :
    Language Bool :=
  {w | ∃ is ∈ S, w = sideKey side P is}

/-- Upper bounds for the languages generated from the nonterminals of `pcpGrammar P`. -/
private def pcpVal (P : List (Domino Bool)) : ℕ → Language Bool
  | 0 => sumLang (keys P)
  | 1 => keyLang Prod.fst P (indices P)
  | 2 => keyLang Prod.snd P (indices₁ P)
  | 3 => blocks false
  | 4 => blocks true
  | _ => 0

private theorem fixedRules_sound (P : List (Domino Bool)) :
    Sound (pcpVal P) fixedRules := by
  intro e he w hw
  simp only [fixedRules, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_evalCode_inr, mem_evalCode_inl, mem_evalCode_nil] at hw
  · obtain ⟨_, ⟨is, his, rfl⟩, _, ⟨_, ⟨_, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨_, Or.inl ⟨is, his, rfl⟩, r, by simp⟩
  · obtain ⟨_, ⟨is, his, rfl⟩, _, ⟨_, ⟨_, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨_, Or.inr ⟨is, his, rfl⟩, r, by simp⟩
  · obtain ⟨_, rfl, rfl⟩ := hw
    exact ⟨[], by simp [indices], rfl⟩
  · obtain ⟨_, ⟨_, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨false :: r, by simp [block]⟩
  · obtain ⟨_, ⟨_, ⟨_, ⟨r, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨true :: r, by simp [block]⟩
  · obtain ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨[], rfl⟩

private theorem keyRules_sound {side : Domino Bool → List Bool} {A : ℕ} {P : List (Domino Bool)}
    {V : ℕ → Language Bool} {S : Set (List ℕ)} (hS : indices₁ P ⊆ S) (hS' : S ⊆ indices P)
    (hA : V A = keyLang side P S) : Sound V (keyRules side A P) := by
  intro e he w hw
  obtain ⟨i, hi, s, hs, rfl⟩ := mem_keyRules.1 he
  rw [hA]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [mem_evalCode_map_append, mem_evalCode_inl, mem_evalCode_map, hA] at hw
    obtain ⟨_, ⟨_, ⟨is, his, rfl⟩, _, rfl, rfl⟩, rfl⟩ := hw
    exact ⟨i :: is, hS ⟨by simpa [indices, hi] using hS' his, by simp⟩, (sideKey_cons i is).symm⟩
  · simp only [mem_evalCode_map_append, mem_evalCode_inr, mem_evalCode_map] at hw
    obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := hw
    exact ⟨[i], hS ⟨by simpa [indices] using hi, by simp⟩, by simp [sideKey, flat]⟩

private theorem languageFrom_pcpGrammar_le (P : List (Domino Bool)) (A : ℕ) :
    languageFrom (pcpGrammar P).toCFG A ≤ pcpVal P A := by
  refine languageFrom_le (fun e he ↦ ?_) A
  simp only [pcpGrammar, List.mem_append] at he
  rcases he with (he | he) | he | he
  · exact etaRules_sound rfl e he
  · exact fixedRules_sound P e he
  · exact keyRules_sound (fun _ h ↦ h.1) (fun _ h ↦ h) rfl e he
  · exact keyRules_sound (fun _ h ↦ h) (fun _ h ↦ h.1) rfl e he

private theorem isPrefixGrammar_pcpGrammar (P : List (Domino Bool)) :
    IsPrefixGrammar (pcpGrammar P).toCFG := by
  intro A
  refine InformationTheory.IsPrefixFree.anti (S := pcpVal P A) ?_ (languageFrom_pcpGrammar_le P A)
  unfold pcpVal
  split
  · exact isPrefixFree_sumLang fun p hp q hq u v ↦ keys_decode hp hq
  · exact isPrefixFree_sideKey _
  · exact isPrefixFree_sideKey _
  · exact isPrefixFree_blocks false
  · exact isPrefixFree_blocks true
  · exact isPrefixFree_zero

private theorem sideKey_mem {side : Domino Bool → List Bool} {A : ℕ} {P : List (Domino Bool)}
    {g : EncodedCFG Bool} (hg : ∀ e ∈ keyRules side A P, e ∈ g.rules) :
    ∀ {is : List ℕ}, is ∈ indices₁ P → sideKey side P is ∈ languageFrom g.toCFG A
  | [], h => absurd rfl h.2
  | [i], h => by
    refine mem_languageFrom_of_rule
      (hg _ (mem_keyRules.2 ⟨i, h.1 i (by simp), .inr false, by simp, rfl⟩)) ?_
    simp only [mem_evalCode_map_append, mem_evalCode_inr, mem_evalCode_map]
    exact ⟨_, ⟨_, rfl, rfl⟩, by simp [sideKey, flat]⟩
  | i :: j :: is, h => by
    refine mem_languageFrom_of_rule
      (hg _ (mem_keyRules.2 ⟨i, h.1 i (by simp), .inl A, by simp, rfl⟩)) ?_
    simp only [mem_evalCode_map_append, mem_evalCode_inl, mem_evalCode_map]
    exact ⟨_, ⟨_, sideKey_mem hg ⟨fun k hk ↦ h.1 k (List.mem_cons_of_mem _ hk), by simp⟩, _, rfl,
      rfl⟩, sideKey_cons i (j :: is)⟩

private theorem language_pcpGrammar (P : List (Domino Bool)) :
    (pcpGrammar P).language = sumLang (keys P) := by
  refine le_antisymm (languageFrom_pcpGrammar_le P 0) ?_
  have hfix : ∀ e ∈ fixedRules, e ∈ (pcpGrammar P).rules := fun e he ↦ by simp [pcpGrammar, he]
  have h₃ : ∀ r, block false r ∈ languageFrom (pcpGrammar P).toCFG 3 :=
    block_mem fun e he ↦ by simp [pcpGrammar, he]
  rintro _ ⟨_, ⟨is, his, rfl⟩ | ⟨is, his, rfl⟩, r, rfl⟩
  · have h₁ : sideKey Prod.fst P is ∈ languageFrom (pcpGrammar P).toCFG 1 := by
      by_cases hne : is = []
      · subst hne
        refine mem_languageFrom_of_rule (hfix (1, [.inr false]) (by simp [fixedRules])) ?_
        simp [mem_evalCode_inr, mem_evalCode_nil, sideKey, flat]
      · exact sideKey_mem (fun e he ↦ by simp [pcpGrammar, he]) ⟨his, hne⟩
    refine mem_languageFrom_of_rule (hfix (0, [.inl 1, .inr false, .inr true, .inl 3])
      (by simp [fixedRules])) ?_
    simp only [mem_evalCode_inr, mem_evalCode_inl, mem_evalCode_nil]
    exact ⟨_, h₁, _, ⟨_, ⟨_, ⟨_, h₃ r, _, rfl, rfl⟩, rfl⟩, rfl⟩, by simp⟩
  · have h₂ : sideKey Prod.snd P is ∈ languageFrom (pcpGrammar P).toCFG 2 :=
      sideKey_mem (fun e he ↦ by simp [pcpGrammar, he]) his
    have h₄ : block true r ∈ languageFrom (pcpGrammar P).toCFG 4 := by
      cases r with
      | nil =>
        refine mem_languageFrom_of_rule (hfix (4, [.inr false, .inr true, .inr true])
          (by simp [fixedRules])) ?_
        simp [mem_evalCode_inr, mem_evalCode_nil, block]
      | cons a r =>
        refine mem_languageFrom_of_rule (hfix (4, [.inr a, .inr a, .inl 3])
          (by cases a <;> simp [fixedRules])) ?_
        simp only [mem_evalCode_inr, mem_evalCode_inl, mem_evalCode_nil]
        exact ⟨_, ⟨_, ⟨_, h₃ r, _, rfl, rfl⟩, rfl⟩, by simp [block_cons]⟩
    refine mem_languageFrom_of_rule (hfix (0, [.inl 2, .inr false, .inr true, .inl 4])
      (by simp [fixedRules])) ?_
    simp only [mem_evalCode_inr, mem_evalCode_inl, mem_evalCode_nil]
    exact ⟨_, h₂, _, ⟨_, ⟨_, ⟨_, h₄, _, rfl, rfl⟩, rfl⟩, rfl⟩, by simp⟩

private theorem lexIsomorphic_pcpGrammar_iff (P : List (Domino Bool)) :
    LexIsomorphic (pcpGrammar P).language etaGrammar.language ↔ ¬PCP P := by
  rw [← isEta_keys_iff, isEta_iff, ← language_pcpGrammar]
  exact ⟨fun h ↦ h.hasLexOrderTypeEta_iff.2 hasLexOrderTypeEta_etaGrammar,
    fun h ↦ h.lexIsomorphic hasLexOrderTypeEta_etaGrammar⟩

end Grammars

/-- **Isomorphism with a right-linear grammar's lexicographic order is undecidable on prefix
grammars.** Let words over $\{0,1\}$ be lists of booleans, $0$ being false and $1$ being true,
ordered lexicographically ($<_\ell$, with $0 < 1$). No predicate $q$ of pairs of encoded grammars
that a multi-stack Turing machine decides satisfies
$q(G, G') \iff (L(G), <_\ell) \cong (L(G'), <_\ell)$ for every pair of encoded grammars $G, G'$ over
$\{0,1\}$ such that $G$ is a prefix grammar and $G'$ is a right-linear prefix grammar (a prefix
grammar: the language generated from each nonterminal is prefix-free; a right-linear grammar: in the
right-hand side of each production, every symbol except possibly the last one is a terminal), where
$L(G)$ and $L(G')$ are the languages that $G$ and $G'$ generate from their start nonterminals, and
$\cong$ means isomorphic. The machine halts on every input; its answers on other pairs are
unconstrained.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.4, stated there for a context-free (prefix)
grammar and a right linear (prefix) grammar, in the numbering of that version. -/
public theorem not_tm2Decidable_lexIsomorphic_rightLinear_prefixGrammar :
    ¬∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g g' : EncodedCFG Bool, IsPrefixGrammar g.toCFG → IsRightLinear g'.toCFG →
        IsPrefixGrammar g'.toCFG → (q (g, g') ↔ LexIsomorphic g.language g'.language) := by
  rintro ⟨q, hq, h⟩
  refine not_tm2Decidable_pcp_bool (tm2Decidable_of_manyOneReducible
    ⟨fun P ↦ (pcpGrammar P, etaGrammar),
      (Primrec.pair primrec_pcpGrammar (Primrec.const etaGrammar)).to_comp, fun P ↦ ?_⟩ hq.not)
  rw [h _ _ (isPrefixGrammar_pcpGrammar P) isRightLinear_etaGrammar isPrefixGrammar_etaGrammar,
    lexIsomorphic_pcpGrammar_iff, not_not]

end Cslib.Decidability
