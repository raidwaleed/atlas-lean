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
import CSLibExt.Computability.Decidability.Undecidable

set_option autoImplicit false

/-!
# Isomorphism with the lexicographic order of a right-linear grammar is undecidable

Words over $\{0,1\}$ are lists of booleans, $0$ being `false` and $1$ being `true`, ordered
lexicographically. The proof reduces the question whether two context-free languages $A$ and $B$
over $\{0,1\}$ have a common word, which is undecidable, to the question whether a context-free
grammar and a fixed right-linear grammar have isomorphic lexicographic orders.

Let $\dot u$ be the word $u$ with every letter doubled. The fixed grammar has the productions
$S \to 00S \mid 11S \mid 0001$ and generates the words $\dot u 0001$. The other grammar generates
$$L = \{\dot u 0001 : u \in \{0,1\}^*\} \cup \{\dot u 1101 : u \in A\} \cup
  \{\dot u 1110 : u \in B\}.$$
Every word of $L$ has the form $\dot v 01$ or $\dot v 10$, and $v$ is called its address. Some word
$\dot u 0001$ lies between any two words of $L$ with different addresses, some such word lies below
any given word of $L$, and some such word lies above it. Two different words of $L$ with the same
address are $\dot u 1101$ and $\dot u 1110$ with $u \in A \cap B$, and no word of $L$ lies between
them. Hence $L$ has the order type $\eta$ of the rationals if $A \cap B$ is empty, and is not dense
otherwise. The language of the fixed grammar is $L$ for empty $A$ and $B$, so its order type is
$\eta$.

That the first question is undecidable is `Cslib.Decidability.not_tm2Decidable_overlap_bool`.

## Main results

* `Cslib.Decidability.not_tm2Decidable_lexIsomorphic_rightLinear`: for a context-free grammar $G$
  and a right-linear grammar $G'$ over $\{0,1\}$, no multi-stack Turing machine that halts on every
  input decides whether the lexicographic orders of $L(G)$ and $L(G')$ are isomorphic.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorem 3.4, in the numbering of that version.
-/

namespace Cslib.Decidability

open Cslib.Language

/-! ### The points and their order -/

/-- The letter doubling `false ↦ 00`, `true ↦ 11`. -/
private def twice (b : Bool) : List Bool := [b, b]

/-- The point with address `v` and mark `b`: every letter of `v` doubled, then `01` if `b` is
`false` and `10` if `b` is `true`. -/
private def point : List Bool → Bool → List Bool
  | [], b => [b, !b]
  | c :: v, b => c :: c :: point v b

private theorem point_eq (v : List Bool) (b : Bool) : point v b = v.flatMap twice ++ [b, !b] := by
  induction v with
  | nil => rfl
  | cons c v ih => simp [point, twice, ih]

private theorem point_append_singleton (v : List Bool) (c b : Bool) :
    point (v ++ [c]) b = v.flatMap twice ++ [c, c, b, !b] := by
  simp [point_eq, twice]

/-- A point lies below every point whose address extends its own by a word starting with `1`. -/
private theorem point_lt_append_true (u z : List Bool) (b b' : Bool) :
    point u b < point (u ++ true :: z) b' := by
  induction u with
  | nil => cases b <;> simp [point, List.cons_lt_cons_iff]
  | cons c u ih => simpa [point, List.cons_lt_cons_iff] using ih

/-- The point with address `0ⁿ⁺¹` and mark `0` lies below every point with an address of length at
most `n`. -/
private theorem point_replicate_lt {v : List Bool} {n : ℕ} (hn : v.length ≤ n) (b : Bool) :
    point (List.replicate (n + 1) false) false < point v b := by
  induction v generalizing n with
  | nil => cases b <;> simp [point, List.replicate_succ, List.cons_lt_cons_iff]
  | cons c v ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have := ih (n := m) (by simpa using hn)
    cases c
    · rw [List.replicate_succ]
      simpa [point, List.cons_lt_cons_iff] using this
    · simp [point, List.replicate_succ, List.cons_lt_cons_iff]

/-- Above a point with address `u` and below every larger point with another address, of length at
most `n`, lies the point with address `u10ⁿ⁺¹` and mark `0`. -/
private theorem point_append_replicate_lt {u v : List Bool} {n : ℕ} {b b' : Bool}
    (hn : v.length ≤ n) (huv : u ≠ v) (h : point u b < point v b') :
    point (u ++ true :: List.replicate (n + 1) false) false < point v b' := by
  induction u generalizing v n with
  | nil =>
    cases v with
    | nil => exact absurd rfl huv
    | cons c v =>
      cases c
      · exact absurd h (by cases b <;> simp [point, List.cons_lt_cons_iff])
      · simpa [point, List.cons_lt_cons_iff] using
          point_replicate_lt (n := n) (v := v) (by simp at hn; omega) b'
  | cons c u ih =>
    cases v with
    | nil => cases c <;> cases b' <;> simp_all [point, List.cons_lt_cons_iff]
    | cons d v =>
      simp only [point, List.cons_append, List.cons_lt_cons_iff] at h ⊢
      rcases h with h | ⟨rfl, h | ⟨-, h⟩⟩
      · exact Or.inl h
      · exact absurd h (lt_irrefl _)
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, ih (by simp at hn; omega) (by simpa using huv) h⟩⟩

private theorem point_replicate_eq (n : ℕ) :
    point (List.replicate (n + 1) false) false =
      point (List.replicate n false ++ [false]) false := by
  rw [← List.replicate_succ']

private theorem point_append_replicate_eq (u : List Bool) (n : ℕ) :
    point (u ++ true :: List.replicate (n + 1) false) false =
      point ((u ++ true :: List.replicate n false) ++ [false]) false := by
  rw [List.replicate_succ']; simp

/-! ### The language built from two languages -/

/-- The language of the points with an address ending in `0` and mark `0`, the points with address
`u1` and mark `0` for `u ∈ A`, and the points with address `u1` and mark `1` for `u ∈ B`. -/
private def IsMerge (L A B : Language Bool) : Prop :=
  ∀ x, x ∈ L ↔ (∃ u, x = point (u ++ [false]) false) ∨
    (∃ u ∈ A, x = point (u ++ [true]) false) ∨ ∃ u ∈ B, x = point (u ++ [true]) true

private theorem IsMerge.exists_point {L A B : Language Bool} (h : IsMerge L A B) {x : List Bool}
    (hx : x ∈ L) : ∃ v b, x = point v b := by
  rcases (h x).1 hx with ⟨u, rfl⟩ | ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩ <;> exact ⟨_, _, rfl⟩

private theorem IsMerge.mem_replicate {L A B : Language Bool} (h : IsMerge L A B) (n : ℕ) :
    point (List.replicate (n + 1) false) false ∈ L :=
  (h _).2 (Or.inl ⟨_, point_replicate_eq n⟩)

private theorem IsMerge.mem_append_replicate {L A B : Language Bool} (h : IsMerge L A B)
    (u : List Bool) (n : ℕ) : point (u ++ true :: List.replicate (n + 1) false) false ∈ L :=
  (h _).2 (Or.inl ⟨_, point_append_replicate_eq u n⟩)

/-- Two distinct points of the language with the same address give a common word of `A` and `B`. -/
private theorem IsMerge.exists_mem_of_lt {L A B : Language Bool} (h : IsMerge L A B)
    {v : List Bool} {b b' : Bool} (hx : point v b ∈ L) (hy : point v b' ∈ L)
    (hlt : point v b < point v b') : ∃ w, w ∈ A ∧ w ∈ B := by
  have key : ∀ {v v' : List Bool} {b b' : Bool}, point v b = point v' b' → v = v' ∧ b = b' := by
    intro v
    induction v with
    | nil =>
      intro v' b b' e
      cases v' with
      | nil => simpa [point] using e
      | cons c v' => cases b <;> cases c <;> simp [point] at e
    | cons c v ih =>
      intro v' b b' e
      cases v' with
      | nil => cases c <;> cases b' <;> simp [point] at e
      | cons d v' =>
        simp only [point, List.cons.injEq] at e
        obtain ⟨rfl, -, e⟩ := e
        obtain ⟨rfl, rfl⟩ := ih e
        exact ⟨rfl, rfl⟩
  have hb : b = false ∧ b' = true := by
    have hv : ∀ v, point v b < point v b' → b = false ∧ b' = true := by
      intro v
      induction v with
      | nil => cases b <;> cases b' <;> simp [point, List.cons_lt_cons_iff]
      | cons c v ih => simpa [point, List.cons_lt_cons_iff] using ih
    exact hv v hlt
  obtain ⟨rfl, rfl⟩ := hb
  rcases (h _).1 hy with ⟨u, e⟩ | ⟨u, -, e⟩ | ⟨u, hu, e⟩
  · exact absurd (key e).2 (by simp)
  · exact absurd (key e).2 (by simp)
  · obtain ⟨rfl, -⟩ := key e
    rcases (h _).1 hx with ⟨u', e'⟩ | ⟨u', hu', e'⟩ | ⟨u', -, e'⟩
    · exact absurd (key e').1 (by simp)
    · obtain rfl : u = u' := by simpa using (key e').1
      exact ⟨u, hu', hu⟩
    · exact absurd (key e').2 (by simp)

/-- If `A` and `B` have no common word, the order type is `η`. -/
private theorem IsMerge.hasLexOrderTypeEta {L A B : Language Bool} (h : IsMerge L A B)
    (hAB : ¬∃ w, w ∈ A ∧ w ∈ B) : HasLexOrderTypeEta L := by
  refine hasLexOrderTypeEta_iff.2 ⟨⟨⟨_, h.mem_replicate 0⟩⟩, inferInstance, ?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨u, b, rfl⟩ := h.exists_point hx
    obtain ⟨v, b', rfl⟩ := h.exists_point hy
    have huv : u ≠ v := fun e ↦ hAB (by subst e; exact h.exists_mem_of_lt hx hy hxy)
    exact ⟨⟨_, h.mem_append_replicate u v.length⟩, point_lt_append_true _ _ _ _,
      point_append_replicate_lt le_rfl huv hxy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, b, rfl⟩ := h.exists_point hx
    exact ⟨⟨_, h.mem_replicate u.length⟩, point_replicate_lt le_rfl b⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, b, rfl⟩ := h.exists_point hx
    exact ⟨⟨_, h.mem_append_replicate u 0⟩, point_lt_append_true _ _ _ _⟩

/-- A common word `w` of `A` and `B` gives two neighbouring points, with address `w1`. -/
private theorem IsMerge.not_isLexDense {L A B : Language Bool} (h : IsMerge L A B)
    {w : List Bool} (hA : w ∈ A) (hB : w ∈ B) : ¬IsLexDense L := by
  rintro ⟨-, ⟨hd⟩⟩
  have hlt : point (w ++ [true]) false < point (w ++ [true]) true := by
    rw [point_append_singleton, point_append_singleton]
    exact List.append_left_lt (by simp [List.cons_lt_cons_iff])
  obtain ⟨⟨z, hz⟩, h₁, h₂⟩ := hd ⟨_, (h _).2 (Or.inr (Or.inl ⟨w, hA, rfl⟩))⟩
    ⟨_, (h _).2 (Or.inr (Or.inr ⟨w, hB, rfl⟩))⟩ hlt
  obtain ⟨v, b, rfl⟩ := h.exists_point hz
  change point (w ++ [true]) false < point v b at h₁
  change point v b < point (w ++ [true]) true at h₂
  by_cases hv : w ++ [true] = v
  · subst hv
    cases b
    · exact lt_irrefl _ h₁
    · exact lt_irrefl _ h₂
  · exact lt_irrefl _ (((point_lt_append_true _ _ true false).trans
      (point_append_replicate_lt le_rfl hv h₁)).trans h₂)

/-! ### The grammars -/

/-- The right-linear grammar `S → 00S | 11S | 0001`. -/
private def baseGrammar : EncodedCFG Bool :=
  ⟨0, [(0, [.inr false, .inr false, .inl 0]), (0, [.inr true, .inr true, .inl 0]),
    (0, [.inr false, .inr false, .inr false, .inr true])]⟩

private theorem isRightLinear_baseGrammar : IsRightLinear baseGrammar.toCFG := by
  intro r hr s hs
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  simp only [baseGrammar, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    simp [EncodedCFG.decodeRule, EncodedCFG.decodeSymbol] at hs <;> aesop

/-- The nonterminal `n` of the grammar with number `i`. -/
private def place (i n : ℕ) : ℕ := 3 * n + i + 1

/-- A production of the grammar with number `i`, with its nonterminals renamed by `place i`. -/
private def placeRule (i : ℕ) (r : ℕ × List (ℕ ⊕ Bool)) : ℕ × List (ℕ ⊕ Bool) :=
  (place i r.1, r.2.map (Sum.map (place i) id))

private theorem decodeRule_placeRule (i : ℕ) (r : ℕ × List (ℕ ⊕ Bool)) :
    EncodedCFG.decodeRule (placeRule i r) = mapRule (place i) (EncodedCFG.decodeRule r) := by
  simp only [EncodedCFG.decodeRule, placeRule, mapRule, List.map_map, ContextFreeRule.mk.injEq,
    true_and]
  refine List.map_congr_left fun s _ ↦ ?_
  cases s <;> rfl

/-- The word that follows the words of the grammar with number `i`: `ε`, `1101` or `1110`. -/
private def suffix : ℕ → List Bool
  | 0 => []
  | 1 => [true, true, false, true]
  | _ => [true, true, true, false]

/-- The start production for the grammar with number `i` and start nonterminal `s`. -/
private def startRule (i s : ℕ) : ℕ × List (ℕ ⊕ Bool) :=
  (0, .inl (place i s) :: (suffix i).map .inr)

/-- The grammar with productions `S → S₀ | S₁1101 | S₂1110`, where `S₀`, `S₁` and `S₂` are the start
nonterminals of disjoint copies of `baseGrammar`, `g` and `h`, and with the productions of these
copies. -/
private def mergeGrammar (g h : EncodedCFG Bool) : EncodedCFG Bool :=
  ⟨0, startRule 0 baseGrammar.start :: startRule 1 g.start :: startRule 2 h.start ::
    (baseGrammar.rules.map (placeRule 0) ++
      (g.rules.map (placeRule 1) ++ h.rules.map (placeRule 2)))⟩

/-- The grammar with number `i`. -/
private def part (g h : EncodedCFG Bool) : ℕ → EncodedCFG Bool
  | 0 => baseGrammar
  | 1 => g
  | _ => h

private theorem mem_rules_mergeGrammar {g h : EncodedCFG Bool} {e : ℕ × List (ℕ ⊕ Bool)} :
    e ∈ (mergeGrammar g h).rules ↔ ∃ i < 3, e = startRule i (part g h i).start ∨
      ∃ r ∈ (part g h i).rules, placeRule i r = e := by
  simp only [mergeGrammar, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (he | he | he | he | he | he)
    · exact ⟨0, by omega, Or.inl he⟩
    · exact ⟨1, by omega, Or.inl he⟩
    · exact ⟨2, by omega, Or.inl he⟩
    · exact ⟨0, by omega, Or.inr he⟩
    · exact ⟨1, by omega, Or.inr he⟩
    · exact ⟨2, by omega, Or.inr he⟩
  · rintro ⟨i, hi, he⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact he.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact he.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact he.elim (fun h ↦ Or.inr (Or.inr (Or.inl h))) fun h ↦
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- The languages of the nonterminals of `mergeGrammar g h`. -/
private def mergeValuation (g h : EncodedCFG Bool) : ℕ → Language Bool
  | 0 => {w | ∃ i < 3, ∃ u ∈ (part g h i).language, w = u ++ suffix i}
  | n + 1 => languageFrom (part g h (n % 3)).toCFG (n / 3)

private theorem mergeValuation_place (g h : EncodedCFG Bool) {i : ℕ} (hi : i < 3) :
    mergeValuation g h ∘ place i = languageFrom (part g h i).toCFG := by
  funext n
  have h₁ : (3 * n + i) % 3 = i := by omega
  have h₂ : (3 * n + i) / 3 = n := by omega
  change languageFrom (part g h ((3 * n + i) % 3)).toCFG ((3 * n + i) / 3) = _
  rw [h₂]
  exact congrArg (fun k ↦ languageFrom (part g h k).toCFG n) h₁

private theorem languageFrom_part_le (g h : EncodedCFG Bool) {i : ℕ} (hi : i < 3) (n : ℕ) :
    languageFrom (part g h i).toCFG n ≤ languageFrom (mergeGrammar g h).toCFG (place i n) := by
  intro w hw
  have := derives_map_of_forall_mem (G := (mergeGrammar g h).toCFG) (f := place i)
    (fun r hr ↦ by
      obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
      exact EncodedCFG.mem_toCFG_rules.2 ⟨_, mem_rules_mergeGrammar.2
        ⟨i, hi, Or.inr ⟨e, he, rfl⟩⟩, decodeRule_placeRule i e⟩)
    ((mem_languageFrom ..).1 hw)
  exact (mem_languageFrom ..).2 (by simpa using this)

/-- The words that the right-hand side of a start production denotes. -/
private theorem mem_evalForm_startRule {V : ℕ → Language Bool} {i s : ℕ} {w : List Bool} :
    w ∈ evalForm V (EncodedCFG.decodeRule (startRule i s)).output ↔
      ∃ u ∈ V (place i s), w = u ++ suffix i := by
  have h₁ : (EncodedCFG.decodeRule (startRule i s)).output =
      Symbol.nonterminal (place i s) :: (suffix i).map Symbol.terminal := by
    simp [EncodedCFG.decodeRule, startRule, EncodedCFG.decodeSymbol, Function.comp_def]
  rw [h₁, evalForm_cons, evalForm_map_terminal, evalSymbol_nonterminal, Language.mem_mul]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨by rintro ⟨_, rfl, e⟩; exact e.symm, fun e ↦ ⟨_, rfl, e.symm⟩⟩

private theorem isValuation_mergeValuation (g h : EncodedCFG Bool) :
    IsValuation (mergeGrammar g h).toCFG (mergeValuation g h) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
  obtain ⟨i, hi, rfl | ⟨e, he', rfl⟩⟩ := mem_rules_mergeGrammar.1 he
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_evalForm_startRule.1 hw
    exact ⟨i, hi, u, (congrFun (mergeValuation_place g h hi) _).le hu, rfl⟩
  · have hv := isValuation_languageFrom (g := (part g h i).toCFG) _
      (EncodedCFG.mem_toCFG_rules.2 ⟨e, he', rfl⟩)
    rw [← mergeValuation_place g h hi] at hv
    rw [decodeRule_placeRule, mapRule_output, evalForm_map]
    exact hv

private theorem mem_language_mergeGrammar {g h : EncodedCFG Bool} {w : List Bool} :
    w ∈ (mergeGrammar g h).language ↔
      ∃ i < 3, ∃ u ∈ (part g h i).language, w = u ++ suffix i := by
  refine ⟨fun hw ↦ language_le_of_valuation (isValuation_mergeValuation g h) hw, ?_⟩
  rintro ⟨i, hi, u, hu, rfl⟩
  exact isValuation_languageFrom (g := (mergeGrammar g h).toCFG) _
    (EncodedCFG.mem_toCFG_rules.2 ⟨_, mem_rules_mergeGrammar.2 ⟨i, hi, Or.inl rfl⟩, rfl⟩)
    (mem_evalForm_startRule.2 ⟨u, languageFrom_part_le g h hi _ hu, rfl⟩)

/-- `baseGrammar` generates the points with an address ending in `0` and mark `0`. -/
private theorem mem_language_baseGrammar {w : List Bool} :
    w ∈ baseGrammar.language ↔ ∃ u, w = point (u ++ [false]) false := by
  constructor
  · refine fun hw ↦ language_le_of_valuation (g := baseGrammar.toCFG)
      (V := fun _ ↦ {w | ∃ u, w = point (u ++ [false]) false}) (fun r hr v hv ↦ ?_) hw
    obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.1 hr
    simp only [baseGrammar, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, ⟨u, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hv
      exact ⟨false :: u, by simp [point]⟩
    · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, ⟨u, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hv
      exact ⟨true :: u, by simp [point]⟩
    · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
      exact ⟨[], rfl⟩
  · rintro ⟨u, rfl⟩
    have hv := isValuation_languageFrom (g := baseGrammar.toCFG)
    have hr : ∀ e ∈ baseGrammar.rules, EncodedCFG.decodeRule e ∈ baseGrammar.toCFG.rules :=
      fun e he ↦ EncodedCFG.mem_toCFG_rules.2 ⟨e, he, rfl⟩
    induction u with
    | nil =>
      exact hv _ (hr (0, [.inr false, .inr false, .inr false, .inr true]) (by simp [baseGrammar]))
        ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    | cons c u ih =>
      exact hv _ (hr (0, [.inr c, .inr c, .inl 0]) (by cases c <;> simp [baseGrammar]))
        ⟨_, rfl, _, ⟨_, rfl, _, ⟨_, ih, _, rfl, rfl⟩, rfl⟩, by simp [point]⟩

/-! ### The reduction -/

/-- The merged grammar of the two given grammars with every terminal doubled. -/
private def reduction (p : EncodedCFG Bool × EncodedCFG Bool) : EncodedCFG Bool :=
  mergeGrammar (EncodedCFG.mapTerminals twice p.1) (EncodedCFG.mapTerminals twice p.2)

private theorem isMerge_reduction (p : EncodedCFG Bool × EncodedCFG Bool) :
    IsMerge (reduction p).language p.1.language p.2.language := by
  intro x
  have hd : ∀ (g : EncodedCFG Bool) (w : List Bool),
      w ∈ (EncodedCFG.mapTerminals twice g).language ↔ ∃ u ∈ g.language, u.flatMap twice = w :=
    EncodedCFG.mem_language_mapTerminals twice
  rw [reduction, mem_language_mergeGrammar]
  constructor
  · rintro ⟨i, hi, w, hw, rfl⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · obtain ⟨u, rfl⟩ := mem_language_baseGrammar.1 hw
      exact Or.inl ⟨u, by simp [suffix]⟩
    · obtain ⟨u, hu, rfl⟩ := (hd _ _).1 hw
      exact Or.inr (Or.inl ⟨u, hu, (point_append_singleton ..).symm⟩)
    · obtain ⟨u, hu, rfl⟩ := (hd _ _).1 hw
      exact Or.inr (Or.inr ⟨u, hu, (point_append_singleton ..).symm⟩)
  · rintro (⟨u, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨0, by omega, _, mem_language_baseGrammar.2 ⟨u, rfl⟩, by simp [suffix]⟩
    · exact ⟨1, by omega, _, (hd _ _).2 ⟨u, hu, rfl⟩, point_append_singleton ..⟩
    · exact ⟨2, by omega, _, (hd _ _).2 ⟨u, hu, rfl⟩, point_append_singleton ..⟩

private theorem isMerge_baseGrammar : IsMerge baseGrammar.language 0 0 := by
  intro x
  simp [mem_language_baseGrammar, Language.notMem_zero]

/-- The order of the merged language is that of `baseGrammar` exactly when the two given languages
have no common word. -/
private theorem lexIsomorphic_reduction_iff (p : EncodedCFG Bool × EncodedCFG Bool) :
    LexIsomorphic (reduction p).language baseGrammar.language ↔
      ¬∃ w, w ∈ p.1.language ∧ w ∈ p.2.language := by
  have hbase : HasLexOrderTypeEta baseGrammar.language :=
    isMerge_baseGrammar.hasLexOrderTypeEta (by simp [Language.notMem_zero])
  refine ⟨?_, fun hp ↦ ((isMerge_reduction p).hasLexOrderTypeEta hp).lexIsomorphic hbase⟩
  rintro hiso ⟨w, h₁, h₂⟩
  exact (isMerge_reduction p).not_isLexDense h₁ h₂ (hiso.isLexDense_iff.2 hbase.isLexDense)

private theorem primrec_place (i : ℕ) : Primrec (place i) :=
  Primrec.succ.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const i))

private theorem primrec_placeRule (i : ℕ) : Primrec (placeRule i) := by
  have hs : Primrec (Sum.map (place i) (id : Bool → Bool)) :=
    (Primrec.sumCasesOn Primrec.id
      (Primrec.sumInl.comp ((primrec_place i).comp Primrec.snd)).to₂
      (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun s ↦ by cases s <;> rfl
  exact Primrec.pair ((primrec_place i).comp Primrec.fst)
    (Primrec.list_map Primrec.snd (hs.comp Primrec.snd).to₂)

private theorem primrec_startRule (i : ℕ) : Primrec (startRule i) :=
  Primrec.pair (Primrec.const 0) (Primrec.list_cons.comp
    (Primrec.sumInl.comp (primrec_place i)) (Primrec.const _))

private theorem primrec_mergeGrammar :
    Primrec fun p : EncodedCFG Bool × EncodedCFG Bool ↦ mergeGrammar p.1 p.2 := by
  have hr : ∀ i, Primrec fun g : EncodedCFG Bool ↦ g.rules.map (placeRule i) := fun i ↦
    Primrec.list_map EncodedCFG.primrec_rules ((primrec_placeRule i).comp Primrec.snd).to₂
  have hs : ∀ i, Primrec fun g : EncodedCFG Bool ↦ startRule i g.start := fun i ↦
    (primrec_startRule i).comp EncodedCFG.primrec_start
  exact EncodedCFG.primrec₂_mk.comp (Primrec.const 0)
    (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp ((hs 1).comp Primrec.fst)
      (Primrec.list_cons.comp ((hs 2).comp Primrec.snd) (Primrec.list_append.comp
        (Primrec.const _) (Primrec.list_append.comp ((hr 1).comp Primrec.fst)
          ((hr 2).comp Primrec.snd))))))

private theorem primrec_reduction : Primrec reduction :=
  have ht : Primrec (EncodedCFG.mapTerminals twice) :=
    EncodedCFG.primrec_mapTerminals (Primrec.dom_finite _)
  primrec_mergeGrammar.comp
    (Primrec.pair (ht.comp Primrec.fst) (ht.comp Primrec.snd))

/-- **Isomorphism with a right-linear grammar's lexicographic order is undecidable.** Let words over
$\{0,1\}$ be lists of booleans, $0$ being false and $1$ being true, ordered lexicographically
($<_\ell$, with $0 < 1$). No predicate $q$ of pairs of encoded grammars that a multi-stack Turing
machine decides satisfies $q(G, G') \iff (L(G), <_\ell) \cong (L(G'), <_\ell)$ for every pair of
encoded grammars $G, G'$ over $\{0,1\}$ with $G'$ right-linear (that is, in the right-hand side of
each production of $G'$, every symbol except possibly the last one is a terminal), where $L(G)$ and
$L(G')$ are the languages that $G$ and $G'$ generate from their start nonterminals, and $\cong$
means isomorphic. The machine halts on every input; its answers on pairs whose second grammar is not
right-linear are unconstrained.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.4, in the numbering of that version. -/
public theorem not_tm2Decidable_lexIsomorphic_rightLinear :
    ¬∃ q : EncodedCFG Bool × EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g g' : EncodedCFG Bool, IsRightLinear g'.toCFG →
        (q (g, g') ↔ LexIsomorphic g.language g'.language) := by
  rintro ⟨q, hq, h⟩
  refine not_tm2Decidable_overlap_bool (tm2Decidable_of_manyOneReducible
    (q := fun p ↦ ¬q p) ⟨fun p ↦ (reduction p, baseGrammar),
      (Primrec.pair primrec_reduction (Primrec.const _)).to_comp, fun p ↦ ?_⟩ hq.not)
  change (∃ w, w ∈ p.1.language ∧ w ∈ p.2.language) ↔ ¬q (reduction p, baseGrammar)
  rw [h _ _ isRightLinear_baseGrammar, lexIsomorphic_reduction_iff, not_not]

end Cslib.Decidability
