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
import CSLibExt.Computability.Decidability.Closure

set_option autoImplicit false

/-!
# Density of context-free lexicographic orders is undecidable on prefix grammars

A context-free grammar is a prefix grammar when the language generated from each of its
nonterminals is prefix-free. This module proves that no multi-stack Turing machine that halts on
every input decides, correctly on all prefix grammars over $\{0,1\}$, whether the generated language
is dense in the lexicographic order.

## Main results

* `Cslib.Decidability.not_tm2Decidable_isLexDense_prefixGrammar`: density of the lexicographic
  order is undecidable as a promise problem on prefix grammars.

## The proof

The proof reduces the Post correspondence problem over $\{0,1\}$. For a list $P$ of dominoes, a
grammar generates the words $c(s)\,0\,k(t(s))\,0\,x$ with $x \in X_0$ and the words
$c(s)\,0\,k(b(s))\,0\,x$ with $x \in X_1$, where $s$ runs over the nonempty sequences of dominoes of
$P$. Here $c(s)$ joins the unary codes of the dominoes of $s$, $t(s)$ and $b(s)$ are the top and the
bottom word of $s$, $k(w)$ writes the reversal of $w$ with a $1$ before each letter, and $X_i$ is
the language $(00 \cup 11)^*01$ with its word $01$ replaced by $01i$.

* The codes can be read off from left to right, so the grammar is a prefix grammar for every $P$.
* $X_0$ and $X_1$ are dense without least or greatest word. If $P$ has no solution, then the
  beginning $c(s)\,0\,k(\cdot)\,0$ of a word determines $s$ and the side, so the generated language
  is a sum of such orders, and it is dense when $P$ is nonempty.
* If $s$ is a solution, then the words with beginning $c(s)\,0\,k(t(s))\,0$ and ends $010$ and $011$
  both belong to the language, and no word of the language lies between them.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  Theorems 3.3 and 3.4, Remark 2.1 and the definitions of Section 2, in the numbering of that
  version.
-/

public section

namespace Cslib.Decidability

open Cslib.Language Post

/-! ### A dense prefix-free language and a variant with a marked centre -/

/-- For $x = x_1 \cdots x_n$, the word $x_1x_1 \cdots x_nx_n01$ when $n > 0$, and the word $01e$
when $n = 0$. -/
private def pairWord (e : List Bool) : List Bool → List Bool
  | [] => false :: true :: e
  | b :: x => b :: b :: pairWord [] x

private theorem pairWord_nil_lt_cons {e e' x : List Bool} {b : Bool} :
    pairWord e [] < pairWord e' (b :: x) ↔ b = true := by
  cases b <;> simp [pairWord, List.cons_lt_cons_iff]

private theorem pairWord_cons_lt_nil {e e' x : List Bool} {b : Bool} :
    pairWord e (b :: x) < pairWord e' [] ↔ b = false := by
  cases b <;> simp [pairWord, List.cons_lt_cons_iff]

private theorem pairWord_cons_lt_cons {e e' x y : List Bool} {b c : Bool} :
    pairWord e (b :: x) < pairWord e' (c :: y) ↔
      b < c ∨ b = c ∧ pairWord [] x < pairWord [] y := by
  cases b <;> cases c <;> simp [pairWord, List.cons_lt_cons_iff]

private theorem pairWord_lt_append_true (e x : List Bool) :
    pairWord e x < pairWord e (x ++ [true]) := by
  induction x generalizing e with
  | nil => exact pairWord_nil_lt_cons.mpr rfl
  | cons b x ih => exact pairWord_cons_lt_cons.mpr (Or.inr ⟨rfl, ih []⟩)

private theorem pairWord_append_false_lt (e x : List Bool) :
    pairWord e (x ++ [false]) < pairWord e x := by
  induction x generalizing e with
  | nil => exact pairWord_cons_lt_nil.mpr rfl
  | cons b x ih => exact pairWord_cons_lt_cons.mpr (Or.inr ⟨rfl, ih []⟩)

private theorem exists_pairWord_between {e x y : List Bool} (h : pairWord e x < pairWord e y) :
    ∃ z, pairWord e x < pairWord e z ∧ pairWord e z < pairWord e y := by
  induction x generalizing e y with
  | nil =>
    cases y with
    | nil => exact absurd h (lt_irrefl _)
    | cons c y =>
      obtain rfl := pairWord_nil_lt_cons.mp h
      exact ⟨true :: (y ++ [false]), pairWord_nil_lt_cons.mpr rfl,
        pairWord_append_false_lt e (true :: y)⟩
  | cons b x ih =>
    cases y with
    | nil =>
      obtain rfl := pairWord_cons_lt_nil.mp h
      exact ⟨false :: (x ++ [true]), pairWord_lt_append_true e (false :: x),
        pairWord_cons_lt_nil.mpr rfl⟩
    | cons c y =>
      rcases pairWord_cons_lt_cons.mp h with hbc | ⟨rfl, hxy⟩
      · obtain ⟨rfl, rfl⟩ := Bool.lt_iff.mp hbc
        exact ⟨[], pairWord_cons_lt_nil.mpr rfl, pairWord_nil_lt_cons.mpr rfl⟩
      · obtain ⟨z, hxz, hzy⟩ := ih hxy
        exact ⟨b :: z, pairWord_cons_lt_cons.mpr (Or.inr ⟨rfl, hxz⟩),
          pairWord_cons_lt_cons.mpr (Or.inr ⟨rfl, hzy⟩)⟩

private theorem pairWord_eq_of_prefix {e e' x y : List Bool} (he : e.length = e'.length)
    (h : pairWord e x <+: pairWord e' y) : pairWord e x = pairWord e' y := by
  induction x generalizing e e' y with
  | nil =>
    cases y with
    | nil =>
      simp only [pairWord, List.cons_prefix_cons, true_and] at h
      rw [h.eq_of_length he]
    | cons c y => cases c <;> simp [pairWord] at h
  | cons b x ih =>
    cases y with
    | nil => cases b <;> simp [pairWord] at h
    | cons c y =>
      simp only [pairWord, List.cons_prefix_cons] at h
      obtain ⟨rfl, -, h⟩ := h
      simp only [pairWord, ih rfl h]

/-! ### Comparing words with given beginnings -/

private theorem append_lt_append_cases {w w' u u' : List Bool} (h : w ++ u < w' ++ u') :
    w <+: w' ∨ w' <+: w ∨ ∀ v v' : List Bool, w ++ v < w' ++ v' := by
  induction w generalizing w' with
  | nil => exact Or.inl List.nil_prefix
  | cons a w ih =>
    cases w' with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons b w' =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at h
      rcases h with hab | ⟨rfl, h⟩
      · exact Or.inr (Or.inr fun v v' ↦ List.cons_lt_cons_iff.mpr (Or.inl hab))
      · rcases ih h with h | h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · exact Or.inr (Or.inr fun v v' ↦ List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h v v'⟩))

private theorem prefix_of_between {p z : List Bool} (h₁ : p ++ [false] < z)
    (h₂ : z < p ++ [true]) : p ++ [false] <+: z := by
  induction p generalizing z with
  | nil =>
    cases z with
    | nil => exact absurd h₁ (List.not_lt_nil _)
    | cons c z => cases c <;> simp_all [List.cons_lt_cons_iff]
  | cons a p ih =>
    cases z with
    | nil => exact absurd h₁ (List.not_lt_nil _)
    | cons c z =>
      simp only [List.cons_append, List.cons_lt_cons_iff] at h₁ h₂
      rcases h₁ with hac | ⟨rfl, h₁⟩
      · rcases h₂ with hca | ⟨rfl, -⟩
        · exact absurd (hac.trans hca) (lt_irrefl _)
        · exact absurd hac (lt_irrefl _)
      · rcases h₂ with hca | ⟨-, h₂⟩
        · exact absurd hca (lt_irrefl _)
        · exact List.cons_prefix_cons.mpr ⟨rfl, ih h₁ h₂⟩

/-! ### Words of domino sequences -/

/-- The code $1^{n+1}0$ of a domino with number $n$. -/
private def dominoCode (d : Domino Bool) : List Bool :=
  unaryCode (fun d : Domino Bool ↦ Encodable.encode d + 1) d

/-- The word $1c_1 \cdots 1c_n$ for $c_1 \cdots c_n$. -/
private def letterCode (w : List Bool) : List Bool := w.flatMap fun c ↦ [true, c]

/-- The top word of a domino for `false` and its bottom word for `true`. -/
private def side (b : Bool) (d : Domino Bool) : List Bool := cond b d.2 d.1

/-- The codes of the dominoes of a sequence, a separator, and the code of the reversed top or
bottom word of the sequence. -/
private def sideWord (b : Bool) (s : List (Domino Bool)) : List Bool :=
  s.flatMap dominoCode ++ false :: letterCode (s.flatMap (side b)).reverse

private theorem dominoes_append_eq {s s' : List (Domino Bool)} {u u' : List Bool}
    (h : s.flatMap dominoCode ++ false :: u = s'.flatMap dominoCode ++ false :: u') :
    s = s' ∧ u = u' := by
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil => simpa using h
    | cons d s' => simp [dominoCode, unaryCode, List.replicate_succ] at h
  | cons d s ih =>
    cases s' with
    | nil => simp [dominoCode, unaryCode, List.replicate_succ] at h
    | cons d' s' =>
      simp only [List.flatMap_cons, dominoCode, unaryCode, List.append_assoc, List.cons_append,
        List.nil_append] at h
      obtain ⟨hd, h⟩ := eq_of_replicate_true_append h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨by rw [Encodable.encode_injective (Nat.add_right_cancel hd)], rfl⟩

private theorem letters_append_eq {w w' u u' : List Bool}
    (h : letterCode w ++ false :: u = letterCode w' ++ false :: u') : w = w' ∧ u = u' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => simpa [letterCode] using h
    | cons c w' => simp [letterCode] at h
  | cons c w ih =>
    cases w' with
    | nil => simp [letterCode] at h
    | cons c' w' =>
      simp only [letterCode, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

private theorem sideWord_append_eq {b b' : Bool} {s s' : List (Domino Bool)} {u u' : List Bool}
    (h : sideWord b s ++ false :: u = sideWord b' s' ++ false :: u') :
    s = s' ∧ s.flatMap (side b) = s'.flatMap (side b') ∧ u = u' := by
  simp only [sideWord, List.append_assoc, List.cons_append] at h
  obtain ⟨rfl, h⟩ := dominoes_append_eq h
  obtain ⟨hflat, rfl⟩ := letters_append_eq h
  exact ⟨rfl, List.reverse_injective hflat, rfl⟩

private theorem sideWord_singleton (b : Bool) (d : Domino Bool) :
    sideWord b [d] = dominoCode d ++ false :: letterCode (side b d).reverse := by
  simp [sideWord]

private theorem sideWord_cons (b : Bool) (d : Domino Bool) (s : List (Domino Bool)) :
    sideWord b (d :: s) = dominoCode d ++ (sideWord b s ++ letterCode (side b d).reverse) := by
  simp [sideWord, letterCode]

/-! ### The grammar of an instance -/

/-- A terminal word as the right-hand side of an encoded production. -/
private def terminals (w : List Bool) : List (ℕ ⊕ Bool) := w.map Sum.inr

/-- For each domino $d$ of $P$ with code $c$ and with $v$ the code of its reversed top or bottom
word, the productions $A \to c\,A\,v$ and $A \to c\,0\,v$. -/
private def sideRules (b : Bool) (A : ℕ) (P : List (Domino Bool)) :
    List (ℕ × List (ℕ ⊕ Bool)) :=
  P.flatMap fun d ↦
    [(A, terminals (dominoCode d) ++ Sum.inl A :: terminals (letterCode (side b d).reverse)),
      (A, terminals (dominoCode d) ++ Sum.inr false :: terminals (letterCode (side b d).reverse))]

/-- The productions $A \to 01e$, $A \to 00D$ and $A \to 11D$, where $D$ is nonterminal $5$. -/
private def pairRules (A : ℕ) (e : List Bool) : List (ℕ × List (ℕ ⊕ Bool)) :=
  [(A, terminals (false :: true :: e)), (A, [Sum.inr false, Sum.inr false, Sum.inl 5]),
    (A, [Sum.inr true, Sum.inr true, Sum.inl 5])]

/-- The productions that do not depend on the instance. -/
private def fixedRules : List (ℕ × List (ℕ ⊕ Bool)) :=
  (0, [Sum.inl 1, Sum.inr false, Sum.inl 3]) :: (0, [Sum.inl 2, Sum.inr false, Sum.inl 4]) ::
    (pairRules 3 [false] ++ pairRules 4 [true] ++ pairRules 5 [])

/-- The grammar of an instance: nonterminal $0$ is the start, $1$ and $2$ generate the words of the
top and of the bottom side, and $3$, $4$ and $5$ generate the dense languages. -/
private def densityGrammar (P : List (Domino Bool)) : EncodedCFG Bool :=
  ⟨0, fixedRules ++ (sideRules false 1 P ++ sideRules true 2 P)⟩

/-- The words that nonterminals $1$ (for `false`) and $2$ (for `true`) generate. -/
private def sideLanguage (P : List (Domino Bool)) (b : Bool) : Language Bool :=
  {w | ∃ s, s ≠ [] ∧ (∀ d ∈ s, d ∈ P) ∧ w = sideWord b s}

/-- The words that nonterminals $3$, $4$ and $5$ generate. -/
private def pairLanguage (e : List Bool) : Language Bool := {w | ∃ x, w = pairWord e x}

/-- The words that the start nonterminal generates. -/
private def startLanguage (P : List (Domino Bool)) : Language Bool :=
  {w | ∃ b s x, s ≠ [] ∧ (∀ d ∈ s, d ∈ P) ∧ w = sideWord b s ++ false :: pairWord [b] x}

/-- The language of each nonterminal of the grammar of an instance. -/
private def valuation (P : List (Domino Bool)) : ℕ → Language Bool
  | 0 => startLanguage P
  | 1 => sideLanguage P false
  | 2 => sideLanguage P true
  | 3 => pairLanguage [false]
  | 4 => pairLanguage [true]
  | 5 => pairLanguage []
  | _ => ⊥

/-- The interpretation of an encoded right-hand side under an assignment of languages to the
nonterminals. -/
private def evalRhs (V : ℕ → Language Bool) (u : List (ℕ ⊕ Bool)) : Language Bool :=
  evalForm V (u.map EncodedCFG.decodeSymbol)

section Forms

variable {V : ℕ → Language Bool}

private theorem mem_evalRhs_terminal {a : Bool} {u : List (ℕ ⊕ Bool)} {w : List Bool} :
    w ∈ evalRhs V (Sum.inr a :: u) ↔
      ∃ z ∈ evalRhs V u, a :: z = w := by
  simp only [evalRhs, List.map_cons, EncodedCFG.decodeSymbol, evalForm_cons, evalSymbol_terminal,
    Language.mem_mul]
  constructor
  · rintro ⟨x, rfl, z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨[a], rfl, z, hz, rfl⟩

private theorem mem_evalRhs_nonterminal {A : ℕ} {u : List (ℕ ⊕ Bool)} {w : List Bool} :
    w ∈ evalRhs V (Sum.inl A :: u) ↔
      ∃ y ∈ V A, ∃ z ∈ evalRhs V u, y ++ z = w := by
  simp only [evalRhs, List.map_cons, EncodedCFG.decodeSymbol, evalForm_cons, evalSymbol_nonterminal,
    Language.mem_mul]

private theorem mem_evalRhs_nil {w : List Bool} :
    w ∈ evalRhs V [] ↔ w = [] := by
  simp [evalRhs, Language.mem_one]

private theorem mem_evalRhs_terminals_append {v w : List Bool} {u : List (ℕ ⊕ Bool)} :
    w ∈ evalRhs V (terminals v ++ u) ↔
      ∃ z ∈ evalRhs V u, v ++ z = w := by
  induction v generalizing w with
  | nil => simp [terminals]
  | cons a v ih =>
    change w ∈ evalRhs V (Sum.inr a :: (terminals v ++ u)) ↔ _
    rw [mem_evalRhs_terminal]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := ih.mp hz
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨v ++ y, ih.mpr ⟨y, hy, rfl⟩, rfl⟩

private theorem mem_evalRhs_terminals {v w : List Bool} :
    w ∈ evalRhs V (terminals v) ↔ w = v := by
  have h := mem_evalRhs_terminals_append (V := V) (v := v) (w := w) (u := [])
  rw [List.append_nil] at h
  rw [h]
  simp [mem_evalRhs_nil, eq_comm]

end Forms

private theorem evalRhs_pairRules_le {P : List (Domino Bool)} {A : ℕ} {e : List Bool}
    (hA : valuation P A = pairLanguage e) {r : ℕ × List (ℕ ⊕ Bool)} (hr : r ∈ pairRules A e) :
    evalRhs (valuation P) r.2 ≤ valuation P r.1 := by
  intro w (hw : w ∈ evalRhs (valuation P) r.2)
  simp only [pairRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [mem_evalRhs_terminals.mp hw, hA]
    exact ⟨[], rfl⟩
  · simp only [mem_evalRhs_terminal, mem_evalRhs_nonterminal, mem_evalRhs_nil] at hw
    obtain ⟨_, ⟨_, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    rw [hA]
    exact ⟨false :: x, by simp [pairWord]⟩
  · simp only [mem_evalRhs_terminal, mem_evalRhs_nonterminal, mem_evalRhs_nil] at hw
    obtain ⟨_, ⟨_, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    rw [hA]
    exact ⟨true :: x, by simp [pairWord]⟩

private theorem evalRhs_sideRules_le {P : List (Domino Bool)} {A : ℕ} {b : Bool}
    (hA : valuation P A = sideLanguage P b) {r : ℕ × List (ℕ ⊕ Bool)}
    (hr : r ∈ sideRules b A P) :
    evalRhs (valuation P) r.2 ≤ valuation P r.1 := by
  intro w (hw : w ∈ evalRhs (valuation P) r.2)
  obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨_, hz, rfl⟩ := mem_evalRhs_terminals_append.mp hw
    obtain ⟨y, hy, z, hz', rfl⟩ := mem_evalRhs_nonterminal.mp hz
    obtain rfl := mem_evalRhs_terminals.mp hz'
    rw [hA] at hy ⊢
    obtain ⟨s, hs, hsP, rfl⟩ := hy
    exact ⟨d :: s, List.cons_ne_nil _ _, List.forall_mem_cons.mpr ⟨hd, hsP⟩,
      (sideWord_cons b d s).symm⟩
  · obtain ⟨_, hz, rfl⟩ := mem_evalRhs_terminals_append.mp hw
    obtain ⟨z, hz', rfl⟩ := mem_evalRhs_terminal.mp hz
    obtain rfl := mem_evalRhs_terminals.mp hz'
    rw [hA]
    exact ⟨[d], List.cons_ne_nil _ _, by simpa using hd, (sideWord_singleton b d).symm⟩

private theorem isValuation_valuation (P : List (Domino Bool)) :
    IsValuation (densityGrammar P).toCFG (valuation P) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := EncodedCFG.mem_toCFG_rules.mp hr
  change evalRhs (valuation P) e.2 ≤ valuation P e.1
  simp only [densityGrammar, fixedRules, List.cons_append, List.mem_cons, List.mem_append] at he
  rcases he with rfl | rfl | ((he | he) | he) | he | he
  · intro w (hw : w ∈ evalRhs (valuation P) _)
    simp only [mem_evalRhs_terminal, mem_evalRhs_nonterminal, mem_evalRhs_nil] at hw
    obtain ⟨_, ⟨s, hs, hsP, rfl⟩, _, ⟨_, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨false, s, x, hs, hsP, by simp⟩
  · intro w (hw : w ∈ evalRhs (valuation P) _)
    simp only [mem_evalRhs_terminal, mem_evalRhs_nonterminal, mem_evalRhs_nil] at hw
    obtain ⟨_, ⟨s, hs, hsP, rfl⟩, _, ⟨_, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    exact ⟨true, s, x, hs, hsP, by simp⟩
  · exact evalRhs_pairRules_le rfl he
  · exact evalRhs_pairRules_le rfl he
  · exact evalRhs_pairRules_le rfl he
  · exact evalRhs_sideRules_le rfl he
  · exact evalRhs_sideRules_le rfl he

private theorem languageFrom_le_valuation (P : List (Domino Bool)) (A : ℕ) :
    languageFrom (densityGrammar P).toCFG A ≤ valuation P A := by
  intro w hw
  have h := evalForm_le_of_derives (isValuation_valuation P) (mem_languageFrom.mp hw)
  rw [evalForm_map_terminal] at h
  simpa using h rfl

/-- The words derivable from a nonterminal are closed under each production. -/
private theorem mem_languageFrom_of_rule {g : EncodedCFG Bool} {r : ℕ × List (ℕ ⊕ Bool)}
    (hr : r ∈ g.rules) {w : List Bool}
    (hw : w ∈ evalRhs (languageFrom g.toCFG) r.2) :
    w ∈ languageFrom g.toCFG r.1 :=
  isValuation_languageFrom _ (EncodedCFG.mem_toCFG_rules.mpr ⟨r, hr, rfl⟩) hw

private theorem pairWord_mem_languageFrom {g : EncodedCFG Bool} {A : ℕ} {e : List Bool}
    (hA : ∀ r ∈ pairRules A e, r ∈ g.rules) (h5 : ∀ r ∈ pairRules 5 [], r ∈ g.rules)
    (x : List Bool) : pairWord e x ∈ languageFrom g.toCFG A := by
  induction x generalizing A e with
  | nil => exact mem_languageFrom_of_rule (hA (A, terminals (false :: true :: e))
      (by simp [pairRules])) (mem_evalRhs_terminals.mpr rfl)
  | cons b x ih =>
    refine mem_languageFrom_of_rule (r := (A, [Sum.inr b, Sum.inr b, Sum.inl 5]))
      (hA _ (by cases b <;> simp [pairRules])) ?_
    exact mem_evalRhs_terminal.mpr ⟨_, mem_evalRhs_terminal.mpr ⟨_,
      mem_evalRhs_nonterminal.mpr ⟨_, ih h5, [], mem_evalRhs_nil.mpr rfl, List.append_nil _⟩,
      rfl⟩, rfl⟩

private theorem sideWord_mem_languageFrom {g : EncodedCFG Bool} {P : List (Domino Bool)} {A : ℕ}
    {b : Bool} (hA : ∀ r ∈ sideRules b A P, r ∈ g.rules) {s : List (Domino Bool)} (hs : s ≠ [])
    (hsP : ∀ d ∈ s, d ∈ P) : sideWord b s ∈ languageFrom g.toCFG A := by
  induction s with
  | nil => exact absurd rfl hs
  | cons d s ih =>
    obtain ⟨hd, hsP⟩ := List.forall_mem_cons.mp hsP
    rcases eq_or_ne s [] with rfl | hs'
    · rw [sideWord_singleton]
      refine mem_languageFrom_of_rule (hA (A, terminals (dominoCode d) ++
        Sum.inr false :: terminals (letterCode (side b d).reverse))
        (List.mem_flatMap.mpr ⟨d, hd, by simp⟩)) ?_
      exact mem_evalRhs_terminals_append.mpr ⟨_, mem_evalRhs_terminal.mpr
        ⟨_, mem_evalRhs_terminals.mpr rfl, rfl⟩, rfl⟩
    · rw [sideWord_cons]
      refine mem_languageFrom_of_rule (hA (A, terminals (dominoCode d) ++
        Sum.inl A :: terminals (letterCode (side b d).reverse))
        (List.mem_flatMap.mpr ⟨d, hd, by simp⟩)) ?_
      exact mem_evalRhs_terminals_append.mpr ⟨_, mem_evalRhs_nonterminal.mpr
        ⟨_, ih hs' hsP, _, mem_evalRhs_terminals.mpr rfl, rfl⟩, rfl⟩

private theorem language_densityGrammar (P : List (Domino Bool)) :
    (densityGrammar P).language = startLanguage P := by
  refine le_antisymm (languageFrom_le_valuation P 0) ?_
  rintro w ⟨b, s, x, hs, hsP, rfl⟩
  have h5 : ∀ r ∈ pairRules 5 [], r ∈ (densityGrammar P).rules := fun r hr ↦ by
    simp [densityGrammar, fixedRules, hr]
  cases b with
  | false =>
    refine mem_languageFrom_of_rule (g := densityGrammar P)
      (r := (0, [Sum.inl 1, Sum.inr false, Sum.inl 3])) (by simp [densityGrammar, fixedRules]) ?_
    refine mem_evalRhs_nonterminal.mpr ⟨_, sideWord_mem_languageFrom (P := P) (b := false)
      (fun r hr ↦ by simp [densityGrammar, hr]) hs hsP, _, mem_evalRhs_terminal.mpr ⟨_,
      mem_evalRhs_nonterminal.mpr ⟨_, pairWord_mem_languageFrom (e := [false])
        (fun r hr ↦ by simp [densityGrammar, fixedRules, hr]) h5 x, [], mem_evalRhs_nil.mpr rfl,
        List.append_nil _⟩, rfl⟩, rfl⟩
  | true =>
    refine mem_languageFrom_of_rule (g := densityGrammar P)
      (r := (0, [Sum.inl 2, Sum.inr false, Sum.inl 4])) (by simp [densityGrammar, fixedRules]) ?_
    refine mem_evalRhs_nonterminal.mpr ⟨_, sideWord_mem_languageFrom (P := P) (b := true)
      (fun r hr ↦ by simp [densityGrammar, hr]) hs hsP, _, mem_evalRhs_terminal.mpr ⟨_,
      mem_evalRhs_nonterminal.mpr ⟨_, pairWord_mem_languageFrom (e := [true])
        (fun r hr ↦ by simp [densityGrammar, fixedRules, hr]) h5 x, [], mem_evalRhs_nil.mpr rfl,
        List.append_nil _⟩, rfl⟩, rfl⟩

/-! ### The grammar is a prefix grammar -/

private theorem isPrefixFree_pairLanguage (e : List Bool) :
    InformationTheory.IsPrefixFree (pairLanguage e) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact pairWord_eq_of_prefix rfl h

private theorem isPrefixFree_sideLanguage (P : List (Domino Bool)) (b : Bool) :
    InformationTheory.IsPrefixFree (sideLanguage P b) := by
  rintro _ ⟨s, -, -, rfl⟩ _ ⟨s', -, -, rfl⟩ ⟨t, h⟩
  simp only [sideWord, List.append_assoc, List.cons_append] at h
  obtain ⟨rfl, -⟩ := dominoes_append_eq h
  rfl

private theorem isPrefixFree_startLanguage (P : List (Domino Bool)) :
    InformationTheory.IsPrefixFree (startLanguage P) := by
  rintro _ ⟨b, s, x, -, -, rfl⟩ _ ⟨b', s', x', -, -, rfl⟩ ⟨t, h⟩
  rw [List.append_assoc, List.cons_append] at h
  obtain ⟨rfl, hflat, h⟩ := sideWord_append_eq h
  rw [pairWord_eq_of_prefix (e := [b]) (e' := [b']) rfl ⟨t, h⟩, sideWord, sideWord, hflat]

private theorem isPrefixGrammar_densityGrammar (P : List (Domino Bool)) :
    IsPrefixGrammar (densityGrammar P).toCFG := by
  intro A
  refine InformationTheory.IsPrefixFree.anti ?_ (languageFrom_le_valuation P A)
  match A with
  | 0 => exact isPrefixFree_startLanguage P
  | 1 => exact isPrefixFree_sideLanguage P false
  | 2 => exact isPrefixFree_sideLanguage P true
  | 3 => exact isPrefixFree_pairLanguage [false]
  | 4 => exact isPrefixFree_pairLanguage [true]
  | 5 => exact isPrefixFree_pairLanguage []
  | _ + 6 => exact fun _ hu ↦ hu.elim

/-! ### Density of the generated language -/

private theorem top_eq_bottom_of_flatMap_side_eq {b b' : Bool} {s : List (Domino Bool)}
    (h : s.flatMap (side b) = s.flatMap (side b')) (hbb : b ≠ b') : top s = bottom s := by
  cases b <;> cases b'
  · exact absurd rfl hbb
  · exact h
  · exact h.symm
  · exact absurd rfl hbb

private theorem startWord_lt {b : Bool} {s : List (Domino Bool)} {x y : List Bool}
    (h : pairWord [b] x < pairWord [b] y) :
    sideWord b s ++ false :: pairWord [b] x < sideWord b s ++ false :: pairWord [b] y :=
  List.append_left_lt (List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, h⟩))

private theorem exists_startLanguage_between {P : List (Domino Bool)} (hP : ¬PCP P)
    {u v : List Bool} (hu : u ∈ startLanguage P) (hv : v ∈ startLanguage P) (huv : u < v) :
    ∃ w ∈ startLanguage P, u < w ∧ w < v := by
  obtain ⟨b, s, x, hs, hsP, rfl⟩ := hu
  obtain ⟨b', s', x', hs', hsP', rfl⟩ := hv
  have key : s = s' → s.flatMap (side b) = s'.flatMap (side b') →
      ∃ w ∈ startLanguage P, sideWord b s ++ false :: pairWord [b] x < w ∧
        w < sideWord b' s' ++ false :: pairWord [b'] x' := by
    rintro rfl hflat
    obtain rfl : b = b' := by
      by_contra hbb
      exact hP ⟨s, hs, hsP, top_eq_bottom_of_flatMap_side_eq hflat hbb⟩
    have hlt : pairWord [b] x < pairWord [b] x' := by
      rcases lt_trichotomy (pairWord [b] x) (pairWord [b] x') with h | h | h
      · exact h
      · rw [h] at huv
        exact absurd huv (lt_irrefl _)
      · exact absurd (huv.trans (startWord_lt h)) (lt_irrefl _)
    obtain ⟨z, h₁, h₂⟩ := exists_pairWord_between hlt
    exact ⟨_, ⟨b, s, z, hs, hsP, rfl⟩, startWord_lt h₁, startWord_lt h₂⟩
  have e : ∀ (c : Bool) (t : List (Domino Bool)) (y : List Bool),
      sideWord c t ++ false :: y = (sideWord c t ++ [false]) ++ y := by simp
  rw [e b, e b'] at huv
  rcases append_lt_append_cases huv with ⟨t, h⟩ | ⟨t, h⟩ | h
  · rw [List.append_assoc, List.cons_append] at h
    obtain ⟨hs, hflat, -⟩ := sideWord_append_eq h
    exact key hs hflat
  · rw [List.append_assoc, List.cons_append] at h
    obtain ⟨hs, hflat, -⟩ := sideWord_append_eq h
    exact key hs.symm hflat.symm
  · refine ⟨_, ⟨b, s, x ++ [true], hs, hsP, rfl⟩,
      startWord_lt (pairWord_lt_append_true [b] x), ?_⟩
    rw [e b, e b']
    exact h _ _

private theorem isLexDense_densityGrammar_iff {P : List (Domino Bool)} (hne : P ≠ []) :
    IsLexDense (densityGrammar P).language ↔ ¬PCP P := by
  rw [language_densityGrammar]
  constructor
  · rintro ⟨-, hdense⟩ ⟨s, hs, hsP, htb⟩
    have hside : sideWord true s = sideWord false s := by
      change s.flatMap (side false) = s.flatMap (side true) at htb
      rw [sideWord, sideWord, htb]
    have e : ∀ b : Bool, sideWord b s ++ false :: pairWord [b] [] =
        (sideWord false s ++ [false, false, true]) ++ [b] := by
      intro b
      cases b
      · simp [pairWord]
      · simp [pairWord, hside]
    have hmem : ∀ b : Bool,
        (sideWord false s ++ [false, false, true]) ++ [b] ∈ startLanguage P :=
      fun b ↦ ⟨b, s, [], hs, hsP, (e b).symm⟩
    have hlt : (⟨_, hmem false⟩ : {w // w ∈ startLanguage P}) < ⟨_, hmem true⟩ :=
      Subtype.mk_lt_mk.mpr (List.append_left_lt (by decide))
    obtain ⟨⟨z, hz⟩, h₁, h₂⟩ := hdense.dense _ _ hlt
    have hpre := prefix_of_between (Subtype.mk_lt_mk.mp h₁) (Subtype.mk_lt_mk.mp h₂)
    have heq := isPrefixFree_startLanguage P _ (hmem false) _ hz hpre
    exact absurd (heq ▸ Subtype.mk_lt_mk.mp h₁) (lt_irrefl _)
  · intro hP
    refine ⟨?_, ⟨?_⟩⟩
    · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil P hne
      have hmem : ∀ x : List Bool,
          sideWord false [d] ++ false :: pairWord [false] x ∈ startLanguage P := fun x ↦
        ⟨false, [d], x, List.cons_ne_nil _ _, by simpa using hd, rfl⟩
      exact ⟨⟨_, hmem []⟩, ⟨_, hmem [true]⟩, fun h ↦
        (startWord_lt (pairWord_lt_append_true [false] [])).ne (Subtype.mk.inj h)⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      obtain ⟨w, hw, h₁, h₂⟩ := exists_startLanguage_between hP hu hv (Subtype.mk_lt_mk.mp huv)
      exact ⟨⟨w, hw⟩, Subtype.mk_lt_mk.mpr h₁, Subtype.mk_lt_mk.mpr h₂⟩

/-! ### The reduction is computable -/

private theorem primrec_terminals : Primrec terminals :=
  Primrec.list_map Primrec.id (Primrec.sumInr.comp Primrec.snd).to₂

private theorem primrec_dominoCode : Primrec dominoCode :=
  primrec_unaryCode (Primrec.succ.comp Primrec.encode)

private theorem primrec_letterCode : Primrec letterCode :=
  Primrec.list_flatMap Primrec.id
    (Primrec.list_cons.comp (Primrec.const true)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂

private theorem primrec_side (b : Bool) : Primrec (side b) := by
  cases b
  · exact Primrec.fst
  · exact Primrec.snd

private theorem primrec_sideRules (b : Bool) (A : ℕ) : Primrec (sideRules b A) := by
  have hc : Primrec fun p : List (Domino Bool) × Domino Bool ↦ terminals (dominoCode p.2) :=
    primrec_terminals.comp (primrec_dominoCode.comp Primrec.snd)
  have hv : Primrec fun p : List (Domino Bool) × Domino Bool ↦
      terminals (letterCode (side b p.2).reverse) :=
    primrec_terminals.comp (primrec_letterCode.comp
      (Primrec.list_reverse.comp ((primrec_side b).comp Primrec.snd)))
  have hr : ∀ a : ℕ ⊕ Bool, Primrec fun p : List (Domino Bool) × Domino Bool ↦
      (A, terminals (dominoCode p.2) ++ a :: terminals (letterCode (side b p.2).reverse)) :=
    fun a ↦ Primrec.pair (Primrec.const A)
      (Primrec.list_append.comp hc (Primrec.list_cons.comp (Primrec.const a) hv))
  exact Primrec.list_flatMap Primrec.id (Primrec.list_cons.comp (hr (Sum.inl A))
    (Primrec.list_cons.comp (hr (Sum.inr false)) (Primrec.const []))).to₂

private theorem primrec_densityGrammar : Primrec densityGrammar :=
  EncodedCFG.primrec₂_mk.comp (Primrec.const 0) (Primrec.list_append.comp
    (Primrec.const fixedRules)
    (Primrec.list_append.comp (primrec_sideRules false 1) (primrec_sideRules true 2)))

/-- **Density stays undecidable on prefix grammars.** Let words over $\{0,1\}$ be lists of booleans,
$0$ being false and $1$ being true, ordered lexicographically ($<_\ell$, with $0 < 1$). No predicate
$q$ of encoded grammars that a multi-stack Turing machine decides satisfies
$q(G) \iff (L(G), <_\ell)$ is dense for every encoded grammar $G$ over $\{0,1\}$ that is a prefix
grammar (that is, the language generated from each nonterminal of $G$ is prefix-free), with $L(G)$
the language that $G$ generates from its start nonterminal. The machine halts on every input; its
answers on grammars that are not prefix grammars are unconstrained.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Theorem 3.3, stated there for context-free (prefix)
grammars, in the numbering of that version. -/
public theorem not_tm2Decidable_isLexDense_prefixGrammar :
    ¬∃ q : EncodedCFG Bool → Prop, TM2Decidable q ∧
      ∀ g : EncodedCFG Bool, IsPrefixGrammar g.toCFG → (q g ↔ IsLexDense g.language) := by
  rintro ⟨q, hq, h⟩
  have hne : TM2Decidable fun P : List (Domino Bool) ↦ P ≠ [] :=
    tm2Decidable_iff_computablePred.mpr
      (Primrec.eq.comp Primrec.id (Primrec.const [])).computablePred.not
  have hnq : TM2Decidable fun P : List (Domino Bool) ↦ ¬q (densityGrammar P) :=
    tm2Decidable_of_manyOneReducible
      ⟨densityGrammar, primrec_densityGrammar.to_comp, fun _ ↦ Iff.rfl⟩ hq.not
  refine not_tm2Decidable_pcp_bool ?_
  convert hne.and hnq using 2 with P
  by_cases hP : P = []
  · simp [hP, not_pcp_nil]
  · rw [h _ (isPrefixGrammar_densityGrammar P), isLexDense_densityGrammar_iff hP, not_not]
    exact (and_iff_right hP).symm

end Cslib.Decidability
