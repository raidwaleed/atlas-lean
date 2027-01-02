/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.CykTable
public import CSLibExt.ComputerScience.GrammarConstraint

import CSLibExt.Computability.Languages.ContextFree.Yields

/-!
# CYK table invariant for position domains

Let the rules of a context-free grammar have the forms `A → a`, `A → B` and `A → B C`, and let
`n ≥ 1` positions have finite domains of terminals. The cell of a nonempty span in the CYK table
then contains exactly the nonterminals that derive a word with one letter for each position of the
span, in the domain of that position.

For one direction, assign to each nonterminal `A` the nonempty words that put `A` in the
corresponding cell wherever they fit. This assignment is closed under the three forms of
productions, so it contains every word derived from `A` in its component at `A`. The other direction
is by strong induction on the length of the span. The assumption `n ≥ 1` follows from the other ones
for a nonempty span, and the proof does not use it.

## Main result

* `WantedExt.ComputerScience.CykTableInvariantWanted.cyk_table_invariant`

## References

* G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh, *Restricted Global Grammar Constraints*, CP
  2009 (not read; unverified)
-/

public section

namespace WantedExt.ComputerScience.CykTableInvariantWanted

open CSLibExt.ComputerScience.CykTable Cslib.Language

section Cells

variable {α : Type*} {H : ContextFreeGrammar α} {n : ℕ} {domains : Fin n → Finset α}

/-- The rule `A → B` belongs to the grammar. -/
private def UnitStep (H : ContextFreeGrammar α) (A B : H.NT) : Prop :=
  (⟨A, [Symbol.nonterminal B]⟩ : ContextFreeRule α H.NT) ∈ H.rules

/-- The grammar has a rule `B → a` with `a` in the domain of position `i`. -/
private def LexicalSeed (H : ContextFreeGrammar α) (domains : Fin n → Finset α) (i : ℕ)
    (B : H.NT) : Prop :=
  ∃ p : Fin n, p.val = i ∧ ∃ a ∈ domains p,
    (⟨B, [Symbol.terminal a]⟩ : ContextFreeRule α H.NT) ∈ H.rules

/-- The grammar has a rule `B → C E` and the span from `i` to `j` splits at some `k`, with `C` and
`E` in the two cells of the table `V`. -/
private def BinarySeed (H : ContextFreeGrammar α) (V : ℕ → ℕ → Set H.NT) (i j : ℕ) (B : H.NT) :
    Prop :=
  ∃ (k : ℕ) (C E : H.NT), i < k ∧ k < j ∧
    (⟨B, [Symbol.nonterminal C, Symbol.nonterminal E]⟩ : ContextFreeRule α H.NT) ∈ H.rules ∧
      C ∈ V i k ∧ E ∈ V k j

/-- The table with the cells of the spans of length `d + 1` filled from the table `V`. -/
private def fillRow (H : ContextFreeGrammar α) (domains : Fin n → Finset α)
    (V : ℕ → ℕ → Set H.NT) (d i j : ℕ) : Set H.NT :=
  if j = i + (d + 1) ∧ j ≤ n then
    {A | ∃ B, Relation.ReflTransGen (UnitStep H) A B ∧
      (if d = 0 then LexicalSeed H domains i B else BinarySeed H V i j B)}
  else V i j

/-- The table after the spans of length at most `m` are filled. -/
private def rows (H : ContextFreeGrammar α) (domains : Fin n → Finset α) (m : ℕ) :
    ℕ → ℕ → Set H.NT :=
  (List.range m).foldl (fillRow H domains) fun _ _ => ∅

private lemma rows_succ (m : ℕ) :
    rows H domains (m + 1) = fillRow H domains (rows H domains m) m := by
  rw [rows, List.range_succ, List.foldl_append]
  rfl

private lemma cykTable_eq : cykTable H domains = rows H domains n := rfl

-- A row does not change after it is filled.
private lemma rows_eq (i d : ℕ) : ∀ m, d < m →
    rows H domains m i (i + (d + 1)) = rows H domains (d + 1) i (i + (d + 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [rows_succ, fillRow, ite_eq_right (by omega), ih]

-- The equation of a cell of length `d + 1`.
private lemma mem_cykTable_iff {i d : ℕ} (h : i + (d + 1) ≤ n) (A : H.NT) :
    A ∈ cykTable H domains i (i + (d + 1)) ↔ ∃ B, Relation.ReflTransGen (UnitStep H) A B ∧
      (if d = 0 then LexicalSeed H domains i B
        else BinarySeed H (cykTable H domains) i (i + (d + 1)) B) := by
  rw [cykTable_eq, rows_eq i d n (by omega), rows_succ, fillRow, ite_eq_left ⟨rfl, h⟩]
  refine exists_congr fun B => and_congr_right fun _ => ?_
  split_ifs with hd
  · rfl
  · refine exists_congr fun k => exists_congr fun C => exists_congr fun E =>
      and_congr_right fun hk => and_congr_right fun hk' => and_congr_right fun _ => ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hk'
    rw [show i + a + 1 = i + (a + 1) by omega] at hk' hb ⊢
    rw [show i + (d + 1) = i + (a + 1) + (b + 1) by omega]
    rw [rows_eq i a d (by omega), rows_eq (i + (a + 1)) b d (by omega),
      rows_eq i a n (by omega), rows_eq (i + (a + 1)) b n (by omega)]

/-- The word `w` can be placed at the positions from `i` on: it ends by position `n`, and its
letters belong to the domains of their positions. -/
private def Fits (domains : Fin n → Finset α) (i : ℕ) (w : List α) : Prop :=
  i + w.length ≤ n ∧ ∀ (p : ℕ) (hp : p < w.length) (h : i + p < n), w[p] ∈ domains ⟨i + p, h⟩

private lemma fits_append {i : ℕ} {x y : List α} :
    Fits domains i (x ++ y) ↔ Fits domains i x ∧ Fits domains (i + x.length) y := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.length_append] at h1
    refine ⟨⟨by omega, fun p hp h => ?_⟩, ⟨by omega, fun p hp h => ?_⟩⟩
    · have := h2 p (by rw [List.length_append]; omega) h
      rwa [List.getElem_append_left hp] at this
    · have := h2 (x.length + p) (by rw [List.length_append]; omega) (by omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa [Nat.add_assoc] using this
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨by rw [List.length_append]; omega, fun p hp h => ?_⟩
    rcases Nat.lt_or_ge p x.length with hpx | hpx
    · rw [List.getElem_append_left hpx]
      exact h2 p hpx h
    · rw [List.getElem_append_right hpx]
      rw [List.length_append] at hp
      have := h4 (p - x.length) (by omega) (by omega)
      have e : i + x.length + (p - x.length) = i + p := by omega
      simpa only [e] using this

-- The words of the domain product are the words of length `ℓ` that fit.
private lemma mem_domainProduct_iff {i ℓ : ℕ} (h : i + ℓ ≤ n) (w : List α) :
    w ∈ Cslib.Algorithms.Lean.GrammarConstraint.domainProduct
      (fun p : Fin ℓ => domains (Fin.castLE h (Fin.natAdd i p))) ↔
        w.length = ℓ ∧ Fits domains i w := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simp, by simpa using h, fun p hp h' => ?_⟩
    rw [List.getElem_ofFn]
    exact hx ⟨p, by simpa using hp⟩
  · rintro ⟨rfl, -, h2⟩
    exact ⟨fun p => w[p], fun p => h2 p p.isLt _, List.ofFn_getElem⟩

-- A unit rule `A → B` puts `A` into every cell that contains `B`.
private lemma mem_cykTable_of_unitStep {i j : ℕ} (hij : i < j) (hj : j ≤ n) {A B : H.NT}
    (h : UnitStep H A B) (hB : B ∈ cykTable H domains i j) : A ∈ cykTable H domains i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [Nat.add_assoc] at hj hB ⊢
  obtain ⟨E, h1, h2⟩ := (mem_cykTable_iff hj B).1 hB
  exact (mem_cykTable_iff hj A).2 ⟨E, .head h h1, h2⟩

-- A word that is derived from `A` and fits puts `A` into its cell.
private lemma mem_cykTable_of_mem_languageFrom
    (hforms : ∀ r ∈ H.rules,
      (∃ a : α, r.output = [Symbol.terminal a]) ∨
      (∃ B : H.NT, r.output = [Symbol.nonterminal B]) ∨
      (∃ B C : H.NT, r.output = [Symbol.nonterminal B, Symbol.nonterminal C]))
    {A : H.NT} {w : List α} (hw : w ∈ languageFrom H A) :
    0 < w.length ∧ ∀ i, Fits domains i w → A ∈ cykTable H domains i (i + w.length) := by
  -- the words with this property form a valuation of the grammar
  let V : H.NT → Language α := fun A => {w | 0 < w.length ∧
    ∀ i, Fits domains i w → A ∈ cykTable H domains i (i + w.length)}
  have hV : IsValuation H V := by
    rintro ⟨B, u⟩ hr v hv
    rcases hforms _ hr with ⟨a, ha⟩ | ⟨C, hC⟩ | ⟨C, E, hCE⟩
    · simp only at ha
      subst ha
      simp only [evalForm_cons, evalForm_nil, evalSymbol_terminal, mul_one] at hv
      have hv : v = [a] := hv
      subst hv
      refine ⟨by simp, fun i hi => (mem_cykTable_iff (d := 0) hi.1 B).2 ⟨B, .refl, ?_⟩⟩
      rw [ite_eq_left rfl]
      have hin : i < n := by have := hi.1; simp only [List.length_singleton] at this; omega
      exact ⟨⟨i, hin⟩, rfl, a, by simpa using hi.2 0 (by simp) hin, hr⟩
    · simp only at hC
      subst hC
      simp only [evalForm_cons, evalForm_nil, evalSymbol_nonterminal, mul_one] at hv
      obtain ⟨h1, h2⟩ := hv
      exact ⟨h1, fun i hi => mem_cykTable_of_unitStep (by omega) hi.1 hr (h2 i hi)⟩
    · simp only at hCE
      subst hCE
      simp only [evalForm_cons, evalForm_nil, evalSymbol_nonterminal, mul_one] at hv
      obtain ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, rfl⟩ := Language.mem_mul.1 hv
      refine ⟨by simp; omega, fun i hi => ?_⟩
      obtain ⟨h1, h2⟩ := fits_append.1 hi
      have hlen : (x ++ y).length = x.length + y.length := List.length_append
      have hle := hi.1
      obtain ⟨d, hd⟩ : ∃ d, x.length + y.length = d + 1 := ⟨x.length + y.length - 1, by omega⟩
      rw [hlen, hd] at hle ⊢
      refine (mem_cykTable_iff hle B).2 ⟨B, .refl, ?_⟩
      rw [ite_eq_right (by omega)]
      refine ⟨i + x.length, C, E, by omega, by omega, hr, hx2 i h1, ?_⟩
      have := hy2 _ h2
      rwa [Nat.add_assoc, hd] at this
  have h1 := evalForm_le_of_derives hV (mem_languageFrom.1 hw)
  rw [evalForm_map_terminal] at h1
  have h2 : w ∈ evalForm V [Symbol.nonterminal A] := h1 rfl
  rw [evalForm_cons, evalForm_nil, evalSymbol_nonterminal, mul_one] at h2
  exact h2

-- A nonterminal in a cell derives a word that fits.
private lemma exists_of_mem_cykTable (d : ℕ) : ∀ (i : ℕ), i + (d + 1) ≤ n → ∀ A : H.NT,
    A ∈ cykTable H domains i (i + (d + 1)) →
      ∃ w ∈ languageFrom H A, w.length = d + 1 ∧ Fits domains i w := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi A hA
    obtain ⟨B, hAB, hB⟩ := (mem_cykTable_iff hi A).1 hA
    obtain ⟨w, hw, h1, h2⟩ : ∃ w ∈ languageFrom H B, w.length = d + 1 ∧ Fits domains i w := by
      split_ifs at hB with hd
      · obtain ⟨p, rfl, a, ha, hr⟩ := hB
        subst hd
        refine ⟨[a], mem_languageFrom.2 (derives_of_yields
          (yields_of_rule hr (.terminal a .nil))), rfl, hi, fun q hq h => ?_⟩
        simp only [List.length_singleton, Nat.lt_one_iff] at hq
        subst hq
        simpa using ha
      · obtain ⟨k, C, E, hk, hk', hr, hC, hE⟩ := hB
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hk
        obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hk'
        rw [Nat.add_assoc] at hC hE hk' hb
        rw [show i + (d + 1) = i + (a + 1) + (b + 1) by omega] at hE
        obtain ⟨x, hx, hx1, hx2⟩ := ih a (by omega) i (by omega) C hC
        obtain ⟨y, hy, hy1, hy2⟩ := ih b (by omega) (i + (a + 1)) (by omega) E hE
        refine ⟨x ++ y, mem_languageFrom.2 (derives_of_yields (yields_of_rule hr ?_)),
          by rw [List.length_append]; omega, fits_append.2 ⟨hx2, by rw [hx1]; exact hy2⟩⟩
        exact Yields.append (u := [Symbol.nonterminal C]) (v := [Symbol.nonterminal E])
          (yields_of_derives (mem_languageFrom.1 hx)) (yields_of_derives (mem_languageFrom.1 hy))
    refine ⟨w, ?_, h1, h2⟩
    clear hA hB
    induction hAB using Relation.ReflTransGen.head_induction_on with
    | refl => exact hw
    | head h _ ih' =>
      exact mem_languageFrom.2 (derives_of_yields (yields_of_rule h
        (yields_of_derives (mem_languageFrom.1 ih'))))

end Cells

/-- **The CYK table invariant for position domains.** Let $H$ be a context-free grammar
whose finite set of productions consists of rules of the forms $A\to a$, $A\to B$, and
$A\to BC$. Let $D_1,\ldots,D_n$ be finite position domains with $n\ge 1$. For every span
$0\le i<j\le n$ and every nonterminal $A$, the CYK cell $V[i,j]$ contains $A$ if and only
if $A$ derives a terminal word $a_{i+1}\cdots a_j$ with $a_p\in D_p$ for every $i<p\le j$.

Source: G. Katsirelos, S. Maneth, N. Narodytska, and T. Walsh,
*Restricted Global Grammar Constraints*, CP 2009; locations in arXiv:0906.5233v1, §2 and
§4, Theorem 3 and its proof. -/
theorem cyk_table_invariant {α : Type*} (H : ContextFreeGrammar α)
    (_hforms : ∀ r ∈ H.rules,
      (∃ a : α, r.output = [Symbol.terminal a]) ∨
      (∃ B : H.NT, r.output = [Symbol.nonterminal B]) ∨
      (∃ B C : H.NT, r.output = [Symbol.nonterminal B, Symbol.nonterminal C]))
    {n : ℕ} (_hn : 0 < n) (domains : Fin n → Finset α)
    (i ℓ : ℕ) (_hpos : 0 < ℓ) (hbound : i + ℓ ≤ n) (A : H.NT) :
    A ∈ CSLibExt.ComputerScience.CykTable.cykTable H domains i (i + ℓ) ↔
      ∃ w ∈ Cslib.Language.languageFrom H A,
        w ∈ Cslib.Algorithms.Lean.GrammarConstraint.domainProduct
          (fun p : Fin ℓ => domains (Fin.castLE hbound (Fin.natAdd i p))) := by
  simp only [mem_domainProduct_iff hbound]
  constructor
  · intro h
    obtain ⟨d, rfl⟩ : ∃ d, ℓ = d + 1 := ⟨ℓ - 1, by omega⟩
    exact exists_of_mem_cykTable d i hbound A h
  · rintro ⟨w, hw, rfl, h⟩
    exact (mem_cykTable_of_mem_languageFrom _hforms hw).2 i h

end WantedExt.ComputerScience.CykTableInvariantWanted
