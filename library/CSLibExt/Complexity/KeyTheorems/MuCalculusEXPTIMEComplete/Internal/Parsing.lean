/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Elimination
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatSqrt
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists

/-!
# The nodes of a formula from its tokens

A formula is given by its tokens in prefix order. The lengths of the subformulas that start at the
tokens (`lengths`) give the second child of every conjunction and disjunction and the binders in
whose scope a node lies (`scope`), and so a table of the nodes (`table`). The table is computed in
polynomial time (`polyRaw_table`), and the tokens describe a closed formula if and only if a simple
test succeeds (`isClosedFormula_iff`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus

/-! ### Lengths of subformulas -/

/-- The length of the subformula that starts with a token of kind `k`, where `l` lists the lengths
of the subformulas that start at the following tokens; it is `0` if there is no subformula. -/
private def newLength (k : ℕ) (l : List ℕ) : ℕ :=
  if k < 5 then 1
  else if k < 7 then
    if l.getD (l.getD 0 0) 0 = 0 then 0 else l.getD 0 0 + l.getD (l.getD 0 0) 0 + 1
  else if k < 11 then if l.getD 0 0 = 0 then 0 else l.getD 0 0 + 1
  else 0

/-- For every token the length of the subformula that starts there, or `0` if there is none. -/
private def lengths : List ℕ → List ℕ
  | [] => []
  | t :: ts => newLength t.unpair.1 (lengths ts) :: lengths ts

/-- The length of the subformula that starts at the token `i`, or `0` if there is none. -/
private def len (ts : List ℕ) (i : ℕ) : ℕ := (lengths ts).getD i 0

/-- The kind and the value of the token `i`. -/
private def token (ts : List ℕ) (i : ℕ) : Option (ℕ × ℕ) := ts[i]?.map Nat.unpair

variable {ts : List ℕ}

private theorem lengths_drop (i : ℕ) : lengths (ts.drop i) = (lengths ts).drop i := by
  induction ts generalizing i with
  | nil => simp [lengths]
  | cons t ts ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [lengths] using ih i

private theorem length_lengths : (lengths ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [lengths, ih]

private theorem token_eq_none {i : ℕ} : token ts i = none ↔ ts.length ≤ i := by
  simp [token]

private theorem lt_of_token {i : ℕ} {p : ℕ × ℕ} (h : token ts i = some p) : i < ts.length := by
  by_contra hc
  rw [token_eq_none.mpr (not_lt.mp hc)] at h
  cases h

private theorem len_of_le {i : ℕ} (h : ts.length ≤ i) : len ts i = 0 :=
  List.getD_eq_default _ _ (by rwa [length_lengths])

private theorem len_eq {i k v : ℕ} (h : token ts i = some (k, v)) : len ts i =
    if k < 5 then 1
    else if k < 7 then if len ts (i + 1 + len ts (i + 1)) = 0 then 0 else
      len ts (i + 1) + len ts (i + 1 + len ts (i + 1)) + 1
    else if k < 11 then if len ts (i + 1) = 0 then 0 else len ts (i + 1) + 1
    else 0 := by
  have hi := lt_of_token h
  have hk : (ts[i]).unpair.1 = k := by
    simp only [token, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at h
    rw [h]
  have hd (m : ℕ) : (lengths (ts.drop (i + 1))).getD m 0 = len ts (i + 1 + m) := by
    rw [lengths_drop, len, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_drop]
  have h₁ : len ts i = newLength k (lengths (ts.drop (i + 1))) := by
    have : (lengths ts).drop i = newLength k (lengths (ts.drop (i + 1))) ::
        lengths (ts.drop (i + 1)) := by
      rw [← lengths_drop, List.drop_eq_getElem_cons hi, lengths, hk]
    rw [len, List.getD_eq_getElem?_getD, ← Nat.add_zero i, ← List.getElem?_drop, this]
    rfl
  rw [h₁, newLength, hd, hd, Nat.add_zero]

/-! ### Occurrences in a list of tokens -/

/-- The tokens `i, …, j - 1` are the tokens of the formula. -/
private def At (ts : List ℕ) : MuFormula ℕ → ℕ → ℕ → Prop
  | .atom a, i, j => token ts i = some (0, a) ∧ j = i + 1
  | .natom a, i, j => token ts i = some (1, a) ∧ j = i + 1
  | .var k, i, j => token ts i = some (2, k) ∧ j = i + 1
  | .bot, i, j => (∃ v, token ts i = some (3, v)) ∧ j = i + 1
  | .top, i, j => (∃ v, token ts i = some (4, v)) ∧ j = i + 1
  | .and φ ψ, i, j => (∃ v, token ts i = some (5, v)) ∧ ∃ m, At ts φ (i + 1) m ∧ At ts ψ m j
  | .or φ ψ, i, j => (∃ v, token ts i = some (6, v)) ∧ ∃ m, At ts φ (i + 1) m ∧ At ts ψ m j
  | .box φ, i, j => (∃ v, token ts i = some (7, v)) ∧ At ts φ (i + 1) j
  | .dia φ, i, j => (∃ v, token ts i = some (8, v)) ∧ At ts φ (i + 1) j
  | .mu φ, i, j => (∃ v, token ts i = some (9, v)) ∧ At ts φ (i + 1) j
  | .nu φ, i, j => (∃ v, token ts i = some (10, v)) ∧ At ts φ (i + 1) j

private theorem At.lt {φ : MuFormula ℕ} : ∀ {i j : ℕ}, At ts φ i j → i < j ∧ j ≤ ts.length := by
  induction φ with
  | atom | natom | var => rintro i j ⟨h, rfl⟩; exact ⟨i.lt_succ_self, lt_of_token h⟩
  | bot | top => rintro i j ⟨⟨v, h⟩, rfl⟩; exact ⟨i.lt_succ_self, lt_of_token h⟩
  | and φ ψ h₁ h₂ | or φ ψ h₁ h₂ =>
    rintro i j ⟨-, m, h, h'⟩
    have := h₁ h
    have := h₂ h'
    omega
  | box φ ih | dia φ ih | mu φ ih | nu φ ih => rintro i j ⟨-, h⟩; have := ih h; omega

/-- What the parser reads is an occurrence of the formula that it returns. -/
private theorem at_of_parse : ∀ (fuel i : ℕ) (φ : MuFormula ℕ) (rest : List ℕ),
    muParseFuel fuel (ts.drop i) = some (φ, rest) → ∃ j, rest = ts.drop j ∧ At ts φ i j := by
  intro fuel
  induction fuel with
  | zero => intro i φ rest h; simp [muParseFuel] at h
  | succ fuel ih =>
    intro i φ rest h
    by_cases hi : i < ts.length
    · have ht (k v : ℕ) (h' : (ts[i]).unpair = (k, v)) : token ts i = some (k, v) := by
        simp [token, List.getElem?_eq_getElem hi, h']
      rw [List.drop_eq_getElem_cons hi, muParseFuel] at h
      split at h
      all_goals rename_i hu
      case h_1 | h_2 | h_3 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨i + 1, rfl, ht _ _ hu, rfl⟩
      case h_4 | h_5 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨i + 1, rfl, ⟨_, ht _ _ hu⟩, rfl⟩
      case h_6 | h_7 =>
        split at h
        · rename_i φ₁ r₁ h₁
          split at h
          · rename_i φ₂ r₂ h₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨m, rfl, hm⟩ := ih _ _ _ h₁
            obtain ⟨j, rfl, hj⟩ := ih _ _ _ h₂
            exact ⟨j, rfl, ⟨_, ht _ _ hu⟩, m, hm, hj⟩
          · cases h
        · cases h
      case h_8 | h_9 | h_10 | h_11 =>
        split at h
        · rename_i φ₁ r₁ h₁
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨j, rfl, hj⟩ := ih _ _ _ h₁
          exact ⟨j, rfl, ⟨_, ht _ _ hu⟩, hj⟩
        · cases h
      case h_12 => cases h
    · rw [List.drop_eq_nil_of_le (not_lt.mp hi), muParseFuel] at h
      cases h

/-- The parser reads every occurrence, given enough fuel. -/
private theorem parse_of_at {φ : MuFormula ℕ} : ∀ {i j fuel : ℕ}, At ts φ i j → j - i < fuel →
    muParseFuel fuel (ts.drop i) = some (φ, ts.drop j) := by
  have head {i k v : ℕ} (h : token ts i = some (k, v)) :
      ∃ c, ts.drop i = c :: ts.drop (i + 1) ∧ c.unpair = (k, v) := by
    have hi := lt_of_token h
    simp only [token, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at h
    exact ⟨_, List.drop_eq_getElem_cons hi, h⟩
  induction φ with
  | atom | natom | var =>
    rintro i j (- | fuel) ⟨h, rfl⟩ hf
    · omega
    · obtain ⟨c, hc, hu⟩ := head h
      rw [hc, muParseFuel, hu]
      rfl
  | bot | top =>
    rintro i j (- | fuel) ⟨⟨v, h⟩, rfl⟩ hf
    · omega
    · obtain ⟨c, hc, hu⟩ := head h
      rw [hc, muParseFuel, hu]
      rfl
  | and φ ψ h₁ h₂ | or φ ψ h₁ h₂ =>
    rintro i j (- | fuel) ⟨⟨v, h⟩, m, h', h''⟩ hf
    · omega
    · obtain ⟨c, hc, hu⟩ := head h
      have := h'.lt
      have := h''.lt
      rw [hc, muParseFuel, hu]
      simp only [h₁ (fuel := fuel) h' (by omega), h₂ (fuel := fuel) h'' (by omega)]
  | box φ ih | dia φ ih | mu φ ih | nu φ ih =>
    rintro i j (- | fuel) ⟨⟨v, h⟩, h'⟩ hf
    · omega
    · obtain ⟨c, hc, hu⟩ := head h
      have := h'.lt
      rw [hc, muParseFuel, hu]
      simp only [ih (fuel := fuel) h' (by omega)]

/-- The length at the first token of an occurrence is the number of its tokens. -/
private theorem At.length_eq {φ : MuFormula ℕ} : ∀ {i j : ℕ}, At ts φ i j → len ts i = j - i := by
  induction φ with
  | atom | natom | var => rintro i j ⟨h, rfl⟩; rw [len_eq h]; simp
  | bot | top => rintro i j ⟨⟨v, h⟩, rfl⟩; rw [len_eq h]; simp
  | and φ ψ h₁ h₂ | or φ ψ h₁ h₂ =>
    rintro i j ⟨⟨v, h⟩, m, h', h''⟩
    have := h'.lt
    have := h''.lt
    rw [len_eq h, h₁ h', show i + 1 + (m - (i + 1)) = m by omega, h₂ h'']
    simp only [Nat.reduceLT, ite_false, ite_true]
    rw [ite_eq_right (by omega)]
    omega
  | box φ ih | dia φ ih | mu φ ih | nu φ ih =>
    rintro i j ⟨⟨v, h⟩, h'⟩
    have := h'.lt
    rw [len_eq h, ih h']
    simp only [Nat.reduceLT, ite_false, ite_true]
    rw [ite_eq_right (by omega)]
    omega

/-- A subformula starts wherever the length is positive. -/
private theorem exists_at : ∀ (m i : ℕ), ts.length - i ≤ m → len ts i ≠ 0 →
    ∃ φ, At ts φ i (i + len ts i) := by
  intro m
  induction m with
  | zero => exact fun i hi h => absurd (len_of_le (by omega)) h
  | succ m ih =>
    intro i hi h
    have hn : i < ts.length := by
      by_contra hc
      exact h (len_of_le (not_lt.mp hc))
    obtain ⟨⟨k, v⟩, ht⟩ : ∃ p, token ts i = some p :=
      Option.ne_none_iff_exists'.mp (mt token_eq_none.mp (not_le.mpr hn))
    have hl := len_eq ht
    -- The first child, and the second one after it.
    have h₁ (h' : len ts (i + 1) ≠ 0) := ih (i + 1) (by omega) h'
    have h₂ (h' : len ts (i + 1 + len ts (i + 1)) ≠ 0) :=
      ih (i + 1 + len ts (i + 1)) (by omega) h'
    by_cases hk : k < 5
    · rw [ite_eq_left hk] at hl
      rw [hl]
      match k, hk with
      | 0, _ => exact ⟨.atom v, ht, rfl⟩
      | 1, _ => exact ⟨.natom v, ht, rfl⟩
      | 2, _ => exact ⟨.var v, ht, rfl⟩
      | 3, _ => exact ⟨.bot, ⟨v, ht⟩, rfl⟩
      | 4, _ => exact ⟨.top, ⟨v, ht⟩, rfl⟩
    rw [ite_eq_right hk] at hl
    by_cases hk' : k < 7
    · rw [ite_eq_left hk'] at hl
      by_cases h' : len ts (i + 1 + len ts (i + 1)) = 0
      · rw [ite_eq_left h'] at hl
        exact absurd hl h
      · rw [ite_eq_right h'] at hl
        have h'' : len ts (i + 1) ≠ 0 := by
          intro h''
          rw [h'', Nat.add_zero] at h'
          exact h' h''
        obtain ⟨φ, hφ⟩ := h₁ h''
        obtain ⟨ψ, hψ⟩ := h₂ h'
        rw [show i + 1 + len ts (i + 1) + len ts (i + 1 + len ts (i + 1)) = i + len ts i by
          omega] at hψ
        obtain rfl | rfl : k = 5 ∨ k = 6 := by omega
        · exact ⟨.and φ ψ, ⟨v, ht⟩, _, hφ, hψ⟩
        · exact ⟨.or φ ψ, ⟨v, ht⟩, _, hφ, hψ⟩
    rw [ite_eq_right hk'] at hl
    by_cases hk'' : k < 11
    · rw [ite_eq_left hk''] at hl
      by_cases h' : len ts (i + 1) = 0
      · rw [ite_eq_left h'] at hl
        exact absurd hl h
      · rw [ite_eq_right h'] at hl
        obtain ⟨φ, hφ⟩ := h₁ h'
        rw [show i + 1 + len ts (i + 1) = i + len ts i by omega] at hφ
        obtain rfl | rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        · exact ⟨.box φ, ⟨v, ht⟩, hφ⟩
        · exact ⟨.dia φ, ⟨v, ht⟩, hφ⟩
        · exact ⟨.mu φ, ⟨v, ht⟩, hφ⟩
        · exact ⟨.nu φ, ⟨v, ht⟩, hφ⟩
    · rw [ite_eq_right hk''] at hl
      exact absurd hl h

/-- Subformulas are nested. -/
private theorem At.nested {φ : MuFormula ℕ} : ∀ {i j x : ℕ}, At ts φ i j → i ≤ x → x < j →
    len ts x ≠ 0 ∧ x + len ts x ≤ j := by
  induction φ with
  | atom | natom | var | bot | top =>
    intro i j x h hx hx'
    have h₁ := h.length_eq
    have h₂ := h.lt
    obtain rfl : x = i := by have := h.2; omega
    omega
  | and φ ψ h₁ h₂ | or φ ψ h₁ h₂ =>
    intro i j x h hx hx'
    have hl := h.length_eq
    have hlt := h.lt
    obtain ⟨-, m, h', h''⟩ := h
    have := h'.lt
    have := h''.lt
    rcases Nat.eq_or_lt_of_le hx with rfl | hx
    · omega
    · rcases lt_or_ge x m with hm | hm
      · have := h₁ h' hx hm
        omega
      · exact h₂ h'' hm hx'
  | box φ ih | dia φ ih | mu φ ih | nu φ ih =>
    intro i j x h hx hx'
    have hl := h.length_eq
    have hlt := h.lt
    obtain ⟨-, h'⟩ := h
    rcases Nat.eq_or_lt_of_le hx with rfl | hx
    · omega
    · exact ih h' hx hx'

/-! ### Scopes and the table of nodes -/

/-- The tokens of the fixed points in whose scope the token `i` lies, from the innermost to the
outermost. -/
private def scope (ts : List ℕ) (i : ℕ) : List ℕ :=
  (((List.range ts.length).take i).filter fun b => decide (i < b + (lengths ts).getD b 0) &&
    decide (8 < (ts.getD b 0).unpair.1)).reverse

-- The table of the nodes of a formula: the kind of every token, and the binder of a variable, the
-- position of the second child of a conjunction or disjunction, or the atom.
@[nolint docBlame]
def table (ts : List ℕ) : List (ℕ × ℕ) :=
  ts.zipIdx.map fun p => (p.1.unpair.1,
    if p.1.unpair.1 = 2 then (scope ts p.2).getD p.1.unpair.2 0
    else if 4 < p.1.unpair.1 ∧ p.1.unpair.1 < 7 then p.2 + 1 + (lengths ts).getD (p.2 + 1) 0
    else p.1.unpair.2)

private theorem getD_of_token {i : ℕ} {p : ℕ × ℕ} (h : token ts i = some p) :
    (ts.getD i 0).unpair = p := by
  have hi := lt_of_token h
  simpa only [token, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq,
    List.getD_eq_getElem _ _ hi] using h

private theorem scope_eq {i : ℕ} (hi : i ≤ ts.length) : scope ts i =
    ((List.range i).filter fun b => decide (i < b + len ts b) &&
      decide (8 < (ts.getD b 0).unpair.1)).reverse := by
  rw [scope, List.take_range, Nat.min_eq_left hi]
  rfl

/-- A token `x` of a subformula belongs to the subformula that starts at an earlier token `b` if and
only if the first token `i` does. -/
private theorem lt_iff_of_lt {φ : MuFormula ℕ} {i j b x : ℕ} (h : At ts φ i j) (hb : b < i)
    (hx : i ≤ x) (hx' : x < j) : x < b + len ts b ↔ i < b + len ts b := by
  refine ⟨fun h' => hx.trans_lt h', fun h' => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_at (ts := ts) _ b le_rfl (by omega)
  have h₁ := (hψ.nested hb.le h').2
  have h₂ := h.length_eq
  have h₃ := h.lt
  omega

private theorem scope_succ {φ : MuFormula ℕ} {i j : ℕ} (h : At ts φ i j) (hj : i + 1 < j) :
    scope ts (i + 1) = if 8 < (ts.getD i 0).unpair.1 then i :: scope ts i else scope ts i := by
  have hl := h.length_eq
  have hlt := h.lt
  rw [scope_eq (by omega), scope_eq (by omega), List.range_succ, List.filter_append,
    List.reverse_append]
  have h₁ : ((List.range i).filter fun b => decide (i + 1 < b + len ts b) &&
      decide (8 < (ts.getD b 0).unpair.1)) = (List.range i).filter fun b =>
        decide (i < b + len ts b) && decide (8 < (ts.getD b 0).unpair.1) :=
    List.filter_congr fun b hb => by
      rw [decide_eq_decide.mpr (lt_iff_of_lt h (List.mem_range.mp hb) i.le_succ hj)]
  rw [h₁, List.filter_singleton, decide_eq_true (show i + 1 < i + len ts i by omega),
    Bool.true_and]
  by_cases hk : 8 < (ts.getD i 0).unpair.1
  · rw [ite_eq_left hk, decide_eq_true hk]
    rfl
  · rw [ite_eq_right hk, decide_eq_false hk]
    rfl

private theorem scope_second {φ ψ χ : MuFormula ℕ} {i m j : ℕ} (h : At ts χ i j)
    (h₁ : At ts φ (i + 1) m) (h₂ : At ts ψ m j) (hk : (ts.getD i 0).unpair.1 ≤ 8) :
    scope ts m = scope ts i := by
  have hl₁ := h₁.lt
  have hl₂ := h₂.lt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hl₁.1
  rw [scope_eq hl₁.2, scope_eq (by omega), hd, show i + 1 + d + 1 = i + (1 + (d + 1)) by omega,
    List.range_add, List.filter_append]
  have h₃ : (((List.range (1 + (d + 1))).map (i + ·)).filter fun b =>
      decide (i + (1 + (d + 1)) < b + len ts b) && decide (8 < (ts.getD b 0).unpair.1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
    rw [List.mem_range] at hb'
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt]
    intro h₄
    cases b with
    | zero => simpa using hk
    | succ b =>
      have := (h₁.nested (x := i + (b + 1)) (by omega) (by omega)).2
      omega
  rw [h₃, List.append_nil]
  congr 1
  refine List.filter_congr fun b hb => ?_
  rw [decide_eq_decide.mpr (lt_iff_of_lt h (List.mem_range.mp hb) (by omega) (by omega))]

theorem length_table : (table ts).length = ts.length := by simp [table]

private theorem tag_table {i k v : ℕ} (h : token ts i = some (k, v)) :
    (nodesOf (table ts)).tag i = k := by
  have hi := lt_of_token h
  have hu := getD_of_token h
  rw [List.getD_eq_getElem _ _ hi] at hu
  simp [nodesOf, table, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hu]

private theorem arg_table {i k v : ℕ} (h : token ts i = some (k, v)) :
    (nodesOf (table ts)).arg i = if k = 2 then (scope ts i).getD v 0
      else if 4 < k ∧ k < 7 then i + 1 + len ts (i + 1) else v := by
  have hi := lt_of_token h
  have hu := getD_of_token h
  rw [List.getD_eq_getElem _ _ hi] at hu
  simp only [nodesOf, table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, hu, len, Nat.zero_add]

/-- An occurrence in the tokens is an occurrence in the table, where the free variables are bound in
the scope of the first token. The formula has no other free variables if and only if the value of
each of its variables is smaller than the length of its scope. -/
private theorem occ_of_at : ∀ (φ : MuFormula ℕ) {i j : ℕ}, At ts φ i j →
    Occ (nodesOf (table ts)) φ i j (fun k => (scope ts i).getD k 0) ∧
      (MuFormula.ClosedAt (scope ts i).length φ ↔ ∀ x v, i ≤ x → x < j →
        token ts x = some (2, v) → v < (scope ts x).length) := by
  -- A token that is not a variable puts no condition on the scope.
  have skip {P : ℕ → ℕ → Prop} {i j k v : ℕ} (h : token ts i = some (k, v)) (hk : k ≠ 2) :
      (∀ x v, i ≤ x → x < j → token ts x = some (2, v) → P x v) ↔
        ∀ x v, i + 1 ≤ x → x < j → token ts x = some (2, v) → P x v := by
    refine ⟨fun h' x v hx => h' x v (by omega), fun h' x v hx hxj hv => ?_⟩
    rcases Nat.eq_or_lt_of_le hx with rfl | hx
    · rw [h] at hv
      exact absurd (Prod.mk.inj (Option.some.inj hv)).1 hk
    · exact h' x v hx hxj hv
  intro φ
  induction φ with
  | atom a | natom a =>
    rintro i j ⟨h, rfl⟩
    refine ⟨⟨tag_table h, by simp [arg_table h], rfl⟩, iff_of_true trivial ?_⟩
    rw [skip h (by decide)]
    intro x v hx hx'
    omega
  | bot | top =>
    rintro i j ⟨⟨v, h⟩, rfl⟩
    refine ⟨⟨tag_table h, rfl⟩, iff_of_true trivial ?_⟩
    rw [skip h (by decide)]
    intro x v hx hx'
    omega
  | var k =>
    rintro i j ⟨h, rfl⟩
    refine ⟨⟨tag_table h, by simp [arg_table h], rfl⟩, fun hk x v hx hx' hv => ?_, fun h' =>
      h' i k le_rfl i.lt_succ_self h⟩
    obtain rfl : x = i := by omega
    rw [h] at hv
    exact (Prod.mk.inj (Option.some.inj hv)).2 ▸ hk
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    intro i j h
    have hlt := h.lt
    have h₀ := h
    obtain ⟨⟨v, ht⟩, m, h₁, h₂⟩ := h
    have hl₁ := h₁.lt
    have hl₂ := h₂.lt
    have hk : (ts.getD i 0).unpair.1 ≤ 8 := by rw [getD_of_token ht]; simp
    have ha : (nodesOf (table ts)).arg i = m := by
      rw [arg_table ht, h₁.length_eq]
      simp only [Nat.reduceEqDiff, ite_false, Nat.reduceLT, and_self, ite_true]
      omega
    have hs₁ := scope_succ h₀ (by omega)
    rw [ite_eq_right (not_lt.mpr hk)] at hs₁
    have hs₂ := scope_second h₀ h₁ h₂ hk
    obtain ⟨o₁, c₁⟩ := ih₁ h₁
    obtain ⟨o₂, c₂⟩ := ih₂ h₂
    rw [hs₁] at o₁ c₁
    rw [hs₂] at o₂ c₂
    refine ⟨⟨tag_table ht, ha.symm ▸ o₁, ha.symm ▸ o₂⟩, ?_⟩
    rw [skip ht (by decide), MuFormula.ClosedAt, c₁, c₂]
    constructor
    · rintro ⟨h₃, h₄⟩ x v hx hxj
      rcases lt_or_ge x m with hxm | hxm
      · exact h₃ x v hx hxm
      · exact h₄ x v hxm hxj
    · exact fun h' => ⟨fun x v hx hxm => h' x v hx (by omega),
        fun x v hx hxj => h' x v (by omega) hxj⟩
  | box φ ih | dia φ ih =>
    intro i j h
    have h₀ := h
    obtain ⟨⟨v, ht⟩, h₁⟩ := h
    have hl₁ := h₁.lt
    have hs₁ := scope_succ h₀ (by omega)
    rw [getD_of_token ht, ite_eq_right (by simp)] at hs₁
    obtain ⟨o₁, c₁⟩ := ih h₁
    rw [hs₁] at o₁ c₁
    exact ⟨⟨tag_table ht, o₁⟩, by rw [skip ht (by decide), MuFormula.ClosedAt, c₁]⟩
  | mu φ ih | nu φ ih =>
    intro i j h
    have h₀ := h
    obtain ⟨⟨v, ht⟩, h₁⟩ := h
    have hl₁ := h₁.lt
    have hs₁ := scope_succ h₀ (by omega)
    rw [getD_of_token ht, ite_eq_left (by simp)] at hs₁
    obtain ⟨o₁, c₁⟩ := ih h₁
    rw [hs₁] at o₁ c₁
    have hb : (fun k => (i :: scope ts i).getD k 0) = bind i fun k => (scope ts i).getD k 0 := by
      funext k
      cases k <;> rfl
    exact ⟨⟨tag_table ht, hb ▸ o₁⟩, by
      rw [skip ht (by decide), MuFormula.ClosedAt, ← c₁, List.length_cons]⟩

-- The test whether the tokens describe a closed formula.
@[nolint docBlame]
def isClosedFormula (ts : List ℕ) : Bool :=
  (decide (0 < ts.length) && decide ((lengths ts).getD 0 0 = ts.length)) &&
    ts.zipIdx.all fun p => !decide (p.1.unpair.1 = 2) ||
      decide (p.1.unpair.2 < (scope ts p.2).length)

private theorem at_of_decode {φ : MuFormula ℕ} (h : muDecodeList ts = some φ) :
    At ts φ 0 ts.length := by
  rw [muDecodeList] at h
  split at h
  · rename_i ψ hψ
    obtain rfl := Option.some.inj h
    obtain ⟨j, hj, hat⟩ := at_of_parse _ 0 _ _ (by rw [List.drop_zero]; exact hψ)
    have hj : j = ts.length := le_antisymm hat.lt.2 (List.drop_eq_nil_iff.mp hj.symm)
    exact hj ▸ hat
  · cases h

private theorem scope_zero : scope ts 0 = [] := by simp [scope]

-- If the tokens describe a formula, then the table lists its nodes.
theorem occ_table {φ : MuFormula ℕ} (h : muDecodeList ts = some φ) :
    Occ (nodesOf (table ts)) φ 0 (table ts).length fun _ => 0 := by
  have := (occ_of_at φ (at_of_decode h)).1
  rw [scope_zero] at this
  exact length_table (ts := ts) ▸ this

-- The test succeeds if and only if the tokens describe a closed formula.
theorem isClosedFormula_iff :
    isClosedFormula ts = true ↔ ∃ φ, muDecodeList ts = some φ ∧ φ.Closed := by
  have hc : (ts.zipIdx.all fun p => !decide (p.1.unpair.1 = 2) ||
      decide (p.1.unpair.2 < (scope ts p.2).length)) = true ↔
        ∀ x v, 0 ≤ x → x < ts.length → token ts x = some (2, v) → v < (scope ts x).length := by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, ← imp_iff_not_or]
    constructor
    · intro h x v _ hx hv
      simp only [token, List.getElem?_eq_getElem hx, Option.map_some, Option.some.injEq] at hv
      have := h (ts[x], x) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hx))
      simp only [hv] at this
      exact this trivial
    · rintro h ⟨t, x⟩ hx ht
      have hx := List.mem_zipIdx_iff_getElem?.mp hx
      simp only at hx ht ⊢
      have hlt := (List.getElem?_eq_some_iff.mp hx).1
      refine h x _ x.zero_le hlt ?_
      rw [token, hx, Option.map_some, ← ht]
  have key {φ : MuFormula ℕ} (h : At ts φ 0 ts.length) := (occ_of_at φ h).2
  rw [scope_zero] at key
  simp only [isClosedFormula, Bool.and_eq_true, decide_eq_true_eq, hc]
  constructor
  · rintro ⟨⟨hn, hl⟩, h⟩
    have hl : len ts 0 = ts.length := hl
    obtain ⟨φ, hφ⟩ := exists_at (ts := ts) _ 0 le_rfl (by omega)
    rw [Nat.zero_add, hl] at hφ
    have hp := parse_of_at (fuel := ts.length + 1) hφ (by omega)
    rw [List.drop_zero, List.drop_length] at hp
    exact ⟨φ, by rw [muDecodeList, hp], (key hφ).mpr h⟩
  · rintro ⟨φ, hφ, hcl⟩
    have hat := at_of_decode hφ
    exact ⟨⟨hat.lt.1, hat.length_eq⟩, (key hat).mp hcl⟩

/-! ### Polynomial time -/

section PolyTime

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

variable {α : Type} [BitstringEncoding α]

/-- The pair that a number codes is computed in polynomial time. -/
private theorem polyRaw_unpair {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => (f a).unpair := by
  have hs : PolyRaw fun a => (f a).sqrt := hf.comp BinaryNatSqrt.polyRaw_natSqrt
  have h : PolyRaw fun a => if f a - (f a).sqrt * (f a).sqrt < (f a).sqrt then
      (f a - (f a).sqrt * (f a).sqrt, (f a).sqrt) else
        ((f a).sqrt, f a - (f a).sqrt * (f a).sqrt - (f a).sqrt) := by
    fun_prop
  exact h

attribute [local fun_prop] polyRaw_unpair

private theorem polyRaw_newLength {k : α → ℕ} {l : α → List ℕ} (hk : PolyRaw k)
    (hl : PolyRaw l) : PolyRaw fun a => newLength (k a) (l a) := by
  unfold newLength
  fun_prop

private theorem foldl_eq_lengths (us : List ℕ) :
    us.foldl (fun l t => newLength t.unpair.1 l :: l) [] = lengths us.reverse := by
  induction us using List.reverseRecOn with
  | nil => rfl
  | append_singleton us t ih => rw [List.foldl_concat, ih, List.reverse_append]; rfl

private theorem le_of_mem_lengths {x : ℕ} (hx : x ∈ lengths ts) : x ≤ ts.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h : (lengths ts)[i] = len ts i := (List.getD_eq_getElem _ _ hi).symm
  rw [h]
  by_cases h₀ : len ts i = 0
  · omega
  · obtain ⟨φ, hφ⟩ := exists_at (ts := ts) _ i le_rfl h₀
    have := hφ.lt
    omega

private theorem polyRaw_lengths : PolyRaw lengths := by
  have h := PolyRaw.foldl_of_le (α := List ℕ) (c := fun _ => ([] : List ℕ)) (l := List.reverse)
    (f := fun p : List ℕ × ℕ => newLength p.2.unpair.1 p.1 :: p.1) .nil .reverse
    (.cons (polyRaw_newLength (by fun_prop) (by fun_prop)) (by fun_prop))
    (.X * (2 * .X + 1)) fun ts j => ?_
  · exact h.congr fun ts => by rw [foldl_eq_lengths, List.reverse_reverse]
  · rw [foldl_eq_lengths]
    set us := (ts.reverse.take j).reverse with hus
    have h₁ : us.length ≤ (bitEncode ts).length := by
      refine le_trans ?_ (PolyRaw.length_le_encode_list ts)
      simp [hus]
    refine (PolyRaw.length_encode_list_le _ us.length fun x hx => ?_).trans ?_
    · rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (le_of_mem_lengths hx)
    · rw [length_lengths]
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact Nat.mul_le_mul h₁ (by omega)

private theorem polyRaw_lengths_comp {l : α → List ℕ} (hl : PolyRaw l) :
    PolyRaw fun a => lengths (l a) := hl.comp polyRaw_lengths

private theorem polyRaw_reverse {δ : Type} [BitstringEncoding δ] {l : α → List δ}
    (hl : PolyRaw l) : PolyRaw fun a => (l a).reverse := hl.comp .reverse

attribute [local fun_prop] polyRaw_lengths_comp polyRaw_reverse

private theorem polyRaw_scope {l : α → List ℕ} {i : α → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun a => scope (l a) (i a) := by
  unfold scope
  fun_prop

attribute [local fun_prop] polyRaw_scope

-- The table of the nodes is computed in polynomial time.
theorem polyRaw_table : PolyRaw table := by
  unfold table
  fun_prop

-- The test for a closed formula runs in polynomial time.
theorem polyRaw_isClosedFormula : PolyRaw isClosedFormula := by
  unfold isClosedFormula
  fun_prop

end PolyTime

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
