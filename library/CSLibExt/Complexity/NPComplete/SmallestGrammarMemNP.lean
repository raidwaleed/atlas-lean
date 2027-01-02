/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SmallestGrammarDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Languages.ContextFree.CYK
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Flatten

/-!
# SMALLEST GRAMMAR belongs to NP

We prove membership in NP using a table of factorizations of words.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

open Cslib.Language
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Word := List ℕ
private abbrev Row := List Word
private abbrev Table := List Row

-- The left side of a row is implicit: it is the concatenation of its pieces.
private def Listed (c : Table) (w : Word) : Prop := ∃ r ∈ c, r.flatten = w

private def Valid (c : Table) (w : Word) : Prop :=
  Listed c w ∧ ∀ r ∈ c, ∀ u ∈ r,
    u.length = 1 ∨ u.length < r.flatten.length ∧ Listed c u

/-! ### From a table to a grammar -/

private def symbol : Word → Symbol ℕ Word
  | [a] => .terminal a
  | u => .nonterminal u

private def rule (r : Row) : ContextFreeRule ℕ Word := ⟨r.flatten, r.map symbol⟩

private abbrev grammar (w : Word) (c : Table) : ContextFreeGrammar ℕ :=
  ⟨Word, w, c.toFinset.image rule⟩

private def value : Symbol ℕ Word → Word
  | .terminal a => [a]
  | .nonterminal u => u

-- Each production preserves the word spelled by a sentential form, even when two
-- different rows define the same word.
private theorem yield_value {w : Word} {c : Table}
    {α : List (Symbol ℕ (grammar w c).NT)} {v : List ℕ}
    (h : Yields (grammar w c) α v) : α.flatMap value = v := by
  induction h with
  | nil => rfl
  | terminal a _ ih => simp [value, ih]
  | @nonterminal r hr _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨row, -, rfl⟩ := Finset.mem_image.mp hr
    have he : (row.map symbol).flatMap value = row.flatten := by
      have h : value ∘ symbol = id := by
        funext u
        simp only [Function.comp_apply, id_eq]
        unfold symbol
        split <;> rfl
      rw [List.flatMap_def, List.map_map, h, List.map_id]
    change (row.map symbol).flatMap value = _ at ih₁
    rw [he] at ih₁
    simp [value, rule, ih₁, ih₂]

private theorem yield_listed {w : Word} {c : Table} (hc : Valid c w) (v : Word)
    (hv : Listed c v) : Yields (grammar w c) [.nonterminal v] v := by
  induction v using WellFounded.induction (measure List.length).wf with
  | h v ih =>
    obtain ⟨r, hr, rfl⟩ := hv
    apply yields_of_rule (g := grammar w c) (r := rule r)
      (Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, rfl⟩)
    have hs : ∀ u ∈ r, Yields (grammar w c) [symbol u] u := by
      intro u hu
      by_cases h : u.length = 1
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
        exact .terminal a .nil
      · obtain ⟨hlt, hl⟩ := (hc.2 r hr u hu).resolve_left h
        have he : symbol u = .nonterminal u := by
          unfold symbol
          split
          · exact (h rfl).elim
          · rfl
        rw [he]
        exact ih u hlt hl
    change Yields (grammar w c) (r.map symbol) r.flatten
    clear ih hr
    induction r with
    | nil => exact .nil
    | cons u r ihr =>
      rw [List.forall_mem_cons] at hs
      exact hs.1.append (ihr hs.2)

private theorem feasible_of_valid {w : Word} {K : ℕ} {c : Table} (hc : Valid c w)
    (hk : c.flatten.length ≤ K) : SmallestGrammarFeasible (w, K) := by
  refine ⟨grammar w c, ?_, ?_⟩
  · ext v
    rw [mem_language_iff_yields]
    constructor
    · intro h
      have hv := yield_value h
      change w ++ [] = v at hv
      exact hv.symm.trans (List.append_nil w)
    · rintro rfl
      exact yield_listed hc _ hc.1
  · calc
      grammarSize (grammar w c) ≤ ∑ r ∈ c.toFinset, (rule r).output.length :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ = (c.dedup.map List.length).sum := by
        simpa [rule] using List.sum_toFinset List.length c.nodup_dedup
      _ ≤ (c.map List.length).sum := ((List.dedup_sublist c).map List.length).sum_le_sum
        fun _ _ => Nat.zero_le _
      _ = c.flatten.length := List.length_flatten.symm
      _ ≤ K := hk

/-! ### Extracting a table without increasing the cost -/

-- On a successful parse of a singleton language, the surrounding context forces
-- every subforest to have a unique yield. Thus the same symbol always contributes
-- the same piece, regardless of which occurrence led us to its production.
private noncomputable def piece (g : ContextFreeGrammar ℕ) (s : Symbol ℕ g.NT) : Word :=
  Classical.epsilon (Yields g [s])

private def UniqueYield (g : ContextFreeGrammar ℕ) (α : List (Symbol ℕ g.NT)) (v : Word) : Prop :=
  ∀ u, Yields g α u → u = v

private def Useful (g : ContextFreeGrammar ℕ) (w : Word) (r : ContextFreeRule ℕ g.NT) : Prop :=
  ∃ v, Yields g r.output v ∧ UniqueYield g r.output v ∧ v.Sublist w ∧
    ∀ u ∈ r.output.map (piece g), u.length = 1 ∨ u.length < v.length

open Classical in
private noncomputable def rows (g : ContextFreeGrammar ℕ) (w : Word) : Finset Row :=
  (g.rules.filter (Useful g w)).image fun r => r.output.map (piece g)

variable {g : ContextFreeGrammar ℕ} {w v : Word} {r : ContextFreeRule ℕ g.NT}

-- A right side with a nonterminal piece as long as its yield adds nothing:
-- the very same word is already covered by that child. This also handles cycles
-- and erasing productions, without a normal-form transformation.
private theorem listed_of_rule (hr : r ∈ g.rules) (hy : Yields g r.output v)
    (hu : UniqueYield g r.output v) (hs : v.Sublist w)
    (he : (r.output.map (piece g)).flatten = v)
    (hp : ∀ u ∈ r.output.map (piece g), u.length = 1 ∨ Listed (rows g w).toList u) :
    Listed (rows g w).toList v := by
  classical
  by_cases h : ∀ u ∈ r.output.map (piece g), u.length = 1 ∨ u.length < v.length
  · exact ⟨_, Finset.mem_toList.mpr (Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨hr, v, hy, hu, hs, h⟩, rfl⟩), he⟩
  push Not at h
  obtain ⟨u, hm, hn, hle⟩ := h
  have hs' : u.Sublist v := by simpa only [List.flatten_singleton, he] using
    (List.singleton_sublist.mpr hm).flatten
  exact hs'.eq_of_length_le hle ▸ (hp u hm).resolve_left hn

private theorem cover {α : List (Symbol ℕ g.NT)} (hy : Yields g α v)
    (hu : UniqueYield g α v) (hs : v.Sublist w) :
    (α.map (piece g)).flatten = v ∧
      ∀ u ∈ α.map (piece g), u.length = 1 ∨ Listed (rows g w).toList u := by
  induction hy with
  | nil => exact ⟨rfl, by simp⟩
  | @terminal a α v ht ih =>
    have he : piece g (.terminal a) = [a] := by
      apply yields_terminal_singleton_iff.mp
      exact Classical.epsilon_spec ⟨[a], .terminal a .nil⟩
    obtain ⟨hv, hp⟩ := ih (fun u h => (List.cons.inj (hu _ (.terminal a h))).2)
      ((List.tail_sublist (a :: v)).trans hs)
    rw [List.map_cons, he, List.flatten_cons, hv, List.forall_mem_cons]
    exact ⟨rfl, Or.inl rfl, hp⟩
  | @nonterminal r hr α v₁ v₂ ho ht iho iht =>
    have h₁ : UniqueYield g r.output v₁ := fun u h =>
      List.append_cancel_right (hu _ (.nonterminal hr h ht))
    have h₂ : UniqueYield g α v₂ := fun u h =>
      List.append_cancel_left (hu _ (.nonterminal hr ho h))
    have he : piece g (.nonterminal r.input) = v₁ := by
      have h : Yields g [.nonterminal r.input] (piece g (.nonterminal r.input)) :=
        Classical.epsilon_spec ⟨v₁, yields_of_rule hr ho⟩
      exact List.append_cancel_right (hu _ (h.append ht))
    have hs₁ := (List.sublist_append_left v₁ v₂).trans hs
    obtain ⟨hv, hp⟩ := iho h₁ hs₁
    obtain ⟨hv', hp'⟩ := iht h₂ ((List.sublist_append_right v₁ v₂).trans hs)
    rw [List.map_cons, he, List.flatten_cons, hv', List.forall_mem_cons]
    exact ⟨rfl, Or.inr (listed_of_rule hr ho h₁ hs₁ hv hp), hp'⟩

private theorem rows_spec (hg : g.language = {w}) :
    Valid (rows g w).toList w ∧ (∀ a ∈ rows g w, a.flatten.Sublist w) ∧
      (rows g w).toList.flatten.length ≤ grammarSize g := by
  classical
  have hm : w ∈ g.language := by rw [hg]; exact rfl
  obtain ⟨s, hs, hi, hy⟩ := yields_nonterminal_singleton_iff.mp (mem_language_iff_yields.mp hm)
  have hu : UniqueYield g s.output w := by
    intro v hv
    have h : v ∈ g.language := mem_language_iff_yields.mpr (hi ▸ yields_of_rule hs hv)
    rw [hg] at h
    exact h
  obtain ⟨he, hp⟩ := cover hy hu (List.Sublist.refl w)
  refine ⟨⟨listed_of_rule hs hy hu (List.Sublist.refl w) he hp, ?_⟩, ?_, ?_⟩
  · intro a ha u hmem
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    obtain ⟨v, hv, huniq, hsub, hlt⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hflat, hpiece⟩ := cover hv huniq hsub
    rw [hflat]
    by_cases h : u.length = 1
    · exact Or.inl h
    · exact Or.inr ⟨(hlt u hmem).resolve_left h, (hpiece u hmem).resolve_left h⟩
  · intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, huniq, hsub, -⟩ := (Finset.mem_filter.mp ht).2
    rwa [(cover hv huniq hsub).1]
  · rw [List.length_flatten, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
    calc
      _ ≤ ∑ r ∈ g.rules.filter (Useful g w), (r.output.map (piece g)).length :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
      _ ≤ grammarSize g := by
        simp only [List.length_map, grammarSize]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ### Short certificates, including for binary bounds -/

-- The single rule spelling out w caps the number of pieces at |w|, even when
-- the bound itself is exponentially large. For the empty word this rule is empty.
private theorem short_table {K : ℕ} (h : SmallestGrammarFeasible (w, K)) :
    ∃ s : Finset Row, Valid s.toList w ∧ (∀ a ∈ s, a.flatten.Sublist w) ∧
      s.toList.flatten.length ≤ w.length ∧ s.toList.flatten.length ≤ K := by
  by_cases hk : w.length ≤ K
  · let a := w.map fun x => [x]
    have he : a.flatten = w := by simpa only [a, ← List.flatMap_def] using List.flatMap_singleton' w
    refine ⟨{a}, ⟨⟨a, by simp, he⟩, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_toList, Finset.mem_singleton, forall_eq]
      intro u hu
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hu
      exact Or.inl rfl
    · simp [he]
    · simp [a]
    · simpa [a] using hk
  obtain ⟨g, hg, hsize⟩ := h
  obtain ⟨hc, hs, hl⟩ := rows_spec hg
  exact ⟨_, hc, hs, (hl.trans hsize).trans (le_of_not_ge hk), hl.trans hsize⟩

private noncomputable def bound : Polynomial ℕ :=
  open Polynomial in
  (X + 1) * (C 2 * (X * X) + 1)

/-- If the rows of a finite set spell sublists of `w` and together have at most `w.length`
pieces, their list encoding fits the cubic bound in the encoded length of `(w, K)` for any `K`. The
sublist encoding estimate follows `CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`. -/
private theorem table_length {K : ℕ} {s : Finset Row} (hsub : ∀ a ∈ s, a.flatten.Sublist w)
    (hl : s.toList.flatten.length ≤ w.length) :
    (bitEncode s.toList).length ≤ bound.eval (bitEncode (w, K)).length := by
  let n := (bitEncode (w, K)).length
  have hw : 2 * (bitEncode w).length + 1 ≤ n := by
    simp only [n, length_bitEncode_prod]
    exact Nat.le_add_right _ _
  have hn : w.length ≤ n := (length_le_length_bitEncode w).trans (by omega)
  rw [List.length_flatten, ← List.sum_toFinset _ s.nodup_toList, Finset.toList_toFinset] at hl
  -- All rows except the (unique possible) empty row cost at least one.
  have hcard : s.toList.length ≤ n + 1 := by
    have h : (s.erase []).card ≤ w.length := calc
      _ = ∑ _a ∈ s.erase [], 1 := by simp
      _ ≤ ∑ a ∈ s.erase [], a.length := Finset.sum_le_sum fun a ha =>
        List.length_pos_iff.mpr (Finset.mem_erase.mp ha).1
      _ ≤ ∑ a ∈ s, a.length := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ ≤ _ := hl
    have := Finset.pred_card_le_card_erase (s := s) (a := [])
    rw [Finset.length_toList]
    omega
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  refine (length_bitEncode_list_le (m := n * n) ?_).trans (Nat.mul_le_mul_right _ hcard)
  intro a ha
  have ha' := Finset.mem_toList.mp ha
  have hrow : a.length ≤ n :=
    (Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) ha').trans (hl.trans hn)
  refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul hrow hw)
  intro u hu
  have hpiece : u.Sublist a.flatten := by
    simpa only [List.flatten_singleton] using (List.singleton_sublist.mpr hu).flatten
  exact length_bitEncode_sublist (hpiece.trans (hsub a ha'))

/-! ### Polynomial-time verification -/

private def hasRow (c : Table) (u : Word) : Bool := c.any fun a => decide (a.flatten = u)

private def checkRow (c : Table) (a : Row) : Bool :=
  a.all fun u => decide (u.length = 1) ||
    (decide (u.length < a.flatten.length) && hasRow c u)

private def check (q : SmallestGrammarInstance × Table) : Bool :=
  (hasRow q.2 q.1.1 && q.2.all (checkRow q.2)) && decide (q.2.flatten.length < q.1.2 + 1)

private theorem check_iff {i : SmallestGrammarInstance} {c : Table} :
    check (i, c) = true ↔ Valid c i.1 ∧ c.flatten.length ≤ i.2 := by
  simp only [check, checkRow, hasRow, Valid, Listed, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]

-- `PolyRaw.decide_eq` replaces the zip criterion for comparing words used in
-- `CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`.
private theorem polyCheck : PolyRaw check := by
  unfold check checkRow hasRow
  fun_prop

-- `mem_NP_of_polyRaw` handles the unframing and decoding previously done as in
-- `CSLibExt.Complexity.NPComplete.MinimumStringAttractorMemNP`.

/-- **SMALLEST GRAMMAR belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem smallestGrammar_mem_NP :
    smallestGrammarDec ∈ Cslib.Complexity.NP := by
  have hw := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := SmallestGrammarFeasible)
    (polyCanonical_prod hw polyCanonical_nat) (polyDecodable_prod hd polyDecodable_nat)
    (polyCanonical_list (polyCanonical_list hw)) (polyDecodable_list (polyDecodable_list hd))
    ?_ polyCheck ?_ bound ?_
  · intro x
    cases hx : bitDecode (α := SmallestGrammarInstance) x <;> simp [smallestGrammarDec, hx]
  · rintro ⟨w, K⟩ c h
    obtain ⟨hc, hk⟩ := check_iff.mp h
    exact feasible_of_valid hc hk
  · rintro ⟨w, K⟩ hf
    obtain ⟨s, hc, hs, hl, hk⟩ := short_table hf
    exact ⟨s.toList, check_iff.mpr ⟨hc, hk⟩, table_length hs hl⟩

end MetaMathlibExt.Complexity.NPComplete.SmallestGrammar
