/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Multiple sequence alignment with SP-score belongs to NP

A certificate lists columns. For each input row, the verifier reads the first bit of its
cell as a letter, treating an empty or missing cell as a gap. It rejects all-gap columns and
checks that deleting gaps recovers each input string. It counts mismatches over all columns
and pairs of rows $i < j$ and compares the total with the budget.

A valid alignment has at most as many columns as there are input letters. Writing each gap as
an empty list and each letter as a singleton gives every yes-instance of canonical encoded
length $n$ an accepted certificate of encoded length at most $n(14n + 1)$.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore

open Cslib.Algorithms.Lean Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding

private abbrev Column := List (List Bool)

private def cell (c : Column) (i : ℕ) : List Bool := (c.getD i []).take 1

private def cost (k : ℕ) (c : Column) : ℕ :=
  ((List.range k).map fun i =>
    ((List.range k).map fun j =>
      if i < j then (if cell c i = cell c j then 0 else 1) else 0).sum).sum

private def check (p : MultipleSequenceAlignmentSPScoreInstance × List Column) : Bool :=
  let ss := p.1.1
  let cs := p.2
  (cs.all fun c => (List.range ss.length).any fun i => !(cell c i).isEmpty) &&
    ((List.range ss.length).all fun i => decide ((cs.flatMap fun c => cell c i) = ss.getD i [])) &&
    decide ((cs.map (cost ss.length)).sum ≤ p.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check cost cell
  fun_prop

/-! ### Reading a certificate as an alignment -/

variable {k : ℕ}

private def readColumn (k : ℕ) (c : Column) (i : Fin k) : Option Bool := (c.getD i.val []).head?

private theorem cell_eq (c : Column) (i : Fin k) :
    cell c i.val = (readColumn k c i).toList := List.take_one

private theorem indices (k : ℕ) : List.range k = List.ofFn (@Fin.val k) := by
  rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range]

private theorem cost_eq (k : ℕ) (c : Column) :
    (cost k c : ℤ) = columnSP unitScore 1 (readColumn k c) := by
  have h : ∀ a b : Option Bool,
      (if a.toList = b.toList then (0 : ℤ) else 1) = columnScore unitScore 1 (a, b) := by decide
  rw [columnSP, pairFinset, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [cost, indices, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_zero, Nat.cast_one, cell_eq, h, Fin.lt_def]

private theorem check_iff (ss : List (List Bool)) (K : ℕ) (cs : List Column) :
    check ((ss, K), cs) = true ↔ IsMSAlignment ss.get (cs.map (readColumn ss.length)) ∧
      msaScore unitScore 1 (cs.map (readColumn ss.length)) ≤ (K : ℤ) := by
  have hs : ((cs.map (cost ss.length)).sum : ℤ) =
      msaScore unitScore 1 (cs.map (readColumn ss.length)) := by
    simp only [msaScore, Nat.cast_list_sum, List.map_map, Function.comp_def, cost_eq]
  rw [← hs, Nat.cast_le]
  simp [check, IsMSAlignment, indices, List.mem_ofFn, cell_eq, List.filterMap_eq_flatMap_toList,
    List.flatMap_map]

/-! ### Constructing a short certificate -/

private def certificate (A : MSAlignment k Bool) : List Column :=
  A.map fun c => List.ofFn fun i => (c i).toList

private theorem read_certificate (A : MSAlignment k Bool) :
    (certificate A).map (readColumn k) = A := by
  have h (c : Fin k → Option Bool) : readColumn k (List.ofFn fun i => (c i).toList) = c := by
    funext i
    simp [readColumn, List.getD_eq_getElem?_getD]
  simp [certificate, List.map_map, Function.comp_def, h]

private def row (A : MSAlignment k Bool) (i : Fin k) := A.map fun c => c i

private theorem columns_le (A : MSAlignment k Bool) (h : ∀ c ∈ A, ∃ i, c i ≠ none) :
    A.length ≤ ∑ i, ((row A i).filterMap id).length := by
  induction A with
  | nil => simp
  | cons c A ih =>
    obtain ⟨⟨i, hi⟩, ht⟩ := List.forall_mem_cons.mp h
    have he (j : Fin k) : ((row (c :: A) j).filterMap id).length =
        ((row A j).filterMap id).length + if c j = none then 0 else 1 := by
      change ((c j :: row A j).filterMap id).length = _
      cases c j <;> rfl
    simp only [List.length_cons, he, Finset.sum_add_distrib]
    refine Nat.add_le_add (ih ht) ?_
    exact le_trans (by simp [hi] : 1 ≤ if c i = none then 0 else 1)
      (Finset.single_le_sum (f := fun j => if c j = none then 0 else 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private theorem certificate_le {ss : List (List Bool)} {A : MSAlignment ss.length Bool}
    (ha : IsMSAlignment ss.get A) {n : ℕ} (hn : (bitEncode ss).length ≤ n) :
    (bitEncode (certificate A)).length ≤ n * (14 * n + 1) := by
  have hk := (PolyRaw.length_le_encode_list ss).trans hn
  have hw : A.length ≤ n := by
    have hb := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode ss)
    rw [← List.ofFn_getElem_eq_map ss List.length, List.sum_ofFn] at hb
    have hr (i : Fin ss.length) : (row A i).filterMap id = ss.get i := ha.2 i
    exact (columns_le A ha.1).trans (by simp only [hr]; exact hb.trans hn)
  refine (PolyRaw.length_encode_list_le (certificate A) (7 * n) ?_).trans
    (Nat.mul_le_mul (by simpa only [certificate, List.length_map] using hw) (by omega))
  intro c hc
  obtain ⟨col, -, rfl⟩ := List.mem_map.mp hc
  refine (PolyRaw.length_encode_list_le _ 3 ?_).trans (by rw [List.length_ofFn]; omega)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have h : ∀ a : Option Bool, (bitEncode a.toList).length ≤ 3 := by decide
  exact h (col i)

/-- **MULTIPLE SEQUENCE ALIGNMENT WITH SP-SCORE (unit metric, binary alphabet) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem multipleSequenceAlignmentSPScore_mem_NP :
    multipleSequenceAlignmentSPScoreDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  refine mem_NP_of_polyRaw (P := MultipleSequenceAlignmentSPScoreFeasible)
    (polyCanonical_prod hc polyCanonical_nat) (polyDecodable_prod hd polyDecodable_nat)
    (polyCanonical_list hc) (polyDecodable_list hd) ?_ polyCheck ?_
    (Polynomial.X * (Polynomial.C 14 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := MultipleSequenceAlignmentSPScoreInstance) x <;>
      simp [multipleSequenceAlignmentSPScoreDec, hx, WellFormed]
  · rintro ⟨ss, K⟩ cs h
    exact ⟨cs.map (readColumn ss.length), (check_iff ss K cs).mp h⟩
  · rintro ⟨ss, K⟩ ⟨A, ha, hb⟩
    refine ⟨certificate A, (check_iff ss K _).mpr ?_, ?_⟩
    · rw [read_certificate]
      exact ⟨ha, hb⟩
    · simpa using certificate_le ha (PolyRaw.length_encode_fst_le (ss, K))

end MetaMathlibExt.Complexity.NPComplete.MultipleSequenceAlignmentSPScore
