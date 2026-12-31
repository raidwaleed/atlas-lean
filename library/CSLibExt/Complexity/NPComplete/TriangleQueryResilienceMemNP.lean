/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Resilience of the triangle query

Source:
C. Freire, W. Gatterbauer, N. Immerman and A. Meliou, "The complexity of resilience and
responsibility for self-join-free conjunctive queries", Proceedings of the VLDB Endowment 9(3)
(2015), 180-191, doi:10.14778/2850583.2850592, Definition 2 (resilience) and Proposition 10
(`RES(q△)` is NP-complete); extended version arXiv:1507.00674, Definition 2.1 and
Proposition 3.3 (reduction from 3SAT).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience

open Cslib.Databases.ConjunctiveQueries

/-!
# Resilience of the triangle query belongs to NP

The triangle query is the self-join-free Boolean conjunctive query
`q△ :- R(x, y), S(y, z), T(z, x)`, with every relation endogenous (its tuples may be deleted).
Its resilience problem `RES(q△)`:

INSTANCE: a database `D` with binary relations `R`, `S`, `T`, and an integer `k`.
QUESTION: does `D ⊨ q△` hold, and is there a set `Γ` of at most `k` tuples of `D` such that
`D - Γ ⊭ q△`?

The query and the satisfaction relation are those of `CSLibExt.Databases.ConjunctiveQueries`:
`q△` is the `CQ` with empty head and body `R(x, y), S(y, z), T(z, x)`, the relation names
`R, S, T` being `0, 1, 2` and the variables `x, y, z` being `0, 1, 2`; `D ⊨ q` is the
existence of a satisfying assignment (`Satisfies`). The domain is `ℕ` and a relation is given
by the list of its tuples (pairs), without repetition. Deleting `Γ` leaves a database `D'`
with `D' r ⊆ D r` for every relation `r`, and `|Γ|` is the number of tuples removed,
`∑ r ∈ {R, S, T}, |D r \ D' r|`; conversely every such `D'` arises from `Γ = D \ D'`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

A certificate is three lists of tuples to delete, one for each relation. The verifier checks that
no relation lists a tuple twice, that some tuples of `R` and `S` match and the closing tuple is in
`T`, that the three lists have at most `k` entries in total, and that no such triangle is left once
the listed tuples are dropped. Every entry counts towards `k`, even a repeated or absent tuple, so
an accepted certificate never understates the number of deletions. For a yes-instance, the tuples
deleted by a solution, each listed once, form an accepted certificate whose encoding is no longer
than the canonical encoding of the instance.
-/

/-- The triangle query `q△ :- R(x, y), S(y, z), T(z, x)`, with `R, S, T` named `0, 1, 2` and
`x, y, z` numbered `0, 1, 2`. -/
def triangleQuery : CQ := ⟨[], [(0, [0, 1]), (1, [1, 2]), (2, [2, 0])]⟩

/-- An instance: the tuples of `R`, `S` and `T`, and the bound `k`. -/
abbrev TriangleQueryResilienceInstance :=
  List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ

/-- The database of the instance: relation `0` is `R`, `1` is `S`, `2` is `T`, and every other
relation is empty. -/
def database (i : TriangleQueryResilienceInstance) : DB := fun r =>
  ((if r = 0 then i.1 else if r = 1 then i.2.1 else if r = 2 then i.2.2.1 else []).map
    fun t => [t.1, t.2]).toFinset

/-- Well-formedness of an instance: no relation lists a tuple twice. -/
def WellFormed (i : TriangleQueryResilienceInstance) : Prop :=
  i.1.Nodup ∧ i.2.1.Nodup ∧ i.2.2.1.Nodup

/-- `(D, k) ∈ RES(q△)`: `D ⊨ q△`, and deleting at most `k` tuples of `D` leaves a database
`D'` with `D' ⊭ q△`. -/
def TriangleQueryResilienceFeasible (i : TriangleQueryResilienceInstance) : Prop :=
  (∃ σ, Satisfies (database i) triangleQuery σ) ∧
    ∃ D' : DB, (∀ r, D' r ⊆ database i r) ∧
      ∑ r ∈ Finset.range 3, (database i r \ D' r).card ≤ i.2.2.2 ∧
      ¬ ∃ σ, Satisfies D' triangleQuery σ

open Classical in
/-- RESILIENCE OF THE TRIANGLE QUERY as a decision problem over bitstrings. -/
noncomputable def triangleQueryResilienceDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TriangleQueryResilienceInstance) x with
  | some i => decide (WellFormed i ∧ TriangleQueryResilienceFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_sublist)

/-! ### The check on decoded data -/

private abbrev Rows := List (ℕ × ℕ)

-- The tuples to delete from `R`, `S` and `T`.
private abbrev Deletions := Rows × Rows × Rows

-- The tuples that are not listed for deletion. The bound plays no role here and is set to `0`.
private def keep (i : TriangleQueryResilienceInstance) (c : Deletions) :
    TriangleQueryResilienceInstance :=
  (i.1.filter (· ∉ c.1), i.2.1.filter (· ∉ c.2.1), i.2.2.1.filter (· ∉ c.2.2), 0)

-- Look for matching tuples of `R` and `S` whose closing tuple is in `T`.
private def triangle (i : TriangleQueryResilienceInstance) : Bool :=
  i.1.any fun u => i.2.1.any fun v => decide (u.2 = v.1 ∧ (v.2, u.1) ∈ i.2.2.1)

-- The check on an instance `z.1` and a certificate `z.2`.
private def check (z : TriangleQueryResilienceInstance × Deletions) : Bool :=
  decide (z.1.1.Nodup ∧ z.1.2.1.Nodup ∧ z.1.2.2.1.Nodup) && triangle z.1 &&
    decide (z.2.1.length + z.2.2.1.length + z.2.2.2.length ≤ z.1.2.2.2) && !triangle (keep z.1 z.2)

/-- The Boolean triangle query holds precisely when the three relations contain a cycle
with matching entries. -/
public theorem satisfies_iff (D : DB) : (∃ σ, Satisfies D triangleQuery σ) ↔
    ∃ x y z, [x, y] ∈ D 0 ∧ [y, z] ∈ D 1 ∧ [z, x] ∈ D 2 := by
  simp only [Satisfies, triangleQuery, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil]
  constructor
  · exact fun ⟨σ, h⟩ => ⟨σ 0, σ 1, σ 2, h⟩
  · exact fun ⟨x, y, z, h⟩ => ⟨fun n => if n = 0 then x else if n = 1 then y else z, h⟩

private theorem mem_rows (R : Rows) (x y : ℕ) :
    [x, y] ∈ (R.map fun p => [p.1, p.2]).toFinset ↔ (x, y) ∈ R := by
  simp [List.mem_map, Prod.exists]

private theorem triangle_iff (i : TriangleQueryResilienceInstance) :
    triangle i = true ↔ ∃ σ, Satisfies (database i) triangleQuery σ := by
  simp only [satisfies_iff, triangle, List.any_eq_true, decide_eq_true_eq, database, ↓reduceIte,
    Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, mem_rows]
  exact ⟨fun ⟨u, hu, v, hv, h, ht⟩ => ⟨u.1, u.2, v.2, hu, h ▸ hv, ht⟩,
    fun ⟨x, y, z, hR, hS, hT⟩ => ⟨(x, y), hR, (y, z), hS, rfl, hT⟩⟩

private theorem check_iff {i : TriangleQueryResilienceInstance} {c : Deletions} :
    check (i, c) = true ↔ WellFormed i ∧ (∃ σ, Satisfies (database i) triangleQuery σ) ∧
      c.1.length + c.2.1.length + c.2.2.length ≤ i.2.2.2 ∧
      ¬ ∃ σ, Satisfies (database (keep i c)) triangleQuery σ := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, triangle_iff,
    decide_eq_true_eq, WellFormed, and_assoc]

private theorem sound {i : TriangleQueryResilienceInstance} {c : Deletions}
    (h : check (i, c) = true) : WellFormed i ∧ TriangleQueryResilienceFeasible i := by
  obtain ⟨hw, hyes, hcost, hno⟩ := check_iff.mp h
  have bound (R A : Rows) : ((R.map fun e => [e.1, e.2]).toFinset \
      ((R.filter (· ∉ A)).map fun e => [e.1, e.2]).toFinset).card ≤ A.length := by
    refine (Finset.card_le_card (t := (A.map fun e => [e.1, e.2]).toFinset) ?_).trans
      (by simpa using List.toFinset_card_le (A.map fun e => [e.1, e.2]))
    intro l
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_map, List.mem_filter]
    grind
  refine ⟨hw, hyes, database (keep i c), fun r => ?_, ?_, hno⟩
  · intro l
    simp only [database, keep, List.mem_toFinset, List.mem_map]
    grind
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact (Nat.add_le_add (Nat.add_le_add (bound _ _) (bound _ _)) (bound _ _)).trans hcost

-- If `R` repeats no tuple and `D` consists of tuples of `R`, then some list `A` has as many entries
-- as `R` has tuples outside `D`, and dropping the entries of `A` from `R` leaves exactly `D`.
private theorem exists_deletions {R : Rows} (hn : R.Nodup) {D : Finset (List ℕ)}
    (hD : D ⊆ (R.map fun e => [e.1, e.2]).toFinset) :
    ∃ A : Rows, (bitEncode A).length ≤ (bitEncode R).length ∧
      A.length = ((R.map fun e => [e.1, e.2]).toFinset \ D).card ∧
      ((R.filter (· ∉ A)).map fun e => [e.1, e.2]).toFinset = D := by
  refine ⟨R.filter fun e => [e.1, e.2] ∉ D, length_bitEncode_sublist List.filter_sublist, ?_, ?_⟩
  · have hf : Function.Injective fun e : ℕ × ℕ => [e.1, e.2] := fun _ _ h => by
      simpa [Prod.ext_iff] using h
    rw [← List.length_map (f := fun e : ℕ × ℕ => [e.1, e.2]),
      ← List.toFinset_card_of_nodup ((hn.filter _).map hf)]
    congr 1
    aesop
  · ext l
    have := @hD l
    aesop

private theorem complete {i : TriangleQueryResilienceInstance} (hw : WellFormed i)
    (hf : TriangleQueryResilienceFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ (bitEncode i).length := by
  obtain ⟨hyes, D, hsub, hcost, hno⟩ := hf
  obtain ⟨A, hlA, hA, eA⟩ := exists_deletions hw.1 (hsub 0)
  obtain ⟨B, hlB, hB, eB⟩ := exists_deletions hw.2.1 (hsub 1)
  obtain ⟨C, hlC, hC, eC⟩ := exists_deletions hw.2.2 (hsub 2)
  refine ⟨(A, B, C), check_iff.mpr ⟨hw, hyes, ?_, ?_⟩, ?_⟩
  · rw [hA, hB, hC]
    simpa [Finset.sum_range_succ, database] using hcost
  · have hD : database (keep i (A, B, C)) = D := by
      funext j
      match j with
      | 0 => exact eA
      | 1 => exact eB
      | 2 => exact eC
      | j + 3 => simpa [database, eq_comm] using hsub (j + 3)
    rwa [hD]
  · simp only [length_bitEncode_prod]
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw check := by
  unfold check triangle keep
  simp only [← List.dedup_eq_self, decide_not]
  fun_prop

/-- **RESILIENCE OF THE TRIANGLE QUERY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem triangleQueryResilience_mem_NP :
    triangleQueryResilienceDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cr : PolyCanonical Rows := polyCanonical_list (polyCanonical_prod cn cn)
  have dr : PolyDecodable Rows := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := TriangleQueryResilienceInstance) (β := Deletions)
    (polyCanonical_prod cr (polyCanonical_prod cr (polyCanonical_prod cr cn)))
    (polyDecodable_prod dr (polyDecodable_prod dr (polyDecodable_prod dr dn)))
    (polyCanonical_prod cr (polyCanonical_prod cr cr))
    (polyDecodable_prod dr (polyDecodable_prod dr dr))
    (P := fun i => WellFormed i ∧ TriangleQueryResilienceFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) Polynomial.X fun i h => ?_
  · cases h : bitDecode (α := TriangleQueryResilienceInstance) x <;>
      simp [triangleQueryResilienceDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.TriangleQueryResilience
