/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaxCutDefs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Order.Defs.Unbundled
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SIMPLE MAX CUT on comparability graphs belongs to NP

Every yes-instance `i` has a polynomial-time verifiable certificate of at most
`28 * ((bitEncode i).length + 1) ^ 2` bits.

The definitions come from `SimpleMaxCutComparabilityWanted`. In `WellFormed` the comparability
predicate is unfolded at `Fin i.1`, since the general predicate lives in `WantedExt`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability

open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance MaxCutFeasible)

@[expose] public section

/-- An instance: the vertex count `n`, the edge list, and the bound `K`; this is the MAXIMUM
CUT instance type. -/
abbrev SimpleMaxCutComparabilityInstance := MaxCutInstance

/-- Well-formedness of an instance: a well-formed MAXIMUM CUT instance (a simple edge list on
the vertices `0, ..., n - 1`) whose graph is a comparability graph, and `0 < K`. -/
def WellFormed (i : SimpleMaxCutComparabilityInstance) : Prop :=
  MaxCut.WellFormed i ∧
    (∃ r : Fin i.1 → Fin i.1 → Prop, IsStrictOrder (Fin i.1) r ∧
      ∀ u v, (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1).Adj u v ↔ r u v ∨ r v u) ∧
    0 < i.2.2

/-- A partition `V₁ = S`, `V₂ = V - S` with at least `K` edges between the two sets (the
MAXIMUM CUT question). -/
def SimpleMaxCutComparabilityFeasible (i : SimpleMaxCutComparabilityInstance) : Prop :=
  MaxCutFeasible i

open Classical in
/-- SIMPLE MAX CUT on comparability graphs as a decision problem over bitstrings. -/
noncomputable def simpleMaxCutComparabilityDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SimpleMaxCutComparabilityInstance) x with
  | some i => decide (WellFormed i ∧ SimpleMaxCutComparabilityFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)

-- The vertex count is binary. Rather than enumerate the vertices, list a transitive orientation
-- `R` and the endpoints `S` on one side of the cut. The verifier checks transitivity by looking
-- for a shortcut for each composable pair of arcs, and counts the edges with exactly one end in
-- `S`. Isolated vertices need no entries in either list.
private def check (n : ℕ) (E : Edges) (K : ℕ) (R : Edges) (S : List ℕ) : Bool :=
  decide (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) &&
  decide (0 < K ∧ ∀ e ∈ E, e ∈ R ∨ e.swap ∈ R) &&
  decide (∀ a ∈ R, (a ∈ E ∨ a.swap ∈ E) ∧ ∀ b ∈ R, a.2 = b.1 → (a.1, b.2) ∈ R) &&
  decide (K ≤ (E.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.1 ∉ S ∧ e.2 ∈ S)).length)

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun z : MaxCutInstance × Edges × List ℕ =>
    check z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2 := by
  simp only [check, ← List.dedup_eq_self, imp_iff_not_or, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem, Prod.swap]
  fun_prop

private theorem check_sound {n K : ℕ} {E R : Edges} {S : List ℕ} (h : check n E K R S = true) :
    WellFormed (n, E, K) ∧ SimpleMaxCutComparabilityFeasible (n, E, K) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hk, edges⟩, arcs⟩, hl⟩ := h
  let r (u v : Fin n) := (u.val, v.val) ∈ R
  have adj {u v : Fin n} (h : r u v) : (edgeGraph n E).Adj u v := by
    have hm := (arcs _ h).1
    refine ⟨?_, hm⟩
    rintro rfl
    exact (hw.2 _ (hm.elim id id)).2.2.1 rfl
  have order : IsStrictOrder (Fin n) r := {
    irrefl := fun _ h => (adj h).ne rfl
    trans := fun _ _ _ huv hvw => (arcs _ huv).2 _ hvw rfl }
  refine ⟨⟨hw, ⟨r, order, fun u v => ⟨fun h => ?_, fun h => h.elim adj (fun a => (adj a).symm)⟩⟩,
    hk⟩, (Finset.range n).filter (· ∈ S), by simp +contextual, _, List.filter_sublist, hl,
    fun e he => ?_⟩
  · exact h.2.elim (edges _) fun h => (edges _ h).symm
  · obtain ⟨hE, hS⟩ := List.mem_filter.mp he
    obtain ⟨hu, hv, -⟩ := hw.2 e hE
    simpa [hu, hv] using hS

-- Enumerate both directions of each edge and retain exactly the ordered pairs of `r`.
private theorem orientation {n : ℕ} {E : Edges}
    {r : Fin n → Fin n → Prop} (ho : IsStrictOrder (Fin n) r)
    (h : ∀ u v, (edgeGraph n E).Adj u v ↔ r u v ∨ r v u) :
    ∃ R : Edges, R.length ≤ 2 * E.length ∧
      (∀ u v : Fin n, (u.val, v.val) ∈ R ↔ r u v) ∧
      ∀ a ∈ R, (a ∈ E ∨ a.swap ∈ E) ∧ ∀ b ∈ R, a.2 = b.1 → (a.1, b.2) ∈ R := by
  classical
  let R := (E ++ E.map Prod.swap).filter fun a =>
    decide (∃ u v : Fin n, a = (u.val, v.val) ∧ r u v)
  have spec (a : ℕ × ℕ) : a ∈ R ↔ ∃ u v : Fin n, a = (u.val, v.val) ∧ r u v := by
    simp only [R, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro ⟨u, v, rfl, huv⟩
    rcases ((h u v).mpr (Or.inl huv)).2 with he | he
    · exact List.mem_append_left _ he
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  refine ⟨R, (List.length_filter_le _ _).trans (by simp [two_mul]), ?_, ?_⟩
  · intro u v
    rw [spec]
    refine ⟨?_, fun huv => ⟨u, v, rfl, huv⟩⟩
    rintro ⟨x, y, he, hxy⟩
    obtain ⟨rfl, rfl⟩ := And.intro (Fin.ext (Prod.mk.inj he).1) (Fin.ext (Prod.mk.inj he).2)
    exact hxy
  · intro a ha
    obtain ⟨u, v, rfl, huv⟩ := (spec _).mp ha
    refine ⟨((h u v).mpr (Or.inl huv)).2, fun b hb => ?_⟩
    obtain ⟨x, y, rfl, hxy⟩ := (spec _).mp hb
    intro eq
    obtain rfl : v = x := Fin.ext eq
    exact (spec _).mpr ⟨u, y, rfl, ho.trans u v y huv hxy⟩

private theorem check_complete {n K : ℕ} {E : Edges} (hw : WellFormed (n, E, K))
    (hf : SimpleMaxCutComparabilityFeasible (n, E, K)) :
    ∃ (R : Edges) (S : List ℕ), check n E K R S = true ∧
      (bitEncode (R, S)).length ≤ 28 * ((bitEncode (n, E, K)).length + 1) ^ 2 := by
  obtain ⟨he, ⟨r, ho, adj⟩, hk⟩ := hw
  obtain ⟨R, hr, spec, arcs⟩ := orientation ho adj
  obtain ⟨A, hA, cut, hc, hl, cross⟩ := hf
  let S := (E.map Prod.fst ++ E.map Prod.snd).filter (· ∈ A)
  have hS : S.length ≤ 2 * E.length := (List.length_filter_le _ _).trans (by simp [two_mul])
  refine ⟨R, S, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨he, hk, fun ⟨u, v⟩ h => ?_⟩, arcs⟩, hl.trans ?_⟩
    · obtain ⟨hu, hv, hne, -⟩ := he.2 _ h
      exact ((adj ⟨u, hu⟩ ⟨v, hv⟩).mp ⟨fun eq => hne (congrArg Fin.val eq), Or.inl h⟩).imp
        (spec _ _).mpr (spec _ _).mpr
    · refine (List.sublist_filter_iff.mpr
        ⟨cut, hc, (List.filter_eq_self.mpr fun e h => ?_).symm⟩).length_le
      have left : e.1 ∈ E.map Prod.fst := List.mem_map_of_mem (hc.subset h)
      have right : e.2 ∈ E.map Prod.snd := List.mem_map_of_mem (hc.subset h)
      simpa only [S, List.mem_filter, List.mem_append, left, right, true_or, or_true, true_and,
        decide_eq_true_eq] using cross e h
  · set L := (bitEncode (n, E, K)).length
    have hE : E.length ≤ L := (PolyRaw.length_le_encode_list E).trans
      ((PolyRaw.length_encode_fst_le (E, K)).trans (PolyRaw.length_encode_snd_le (n, E, K)))
    have lt {v : ℕ} (h : v < n) : (bitEncode v).length ≤ L :=
      (PolyRaw.length_encode_nat_mono h.le).trans (PolyRaw.length_encode_fst_le (n, E, K))
    have bR := PolyRaw.length_encode_list_le R (3 * L + 1) fun a ha => by
      have h : a.1 < n ∧ a.2 < n := (arcs a ha).1.elim (fun h => ⟨(he.2 _ h).1, (he.2 _ h).2.1⟩)
        fun h => ⟨(he.2 _ h).2.1, (he.2 _ h).1⟩
      rw [PolyRaw.length_encode_prod]
      have := lt h.1
      have := lt h.2
      omega
    have bS := PolyRaw.length_encode_list_le S L fun v h =>
      lt (hA v (of_decide_eq_true (List.mem_filter.mp h).2))
    rw [PolyRaw.length_encode_prod]
    nlinarith

/-- **SIMPLE MAX CUT on comparability graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutComparability_mem_NP :
    simpleMaxCutComparabilityDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_list cn)) (polyDecodable_prod dp (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ SimpleMaxCutComparabilityFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => check_sound) (Polynomial.C 28 * (Polynomial.X + 1) ^ 2) fun i hi => ?_
  · cases hx : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutComparabilityDec, hx]
  · obtain ⟨R, S, pass, bound⟩ := check_complete hi.1 hi.2
    exact ⟨(R, S), pass, by simpa using bound⟩

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutComparability
