/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM CUT LINEAR ARRANGEMENT belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT44] MINIMUM CUT
LINEAR ARRANGEMENT (credited there to F. Gavril, "Some NP-complete problems on
graphs", Proc. 11th Conference on Information Sciences and Systems, Johns
Hopkins University (1977), 91-95);
B. Monien and I. H. Sudborough, "Min cut is NP-complete for edge weighted
trees", Theoretical Computer Science 58 (1988), 209-229,
doi:10.1016/0304-3975(88)90028-X (NP-complete already for planar graphs of
maximum degree three).
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Perm.Subperm

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

/-!
# MINIMUM CUT LINEAR ARRANGEMENT belongs to NP

INSTANCE: a graph `G = (V, E)` and a positive integer `K`. QUESTION: is there a one-to-one
function `f : V → {1, 2, ..., |V|}` such that for all `i`, `1 ≤ i < |V|`,
`|{{u, v} ∈ E : f(u) ≤ i < f(v)}| ≤ K`? (This is the cutwidth problem.)

The vertices are `0, ..., n - 1` and the edges are given as a list of unordered pairs, one entry
per edge. A one-to-one `f : V → {1, ..., |V|}` is a bijection. As in
`WantedExt.Complexity.NPComplete.MinimumLinearArrangementWanted`, it is represented by a list
`perm` that is a permutation of `0, ..., n - 1`: vertex `v` sits at position `perm.idxOf v`, and
`f(v) = perm.idxOf v + 1`. The cut at `i` (`1 ≤ i < |V|`) is the cut after position `j = i - 1`
(`j + 1 < n`), and `f(u) ≤ i < f(v)` becomes `perm.idxOf u ≤ j < perm.idxOf v`. An edge
`{u, v}` is cut when one of its endpoints is at a position `≤ j` and the other at a position
`> j`; since the edge is unordered, both orientations of the list entry are tested. Under
`WellFormed` the edge list has one entry per edge, so the filtered list's length is the number
of cut edges.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The binary vertex count can be exponential in the input length. For a well-formed instance
with a feasible permutation, deleting the isolated vertices gives an order of the edge endpoints
whose encoding has length at most the square of the canonical instance encoding length.
The verifier checks well-formedness, requires a list of distinct vertices in range containing
all endpoints, and checks that at most `K` edges cross each cut after a listed vertex.
Appending the omitted vertices preserves these cuts and creates no new crossings.
-/

/-- An instance: vertex count `n` (vertices `0, ..., n - 1`), edge list, bound `K`. -/
abbrev MinimumCutLinearArrangementInstance := ℕ × List (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: the edge list describes a simple graph on `0, ..., n - 1`
(no duplicate edges in either orientation, no self-loops, endpoints in range), and `0 < K`. -/
def WellFormed (i : MinimumCutLinearArrangementInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    0 < i.2.2

/-- A one-to-one numbering of the vertices, given by the positions in a permutation `perm` of
`0, ..., n - 1`, such that for every cut position `j` with `j + 1 < n` at most `K` entries
`(u, v)` of the edge list have one endpoint at a position `≤ j` and the other at a position
`> j`; a vertex not in `perm` has position `n`. Entries are counted, so `(0, 1)` and `(1, 0)`
count twice; on a simple edge list, which well-formedness checks, this counts edges. -/
def MinimumCutLinearArrangementFeasible (i : MinimumCutLinearArrangementInstance) : Prop :=
  ∃ perm : List ℕ, perm.Perm (List.range i.1) ∧
    ∀ j, j + 1 < i.1 →
      (i.2.1.filter fun e => (perm.idxOf e.1 ≤ j ∧ j < perm.idxOf e.2) ∨
        (perm.idxOf e.2 ≤ j ∧ j < perm.idxOf e.1)).length ≤ i.2.2

open Classical in
/-- MINIMUM CUT LINEAR ARRANGEMENT as a decision problem over bitstrings. -/
noncomputable def minimumCutLinearArrangementDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumCutLinearArrangementInstance) x with
  | some i => decide (WellFormed i ∧ MinimumCutLinearArrangementFeasible i)
  | none => false

private def cut (p : List ℕ) (es : List (ℕ × ℕ)) (j : ℕ) :=
  es.filter fun e => (p.idxOf e.1 ≤ j ∧ j < p.idxOf e.2) ∨ (p.idxOf e.2 ≤ j ∧ j < p.idxOf e.1)

private def check (i : MinimumCutLinearArrangementInstance) (c : List ℕ) : Prop :=
  WellFormed i ∧ c.Nodup ∧ (∀ v ∈ c, v < i.1) ∧
    (∀ e ∈ i.2.1, e.1 ∈ c ∧ e.2 ∈ c) ∧
    ∀ j ∈ List.range c.length, (cut c i.2.1 j).length ≤ i.2.2

-- Past the last interior cut, every endpoint lies on the left.
private theorem cut_le {p : List ℕ} {es : List (ℕ × ℕ)} {k : ℕ}
    (he : ∀ e ∈ es, e.1 ∈ p ∧ e.2 ∈ p)
    (hc : ∀ j, j + 1 < p.length → (cut p es j).length ≤ k) (j : ℕ) :
    (cut p es j).length ≤ k := by
  by_cases hj : j + 1 < p.length
  · exact hc j hj
  have hz : cut p es j = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e h
    have hu := List.idxOf_lt_length_of_mem (he e h).1
    have hv := List.idxOf_lt_length_of_mem (he e h).2
    simp only [decide_eq_true_eq]
    omega
  simp [hz]

private theorem sound {i : MinimumCutLinearArrangementInstance} {c : List ℕ}
    (h : check i c) : MinimumCutLinearArrangementFeasible i := by
  obtain ⟨-, hd, hv, he, hc⟩ := h
  have hs : c.Subperm (List.range i.1) := hd.subperm fun v h => List.mem_range.mpr (hv v h)
  have hp := List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp hs)
  refine ⟨_, hp, fun j _ => ?_⟩
  have eq : cut (c ++ (List.range i.1).diff c) i.2.1 j = cut c i.2.1 j := by
    apply List.filter_congr
    intro e h
    rw [List.idxOf_append_of_mem (he e h).1, List.idxOf_append_of_mem (he e h).2]
  change (cut _ _ _).length ≤ _
  rw [eq]
  exact cut_le he (fun j hj => hc j (List.mem_range.mpr (by omega))) j

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private theorem complete {i : MinimumCutLinearArrangementInstance} (hw : WellFormed i)
    (hf : MinimumCutLinearArrangementFeasible i) :
    ∃ c, check i c ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  obtain ⟨p, hp, hc⟩ := hf
  let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
  let c := p.filter fun v => v ∈ ends
  have hd := hp.nodup_iff.mpr List.nodup_range
  have hcd : c.Nodup := hd.filter _
  have hv (v) (h : v ∈ c) : v < i.1 :=
    List.mem_range.mp (hp.mem_iff.mp (List.mem_filter.mp h).1)
  have he (e) (h : e ∈ i.2.1) : e.1 ∈ p ∧ e.2 ∈ p :=
    ⟨hp.mem_iff.mpr (List.mem_range.mpr (hw.1.2 e h).1),
      hp.mem_iff.mpr (List.mem_range.mpr (hw.1.2 e h).2.1)⟩
  have hce (e) (h : e ∈ i.2.1) : e.1 ∈ c ∧ e.2 ∈ c := by
    simp only [c, List.mem_filter, decide_eq_true_eq, ends, List.mem_append]
    exact ⟨⟨(he e h).1, .inl (List.mem_map_of_mem h)⟩, ⟨(he e h).2, .inr (List.mem_map_of_mem h)⟩⟩
  refine ⟨c, ⟨hw, hcd, hv, hce, ?_⟩, ?_⟩
  · -- The embedding sends each cut of the filtered list to a cut of the original order.
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp
      (show c.Sublist p from List.filter_sublist)
    have pos (v) (h : v ∈ c) : p.idxOf v = f (c.idxOf v) := by
      apply (hd.getElem?_inj (List.idxOf_lt_length_of_mem (List.mem_filter.mp h).1)).mp
      rw [← hf, List.getElem?_idxOf h, List.getElem?_idxOf (List.mem_filter.mp h).1]
    intro j _
    have eq : cut p i.2.1 (f j) = cut c i.2.1 j := by
      apply List.filter_congr
      intro e h
      simp only [pos _ (hce e h).1, pos _ (hce e h).2, f.le_iff_le, f.lt_iff_lt]
    rw [← eq]
    exact cut_le he (fun j hj => hc j (by simpa only [hp.length_eq, List.length_range] using hj)) _
  · have hl := hcd.length_le_of_subset (show c ⊆ ends from fun _ h =>
      of_decide_eq_true (List.mem_filter.mp h).2)
    simp only [ends, List.length_append, List.length_map] at hl
    refine (length_bitEncode_list_le (m := i.1.size) ?_).trans ?_
    · intro v h
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le_size (hv v h).le
    rw [pow_two, length_bitEncode_prod, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := PolyRaw.length_le_encode_list i.2.1
    exact Nat.mul_le_mul (by omega) (by omega)

open Classical in
private theorem poly_check : PolyRaw (fun z : MinimumCutLinearArrangementInstance × List ℕ =>
    decide (check z.1 z.2)) := by
  simp only [check, WellFormed, cut, ← List.dedup_eq_self, ne_eq, ← Nat.not_lt,
    List.decide_forall_mem, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **MINIMUM CUT LINEAR ARRANGEMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangement_mem_NP :
    minimumCutLinearArrangementDec ∈ Cslib.Complexity.NP := by
  classical
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumCutLinearArrangementFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cp polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dp polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (fun x => ?_) poly_check (fun _ _ h => ?_) (Polynomial.X ^ 2) ?_
  · cases hx : bitDecode (α := MinimumCutLinearArrangementInstance) x <;>
      simp [minimumCutLinearArrangementDec, hx]
  · have hc := of_decide_eq_true h
    exact ⟨hc.1, sound hc⟩
  · rintro i ⟨hw, hf⟩
    simpa only [decide_eq_true_eq, Polynomial.eval_pow, Polynomial.eval_X] using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
