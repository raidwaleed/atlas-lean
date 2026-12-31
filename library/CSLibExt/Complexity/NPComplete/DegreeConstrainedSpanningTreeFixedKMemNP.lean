/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedKDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.GetD

/-!
# DEGREE CONSTRAINED SPANNING TREE with fixed bound belongs to NP

For fixed `K ≥ 2`, check that the input is a simple graph on `n ≥ K` vertices and guess
an ordered sublist of `n - 1` edges and one natural number per vertex. Count the selected
edges incident to each vertex and require at most `K`. Every vertex other than zero must
have a neighbor of strictly smaller rank along a selected edge, so all vertices reach zero.
The verifier loops over positions in the supplied rank list, not the binary vertex count.

On a yes-instance, distances to zero in the spanning tree give ranks below `n`, and the
input has at least `n - 1` edges. This gives a polynomial bound on the encoded length of
the witness constructed from the tree.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Karp (edgeGraph)
open DegreeConstrainedSpanningTree (DegreeConstrainedSpanningTreeFeasible)

private abbrev Edges := List (ℕ × ℕ)

private def incident (T : Edges) (v : ℕ) : Edges :=
  T.filter fun e => decide (e.1 = v ∨ e.2 = v)

private def check (K n : ℕ) (E T : Edges) (d : List ℕ) : Bool :=
  !decide (n < K) && decide (E.dedup = E) &&
    (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ E)) &&
    decide (E.filter (fun e => decide (e ∈ T)) = T) && decide (T.length = n - 1) &&
    decide (d.length = n) && (List.range d.length).all fun v =>
      !decide (K < (incident T v).length) && (decide (v = 0) ||
        (List.range d.length).any fun w => decide (d.getD w 0 < d.getD v 0) &&
          (decide ((v, w) ∈ T) || decide ((w, v) ∈ T)))

private theorem polyCheck (K : ℕ) :
    PolyRaw (fun z : DegreeConstrainedSpanningTreeFixedKInstance × Edges × List ℕ =>
      check K z.1.1 z.1.2 z.2.1 z.2.2) := by
  simp only [check, incident, Bool.decide_or]
  fun_prop

private theorem check_iff {K n : ℕ} (hK : 2 ≤ K) {E T : Edges} {d : List ℕ} :
    check K n E T d = true ↔ WellFormed K (n, E) ∧ T.Sublist E ∧ T.length = n - 1 ∧
      d.length = n ∧ ∀ v < n, (incident T v).length ≤ K ∧
        (v = 0 ∨ ∃ w < n, d.getD w 0 < d.getD v 0 ∧ ((v, w) ∈ T ∨ (w, v) ∈ T)) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.dedup_eq_self, List.all_eq_true, List.any_eq_true,
    List.mem_range, and_assoc]
  constructor
  · rintro ⟨hk, hnd, he, ht, hl, hd, hv⟩
    have hn : 0 < n := by omega
    exact ⟨⟨⟨hn, hnd, he⟩, hk⟩, ht ▸ List.filter_sublist, hl, hd, hd ▸ hv⟩
  · rintro ⟨⟨⟨_, hnd, he⟩, hk⟩, ht, hl, hd, hv⟩
    refine ⟨hk, hnd, he, ?_, hl, hd, hd.symm ▸ hv⟩
    have hs := ht.filter (fun e => decide (e ∈ T))
    rw [List.filter_eq_self.mpr (fun _ h => decide_eq_true h)] at hs
    apply Eq.symm
    apply hs.eq_of_length
    exact le_antisymm hs.length_le ((hnd.filter _).length_le_of_subset fun _ h =>
      of_decide_eq_true (List.mem_filter.mp h).2)

private theorem sound {K n : ℕ} (hK : 2 ≤ K) {E T : Edges} {d : List ℕ}
    (h : check K n E T d = true) :
    WellFormed K (n, E) ∧ DegreeConstrainedSpanningTreeFeasible (withBound K (n, E)) := by
  obtain ⟨hw, ht, hl, _, hv⟩ := (check_iff hK).mp h
  have hnd := hw.1.2.1.sublist ht
  refine ⟨hw, T, ht, hnd, hl, ?_, ?_⟩
  · let root : Fin n := ⟨0, hw.1.1⟩
    let rank (i : Fin n) := d.getD i.val 0
    refine (SimpleGraph.connected_iff_exists_forall_reachable (edgeGraph n T)).mpr ⟨root, ?_⟩
    intro v
    induction v using (measure rank).wf.induction with
    | h v ih =>
      rcases (hv v v.isLt).2 with hz | ⟨w, hw', hlt, he⟩
      · exact (Fin.ext hz : v = root) ▸ SimpleGraph.Reachable.rfl
      let u : Fin n := ⟨w, hw'⟩
      have adj : (edgeGraph n T).Adj v u := by
        refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨?_, he⟩
        exact fun eq => (ne_of_lt hlt) (congrArg rank eq.symm)
      exact (ih u hlt).trans adj.symm.reachable
  · rintro v hlt ⟨D, hd, hlen, hall⟩
    have hin : D ⊆ incident T v := fun e he =>
      List.mem_filter.mpr ⟨hd.subset he, decide_eq_true (hall e he)⟩
    have := ((hnd.sublist hd).length_le_of_subset hin).trans (hv v hlt).1
    change D.length = K + 1 at hlen
    omega

open Polynomial in
private theorem complete {K n : ℕ} (hK : 2 ≤ K) {E : Edges} (hw : WellFormed K (n, E))
    (h : DegreeConstrainedSpanningTreeFeasible (withBound K (n, E))) :
    ∃ c : Edges × List ℕ, check K n E c.1 c.2 = true ∧
      (bitEncode c).length ≤ (C 2 * X + 1 + X * (C 2 * X + 1)).eval (bitEncode (n, E)).length := by
  simp only [DegreeConstrainedSpanningTreeFeasible, withBound] at h
  obtain ⟨T, ht, _, hl, hc, hdeg⟩ := h
  let root : Fin n := ⟨0, hw.1.1⟩
  let d := List.ofFn fun v => (edgeGraph n T).dist v root
  have hd : d.length = n := List.length_ofFn
  have rank (v : Fin n) : d.getD v.val 0 = (edgeGraph n T).dist v root := by
    rw [List.getD_eq_getElem _ _ (hd.symm ▸ v.isLt)]
    exact List.getElem_ofFn _
  refine ⟨(T, d), (check_iff hK).mpr ⟨hw, ht, hl, hd, ?_⟩, ?_⟩
  · intro v hv
    constructor
    · by_contra! hlong
      have hs := List.take_sublist (K + 1) (incident T v)
      exact hdeg v hv ⟨_, hs.trans List.filter_sublist, by rw [List.length_take, min_eq_left hlong],
        fun _ he => of_decide_eq_true (List.mem_filter.mp (hs.subset he)).2⟩
    · by_cases hz : v = 0
      · exact .inl hz
      let i : Fin n := ⟨v, hv⟩
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist i root
      have hne : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne fun eq => hz (congrArg Fin.val eq)
      refine .inr ⟨p.snd, p.snd.isLt, ?_, ((SimpleGraph.fromRel_adj _ _ _).mp
        (p.adj_snd hne)).2⟩
      change d.getD p.snd.val 0 < d.getD i.val 0
      rw [rank, rank, ← hp, ← p.length_tail_add_one hne]
      exact Nat.lt_succ_of_le (SimpleGraph.dist_le p.tail)
  · have hdlen := length_bitEncode_list_le (l := d) (m := n) fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      obtain ⟨p, hpath, hp⟩ := hc.exists_path_of_dist i root
      rw [BinaryNatEncoding.length_bitEncode, ← hp]
      exact (size_le_self _).trans (by simpa using hpath.length_lt_natCard.le)
    have hT := length_bitEncode_sublist ht
    have hn : n ≤ (bitEncode (n, E)).length := by
      simp only [length_bitEncode_prod]
      have := ht.length_le.trans (length_le_length_bitEncode E)
      omega
    simp only [length_bitEncode_prod, eval_add, eval_mul, eval_C, eval_X, eval_one] at hn ⊢
    exact Nat.add_le_add (by omega) (hdlen.trans (Nat.mul_le_mul (hd.le.trans hn) (by omega)))

/-- **DEGREE CONSTRAINED SPANNING TREE belongs to NP for every fixed `K ≥ 2`.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem degreeConstrainedSpanningTreeFixedK_mem_NP (K : ℕ) (hK : 2 ≤ K) :
    degreeConstrainedSpanningTreeFixedKDec K ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat hc)
    (polyDecodable_prod polyDecodable_nat hd)
    (polyCanonical_prod hc (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed K i ∧ DegreeConstrainedSpanningTreeFeasible (withBound K i))
    ?_ (polyCheck K) (fun _ _ h => sound hK h) _ (fun _ h => complete hK h.1 h.2)
  intro x
  cases h : bitDecode (α := DegreeConstrainedSpanningTreeFixedKInstance) x <;>
    simp [degreeConstrainedSpanningTreeFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSpanningTreeFixedK
