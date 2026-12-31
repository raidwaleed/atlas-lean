/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MetricBottleneckWanderingSalespersonDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to METRIC BOTTLENECK WANDERING SALESPERSON

The reduction goes through HAMILTONIAN PATH BETWEEN TWO POINTS. SAT reduces to that problem through
CLIQUE, INDEPENDENT SET and VERTEX COVER by theorems of the library. For a well-formed instance
`(n, E, u, v)` with `n ≤ 2 * E.length + 1`, the cities are the vertices `0, …, n - 1`, with distance
`1` between adjacent and `2` between distinct non-adjacent vertices; the bound is `1`, the initial
city is `u` and the final city is `v`.

Distances `1` and `2` satisfy the triangle inequality, since `2 ≤ 1 + 1`. Consecutive cities of an
ordering of the cities are distinct. So an ordering that starts at `u` and ends at `v` has all
distances between consecutive cities at most `1` exactly when it is a Hamiltonian path from `u` to
`v` in the graph (`feasible_toWandering`). Vertex numbers are written in binary, so the matrix is
written down only if `n ≤ 2 * E.length + 1`, which holds whenever the graph has a Hamiltonian path
from `u` to `v` (`le_of_feasible`). A decoded instance `(n, E, u, v)` that is malformed or violates
this bound becomes `((0, [], 1), u, v)`, and a bitstring that does not decode to an instance becomes
`((0, [], 0), 0, 0)`. Both have no city and are malformed.

Sources: P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition,
2000), entry MINIMUM METRIC BOTTLENECK WANDERING SALESPERSON PROBLEM; D. S. Hochbaum and D. B.
Shmoys, "A unified approach to approximation algorithms for bottleneck problems", Journal of the ACM
33 (1986), 533-550, doi:10.1145/5925.5933; M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT39]
HAMILTONIAN PATH BETWEEN TWO POINTS (none of them read; unverified). The proof is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson

open BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp
open BottleneckTravelingSalesman (dist)
open HamiltonianPathBetweenTwoPoints (HamiltonianPathBetweenTwoPointsInstance
  HamiltonianPathBetweenTwoPointsFeasible hamiltonianPathBetweenTwoPointsDec
  vertexCoverDec_polyManyOneRed_hamiltonianPathBetweenTwoPoints)

private abbrev PathInstance := HamiltonianPathBetweenTwoPointsInstance

/-- The test that a graph instance is well formed and has at most one vertex more than twice the
number of its edges (`ready_iff`). -/
private def ready (i : PathInstance) : Bool :=
  decide (0 < i.1 ∧ i.2.1.dedup = i.2.1) &&
    (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
    decide (i.2.2.1 < i.1 ∧ i.2.2.2 < i.1) && decide (i.1 < (i.2.1 ++ i.2.1).length + 2)

/-- Distance `0` on the diagonal, `1` between adjacent and `2` between other vertices. -/
private def weight (i : PathInstance) (a b : ℕ) : ℕ :=
  if a = b then 0 else if (a, b) ∈ i.2.1 ∨ (b, a) ∈ i.2.1 then 1 else 2

/-- The number of cities: the number of vertices, or `0` if the test `ready` fails. -/
private def cities (i : PathInstance) : ℕ := if ready i then i.1 else 0

/-- The instance with these cities, their distances `weight`, the bound `1`, and the two given
vertices as initial and final city. -/
private def toWandering (i : PathInstance) : MetricBottleneckWanderingSalespersonInstance :=
  ((cities i, (List.range (cities i)).map fun a => (List.range (cities i)).map (weight i a), 1),
    i.2.2.1, i.2.2.2)

/-! ### The map -/

private theorem ready_iff (i : PathInstance) : ready i = true ↔
    HamiltonianPathBetweenTwoPoints.WellFormed i ∧ i.1 ≤ i.2.1.length + i.2.1.length + 1 := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.length_append, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, Nat.lt_succ_iff,
    HamiltonianPathBetweenTwoPoints.WellFormed, HamiltonianCycleUndirected.WellFormed]
  constructor
  · rintro ⟨⟨⟨⟨hn, hd⟩, he⟩, hs⟩, hl⟩
    exact ⟨⟨⟨hn, hd, fun e hm => ⟨(he e hm).1.1.1, (he e hm).1.1.2, (he e hm).1.2, (he e hm).2⟩⟩,
      hs⟩, hl⟩
  · rintro ⟨⟨⟨hn, hd, he⟩, hs⟩, hl⟩
    exact ⟨⟨⟨⟨hn, hd⟩, fun e hm =>
      ⟨⟨⟨(he e hm).1, (he e hm).2.1⟩, (he e hm).2.2.1⟩, (he e hm).2.2.2⟩⟩, hs⟩, hl⟩

private theorem weight_comm (i : PathInstance) (a b : ℕ) : weight i a b = weight i b a := by
  simp only [weight, eq_comm (a := a) (b := b), or_comm (a := (a, b) ∈ i.2.1)]

private theorem weight_of_ne {i : PathInstance} {a b : ℕ} (h : a ≠ b) :
    weight i a b = 1 ∨ weight i a b = 2 := by
  simp only [weight, h, ite_false]
  split <;> simp

private theorem weight_triangle (i : PathInstance) (a b c : ℕ) :
    weight i a c ≤ weight i a b + weight i b c := by
  by_cases hab : a = b
  · subst hab
    exact Nat.le_add_left _ _
  · by_cases hbc : b = c
    · subst hbc
      exact Nat.le_add_right _ _
    · have h : weight i a c ≤ 2 := by
        unfold weight
        split_ifs <;> omega
      rcases weight_of_ne (i := i) hab with h1 | h1 <;>
        rcases weight_of_ne (i := i) hbc with h2 | h2 <;> omega

private theorem dist_toWandering {i : PathInstance} {a b : ℕ} (ha : a < cities i)
    (hb : b < cities i) : dist (toWandering i).1.2.1 a b = weight i a b := by
  simp [BottleneckTravelingSalesman.dist, toWandering, List.getD_eq_getElem?_getD, ha, hb]

private theorem wellFormed_toWandering (i : PathInstance) :
    WellFormed (toWandering i) ↔ ready i = true := by
  constructor
  · intro h
    by_contra hr
    have : 0 < cities i := h.1.1
    simp [cities, hr] at this
  · intro h
    have hw := ((ready_iff i).mp h).1
    have hc : cities i = i.1 := by simp [cities, h]
    refine ⟨⟨(hc.symm ▸ hw.1.1 : 0 < cities i), by simp [toWandering], by simp [toWandering],
      fun a ha b hb => ?_, fun a ha => ?_, fun a ha b hb hab => ?_, one_pos⟩,
      fun a ha b hb c hc' => ?_,
      (hc.symm ▸ hw.2.1 : i.2.2.1 < cities i), (hc.symm ▸ hw.2.2 : i.2.2.2 < cities i)⟩
    · rw [dist_toWandering ha hb, dist_toWandering hb ha, weight_comm]
    · rw [dist_toWandering ha ha, weight, ite_eq_left rfl]
    · rw [dist_toWandering ha hb]
      rcases weight_of_ne (i := i) hab with h | h <;> omega
    · rw [dist_toWandering ha hb, dist_toWandering hb hc', dist_toWandering ha hc']
      exact weight_triangle i a b c

/-! ### Orderings of the cities and Hamiltonian paths -/

private theorem weight_le_one_iff {i : PathInstance} {a b : Fin i.1} (h : a ≠ b) :
    weight i a b ≤ 1 ↔ (HamiltonianPathBetweenTwoPoints.Graph i).Adj a b := by
  have h' : (a : ℕ) ≠ b := fun he => h (Fin.ext he)
  simp only [weight, h', ite_false, HamiltonianPathBetweenTwoPoints.Graph,
    Cslib.Complexity.Karp.edgeGraph]
  by_cases hm : ((a : ℕ), (b : ℕ)) ∈ i.2.1 ∨ ((b : ℕ), (a : ℕ)) ∈ i.2.1
  · simp [hm, h]
  · simp [hm]

/-- A graph instance with a Hamiltonian path between its two vertices has at most one vertex more
than twice the number of its edges, since every vertex except the last one of the path is an end of
an edge. -/
private theorem le_of_feasible {i : PathInstance} (h : HamiltonianPathBetweenTwoPointsFeasible i) :
    i.1 ≤ i.2.1.length + i.2.1.length + 1 := by
  obtain ⟨hu, hv, p, hp⟩ := h
  have hsub : List.range i.1 ⊆ i.2.2.2 :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) := by
    intro w hw
    rcases SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mp
      (hp.mem_support ⟨w, List.mem_range.mp hw⟩) with h | ⟨e, he, hwe⟩
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val h))
    · have hadj := p.edges_subset_edgeSet he
      induction e with | _ a b =>
      refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
      have hm : ((a : ℕ), (b : ℕ)) ∈ i.2.1 ∨ ((b : ℕ), (a : ℕ)) ∈ i.2.1 := hadj.2
      rcases Sym2.mem_iff.mp hwe with h | h <;> replace h := congrArg Fin.val h <;>
        rcases hm with hm | hm
      · exact Or.inl (List.mem_map.mpr ⟨_, hm, h.symm⟩)
      · exact Or.inr (List.mem_map.mpr ⟨_, hm, h.symm⟩)
      · exact Or.inr (List.mem_map.mpr ⟨_, hm, h.symm⟩)
      · exact Or.inl (List.mem_map.mpr ⟨_, hm, h.symm⟩)
  simpa using (List.nodup_range.subperm hsub).length_le

/-- If the test `ready` succeeds, some ordering of the cities from the initial to the final city has
all distances between consecutive cities at most `1` if and only if the graph has a Hamiltonian path
between the two vertices. -/
private theorem feasible_toWandering {i : PathInstance} (h : ready i = true) :
    MetricBottleneckWanderingSalespersonFeasible (toWandering i) ↔
      HamiltonianPathBetweenTwoPointsFeasible i := by
  have hc : cities i = i.1 := by simp [cities, h]
  obtain ⟨⟨-, hu, hv⟩, -⟩ := (ready_iff i).mp h
  have chain (q : List ℕ) (hq : q.Perm (List.range i.1)) :
      (∀ j, j + 1 < cities i →
        dist (toWandering i).1.2.1 (q.getD j 0) (q.getD (j + 1) 0) ≤ 1) ↔
      q.IsChain fun a b => weight i a b ≤ 1 := by
    have hlen : q.length = i.1 := by simpa using hq.length_eq
    rw [List.isChain_iff_getElem, hc, ← hlen]
    refine forall₂_congr fun j hj => ?_
    have hlt (k : ℕ) (hk : k < q.length) : q[k] < cities i :=
      hc ▸ List.mem_range.mp (hq.mem_iff.mp (List.getElem_mem hk))
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      dist_toWandering (hlt _ _) (hlt _ _)]
  constructor
  · rintro ⟨q, hq, hs, hf, hj⟩
    replace hq : q.Perm (List.range i.1) := hc ▸ hq
    obtain ⟨l, rfl⟩ : ∃ l : List (Fin i.1), l.map Fin.val = q :=
      ⟨q.pmap Fin.mk fun a ha => List.mem_range.mp (hq.mem_iff.mp ha), by simp [List.map_pmap]⟩
    have hnd : l.Nodup := (hq.nodup_iff.mpr List.nodup_range).of_map
    have hch := (List.isChain_map _).mp ((chain _ hq).mp hj)
    have hadj : l.IsChain (HamiltonianPathBetweenTwoPoints.Graph i).Adj := by
      rw [List.isChain_iff_getElem] at hch ⊢
      exact fun j hj => (weight_le_one_iff fun he => by
        have := hnd.getElem_inj_iff.mp he
        omega).mp (hch j hj)
    have hne : l ≠ [] := by
      rintro rfl
      simp at hs
    have hhead : l.head hne = ⟨i.2.2.1, hu⟩ := Fin.ext (by
      simpa [toWandering, List.head?_eq_some_head hne] using hs)
    have hlast : l.getLast hne = ⟨i.2.2.2, hv⟩ := Fin.ext (by
      simpa [toWandering, List.getLast?_eq_some_getLast hne] using hf)
    refine ⟨hu, hv, (SimpleGraph.Walk.ofSupport l hne hadj).copy hhead hlast, fun a => ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_ofSupport]
    refine List.count_eq_one_of_mem hnd ?_
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp (hq.mem_iff.mpr (List.mem_range.mpr a.isLt))
    rwa [← Fin.ext hba]
  · rintro ⟨hu, hv, p, hp⟩
    have hnd : (p.support.map Fin.val).Nodup :=
      hp.isPath.support_nodup.map fun _ _ => Fin.ext
    have hq : (p.support.map Fin.val).Perm (List.range i.1) :=
      (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun a =>
        ⟨fun ha => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
          exact List.mem_range.mpr b.isLt,
        fun ha => List.mem_map.mpr ⟨⟨a, List.mem_range.mp ha⟩, hp.mem_support _, rfl⟩⟩
    have hq' : (p.support.map Fin.val).Perm (List.range (cities i)) := by rwa [hc]
    refine ⟨p.support.map Fin.val, hq', ?_, ?_, (chain _ hq).mpr ?_⟩
    · rw [List.head?_map, List.head?_eq_some_head p.support_ne_nil, p.head_support]
      rfl
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
      rfl
    · exact (List.isChain_map _).mpr (p.isChain_adj_support.imp fun a b hab =>
        (weight_le_one_iff hab.ne).mpr hab)

/-! ### Polynomial time -/

private theorem polyReady : PolyRaw ready := by
  unfold ready
  fun_prop

private theorem polyWeight :
    PolyRaw (fun p : (PathInstance × ℕ) × ℕ => weight p.1.1 p.1.2 p.2) := by
  refine (PolyRaw.ite (p := fun p : (PathInstance × ℕ) × ℕ => decide (p.1.2 = p.2))
    (by fun_prop) (PolyRaw.const 0) (PolyRaw.ite (p := fun p : (PathInstance × ℕ) × ℕ =>
      decide ((p.1.2, p.2) ∈ p.1.1.2.1) || decide ((p.2, p.1.2) ∈ p.1.1.2.1))
      (by fun_prop) (PolyRaw.const 1) (PolyRaw.const 2))).congr fun p => ?_
  simp [weight]

private theorem polyToWandering : PolyRaw toWandering := by
  have hc : PolyRaw cities := PolyRaw.ite polyReady PolyRaw.fst (PolyRaw.const 0)
  have hr : PolyRaw (fun i : PathInstance => List.range (cities i)) := by
    apply PolyRaw.range hc (Polynomial.C 2 * Polynomial.X + 1)
    intro i
    have hs : i.2.1.length ≤ (bitEncode i).length := by
      have h := PolyRaw.length_le_encode_list i.2.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    by_cases h : ready i = true
    · have h' := ((ready_iff i).mp h).2
      simp only [cities, h, ite_true]
      omega
    · simp [cities, h]
  exact (hc.pair ((PolyRaw.listMap hr (PolyRaw.listMap (PolyRaw.fst.comp hr) polyWeight)).pair
    (PolyRaw.const 1))).pair (by fun_prop)

/-! ### The reduction -/

private theorem path_reduces : PolyManyOneRed hamiltonianPathBetweenTwoPointsDec
    metricBottleneckWanderingSalespersonDec := by
  let no : MetricBottleneckWanderingSalespersonInstance := ((0, [], 0), 0, 0)
  have hp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hq := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hp
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hq
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyToWandering no
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold hamiltonianPathBetweenTwoPointsDec metricBottleneckWanderingSalespersonDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := PathInstance) x with
  | none => simp [no, WellFormed, BottleneckTravelingSalesman.WellFormed]
  | some i =>
    classical
    change decide (_ ∧ _) = true ↔ decide (_ ∧ _) = true
    rw [decide_eq_true_iff, decide_eq_true_iff, Option.elim_some, wellFormed_toWandering]
    constructor
    · rintro ⟨hw, hf⟩
      have hr := (ready_iff i).mpr ⟨hw, le_of_feasible hf⟩
      exact ⟨hr, (feasible_toWandering hr).mpr hf⟩
    · rintro ⟨hr, hf⟩
      exact ⟨((ready_iff i).mp hr).1, (feasible_toWandering hr).mp hf⟩

/-- **SAT reduces to METRIC BOTTLENECK WANDERING SALESPERSON.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM METRIC BOTTLENECK WANDERING
SALESPERSON PROBLEM; Hochbaum and Shmoys (1986). The special case with distances 1 and 2 is Garey
and Johnson (1979), [GT39]. -/
public theorem satDec_polyManyOneRed_metricBottleneckWanderingSalesperson :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec metricBottleneckWanderingSalespersonDec :=
  satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans
      (vertexCoverDec_polyManyOneRed_hamiltonianPathBetweenTwoPoints.trans path_reduces)))

end MetaMathlibExt.Complexity.NPComplete.MetricBottleneckWanderingSalesperson
