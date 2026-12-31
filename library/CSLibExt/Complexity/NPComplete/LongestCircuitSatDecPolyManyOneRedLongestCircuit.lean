/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestCircuitDefs
import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedHardness
import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to LONGEST CIRCUIT

Use the reduction to undirected Hamiltonian cycle, then give every edge length one and set the
threshold to the number of vertices. A cycle reaches this threshold exactly when it visits every
vertex. The positive threshold check rejects zero vertices, and the cycle condition excludes
one and two vertices. Undecodable inputs to the second map give the rejected empty graph with
threshold zero.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LongestCircuit

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible hamiltonianCycleUndirectedDec
  satDec_polyManyOneRed_hamiltonianCycleUndirected)

private abbrev unitEdges (i : HamiltonianCycleUndirectedInstance) : LongestCircuitInstance :=
  (i.1, i.2.map (fun e => (e.1, e.2, 1)), i.1)

private theorem polyUnitEdges : PolyRaw unitEdges := by
  have h : PolyRaw (fun i : HamiltonianCycleUndirectedInstance =>
      i.2.map (fun e => (e.1, e.2, 1))) :=
    PolyRaw.listMap (f := fun _ (e : ℕ × ℕ) => (e.1, e.2, 1)) PolyRaw.snd
      ((PolyRaw.snd.comp PolyRaw.fst).pair
        ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.const 1)))
  exact PolyRaw.fst.pair (h.pair PolyRaw.fst)

private theorem wf_iff (i : HamiltonianCycleUndirectedInstance) :
    WellFormed (unitEdges i) ↔ HamiltonianCycleUndirected.WellFormed i := by
  have ends : (unitEdges i).2.1.map (fun e => (e.1, e.2.1)) = i.2 := by
    simp [Function.comp_def]
  unfold WellFormed HamiltonianCycleUndirected.WellFormed
  rw [ends]
  constructor
  · rintro ⟨⟨hd, ha⟩, _, hn⟩
    exact ⟨hn, hd, fun e he => ha (e.1, e.2, 1) (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
  · rintro ⟨hn, hd, ha⟩
    refine ⟨⟨hd, ?_⟩, ?_, hn⟩
    · intro e he
      obtain ⟨a, h, rfl⟩ := List.mem_map.mp he
      exact ha a h
    · intro e he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
      exact Nat.one_pos

private theorem graph_eq (i : HamiltonianCycleUndirectedInstance) :
    Graph (unitEdges i) = HamiltonianCycleUndirected.Graph i := by
  simp [Graph, HamiltonianCycleUndirected.Graph, unitEdges, List.map_map, Function.comp_def]

private theorem unit_length (i : HamiltonianCycleUndirectedInstance)
    {u v : Fin i.1} (h : (Graph (unitEdges i)).Adj u v) :
    edgeLength (unitEdges i) s(u, v) = 1 := by
  rw [graph_eq] at h
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2 ∨ (v.val, u.val) ∈ i.2) at h
  let P := fun e : ℕ × ℕ × ℕ => decide (s(u.val, v.val) = s(e.1, e.2.1))
  change (((unitEdges i).2.1.find? P).map fun e => e.2.2).getD 0 = 1
  cases he : (unitEdges i).2.1.find? P with
  | none =>
    have no := List.find?_eq_none.mp he
    rcases h.2 with hu | hv
    · have e := no (u.val, v.val, 1) (List.mem_map.mpr ⟨_, hu, rfl⟩)
      simp [P] at e
    · have e := no (v.val, u.val, 1) (List.mem_map.mpr ⟨_, hv, rfl⟩)
      simp [P] at e
  | some e =>
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    rfl

private theorem length_eq (i : HamiltonianCycleUndirectedInstance) {u v : Fin i.1}
    (p : (Graph (unitEdges i)).Walk u v) :
    (p.edges.map (edgeLength (unitEdges i))).sum = p.length := by
  have h : p.edges.map (edgeLength (unitEdges i)) = p.edges.map (fun _ => 1) := by
    apply List.map_congr_left
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b => exact unit_length i (p.adj_of_mem_edges he)
  rw [h, List.map_const', List.sum_replicate, SimpleGraph.Walk.length_edges]
  simp

private theorem feasible_iff (i : HamiltonianCycleUndirectedInstance) :
    LongestCircuitFeasible (unitEdges i) ↔ HamiltonianCycleUndirectedFeasible i := by
  unfold HamiltonianCycleUndirectedFeasible
  rw [← graph_eq]
  constructor
  · rintro ⟨v, p, hc, h⟩
    rw [length_eq i p] at h
    have hle : p.length ≤ i.1 := by simpa [unitEdges] using hc.length_le_natCard
    have heq : p.length = i.1 := le_antisymm hle h
    refine ⟨hc.three_le_length.trans hle, fun _ => ⟨v, p, ?_⟩⟩
    exact SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hc, by simpa [unitEdges] using heq⟩
  · rintro ⟨hn, h⟩
    obtain ⟨v, p, hp⟩ := h (by simp; omega)
    exact ⟨v, p, hp.isCycle, by rw [length_eq i p, hp.length_eq]; simp⟩

private theorem unit_reduction :
    Cslib.Complexity.PolyManyOneRed hamiltonianCycleUndirectedDec longestCircuitDec := by
  have hc := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd polyUnitEdges (0, [], 0)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have target (j : LongestCircuitInstance) :
      longestCircuitDec (bitEncode j) = true ↔ WellFormed j ∧ LongestCircuitFeasible j := by
    simp [longestCircuitDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, target]
  unfold hamiltonianCycleUndirectedDec
  cases bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none => simp [WellFormed]
  | some i => simp [wf_iff, feasible_iff]

/-- **SAT reduces to LONGEST CIRCUIT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND28]; Karp (1972). -/
public theorem satDec_polyManyOneRed_longestCircuit :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec longestCircuitDec :=
  satDec_polyManyOneRed_hamiltonianCycleUndirected.trans unit_reduction

end MetaMathlibExt.Complexity.NPComplete.LongestCircuit
