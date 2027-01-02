/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphSatDecPolyManyOneRedMaximumWeightConnectedSubgraph
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to MAXIMUM WEIGHT CONNECTED SUBGRAPH

A single polynomial-time many-one reduction from SAT has the following outcomes.

* It sends the encoding of every CNF formula to a yes-instance exactly when the formula is
  satisfiable.
* It sends the empty bit string, which encodes no formula, to a no-instance.

The other examples are about the problem itself.

* On the path with three vertices of weights `1`, `-1` and `1`, the whole path is a connected
  subgraph of weight at least `1`, and no connected subgraph has weight at least `3`.
* A list with two entries for one edge is a no-instance, a graph without vertices is a no-instance
  for the bound `0`, and so is a bit string that does not decode.
* The problem is NP-complete.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
open Cslib.CookLevin

-- The reduction on encodings of formulas and on the empty bit string.
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      (∀ x, satDec x = maximumWeightConnectedSubgraphDec (f x)) ∧
      (∀ φ : CNF, maximumWeightConnectedSubgraphDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
      maximumWeightConnectedSubgraphDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_maximumWeightConnectedSubgraph
  refine ⟨f, hf, he, fun φ => ?_, ?_⟩
  · rw [← he]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF φ
  · rw [← he]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

-- The whole path has weight `1`.
example : maximumWeightConnectedSubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], [(1, 0), (0, 1), (1, 0)], (1, 0)) :
      MaximumWeightConnectedSubgraphInstance)) = true := by
  simp only [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, Finset.univ, ?_, by decide⟩
  have h01 : (Graph (3, [(0, 1), (1, 2)], [(1, 0), (0, 1), (1, 0)], (1, 0))).Adj (1 : Fin 3)
      (0 : Fin 3) := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, by decide⟩
  have h12 : (Graph (3, [(0, 1), (1, 2)], [(1, 0), (0, 1), (1, 0)], (1, 0))).Adj (1 : Fin 3)
      (2 : Fin 3) := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, by decide⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨(1 : Fin 3), by simp⟩, fun ⟨v, hv⟩ => ?_⟩
  have hv3 : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by decide
  rcases hv3 v with rfl | rfl | rfl
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h01)
  · exact .refl _
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h12)

-- No set of vertices has weight at least `3`.
example : maximumWeightConnectedSubgraphDec
    (bitEncode ((3, [(0, 1), (1, 2)], [(1, 0), (0, 1), (1, 0)], (3, 0)) :
      MaximumWeightConnectedSubgraphInstance)) = false := by
  simp only [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, -, h⟩
  revert S
  decide

-- One edge listed in both directions.
example : maximumWeightConnectedSubgraphDec
    (bitEncode ((2, [(0, 1), (1, 0)], [(1, 0), (1, 0)], (0, 0)) :
      MaximumWeightConnectedSubgraphInstance)) = false := by
  simp [maximumWeightConnectedSubgraphDec, WellFormed]

-- No vertices.
example : maximumWeightConnectedSubgraphDec
    (bitEncode ((0, [], [], (0, 0)) :
      MaximumWeightConnectedSubgraphInstance)) = false := by
  simp only [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, -⟩
  obtain ⟨⟨v, -⟩⟩ := hS.nonempty
  exact Fin.elim0 v

-- A bit string that does not decode.
example : maximumWeightConnectedSubgraphDec [true] = false := by
  have h : bitDecode (α := MaximumWeightConnectedSubgraphInstance) [true] = none := rfl
  simp only [maximumWeightConnectedSubgraphDec, h]

-- NP-completeness.
example : Cslib.Complexity.NPComplete maximumWeightConnectedSubgraphDec := maximumWeightConnectedSubgraph_npComplete
