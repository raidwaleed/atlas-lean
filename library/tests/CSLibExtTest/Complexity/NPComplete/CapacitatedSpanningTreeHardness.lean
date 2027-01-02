/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeHardness
import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to CAPACITATED SPANNING TREE

A single polynomial-time many-one reduction from SAT has the following outcomes.

* It sends the encoding of every CNF formula to a yes-instance exactly when the formula is
  satisfiable.
* It sends the empty bit string, which encodes no formula, to a no-instance.

The other examples are about the problem itself.

* Two vertices joined by an edge of length `0` and capacity `1`, where the vertex other than `v₀`
  has the requirement `1` and the bound on the length is `0`, are a yes-instance. With the
  capacity `0` they are a no-instance.
* Two vertices without an edge are a no-instance, since there is no spanning tree.
* An instance whose `v₀` is not a vertex is malformed, and a bit string that does not decode is a
  no-instance.
* The problem is NP-complete.
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree
open Cslib.CookLevin

-- The reduction on encodings of formulas and on the empty bit string.
example : ∃ f : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime f ∧
      (∀ x, satDec x = capacitatedSpanningTreeDec (f x)) ∧
      (∀ φ : CNF, capacitatedSpanningTreeDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
      capacitatedSpanningTreeDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_capacitatedSpanningTree
  refine ⟨f, hf, he, fun φ => ?_, ?_⟩
  · rw [← he]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF φ
  · rw [← he]
    exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

-- One edge whose capacity is equal to the requirement.
example : capacitatedSpanningTreeDec
    (bitEncode ((2, [(0, 1, 1, 0)], 0, [0, 1], 0) : CapacitatedSpanningTreeInstance)) = true := by
  classical
  simp only [capacitatedSpanningTreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, endpoints], by decide, ⊤, ?_,
    ⟨SimpleGraph.connected_top, ?_⟩, ?_, ?_⟩
  · intro u v h
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h, ?_⟩
    change Fin 2 at u v
    fin_cases u <;> fin_cases v <;> simp_all [endpoints]
  · exact SimpleGraph.IsAcyclic.of_card_le_two (by simp)
  · refine (Finset.sum_eq_zero fun e _ => ?_).le
    unfold edgeLength entry
    cases h : List.find? _ _ with
    | none => rfl
    | some a =>
      obtain rfl : a = (0, 1, 1, 0) := by simpa using List.mem_of_find?_eq_some h
      rfl
  · intro e he
    refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
    induction e with
    | _ u v =>
      change Fin 2 at u v
      have hne : u ≠ v := (SimpleGraph.mem_edgeSet _).mp he
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide

-- One edge whose capacity is smaller than the requirement.
example : capacitatedSpanningTreeDec
    (bitEncode ((2, [(0, 1, 0, 0)], 0, [0, 1], 0) : CapacitatedSpanningTreeInstance)) = false := by
  classical
  simp only [capacitatedSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hv, T, -, htree, -, hcap⟩
  change SimpleGraph (Fin 2) at T
  obtain ⟨p, hp, -⟩ := htree.existsUnique_path (1 : Fin 2) (0 : Fin 2)
  have he : s((1 : Fin 2), 0) ∈ p.edges := by
    cases p with
    | @cons _ v _ h q =>
      have hne := h.ne
      have : v = 0 := by
        fin_cases v
        · rfl
        · exact absurd rfl hne
      subst this
      exact List.mem_cons_self
  have h := hcap _ (p.edges_subset_edgeSet he)
  have h1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (1 : Fin 2), p, hp, he⟩)).trans h
  exact absurd h1 (by decide)

-- Two vertices without an edge.
example : capacitatedSpanningTreeDec
    (bitEncode ((2, [], 0, [0, 1], 0) : CapacitatedSpanningTreeInstance)) = false := by
  simp only [capacitatedSpanningTreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hv, T, hT, htree, -⟩
  change SimpleGraph (Fin 2) at T
  obtain ⟨p, -⟩ := htree.existsUnique_path (1 : Fin 2) (0 : Fin 2)
  cases p with
  | cons h q =>
    obtain ⟨-, hE⟩ := (SimpleGraph.fromRel_adj _ _ _).mp (hT h)
    simp [endpoints] at hE

-- The vertex `v₀` is out of range.
example : capacitatedSpanningTreeDec
    (bitEncode ((1, [], 1, [0], 0) : CapacitatedSpanningTreeInstance)) = false := by
  simp [capacitatedSpanningTreeDec, WellFormed]

-- A bit string that does not decode.
example : capacitatedSpanningTreeDec [true] = false := by
  have h : bitDecode (α := CapacitatedSpanningTreeInstance) [true] = none := rfl
  simp only [capacitatedSpanningTreeDec, h]

-- NP-completeness.
example : Cslib.Complexity.NPComplete capacitatedSpanningTreeDec :=
  capacitatedSpanningTree_npComplete
