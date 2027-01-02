/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder

/-!
# Tests for the reduction to cubic planar bipartite circuits

Use the same map on an empty conjunction, an empty clause, and undecodable inputs.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnected

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (f (encodeCNF [])) = true ∧
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none →
      hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_hamiltonianCircuitCubicPlanarBipartiteBiconnected
  refine ⟨f, hf, ?_, ?_, fun x hx => (he x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (hamiltonianCycleUndirectedDec HamiltonianCycleUndirectedFeasible Graph
    HamiltonianCycleUndirectedInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode)

-- The same map reduces SAT to HAMILTONIAN CIRCUIT on all graphs: that problem agrees with
-- HAMILTONIAN CIRCUIT on the well-formed cubic planar bipartite instances and rejects `(0, [])`.
example : Cslib.Complexity.PolyManyOneRed satDec hamiltonianCycleUndirectedDec := by
  apply satDec_polyManyOneRed_of_agree
  · intro i hw _ _ _
    simp only [hamiltonianCycleUndirectedDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact and_iff_right hw
  · simp [hamiltonianCycleUndirectedDec, bitDecode_bitEncode, HamiltonianCycleUndirectedFeasible]

-- The graph of every output is planar, also of an output without a Hamiltonian circuit.
example : ∃ F : List Bool → HamiltonianCycleUndirectedInstance,
    Cslib.Complexity.PolynomialEncoding.PolyRaw F ∧ (Graph (F (encodeCNF []))).IsHamiltonian ∧
      ¬(Graph (F (encodeCNF [[]]))).IsHamiltonian ∧ ∀ x, (Graph (F x)).IsPlanar := by
  obtain ⟨F, hF, h⟩ := exists_polyRaw_satDec_iff_isHamiltonian
  have h₁ : satDec (encodeCNF []) = true := (satDec_encodeCNF _).2 ⟨fun _ => false, by simp⟩
  have h₂ : satDec (encodeCNF [[]]) = false := by
    rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  refine ⟨F, hF, ?_, ?_, fun x => ?_⟩
  · rcases h (encodeCNF []) with ⟨h, -⟩ | ⟨-, -, -, -, -, h⟩
    · simp [h₁] at h
    · exact h.1 h₁
  · rcases h (encodeCNF [[]]) with ⟨-, h⟩ | ⟨-, -, -, -, -, h⟩
    · rw [h]
      exact fun h => (h (by simp)).choose.elim0
    · simp [← h, h₂]
  · rcases h x with ⟨-, h⟩ | ⟨-, -, -, h, -⟩
    · rw [h]
      exact SimpleGraph.VisibleOrder.planar (x := Fin.val) (y := Fin.val)
        ⟨Fin.val_injective, Fin.val_injective, fun a => a.elim0⟩
    · exact h
