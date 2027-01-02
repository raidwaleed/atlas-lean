/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalMemNP
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-! # Tests for the strongly chordal Hamiltonian circuit certificate -/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitStronglyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordal
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph)

example : hamiltonianCircuitStronglyChordalDec ∈ Cslib.Complexity.NP :=
  hamiltonianCircuitStronglyChordal_mem_NP

private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

private theorem lists : Lists triangle.1 [1, 2, 0] := by unfold Lists; decide

-- A list that misses a vertex, or repeats one, is rejected.
example : ¬Lists triangle.1 [1, 2] ∧ ¬Lists triangle.1 [1, 2, 2] := by unfold Lists; decide

-- One pair of universal sets serves all triples in the triangle.
example : hamiltonianCircuitStronglyChordalDec (bitEncode triangle) = true := by
  have hc : Checks triangle.2 [1, 2, 0] [([1, 2, 0], [1, 2, 0])] := by
    intro a ha b _ c _ _ _
    refine ⟨_, List.mem_singleton_self _, ha, fun x hx y hy => ⟨fun _ _ _ => hy,
      fun _ _ _ => hy, fun _ _ => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hx
    rcases ha with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;>
      unfold Close <;> decide
  have adj (u v : Fin 3) (h : u ≠ v) : (Graph triangle).Adj u v := by
    refine ⟨h, ?_⟩
    revert u v
    decide
  simp only [hamiltonianCircuitStronglyChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨?_, checks_sound lists hc⟩, by decide, ?_⟩
  · unfold MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected.WellFormed
    decide
  · refine .of_cyclic_list _ ([0, 1, 2, 0] : List (Fin 3)) (by simp) rfl ?_ (by decide)
      (by decide) (by decide)
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨adj _ _ (by decide), adj _ _ (by decide), adj _ _ (by decide)⟩

-- A circuit alone does not witness the restriction, even when the graph is complete.
example : ¬Checks triangle.2 [1, 2, 0] [] := by
  intro h
  obtain ⟨_, hm, -⟩ := h 0 (by decide) 0 (by decide) 0 (by decide) (.inl rfl) (.inl rfl)
  exact List.not_mem_nil hm

example : hamiltonianCircuitStronglyChordalDec [true] = false := by
  unfold hamiltonianCircuitStronglyChordalDec
  rfl

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitStronglyChordalMemNP
