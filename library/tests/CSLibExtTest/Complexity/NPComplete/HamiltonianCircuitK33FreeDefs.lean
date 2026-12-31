/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitK33FreeDefs
import Mathlib.Data.Fin.VecNotation

/-! # Tests for the definitions of HAMILTONIAN CIRCUIT for K₃,₃-free graphs -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitK33Free

open SimpleGraph BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open DominatingSetK33Free (HasK33Subdivision)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible hamiltonianCycleUndirectedDec)

-- An instance whose edges include those of the circuit `0, 1, …, n - 1` is feasible.
private lemma feasible_of_cycle {n : ℕ} {E : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (h : ∀ u v : Fin n, (cycleGraph n).Adj u v → u ≠ v ∧ ((u.1, v.1) ∈ E ∨ (v.1, u.1) ∈ E)) :
    HamiltonianCycleUndirectedFeasible (n, E) :=
  ⟨hn, (isHamiltonian_cycleGraph hn).mono fun u v huv => (fromRel_adj _ u v).mpr (h u v huv)⟩

/-! `K₃,₃` with parts `{0, 2, 4}` and `{1, 3, 5}`, where the vertex `6` subdivides the edge between
`0` and `5`. The circuit `0, 1, …, 6` makes it a yes-instance of HAMILTONIAN CIRCUIT, but it is
rejected here. -/

private abbrev subdivided : HamiltonianCycleUndirectedInstance :=
  (7, [(0, 1), (0, 3), (0, 6), (6, 5), (2, 1), (2, 3), (2, 5), (4, 1), (4, 3), (4, 5)])

private abbrev a : Fin 3 → Fin 7 := ![0, 2, 4]

private abbrev b : Fin 3 → Fin 7 := ![1, 3, 5]

private lemma exists_path (i j : Fin 3) : ∃ p : (Graph subdivided).Walk (a i) (b j), p.IsPath ∧
    ∀ v ∈ p.support, v = a i ∨ v = b j ∨ v = 6 ∧ (i, j) = (0, 2) := by
  have adj : ∀ u v : Fin 7, (u.1, v.1) ∈ subdivided.2 ∨ (v.1, u.1) ∈ subdivided.2 →
      (Graph subdivided).Adj u v := by
    simp only [Graph, edgeGraph, fromRel_adj]
    decide
  by_cases h : (i, j) = (0, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨.cons (adj 0 6 (by decide)) (.cons (adj 6 5 (by decide)) .nil), by simp, by simp⟩
  · have h := adj (a i) (b j) (by revert i j; decide)
    exact ⟨h.toWalk, by simp [h.ne], by simp⟩

private lemma hasK33Subdivision_subdivided : HasK33Subdivision (Graph subdivided) := by
  choose p hp hs using exists_path
  have h6 : ∀ i, a i ≠ 6 ∧ b i ≠ 6 := by decide
  refine ⟨a, b, p, by decide, hp, fun i j k l hne v h₁ h₂ => ?_⟩
  grind

example : hamiltonianCycleUndirectedDec (bitEncode subdivided) = true ∧
    hamiltonianCircuitK33FreeDec (bitEncode subdivided) = false := by
  have hw : HamiltonianCycleUndirected.WellFormed subdivided := by
    unfold HamiltonianCycleUndirected.WellFormed
    decide
  have hf : HamiltonianCycleUndirectedFeasible subdivided :=
    feasible_of_cycle (by decide) (by decide)
  have h : ¬ WellFormed subdivided := fun h => h.2 hasK33Subdivision_subdivided
  simp [hamiltonianCycleUndirectedDec, hamiltonianCircuitK33FreeDec, hw, hf, h]

/-! A graph with fewer than six vertices contains no subdivision of `K₃,₃`. So `K₅` is accepted,
although it is not planar, and three vertices without edges are rejected only because they have no
Hamiltonian circuit. -/

private lemma wellFormed_of_lt {i : HamiltonianCycleUndirectedInstance} (hi : i.1 < 6)
    (h : HamiltonianCycleUndirected.WellFormed i) : WellFormed i :=
  ⟨h, fun ⟨_, _, _, hab, _⟩ => by simpa [hi.not_ge] using Fintype.card_le_of_injective _ hab⟩

private abbrev k5 : HamiltonianCycleUndirectedInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)])

example : hamiltonianCircuitK33FreeDec (bitEncode k5) = true := by
  have hw : WellFormed k5 :=
    wellFormed_of_lt (by decide) (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  have hf : HamiltonianCycleUndirectedFeasible k5 := feasible_of_cycle (by decide) (by decide)
  simp [hamiltonianCircuitK33FreeDec, hw, hf]

private abbrev edgeless : HamiltonianCycleUndirectedInstance := (3, [])

example : WellFormed edgeless ∧ hamiltonianCircuitK33FreeDec (bitEncode edgeless) = false := by
  have hw : WellFormed edgeless :=
    wellFormed_of_lt (by decide) (by unfold HamiltonianCycleUndirected.WellFormed; decide)
  have hG : Graph edgeless = ⊥ := by ext; simp [Graph, edgeGraph]
  have hf : ¬ HamiltonianCycleUndirectedFeasible edgeless := fun h =>
    not_isHamiltonian_bot_of_card_ne_one (by simp) (hG ▸ h.2)
  simp [hamiltonianCircuitK33FreeDec, hw, hf]

/-! The empty bit string encodes no instance. -/

example : hamiltonianCircuitK33FreeDec [] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitK33Free
