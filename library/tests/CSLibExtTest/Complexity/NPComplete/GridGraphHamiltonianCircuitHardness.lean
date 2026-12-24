/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Reduction
import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitHardness

/-!
Tests for the reduction from SAT to HAMILTONIAN CIRCUIT IN GRID GRAPHS: the type of the public
theorem, small yes- and no-instances of the decision problem, and the grid graphs of satisfiable and
unsatisfiable formulas.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedFeasible)
open Blocks

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec gridGraphHamiltonianCircuitDec :=
  satDec_polyManyOneRed_gridGraphHamiltonianCircuit

/-- The corners of a unit square. -/
private def square : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1), (2, 2)]

/-- The circuit around the square. -/
private theorem square_tour : Tour (fun r c => decide ((r, c) ∈ square))
    (fun r c => decide ((r, c) ∈ [(1, 1), (2, 1)]))
    (fun r c => decide ((r, c) ∈ [(1, 1), (1, 2)])) where
  cell r c := by
    rcases r with _ | _ | _ | r <;> rcases c with _ | _ | _ | c <;> simp [square, okCell]
  joined A hR hD r c r' c' h h' := by
    have h₁ := hR 1 1 (by decide)
    have h₂ := hR 2 1 (by decide)
    have h₃ := hD 1 1 (by decide)
    simp only [square, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

-- The square is a yes-instance.
example : gridGraphHamiltonianCircuitDec (bitEncode (square.map enc)) = true := by
  have hw : WellFormed (square.map enc) := by unfold WellFormed; decide
  have hf : HamiltonianCycleUndirectedFeasible (toHamiltonianInstance (square.map enc)) :=
    feasible_of_tour (by decide) (fun r c => by simp) (fun c => by simp [square])
      (fun r => by simp [square]) (by decide) square_tour
  simp [gridGraphHamiltonianCircuitDec, hw, hf]

-- Three points in a row have no circuit: the first one has a single neighbour.
example : ¬ HamiltonianCycleUndirectedFeasible
    (toHamiltonianInstance ([(1, 1), (1, 2), (1, 3)].map enc)) := by
  intro h
  obtain ⟨R, D, h⟩ := exists_tour (P := fun r c => decide ((r, c) ∈ [(1, 1), (1, 2), (1, 3)]))
    (by decide) (fun r c => by simp) (fun c => by simp) (fun r => by simp) h
  have h₁ := h.cell 1 0
  have h₂ := h.cell 0 1
  have h₃ := h.cell 2 1
  have h₄ := h.cell 1 1
  simp only [okCell] at h₁ h₂ h₃ h₄
  revert h₁ h₂ h₃ h₄
  cases R 1 0 <;> cases D 0 1 <;> cases D 1 1 <;> cases R 1 1 <;> simp

-- The same point through two encodings is listed twice.
example : ¬ WellFormed [((1, 0), (0, 0)), ((2, 1), (0, 0))] := by
  unfold WellFormed; decide

example : gridGraphHamiltonianCircuitDec [] = false := by
  have h : bitDecode (α := GridGraphHamiltonianCircuitInstance) [] = some [] := rfl
  simp [gridGraphHamiltonianCircuitDec, h, HamiltonianCycleUndirectedFeasible,
    toHamiltonianInstance]

-- The grid graph of the clause `x ∨ ¬ y`, drawn in the module `Blocks`.
example : (points 1 2 fun _ j => some (j == 0)).length = 260 := by decide +kernel

example : HamiltonianCycleUndirectedFeasible
    (toHamiltonianInstance ((points 1 2 fun _ j => some (j == 0)).map enc)) :=
  points_feasible_iff.mpr ⟨fun _ => true, fun _ _ => ⟨0, by decide, rfl⟩⟩

-- No clause: the grid graph is a single circuit.
example : HamiltonianCycleUndirectedFeasible
    (toHamiltonianInstance ((points 0 0 fun _ _ => none).map enc)) :=
  points_feasible_iff.mpr ⟨fun _ => true, fun _ h => absurd h (Nat.not_lt_zero _)⟩

-- The clauses `x` and `¬ x`.
example : ¬ HamiltonianCycleUndirectedFeasible
    (toHamiltonianInstance ((points 2 1 fun k _ => some (k == 0)).map enc)) := by
  rw [points_feasible_iff]
  rintro ⟨a, h⟩
  obtain ⟨i, hi, h₀⟩ := h 0 (by decide)
  obtain ⟨j, hj, h₁⟩ := h 1 (by decide)
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  exact absurd (h₀.trans h₁.symm) (by decide)

-- An empty clause.
example : ¬ HamiltonianCycleUndirectedFeasible
    (toHamiltonianInstance ((points 1 3 fun _ _ => none).map enc)) := by
  rw [points_feasible_iff]
  rintro ⟨a, h⟩
  obtain ⟨_, -, h⟩ := h 0 (by decide)
  cases h

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
