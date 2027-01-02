/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBiconnected
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarDefs
import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for HAMILTONIAN CIRCUIT on 2-connected cubic planar graphs

The complete graph on four vertices is a yes-instance with a short certificate. A planar cubic graph
with a bridge is not 2-connected, so it is a no-instance and has no certificate. One map sends an
encoded formula to a yes-instance exactly when the formula is satisfiable.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBiconnected

open SimpleGraph MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open HamiltonianCircuitCubicPlanarBiconnected
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible Graph)

private instance instDecidableRelGraphAdj (i : HamiltonianCycleUndirectedInstance) :
    DecidableRel (Graph i).Adj :=
  fun _ _ => decidable_of_iff _ (fromRel_adj _ _ _).symm

/-- A simple edge list of a cubic graph is well formed if injective ranks `x` and `y` with the
property of `SimpleGraph.VisibleOrder` give a drawing. -/
private theorem wellFormed_of_ranks {i : HamiltonianCycleUndirectedInstance}
    (hw : HamiltonianCycleUndirected.WellFormed i) (hr : ∀ v, (Graph i).degree v = 3)
    (x y : Fin i.1 → ℕ) (hx : ∀ a b, x a = x b → a = b) (hy : ∀ a b, y a = y b → a = b)
    (h : ∀ a b c d, (Graph i).Adj a b → (Graph i).Adj c d → x a < x c → x c < x b →
      y c < max (y a) (y b) → y d ≤ max (y a) (y b)) :
    HamiltonianCircuitCubicPlanar.WellFormed i :=
  ⟨⟨hw, fun v => by convert hr v⟩, VisibleOrder.planar ⟨hx, hy, h⟩⟩

/-! ### A yes-instance -/

/-- The complete graph on four vertices. -/
private abbrev k4 : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private theorem k4_accepted :
    hamiltonianCircuitCubicPlanarBiconnectedDec (bitEncode k4) = true := by
  obtain ⟨⟨hw, hr⟩, hp⟩ : HamiltonianCircuitCubicPlanar.WellFormed k4 :=
    wellFormed_of_ranks (by unfold HamiltonianCycleUndirected.WellFormed; decide) (by decide)
      ![0, 1, 2, 3] ![0, 2, 1, 3] (by decide) (by decide) (by decide)
  have h : (Graph k4).IsHamiltonian := (isHamiltonian_top (by decide)).mono
    (by decide : ∀ u v, u ≠ v → (Graph k4).Adj u v)
  simp only [hamiltonianCircuitCubicPlanarBiconnectedDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨hw, IndependentSetTwoConnectedCubicPlanar.isVertexConnected_two_of_isHamiltonian h
    (by simp), hr, hp⟩, by decide, h⟩

/-! ### A graph with a bridge -/

/-- Two complete graphs on four vertices, each with a new vertex on one edge, and an edge between
the two new vertices `4` and `5`. -/
private abbrev bridged : HamiltonianCycleUndirectedInstance :=
  (10, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5), (5, 6), (5, 7), (6, 8),
    (6, 9), (7, 8), (7, 9), (8, 9)])

-- It is an instance of the problem for planar cubic graphs.
example : HamiltonianCircuitCubicPlanar.WellFormed bridged :=
  wellFormed_of_ranks (by unfold HamiltonianCycleUndirected.WellFormed; decide) (by decide)
    Fin.val ![0, 2, 1, 4, 3, 5, 6, 9, 8, 7] (by decide) (by decide) (by decide +kernel)

/-- Without the vertex `4`, no edge joins a vertex below `4` to one above it. -/
private theorem bridged_not_isVertexConnected : ¬(Graph bridged).IsVertexConnected 2 := by
  intro h
  have side {u v : ((({4} : Finset (Fin 10)) : Set (Fin 10))ᶜ : Set (Fin 10))}
      (p : ((Graph bridged).induce _).Walk u v) : u.1 < 4 ↔ v.1 < 4 := by
    induction p with
    | nil => rfl
    | @cons u v _ huv _ ih =>
      have hu : u.1 ≠ 4 := by simpa using u.2
      have hv : v.1 ≠ 4 := by simpa using v.2
      exact ((by decide : ∀ u v : Fin 10, u ≠ 4 → v ≠ 4 → (Graph bridged).Adj u v →
        (u < 4 ↔ v < 4)) _ _ hu hv huv).trans ih
  obtain ⟨p⟩ := (h.connected_compl_singleton (by decide) 4).preconnected
    ⟨0, by simp⟩ ⟨5, by simp⟩
  exact absurd ((side p).mp (by decide)) (by decide)

/-! ### Certificates -/

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode k4).length ∧ V (bitEncode k4, w) = true) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode bridged).length →
      V (bitEncode bridged, w) = false := by
  obtain ⟨p, V, hV, hv⟩ := hamiltonianCircuitCubicPlanarBiconnected_mem_NP
  refine ⟨p, V, hV, (hv _).mp k4_accepted, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  have h := (hv _).mpr ⟨w, hw, h⟩
  simp only [hamiltonianCircuitCubicPlanarBiconnectedDec, bitDecode_bitEncode,
    decide_eq_true_eq] at h
  exact bridged_not_isVertexConnected h.1.2.1

/-! ### The reduction -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary in
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ, hamiltonianCircuitCubicPlanarBiconnectedDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → hamiltonianCircuitCubicPlanarBiconnectedDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hamiltonianCircuitCubicPlanarBiconnected
  exact ⟨f, hf, fun φ => by rw [← h, satDec_encodeCNF],
    fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBiconnected
