/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarK33
import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for HAMILTONIAN CIRCUIT on planar cubic graphs

The complete graph on four vertices has a short certificate. Three graphs that fail only one of the
conditions have none: the complete bipartite graph with three vertices on each side is not planar,
two disjoint complete graphs on four vertices have no Hamiltonian circuit, and a square with a
diagonal is not cubic. A bit string that encodes no instance has none either.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitCubicPlanarMemNP

open SimpleGraph MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open HamiltonianCircuitCubicPlanar
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance
  HamiltonianCycleUndirectedFeasible Graph)

private abbrev k4 : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

private abbrev twoK4 : HamiltonianCycleUndirectedInstance :=
  (8, k4.2 ++ [(4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)])

private abbrev diagonal : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])

/-- The edges join `0`, `2` and `4` to `1`, `3` and `5`. -/
private abbrev k33 : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (0, 3), (0, 5), (2, 1), (2, 3), (2, 5), (4, 1), (4, 3), (4, 5)])

private instance instDecidableRelGraphAdj (i : HamiltonianCycleUndirectedInstance) :
    DecidableRel (Graph i).Adj :=
  fun _ _ => decidable_of_iff _ (fromRel_adj _ _ _).symm

private theorem accepted_iff {i : HamiltonianCycleUndirectedInstance}
    (hi : i ∈ [k4, twoK4, diagonal, k33]) :
    hamiltonianCircuitCubicPlanarDec (bitEncode i) = true ↔ (∀ v, (Graph i).degree v = 3) ∧
      (Graph i).IsPlanar ∧ HamiltonianCycleUndirectedFeasible i := by
  have hw : HamiltonianCycleUndirected.WellFormed i := by
    unfold HamiltonianCycleUndirected.WellFormed
    revert i
    decide
  simp only [hamiltonianCircuitCubicPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [WellFormed, HamiltonianCircuitRegular.WellFormed, hw, true_and, IsRegularOfDegree,
    and_assoc]
  convert Iff.rfl

/-- Injective ranks `x` and `y` with the property of `SimpleGraph.VisibleOrder` give a drawing. -/
private theorem isPlanar_of_ranks {i : HamiltonianCycleUndirectedInstance} (x y : Fin i.1 → ℕ)
    (hx : ∀ a b, x a = x b → a = b) (hy : ∀ a b, y a = y b → a = b)
    (h : ∀ a b c d, (Graph i).Adj a b → (Graph i).Adj c d → x a < x c → x c < x b →
      y c < max (y a) (y b) → y d ≤ max (y a) (y b)) : (Graph i).IsPlanar :=
  VisibleOrder.planar ⟨hx, hy, h⟩

/-- A graph whose edges include those of the circuit `0, 1, …, n - 1` is feasible. -/
private theorem feasible {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n)
    (h : ∀ u v, (cycleGraph n).Adj u v → (Graph (n, es)).Adj u v) :
    HamiltonianCycleUndirectedFeasible (n, es) :=
  ⟨hn, (isHamiltonian_cycleGraph hn).mono h⟩

/-! ### Which conditions hold -/

private theorem k4_accepted : hamiltonianCircuitCubicPlanarDec (bitEncode k4) = true :=
  (accepted_iff (by simp)).mpr ⟨by decide, isPlanar_of_ranks ![0, 1, 2, 3] ![0, 2, 1, 3]
    (by decide) (by decide) (by decide), feasible (by decide) (by decide)⟩

-- The square with its diagonal satisfies all conditions but the one on the degrees.
example : (Graph diagonal).IsPlanar ∧ HamiltonianCycleUndirectedFeasible diagonal :=
  ⟨isPlanar_of_ranks ![0, 1, 2, 3] ![0, 2, 1, 3] (by decide) (by decide) (by decide),
    feasible (by decide) (by decide)⟩

-- `twoK4` satisfies all conditions but the one on the circuit.
example : (∀ v, (Graph twoK4).degree v = 3) ∧ (Graph twoK4).IsPlanar :=
  ⟨by decide, isPlanar_of_ranks Fin.val ![0, 2, 1, 3, 4, 6, 5, 7] (by decide) (by decide)
    (by decide +kernel)⟩

private theorem twoK4_not_isHamiltonian : ¬(Graph twoK4).IsHamiltonian := by
  intro h
  obtain ⟨p⟩ := h.connected.preconnected 0 4
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart {u | u < 4} (by decide) (by decide)
  exact (by decide : ∀ u v : Fin 8, u < 4 → ¬v < 4 → ¬(Graph twoK4).Adj u v) _ _ h₁ h₂ d.adj

-- `k33` satisfies all conditions but planarity.
example : (∀ v, (Graph k33).degree v = 3) ∧ HamiltonianCycleUndirectedFeasible k33 :=
  ⟨by decide, feasible (by decide) (by decide)⟩

private theorem k33_not_isPlanar : ¬(Graph k33).IsPlanar := fun h =>
  h.not_subdivision_K33 (a := ![0, 2, 4]) (b := ![1, 3, 5]) (by decide)
    (fun i j => ((by decide : ∀ i j, (Graph k33).Adj (![0, 2, 4] i) (![1, 3, 5] j)) i j).toWalk)
    (by simp)

/-! ### The certificates -/

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode k4).length ∧ V (bitEncode k4, w) = true) ∧
    ∀ x ∈ [bitEncode diagonal, bitEncode twoK4, bitEncode k33, [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, hv⟩ := hamiltonianCircuitCubicPlanar_mem_NP
  refine ⟨p, V, hV, (hv _).mp k4_accepted, fun x hx w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  have h := (hv x).mpr ⟨w, hw, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact absurd ((accepted_iff (by simp)).mp h).1 (by decide)
  · exact twoK4_not_isHamiltonian ((accepted_iff (by simp)).mp h).2.2.2
  · exact k33_not_isPlanar ((accepted_iff (by simp)).mp h).2.1
  · exact absurd h (by decide)

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitCubicPlanarMemNP
