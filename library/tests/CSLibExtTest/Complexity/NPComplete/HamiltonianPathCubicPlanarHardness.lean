/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianPathCubicPlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the reduction from SAT to HAMILTONIAN PATH on cubic planar graphs

One map sends an encoded formula to a yes-instance exactly when the formula is satisfiable. It sends
a bit string that encodes no formula to a no-instance.

The new instance of the complete graph on four vertices is a yes-instance. The graph of two dead
ends joined by an edge has a Hamiltonian path but no Hamiltonian cycle, and its new instance is a
no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicPlanarHardness

open SimpleGraph MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary HamiltonianPathCubicPlanar
open HamiltonianCycleUndirected (WellFormed Graph HamiltonianCycleUndirectedFeasible)
open HamiltonianPathUndirected (HamiltonianPathUndirectedFeasible)

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ φ, hamiltonianPathCubicPlanarDec (f (encodeCNF φ)) = true ↔ CNFSat φ) ∧
    ∀ x, decodeCNF x = none → hamiltonianPathCubicPlanarDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hamiltonianPathCubicPlanar
  exact ⟨f, hf, fun φ => by rw [← h, satDec_encodeCNF],
    fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩

/-- The complete graph on four vertices. -/
private abbrev k4 : ℕ × List (ℕ × ℕ) := (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- Two dead ends, joined by an edge between the vertices `0` and `5`. -/
private abbrev bridge : ℕ × List (ℕ × ℕ) :=
  (10, [(0, 5), (0, 1), (0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (5, 6), (5, 8), (6, 7),
    (6, 9), (7, 8), (7, 9), (8, 9)])

private instance instDecidableRelGraphAdj (i : ℕ × List (ℕ × ℕ)) : DecidableRel (Graph i).Adj :=
  fun _ _ => decidable_of_iff _ (fromRel_adj _ _ _).symm

-- The vertices `1`, `2`, `3` become `15`, `16`, `17` and are joined to the three ports.
example : expand k4 = (18, net ++ [(0, 15), (1, 16), (2, 17), (15, 16), (15, 17), (16, 17)]) := by
  decide

/-- The rank lists `x` and `y` show that the graph of `i` is planar. -/
private theorem dec_expand {i : ℕ × List (ℕ × ℕ)} (x y : Fin i.1 → ℕ) (hw : WellFormed i)
    (hd : ∀ v, (Graph i).degree v = 3) (hx : ∀ a b, x a = x b → a = b)
    (hy : ∀ a b, y a = y b → a = b) (h : ∀ a b c d, (Graph i).Adj a b → (Graph i).Adj c d →
      x a < x c → x c < x b → y c < max (y a) (y b) → y d ≤ max (y a) (y b)) :
    CubicPlanarWellFormed i ∧ (hamiltonianPathCubicPlanarDec (bitEncode (expand i)) = true ↔
      HamiltonianCycleUndirectedFeasible i) := by
  have hi : CubicPlanarWellFormed i :=
    ⟨hw, fun v => by convert hd v; rfl, VisibleOrder.planar ⟨hx, hy, h⟩⟩
  obtain ⟨h1, h2⟩ := expand_correct hw hi.2.1 hi.2.2
  exact ⟨hi, by simp [hamiltonianPathCubicPlanarDec, h1, h2]⟩

example : hamiltonianPathCubicPlanarDec (bitEncode (expand k4)) = true :=
  (dec_expand Fin.val ![0, 3, 2, 1] (by unfold WellFormed; decide) (by decide) (by decide)
    (by decide) (by decide +kernel)).2.mpr ⟨by decide, (isHamiltonian_cycleGraph (by decide)).mono
      (by decide : ∀ u v, (cycleGraph 4).Adj u v → (Graph k4).Adj u v)⟩

example : hamiltonianPathCubicPlanarDec (bitEncode bridge) = true ∧
    hamiltonianPathCubicPlanarDec (bitEncode (expand bridge)) = false := by
  obtain ⟨h1, h2⟩ := dec_expand (i := bridge) Fin.val ![9, 0, 4, 6, 1, 7, 2, 5, 8, 3]
    (by unfold WellFormed; decide) (by decide) (by decide) (by decide) (by decide +kernel)
  constructor
  · have : HamiltonianPathUndirectedFeasible bridge := ⟨[3, 4, 2, 1, 0, 5, 6, 7, 9, 8], by decide,
      rfl, by decide, fun j hj => List.isChain_iff_getElem.mp
        (by decide : List.IsChain (Graph bridge).Adj [3, 4, 2, 1, 0, 5, 6, 7, 9, 8]) j hj⟩
    simp [hamiltonianPathCubicPlanarDec, h1, this]
  · rw [Bool.eq_false_iff, ne_eq, h2]
    rintro ⟨-, h⟩
    -- the edge between the two dead ends is a bridge
    refine IsBridge.not_isHamiltonian (e := s(0, 5)) (isBridge_iff.mpr ?_) h
    have side : ∀ a c, ((Graph bridge).deleteEdges {s(0, 5)}).Adj a c →
        (a.val < 5 ↔ c.val < 5) := by
      simp only [deleteEdges_adj]
      decide
    have walk {a c} (w : ((Graph bridge).deleteEdges {s(0, 5)}).Walk a c) :
        a.val < 5 ↔ c.val < 5 := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (side _ _ h).trans ih
    rintro ⟨w⟩
    exact absurd ((walk w).mp (by decide)) (by decide)

end CSLibExtTest.Complexity.NPComplete.HamiltonianPathCubicPlanarHardness
