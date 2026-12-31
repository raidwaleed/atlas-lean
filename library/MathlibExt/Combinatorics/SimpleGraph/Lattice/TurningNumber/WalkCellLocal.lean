/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellPinch
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.WalkCellRegion

/-!
# The bounded face of a simple closed walk has no pinch points

For the bounded face `StatMech.Onsager.WalkCellRegion.interiorCells` of a simple closed walk
without right turns, a side shared by an interior and an exterior cell carries an edge of the walk.
A pinch point would then have four walk edges at one vertex, which a simple closed walk does not
have.

## Main results

* `StatMech.Onsager.WalkCellLocal.not_pinchAt_interiorCells`.
* `StatMech.Onsager.WalkCellLocal.pinchCount_interiorCells_eq_zero`. See also
  `StatMech.Onsager.PinchFree.pinchCount_eq_zero` for the ray-parity interior.
-/

@[expose] public section

namespace StatMech.Onsager.WalkCellLocal

open Finset SimpleGraph Set
open StatMech.Lattice
open StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind
  StatMech.Onsager.WalkCrossing StatMech.Onsager.JordanParity
  StatMech.Onsager.JedBridge StatMech.Onsager.WalkCellRegion
  StatMech.Onsager.CellCount StatMech.Onsager.CellEuler StatMech.Onsager.CellPinch

section Walk

variable {m : ℕ}
variable (d : Fin (m + 3) → Fin 4)
  (hclosed : ∑ i, stepOf (d i) = 0)
  (hsimple : Function.Injective (pos d))
  (hreflexfree : ∀ i : Fin (m + 3), d (i + 1) - d i = 0 ∨ d (i + 1) - d i = 1)

local notation "S" => interiorCells d hclosed hsimple hreflexfree
local notation "P" => walkP d hclosed hsimple
local notation "R" => walkRegionGraph d hclosed hsimple

/-- A side shared by an interior and an exterior cell is an edge of the walk. -/
theorem sharedPrimalEdge_mem_of_membership_diff (p q : ℤ × ℤ)
    (hlat : (hypercubicLattice 2).Adj (cellFace p) (cellFace q))
    (hdiff : (p ∈ S ∧ q ∉ S) ∨ (q ∈ S ∧ p ∉ S)) :
    sharedPrimalEdge (cellFace p) (cellFace q) ∈ (imageGraph P).edgeSet := by
  by_contra hedge
  have hadj : (walkRegionGraph d hclosed hsimple).Adj (cellFace p) (cellFace q) :=
    ⟨hlat, hedge⟩
  have hpar := rayParity_eq_of_faceAdj d hclosed hsimple hadj
  have hp := mem_interiorCells_iff_rayParity d hclosed hsimple hreflexfree p
  have hq := mem_interiorCells_iff_rayParity d hclosed hsimple hreflexfree q
  rcases hdiff with ⟨hpS, hqS⟩ | ⟨hqS, hpS⟩
  · have hp1 := hp.mp hpS
    change rayParity d p.1 p.2 = rayParity d q.1 q.2 at hpar
    exact hqS (hq.mpr (hpar ▸ hp1))
  · have hq1 := hq.mp hqS
    change rayParity d p.1 p.2 = rayParity d q.1 q.2 at hpar
    exact hpS (hp.mpr (hpar.trans hq1))

/-- Three walk edges cannot meet at one vertex of a simple closed walk. -/
theorem pinch_four_edges_impossible (x y : ℤ)
    (hU : sharedPrimalEdge (cellFace (x, y)) (cellFace (x - 1, y)) ∈
      (imageGraph P).edgeSet)
    (hR : sharedPrimalEdge (cellFace (x, y)) (cellFace (x, y - 1)) ∈
      (imageGraph P).edgeSet)
    (hL : sharedPrimalEdge (cellFace (x - 1, y)) (cellFace (x - 1, y - 1)) ∈
      (imageGraph P).edgeSet) : False := by
  have aU : (imageGraph P).Adj ![x, y] ![x, y + 1] := by
    change sharedPrimalEdge ![x, y] ![x - 1, y] ∈ _ at hU
    rwa [sharedPrimalEdge_left] at hU
  have aR : (imageGraph P).Adj ![x, y] ![x + 1, y] := by
    change sharedPrimalEdge ![x, y] ![x, y - 1] ∈ _ at hR
    rwa [sharedPrimalEdge_bottom] at hR
  have aL : (imageGraph P).Adj ![x, y] ![x - 1, y] := by
    change sharedPrimalEdge ![x - 1, y] ![x - 1, y - 1] ∈ _ at hL
    rw [sharedPrimalEdge_bottom, faceCorner10, sub_add_cancel] at hL
    exact hL.symm
  obtain ⟨k, hk⟩ : ∃ k, posSite d k = ![x, y] := let ⟨k, _, _, hk, _⟩ := aU; ⟨k, hk⟩
  rw [← hk, imageGraph_adj_pos_iff d hclosed hsimple] at aU aR aL
  generalize posSite d (k - 1) = p, posSite d (k + 1) = q at aU aR aL
  have ne {a b a' b' : ℤ} (h : a ≠ a') : (![a, b] : Site 2) ≠ ![a', b'] :=
    fun h' => h (congrFun h' 0)
  have neUR : (![x, y + 1] : Site 2) ≠ ![x + 1, y] := ne (by omega)
  have neUL : (![x, y + 1] : Site 2) ≠ ![x - 1, y] := ne (by omega)
  have neRL : (![x + 1, y] : Site 2) ≠ ![x - 1, y] := ne (by omega)
  rcases aU with cU | cU <;> rcases aR with cR | cR <;> rcases aL with cL | cL <;>
    first
      | exact neUR (cU.trans cR.symm)
      | exact neUL (cU.trans cL.symm)
      | exact neRL (cR.trans cL.symm)

/-- The bounded face of the walk has no pinch points. -/
theorem not_pinchAt_interiorCells (v : ℤ × ℤ) : ¬ pinchAt S v := by
  intro hpin
  obtain ⟨x, y⟩ := v
  simp only [pinchAt] at hpin
  refine pinch_four_edges_impossible d hclosed hsimple x y ?_ ?_ ?_ <;>
    exact sharedPrimalEdge_mem_of_membership_diff d hclosed hsimple hreflexfree _ _
      (by rw [hypercubicLattice_adj, Fin.sum_univ_two]; norm_num) (by tauto)

/-- The bounded face of the walk has pinch count `0`. See also
  `StatMech.Onsager.PinchFree.pinchCount_eq_zero`. -/
theorem pinchCount_interiorCells_eq_zero : pinchCount S = 0 := by
  unfold pinchCount
  apply Finset.sum_eq_zero
  intro v _
  rw [pinchW, ite_eq_right (not_pinchAt_interiorCells d hclosed hsimple hreflexfree v)]

end Walk

end StatMech.Onsager.WalkCellLocal
