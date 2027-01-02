/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.CellPinch
public import MathlibExt.Combinatorics.SimpleGraph.Lattice.TurningNumber.StraightCorner

import Lean.Elab.Tactic.Omega

/-!
# The interior of a simple closed walk has no pinch points

If two adjacent cells have different ray parities, some step of the walk lies on their common
side. At a pinch point of the interior, the four sides meeting at the vertex would all carry steps,
so the walk would pass through the vertex twice; hence a simple closed walk has a pinch-free
interior.

## Main results

* `StatMech.Onsager.PinchFree.pinch_free`.
* `StatMech.Onsager.PinchFree.pinchCount_eq_zero`. See also
  `StatMech.Onsager.WalkCellLocal.pinchCount_interiorCells_eq_zero` for the bounded-face interior.
-/

@[expose] public section

namespace StatMech.Onsager.PinchFree

open Finset StatMech.Onsager.BaseCase StatMech.Onsager.NoDoubleWind StatMech.Onsager.WalkCrossing
  StatMech.Onsager.JordanParity StatMech.Onsager.RayFlipV StatMech.Onsager.RayFlipH
  StatMech.Onsager.EdgeUnique StatMech.Onsager.CellCount StatMech.Onsager.CellEuler
  StatMech.Onsager.CellPinch StatMech.Onsager.InteriorCells StatMech.Onsager.WalkCellBridge
  StatMech.Onsager.StraightCorner

variable {n : ℕ} [NeZero n]

/-- If cells `(a, b)` and `(a + 1, b)` have different ray parities, a vertical step separates
  them. -/
theorem straddle_nonempty_of_ne (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0) (a b : ℤ)
    (h : rayParity d a b ≠ rayParity d (a + 1) b) : (straddleSet d a b).Nonempty := by
  by_contra hemp
  exact h (rayParity_hstep d hclosed a b fun k hvk hxk hstr =>
    hemp ⟨k, mem_filter.mpr ⟨mem_univ k, hvk, hxk, hstr⟩⟩)

/-- If cells `(a, b)` and `(a, b + 1)` have different ray parities, a horizontal step separates
  them. -/
theorem mid_nonempty_of_ne (d : Fin n → Fin 4) (a b : ℤ)
    (h : rayParity d a b ≠ rayParity d a (b + 1)) : (midSet d a (b + 1)).Nonempty := by
  by_contra hemp
  exact h (rayParity_vstep d a b fun k hhk hmk hyk =>
    hemp ⟨k, mem_filter.mpr ⟨mem_univ k, hhk, hmk, hyk⟩⟩)

/-- The interior of a simple closed walk has no pinch points. -/
theorem pinch_free (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) (v : ℤ × ℤ) :
    ¬ pinchAt (interiorCells d hclosed) v := by
  obtain ⟨vx, vy⟩ := v
  have hmemc : ∀ x y : ℤ, ((x, y) ∈ interiorCells d hclosed) ↔ rayParity d x y = 1 :=
    fun x y => mem_interiorCells d hclosed (x, y)
  intro hp
  simp only [pinchAt, hmemc] at hp
  obtain ⟨k1, hk1⟩ := straddle_nonempty_of_ne d hclosed (vx - 1) vy
    (by rw [sub_add_cancel]; intro he; rcases hp with hp | hp <;> simp_all)
  obtain ⟨k2, hk2⟩ := mid_nonempty_of_ne d vx (vy - 1)
    (by rw [sub_add_cancel]; intro he; rcases hp with hp | hp <;> simp_all)
  obtain ⟨k3, hk3⟩ := mid_nonempty_of_ne d (vx - 1) (vy - 1)
    (by rw [sub_add_cancel]; intro he; rcases hp with hp | hp <;> simp_all)
  rw [sub_add_cancel] at hk2 hk3
  have hv1 : pos d k1 = (vx, vy) ∨ pos d (k1 + 1) = (vx, vy) := by
    simpa only [sub_add_cancel] using
      (straddleSet_endpoints d hclosed (vx - 1) vy k1 hk1).imp And.left And.right
  have hv2 : pos d k2 = (vx, vy) ∨ pos d (k2 + 1) = (vx, vy) :=
    (midSet_endpoints d hclosed vx vy k2 hk2).imp And.left And.right
  have hv3 : pos d k3 = (vx, vy) ∨ pos d (k3 + 1) = (vx, vy) := by
    simpa only [sub_add_cancel] using
      (midSet_endpoints d hclosed (vx - 1) vy k3 hk3).symm.imp And.left And.right
  simp only [straddleSet, midSet, mem_filter, mem_univ, true_and] at hk1 hk2 hk3
  have h12 : k1 ≠ k2 := by rintro rfl; exact not_isVert_of_isHoriz hk2.1 hk1.1
  have h13 : k1 ≠ k3 := by rintro rfl; exact not_isVert_of_isHoriz hk3.1 hk1.1
  have h23 : k2 ≠ k3 := by rintro rfl; omega
  -- two of the three steps start at `(vx, vy)`, or two of them end there
  have hstart {k l : Fin n} (hk : pos d k = (vx, vy)) (hl : pos d l = (vx, vy)) : k = l :=
    hsimple (hk.trans hl.symm)
  have hend {k l : Fin n} (hk : pos d (k + 1) = (vx, vy)) (hl : pos d (l + 1) = (vx, vy)) :
      k = l := add_right_cancel (hstart hk hl)
  rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;> rcases hv3 with h3 | h3 <;>
    first
      | exact h12 (hstart h1 h2) | exact h13 (hstart h1 h3) | exact h23 (hstart h2 h3)
      | exact h12 (hend h1 h2) | exact h13 (hend h1 h3) | exact h23 (hend h2 h3)

/-- The interior of a simple closed walk has pinch count `0`. See also
  `StatMech.Onsager.WalkCellLocal.pinchCount_interiorCells_eq_zero`. -/
theorem pinchCount_eq_zero (d : Fin n → Fin 4) (hclosed : ∑ i, stepOf (d i) = 0)
    (hsimple : Function.Injective (pos d)) :
    pinchCount (interiorCells d hclosed) = 0 := by
  unfold pinchCount
  apply Finset.sum_eq_zero
  intro v _
  unfold pinchW
  rw [ite_eq_right (pinch_free d hclosed hsimple v)]

end StatMech.Onsager.PinchFree
