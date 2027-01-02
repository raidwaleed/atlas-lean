/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarFan
public import MathlibExt.Combinatorics.SimpleGraph.VisibleOrder
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# From planar fan orders to a visible order

On a finite simple graph with fan orders, keep the position rank and reverse the time
rank by subtracting it from its maximum, using zero for the empty graph. Consider a
vertex strictly between the ends of an edge in position order. If the vertex was
inserted before the later endpoint, the fan condition ensures that all its neighbors
were inserted no later than that endpoint.
-/

namespace SimpleGraph.PlanarFan

open Finset

/-- For a finite simple graph with fan orders `t` and `q`, the horizontal rank `q` and
the insertion rank `v ↦ univ.sup t - t v` form a visible order. -/
public theorem Orders.visibleOrder {V : Type*} [Fintype V] {G : SimpleGraph V} {t q : V → ℕ}
    (h : Orders G t q) : G.VisibleOrder q (fun v => univ.sup t - t v) := by
  have bound (v : V) : t v ≤ univ.sup t := le_sup (mem_univ v)
  refine ⟨h.pos, ?_, ?_⟩
  · intro a b e
    dsimp only at e
    have ha := bound a
    have hb := bound b
    exact h.time (by omega)
  intro a b c d ab cd ac cb hc
  have ha := bound a
  have hb := bound b
  dsimp only at hc ⊢
  by_contra! hd
  rcases lt_or_gt_of_ne (h.time.ne ab.ne) with hab | hba
  · exact cb.not_gt ((h.block cd.symm ab (by omega) hab (by omega)
      (ne_of_apply_ne q cb.ne')).mpr ac)
  · exact cb.not_gt ((h.block cd.symm ab.symm (by omega) hba (by omega)
      (ne_of_apply_ne q ac.ne)).mp ac)

end SimpleGraph.PlanarFan
