/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP

/-!
# Tests for Steiner tree in chordal bipartite graphs

The path on four vertices needs a cut in each direction; closing it to a square removes both
obligations. Closing it via two new vertices instead defeats every proposed cut.
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeChordalBipartite

private def path : SteinerTreeInstance := (4, [(0, 1, 1), (2, 1, 1), (2, 3, 1)], [0, 3], 4)

private def cuts (k : ℕ) (t : List (List ℕ)) : Cert := (k, [0, 1, 2, 3], [0, 2], t)

private theorem pathCuts : valid path (cuts 3 [[0], [3]]) := by
  simp [valid, path, cuts, triple, separates, allowed, linked]

example : ¬ valid path (cuts 3 [[0]]) := by
  simp [valid, path, cuts, triple, separates, allowed, linked]

example : ¬ valid path (cuts 4 [[0], [3]]) := by
  simp [valid, path, cuts, triple, separates, allowed, linked]

example : valid (4, (0, 3, 1) :: path.2.1, [0, 3], 4) (cuts 3 []) := by
  simp [valid, path, cuts, triple, separates, allowed, linked]

private def hexagon : Edges := [(3, 4, 1), (4, 5, 1), (5, 0, 1)] ++ path.2.1

example (S : List ℕ) : ¬ separates hexagon [0, 1, 2, 3, 4, 5] 0 1 2 3 S := by
  rintro ⟨h3, h0, h⟩
  have step (x y : ℕ) (hx : x ∈ [0, 1, 2, 3, 4, 5]) (hy : y ∈ [0, 1, 2, 3, 4, 5])
      (he : linked hexagon x y) (px : allowed (linked hexagon) 0 1 2 3 x)
      (py : allowed (linked hexagon) 0 1 2 3 y) := (h x hx y hy he px py).mp
  refine h0 (step 5 0 ?_ ?_ ?_ ?_ ?_ (step 4 5 ?_ ?_ ?_ ?_ ?_ (step 3 4 ?_ ?_ ?_ ?_ ?_ h3)))
  all_goals simp [allowed, linked, hexagon, path]

-- The selected edges cost exactly the decreased budget. Ranks decrease towards either terminal.
private def ranks : Table :=
  [(0, 0, 0), (1, 0, 1), (2, 0, 2), (3, 0, 3), (3, 3, 0), (2, 3, 1), (1, 3, 2), (0, 3, 3)]

example : check path (path.2.1, ranks, cuts 3 [[0], [3]]) := by
  refine ⟨?_, pathCuts, ?_, ?_, ?_, ?_⟩
  · unfold MetaMathlibExt.Complexity.NPComplete.SteinerTree.WellFormed
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold linked
    decide +kernel

-- The same ranks cannot connect the terminals without the first edge.
example : ¬ check path (path.2.1.tail, ranks, cuts 3 [[0], [3]]) := by
  intro h
  have step := h.2.2.2.2.2 (0, 3, 3) (by decide)
  simp [ranks, linked, path] at step

-- The only possible next vertex is 1, whose rank towards 3 is already 2.
example : ¬ check path (path.2.1, (0, 3, 2) :: ranks, cuts 3 [[0], [3]]) := by
  intro h
  have step := h.2.2.2.2.2 (0, 3, 2) (by decide)
  simp [ranks, linked, path] at step

example : ¬ check (4, path.2.1, [0, 3], 3) (path.2.1, ranks, cuts 2 [[0], [3]]) := by
  intro h
  exact (by decide : ¬ (path.2.1.map fun e => e.2.2).sum ≤ 2) h.2.2.2.1

example : steinerTreeChordalBipartiteDec [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeChordalBipartiteDec, h]

example : bitDecode (α := SteinerTreeInstance × Witness)
    (delimit (bitEncode path) ++ (delimit [] ++ [])) = none := by decide +kernel

example : steinerTreeChordalBipartiteDec ∈ Cslib.Complexity.NP :=
  steinerTreeChordalBipartite_mem_NP

end CSLibExtTest.Complexity.NPComplete.SteinerTreeChordalBipartiteMemNP
