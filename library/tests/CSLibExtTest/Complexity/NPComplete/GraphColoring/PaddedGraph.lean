/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoring.PaddedGraph

/-! # Tests for padding graph-colouring instances -/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring.PaddedGraph

open Cslib.Complexity.Karp BitstringEncoding Hardness

-- Even for the empty graph the loop bound is positive, with no edges to check.
example : 0 < (vertices (encodeE 0 [])).length ∧ edges (encodeE 0 []) = bitEncode
    ([] : List (ℕ × ℕ)) := by
  exact ⟨vertex_bound 0 [], edges_encodeE 0 []⟩

-- Repeated input edges get separate triples, not parallel copies of the first gadget.
example : edges (encodeE 2 [(0, 1), (0, 1)]) = bitEncode
    (gadget 0 1 2 ++ gadget 0 1 5) := by
  rw [edges_encodeE]
  simp [gad]

example : col3Dec (encodeE 0 []) = true := by
  rw [col3Dec_iff (by simp)]
  exact ⟨fun _ => 0, by simp [ColProper, gad]⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoring.PaddedGraph
