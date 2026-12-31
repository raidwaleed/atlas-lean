/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPathHardness

namespace MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath

open MetaMathlibExt.BitstringEncoding
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    stronglyChordalSplitHamiltonianPathDec :=
  satDec_polyManyOneRed_stronglyChordalSplitHamiltonianPath

-- One vertex forms a path and a clique, with no cycle of either forbidden kind.
example : stronglyChordalSplitHamiltonianPathDec
    (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) = true := by
  simp only [stronglyChordalSplitHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold HamiltonianPathUndirected.WellFormed; decide, ⟨Finset.univ, ?_, ?_⟩,
    ?_, ?_⟩, [0], by simp, rfl, fun v => List.mem_singleton.mpr (Subsingleton.elim _ _), ?_⟩
  · intro x _ y _ h
    exact (h (Subsingleton.elim _ _)).elim
  · intro x _ y _ h
    exact (h (Subsingleton.elim _ _)).elim
  · rintro k hk ⟨e⟩
    have hc := Fintype.card_le_of_injective _ e.injective
    simp only [Fintype.card_fin] at hc
    change k ≤ 1 at hc
    omega
  · intro v c _ _ h
    exact ((c.adj_getVert_succ (i := 0) (by omega)).ne (Subsingleton.elim _ _)).elim
  · intro j hj
    simp at hj

-- An empty encoded graph and an undecodable string are both rejected.
example : stronglyChordalSplitHamiltonianPathDec
    (bitEncode ((0, []) : HamiltonianPathUndirectedInstance)) = false := by
  simp [stronglyChordalSplitHamiltonianPathDec, WellFormed, HamiltonianPathUndirected.WellFormed]

example : stronglyChordalSplitHamiltonianPathDec [] = false := by
  have h : bitDecode (α := HamiltonianPathUndirectedInstance) [] = none := rfl
  simp [stronglyChordalSplitHamiltonianPathDec, h]

end MetaMathlibExt.Complexity.NPComplete.StronglyChordalSplitHamiltonianPath
