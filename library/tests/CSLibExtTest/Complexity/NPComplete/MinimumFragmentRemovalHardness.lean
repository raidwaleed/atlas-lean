/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalHardness
import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to MINIMUM FRAGMENT REMOVAL
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumFragmentRemoval

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval
open Cslib.Complexity.Karp (encodeKG)
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One edge, two original rows, and four auxiliary rows.
example : reduce (encodeKG 1 2 [true]) = bitEncode
    ((2, [[0, 0], [0, 1], [1, 2], [1, 2], [1, 2], [1, 2]], 1) :
      MinimumErrorCorrectionInstance) := by decide

-- No pair bit, an oversized cover, and the valid empty graph.
example : reduce (encodeKG 0 2 []) = [] := by decide
example : reduce (encodeKG 1 0 []) = [] := by decide
example : reduce (encodeKG 0 0 []) = bitEncode
    ((1, [[1], [1]], 0) : MinimumErrorCorrectionInstance) := by decide

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumFragmentRemovalDec (f []) = false ∧
    minimumFragmentRemovalDec (f (encodeCNF [])) = true := by
  obtain ⟨f, ht, hf⟩ := satDec_polyManyOneRed_minimumFragmentRemoval
  refine ⟨f, ht, (hf []).symm.trans (satDec_of_decodeCNF_eq_none rfl), ?_⟩
  rw [← hf, satDec_encodeCNF]
  exact ⟨fun _ => false, by simp⟩

end CSLibExtTest.Complexity.NPComplete.MinimumFragmentRemoval
