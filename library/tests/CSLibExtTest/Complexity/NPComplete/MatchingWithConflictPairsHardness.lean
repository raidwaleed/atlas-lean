/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.Clique

/-! # Boundary cases of the reduction to MATCHING WITH CONFLICT PAIRS -/

namespace MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs

open BitstringEncoding Cslib.Complexity.Karp Cslib.CookLevin

-- Isolated vertices still contribute disjoint edges. An adjacency adds only conflicts.
example : fromGraph (encodeKG 2 2 [false]) = bitEncode
    ((4, [(0, 1), (2, 3)], [], 2) : MatchingWithConflictPairsInstance) := by decide

example : fromGraph (encodeKG 2 2 [true]) = bitEncode
    ((4, [(0, 1), (2, 3)], [((0, 1), (2, 3)), ((2, 3), (0, 1))], 2) :
      MatchingWithConflictPairsInstance) := by decide

-- Distinguish the empty conjunction from an empty clause and from a failed parse.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    matchingWithConflictPairsDec (f (encodeCNF [])) = true ∧
    matchingWithConflictPairsDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → matchingWithConflictPairsDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_matchingWithConflictPairs
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans
    (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, Cslib.Complexity.DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)

end MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs
