/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PyramidSolitaireMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

open MetaMathlibExt.BitstringEncoding

example : pyramidSolitaireDec ∈ Cslib.Complexity.NP := pyramidSolitaire_mem_NP

private abbrev deck : PyramidSolitaireInstance := (1, [[(1, 0)]], [(1, 1), (1, 2), (1, 3)])

-- The King is removed before the three discards. The order of the listed states is immaterial.
private abbrev win : List State := [([], 3), ([(0, 0)], 0), ([], 0), ([], 1), ([], 2)]

example : Check deck win := by
  refine ⟨by unfold WellFormed layers deck; decide, ?_, ?_⟩
  · decide
  · simp only [Closed, move_iff, Exposed, IsKing, Matches]
    decide

-- Skipping the last discard leaves a nonterminal state with no successor.
example : ¬ Closed deck [([], 2), ([], 1)] := by
  simp only [Closed, move_iff]
  simp [state, stockSize, deck]

-- A King cannot be removed once the stock is gone.
example : ¬ Move deck (state ([(0, 0)], 3)) (state ([], 3)) := by
  simp [move_iff, stockSize, deck]

-- An even-rank pair can go together. A matching stock card cannot remove the
-- second-layer card until both covering cards are gone.
private abbrev layout : PyramidSolitaireInstance :=
  (2, [[(1, 0), (2, 0)], [(1, 1)]], [(2, 1), (1, 2), (2, 2), (1, 3), (2, 3)])

example : Move layout (state ([(0, 0), (0, 1), (1, 0)], 0)) (state ([(1, 0)], 0)) ∧
    ¬ Move layout (state ([(0, 1), (1, 0)], 0)) (state ([(0, 1)], 1)) := by
  simp [move_iff, layout, stockSize, Exposed, Matches, IsKing, card, stockCard]
  decide

-- A truncated state list fails to decode, and the decision problem rejects a truncated instance.
example : bitDecode (α := List State) [true] = none ∧ pyramidSolitaireDec [true] = false :=
  ⟨rfl, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
