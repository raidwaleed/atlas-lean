/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Automata.ParityHistory

open ParityHistory Cslib.Turing
open Cslib.Turing.SingleTapeTM.FoldedTape (HalfCfg)

namespace ParityHistoryTest

-- On a blank tape the three moves are left (clamped), right, left. The head positions
-- are 0, 0, 1, 0 and the machine halts with both cells of the window filled.
private abbrev Z : Machine Unit where
  State := Fin 3
  q₀ := 0
  tr q _ := (⟨some (), if q = 1 then some .right else some .left⟩,
    if q = 0 then some 1 else if q = 1 then some 2 else none)
  nonblank _ _ := by simp
  first_running := by decide

private def d₁ : Block (Fin 3) Unit := ⟨[], some 0, none, [none]⟩
private def d₂ : Block (Fin 3) Unit := ⟨[], some 1, some (), [none]⟩
private def d₃ : Block (Fin 3) Unit := ⟨[some ()], some 2, none, []⟩
private def d₄ : Block (Fin 3) Unit := ⟨[], none, some (), [some ()]⟩

private def H : History (Fin 3) Unit :=
  ⟨0, fun i => if i = 0 then d₁ else d₃, fun i => if i = 0 then d₂ else d₄⟩

-- Even blocks are in reverse order and the state markers move with the reversed words.
example : H.encode =
    [.state (some 0), .cell none, .cell none, .hash, .cell (some ()), .state (some 2),
      .cell none, .diamond, .cell (some ()), .cell (some ()), .state none, .hash,
      .cell none, .cell (some ()), .state (some 1)] := rfl

-- The window contains no blank, but the next cell of the actual tape is blank.
example : none ∉ d₄.cells ∧ d₄.config.tape 2 = none := ⟨by decide, rfl⟩

example : H.encode ∈ Z.valid := by
  refine (interleaved_checks Z _).mpr ⟨H, rfl, ?_, ?_⟩
  · refine ⟨?_, rfl, by decide, ?_⟩
    · change d₁.config = RightInfiniteTM.initial (some (0 : Fin 3)) none []
      apply congrArg (HalfCfg.mk _ _)
      funext i
      match i with
      | 0 | 1 | _ + 2 => rfl
    · change ∀ i : Fin 2, (H.odd i).word.length = (H.odd 0).word.length ∧
        (H.even i).word.length = (H.odd 0).word.length
      decide
  · change ([d₁, d₃].interleave [d₂, d₄]).IsChain Z.Next
    simp only [List.cons_interleave, List.interleave_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_⟩
    all_goals
      apply congrArg some
      apply congrArg (HalfCfg.mk _ _)
      funext i
      match i with
      | 0 | 1 | _ + 2 => rfl

end ParityHistoryTest
