/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CRCFrameAcceptance

/-!
# Tests: CRC frame parser accepts exactly the well-formed frames

The theorem on a list of bits, and a run of the parser on two frames with a stray bit and an open
frame.
-/

open CSLibExt.Coding.FixedLengthCRCFramesWanted CSLibExt.Coding.FixedLengthCRCFrames

/-- The payloads in a list of outputs. -/
private def payloads (os : List Output) : List (List Bool) :=
  os.filterMap fun o => match o with
    | .accept payload => some payload
    | .reject => none

/-- A list of bits has no start token, so the parser accepts nothing. -/
example (g : Polynomial (ZMod 2)) (r l : ℕ) (hg : g.Monic) (hd : g.natDegree = r) (hr : 1 ≤ r)
    (w : List Bool) :
    payloads ((parser r l (g.toBitVec r)).runFrom .idle (w.map FrameToken.bit)).2 = [] := by
  refine (parser_accepts_exactly_well_formed_frames g r l hg hd hr _).1.trans ?_
  rw [List.filterMap_eq_nil_iff]
  intro i _
  rw [dite_eq_right]
  rintro ⟨v, -, -, h⟩
  have h1 : FrameToken.start ∈ w.map FrameToken.bit :=
    List.mem_of_mem_drop (List.mem_of_mem_take (i := l + r + 2) (by rw [h]; simp))
  simp at h1

/-- Two frames for the payloads `1` and `0`, with a bit between them and an open frame at the end.
The taps are those of `X ^ 2 + X + 1`. The parser accepts the two payloads and rejects the bit. -/
example : ((parser 2 1 3).runFrom .idle (encodeFrame 2 3 [true] ++ [.bit true] ++
    encodeFrame 2 3 [false] ++ [.start, .bit true])).2 =
      [.accept [true], .reject, .accept [false]] := by rfl
