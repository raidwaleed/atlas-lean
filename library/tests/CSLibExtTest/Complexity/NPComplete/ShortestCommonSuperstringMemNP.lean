/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShortestCommonSuperstringMemNP

/-!
# SHORTEST COMMON SUPERSTRING belongs to NP: tests

The theorem in the form stated for the problem; the decisions on three encoded instances over the
alphabet `{0, 1}`; and the check on decoded values, which accepts the word `010` for the strings
`01` and `10` with the bound `3`, and rejects a word that exceeds the bound, one that does not
contain both strings, one that uses a symbol outside the alphabet, and the bound `0`. The empty
string occurs in every word, the empty word included.
-/

namespace CSLibExtTest.Complexity.NPComplete.ShortestCommonSuperstringMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring

-- The theorem, in the form stated for the problem.
example : shortestCommonSuperstringDec ∈ Cslib.Complexity.NP := shortestCommonSuperstring_mem_NP

-- The strings `01` and `10` over `{0, 1}`, with the bound `3`.
private abbrev threeBound : ShortestCommonSuperstringInstance := (2, [[0, 1], [1, 0]], 3)

-- The same strings with the bound `2`.
private abbrev twoBound : ShortestCommonSuperstringInstance := (2, [[0, 1], [1, 0]], 2)

-- The word `010` has length `3` and contains both strings, so the instance is accepted.
example : shortestCommonSuperstringDec (bitEncode threeBound) = true := by
  have hw : WellFormed threeBound := ⟨by decide, by decide⟩
  have hf : ShortestCommonSuperstringFeasible threeBound :=
    ⟨[0, 1, 0], by decide, by decide, by decide⟩
  simp [shortestCommonSuperstringDec, bitDecode_bitEncode, hw, hf]

-- No word of length at most `2` contains both `01` and `10`.
example : shortestCommonSuperstringDec (bitEncode twoBound) = false := by
  have hf : ¬ ShortestCommonSuperstringFeasible twoBound := by
    rintro ⟨w, -, hl, hR⟩
    have h01 : [0, 1] <:+: w := hR [0, 1] (by simp)
    have h10 : [1, 0] <:+: w := hR [1, 0] (by simp)
    have hlen : w.length ≤ 2 := hl
    have he : [0, 1] = w := h01.eq_of_length (by have := h01.length_le; simp at this ⊢; omega)
    subst he
    exact absurd h10 (by decide)
  simp [shortestCommonSuperstringDec, bitDecode_bitEncode, hf]

-- The string `02` uses the symbol `2`, outside the alphabet `{0, 1}`: the instance is malformed.
example : shortestCommonSuperstringDec
    (bitEncode ((2, [[0, 2]], 3) : ShortestCommonSuperstringInstance)) = false := by
  have hw : ¬ WellFormed (2, [[0, 2]], 3) := fun h => absurd (h.1 [0, 2] (by simp) 2 (by simp))
    (by decide)
  simp [shortestCommonSuperstringDec, bitDecode_bitEncode, hw]

-- The check accepts the word `010`, which has `01` at its start and `10` at its end.
example : check threeBound [0, 1, 0] = true := by decide

-- The same word exceeds the bound `2`.
example : check twoBound [0, 1, 0] = false := by decide

-- The word `100` contains `10`, but not `01`.
example : check threeBound [1, 0, 0] = false := by decide

-- The word `012` contains `01`, but its symbol `2` is outside the alphabet `{0, 1}`.
example : check (2, [[0, 1]], 3) [0, 1, 2] = false := by decide

-- The empty word contains the empty string, but the bound must be positive.
example : check (2, [[]], 1) [] = true := by decide
example : check (2, [[]], 0) [] = false := by decide

end CSLibExtTest.Complexity.NPComplete.ShortestCommonSuperstringMemNP
