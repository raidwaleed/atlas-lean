/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.RationalSpeechActSizePrinciple

/-!
# Tests for the size principle of the rational speech act speaker

The worked case of the page: the referents are a blue square `0`, a blue circle `1` and a green
square `2`; the words are *blue* `0` (true of `0, 1`), *green* `1` (true of `2`), *square* `2`
(true of `0, 2`) and *circle* `3` (true of `1`). A speaker meaning the blue circle says *blue*
with probability `1/3`.
-/

open Domains.Biology.Neuroscience.RationalSpeechAct

/-- The extensions of the worked case. -/
def ext : Fin 4 → Finset (Fin 3) :=
  ![{0, 1}, {2}, {0, 2}, {1}]

/-- The reference game of the worked case. -/
def game : ReferenceGame (Fin 3) (Fin 4) where
  ext := ext
  ext_nonempty w := by fin_cases w <;> decide
  exists_true_word r := by
    fin_cases r
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- A speaker meaning the blue circle says *blue* with probability `1/3`. -/
example : game.speaker 1 (fun _ => 0) 1 0 = 1 / 3 := by
  rw [(game.speaker_size_principle (c0 := 0) fun _ => rfl).1 1 0 (by decide)]
  have hW : game.trueWords 1 = {0, 3} := by decide
  have hZ : game.normalizer 1 = 3 / 2 := by
    rw [ReferenceGame.normalizer, hW, Finset.sum_pair (by decide)]
    norm_num [game, ext]
  rw [hZ]
  norm_num [game, ext]
