/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.QGramEditDistance
public meta import CSLibExt.Bioinformatics.Filtering.QGramEditDistance

/-!
# q-gram lower bound tests

DNA strings are lists over `Fin 4`, with `A = 0`, `C = 1`, `G = 2` and `T = 3`.

Executed fixtures: the `2`-gram and `3`-gram distances of `AAAAA` and `AACAA`, one substitution
apart, which attain the bound `d_q ≤ 2 q d` for `q = 2` and `q = 3` (and so `d_3 / 6 = d`); the
`2`-gram distance of `ACGT` and `TTACCTTT`, well below `2 · 2 · 5`; and the excluded case `q = 0`,
where `A` and the empty string are at edit distance `1` and `0`-gram distance `1 > 2 · 0 · 1`.
Closed checks: both parts of `qGramDistance_le_two_mul_editDistance` on these strings.
-/

@[expose] public section

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Filtering.QGramEditDistance

namespace CSLibExtTest.Bioinformatics.Filtering.QGramEditDistance

/-- `AAAAA`. -/
def a₅ : List (Fin 4) := [0, 0, 0, 0, 0]

/-- `AACAA`: one substitution from `AAAAA`. -/
def aacaa : List (Fin 4) := [0, 0, 1, 0, 0]

-- One substitution: `AA` four times against `AA` twice, `AC` and `CA`, so `d_2 = 2 + 1 + 1`;
-- `AAA` three times against `AAC`, `ACA`, `CAA`, so `d_3 = 3 + 3`. Both attain `2 q d`.
#guard (editDistance a₅ aacaa).ret.distance = 1
#guard qGramDistance 2 a₅ aacaa = 4
#guard qGramDistance 3 a₅ aacaa = 6

example : qGramDistance 3 a₅ aacaa ≤ 2 * (3 : ℕ) * (editDistance a₅ aacaa).ret.distance :=
  qGramDistance_le_two_mul_editDistance.1 3 (by decide) a₅ aacaa

example : (qGramDistance 3 a₅ aacaa : ℚ) / 6 ≤ (editDistance a₅ aacaa).ret.distance :=
  qGramDistance_le_two_mul_editDistance.2 a₅ aacaa

/-- `ACGT`. -/
def acgt : List (Fin 4) := [0, 1, 2, 3]

/-- `TTACCTTT`. -/
def ttaccttt : List (Fin 4) := [3, 3, 0, 1, 1, 3, 3, 3]

-- `ACGT` has `AC`, `CG`, `GT`; `TTACCTTT` has `TT` three times, `TA`, `AC`, `CC`, `CT`: only `AC`
-- is shared, so `d_2 = 2 + 6 = 8 ≤ 2 · 2 · 5`.
#guard (editDistance acgt ttaccttt).ret.distance = 5
#guard qGramDistance 2 acgt ttaccttt = 8

-- `q = 0` is excluded: `A` has two empty windows and the empty string one.
#guard (editDistance ([0] : List (Fin 4)) []).ret.distance = 1
#guard qGramDistance 0 ([0] : List (Fin 4)) [] = 1

end CSLibExtTest.Bioinformatics.Filtering.QGramEditDistance
