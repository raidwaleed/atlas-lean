/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CoordinateSignAverage

/-!
# Tests for the coordinate sign average of an outer product

* For `v = (3, 5)` the average over the four sign matrices has the entry `9` at `(0, 0)` and the
  entry `0` at `(0, 1)`.
* Without the average the entry at `(0, 1)` is `15`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.CoordinateSignAverage

open WantedExt.Analysis.CoordinateSignAverageWanted
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)
open scoped _root_.Matrix

private noncomputable def signDiagonals : Finset (Matrix (Fin 2) (Fin 2) ℝ) :=
  Finset.univ.image fun s : Fin 2 → Bool => Matrix.diagonal fun k => if s k then 1 else -1

example : ((2 : ℝ) ^ 2)⁻¹ • (∑ D ∈ signDiagonals,
    Matrix.vecMulVec (D *ᵥ ⇑(!₂[3, 5] : Rn 2)) (D *ᵥ ⇑(!₂[3, 5] : Rn 2))) 0 0 = 9 := by
  refine (coordinateSignAverage_vecMulVec le_rfl (!₂[3, 5] : Rn 2) 0 0).trans ?_
  norm_num

example : ((2 : ℝ) ^ 2)⁻¹ • (∑ D ∈ signDiagonals,
    Matrix.vecMulVec (D *ᵥ ⇑(!₂[3, 5] : Rn 2)) (D *ᵥ ⇑(!₂[3, 5] : Rn 2))) 0 1 = 0 := by
  refine (coordinateSignAverage_vecMulVec le_rfl (!₂[3, 5] : Rn 2) 0 1).trans ?_
  norm_num

example : Matrix.vecMulVec ![(3 : ℝ), 5] ![3, 5] 0 1 = 15 := by
  norm_num [Matrix.vecMulVec_apply]

end MathlibExtTest.Analysis.CoordinateSignAverage
