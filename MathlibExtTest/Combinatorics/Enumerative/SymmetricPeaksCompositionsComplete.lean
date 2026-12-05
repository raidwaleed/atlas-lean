/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsComplete

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsComplete

open MetaMathlibExt MeasureTheory ProbabilityTheory PowerSeries

-- Positive checks at concrete values.

example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 6 => c.length = 4),
        symmetricValleyDepthSum c.blocks = 2 := by
  rw [symmetricValleyDepthSum_compositions_length 6 4 (by omega)]
  decide

example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 7 => c.length = 4),
        symmetricValleyDepthSum c.blocks = 2 := by
  rw [symmetricValleyDepthSum_compositions_length 7 4 (by omega)]
  decide

example (p : unitInterval) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∫ x, (symmetricPeakCount (List.ofFn x) : ℝ) ∂
      (Measure.pi fun _ : Fin 2 => geometricMeasure p) = 0 := by
  simpa using (integral_symmetricPeakValley_geometric 2 (by omega) p hp0 hp1).1

example :
    PowerSeries.coeff 0 (PowerSeries.mk fun m => ∑ c : Composition m,
        MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricPeakCount c.blocks *
          MvPolynomial.X 2 ^ symmetricPeakHeightSum c.blocks :
        PowerSeries (MvPolynomial (Fin 3) ℤ)) = 1 := by
  rw [symmetricPeak_compositions_trivariate_genFun 0]
  simp

example :
    PowerSeries.coeff 0 (PowerSeries.mk fun m => ∑ c : Composition m,
        MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
          MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks :
        PowerSeries (MvPolynomial (Fin 3) ℤ)) = 1 := by
  rw [symmetricValley_compositions_trivariate_genFun 0]
  simp

-- Negative check: `3 < k` is necessary in `symmetricValleyDepthSum_compositions_length`
-- (at `n = 5, k = 3`, the composition `[2, 1, 2]` has valley depth `1`, so the LHS is `1`,
-- whereas the RHS formula with `k - 4 = 0` gives `1 * (1 * choose 0 0 * 1) = 1` at `n = 5`,
-- and at `n = 6, k = 3` the composition `[2, 2, 2]` has depth `0` while `[2, 1, 2]` doesn't sum
-- to `6`, so the LHS is `0` while the RHS formula with `k - 4 = 0` evaluates to `1`).
example :
    ∑ c ∈ Finset.univ.filter (fun c : Composition 6 => c.length = 3),
        symmetricValleyDepthSum c.blocks ≠
      (3 - 2) * ∑ m ∈ Finset.Icc 1 ((6 - 3 + 1) / 3),
        ∑ b ∈ Finset.Icc (m + 1) ((6 - m - (3 - 3)) / 2),
          (6 - 2 * b - m - 1).choose (3 - 4) * (b - m) := by
  have hL : ∑ c ∈ Finset.univ.filter (fun c : Composition 6 => c.length = 3),
      symmetricValleyDepthSum c.blocks = 0 := by
    rw [symmetricValleyDepthSum_compositions_length_three 6]
    decide
  rw [hL]
  decide

end MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsComplete
