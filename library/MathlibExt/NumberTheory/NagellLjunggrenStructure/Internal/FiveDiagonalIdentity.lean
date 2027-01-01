/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

open scoped ComplexConjugate
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private def leading (z C : ℂ) : ℂ :=
  let d := z ^ 4 - z
  let e := z ^ 3 - z ^ 2
  ((1 + C) * (3 * d + e) - (d + 2 * e)) *
    ((1 + C ^ 2) * C ^ 2 * (3 * e - d) - C ^ 4 * (e - 2 * d))

private theorem leading_one {z : ℂ} (h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    leading z z = 25 * z ^ 2 := by
  unfold leading
  linear_combination (3*z^9 + 6*z^8 - 14*z^7 - 4*z^6 + 6*z^5 - 2*z^4 + 25*z^3 - 25*z^2) * h

private theorem leading_two {z : ℂ} (h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    leading z (z ^ 2) = -25 := by
  unfold leading
  linear_combination (3*z^14 + 4*z^13 - 10*z^12 - 4*z^11 - 6*z^10 + 31*z^9 - 20*z^8 +
    9*z^7 - 27*z^6 + 25*z^5 - 25*z + 25) * h

private theorem leading_three {z : ℂ} (h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    leading z (z ^ 3) = -25 := by
  unfold leading
  linear_combination (3*z^19 + 4*z^18 - 12*z^17 - 3*z^16 + 6*z^15 + 7*z^14 + 2*z^13 -
    9*z^12 - 8*z^11 + 8*z^10 + 9*z^9 - 2*z^8 - 25*z^6 + 25*z^5 - 25*z + 25) * h

private theorem leading_four {z : ℂ} (h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    leading z (z ^ 4) = 25 * z ^ 3 := by
  unfold leading
  linear_combination (3*z^24 + 4*z^23 - 12*z^22 - 5*z^21 + 7*z^20 + 16*z^19 - 8*z^18 -
    10*z^17 - 13*z^16 + 26*z^15 + 2*z^14 - 5*z^13 - 17*z^12 + 9*z^11 - 2*z^10 +
    25*z^9 - 25*z^8 + 25*z^4 - 25*z^3) * h

public theorem five_leading_norm {z C : ℂ} (hz : IsPrimitiveRoot z 5) (hc : C ^ 5 = 1)
    (hn : C ≠ 1) :
    let d := conj z - z
    let e := conj (z ^ 2) - z ^ 2
    ‖(1 + C) * (3 * d + e) - (d + 2 * e)‖ *
      ‖(1 + C ^ 2) * C ^ 2 * (3 * e - d) - C ^ 4 * (e - 2 * d)‖ = 25 := by
  have hu : ‖z‖ = 1 := hz.norm'_eq_one (by decide)
  have hconj : conj z = z ^ 4 := by
    apply mul_left_cancel₀ (hz.ne_zero (by decide))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one,
      ← pow_succ', hz.pow_eq_one]
  have h2 : conj (z ^ 2) = z ^ 3 := by
    rw [map_pow, hconj, ← pow_mul, show 4 * 2 = 5 + 3 by decide, pow_add, hz.pow_eq_one, one_mul]
  have h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      add_assoc, add_left_comm, add_comm] using hz.geom_sum_eq_zero (by decide : 1 < 5)
  dsimp only
  rw [h2, hconj, ← norm_mul]
  change ‖leading z C‖ = 25
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hc
  interval_cases i
  · exact (hn (pow_zero _)).elim
  · rw [pow_one, leading_one h, norm_mul, norm_pow, hu]; norm_num
  · rw [leading_two h, norm_neg]; norm_num
  · rw [leading_three h, norm_neg]; norm_num
  · rw [leading_four h, norm_mul, norm_pow, hu]; norm_num

end MetaMathlibExt.NagellLjunggrenStructure.Internal
