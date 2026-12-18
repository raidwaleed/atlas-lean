/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.Binary32MulNormal

/-!
# Tests for `Float32.Model.toRat?_mul`
-/

namespace Float32.Model.Test

open Cslib.Algorithms.Lean.FloatingPoint (fl)
open Float32.Model (mul ofBits toRat?_eq toRat?_mul)

/-- Positive normal-range multiplication test: multiplying $3/2$ and $-5/4$ gives $-15/8$,
which lies in $[2^{-126}, (2^{24}-1)2^{104}]$ and equals `fl 24 (-15/8)`. -/
theorem mul_normal_three_halves_neg_five_fourths :
    (mul (ofBits 0x3fc00000) (ofBits 0xbfa00000)).toRat? =
      some (fl 24 ((3 / 2 : ℚ) * (-5 / 4))) := by
  have ha : (ofBits 0x3fc00000).toRat? = some (3 / 2 : ℚ) := by
    rw [toRat?_eq]
    decide +kernel
  have hb : (ofBits 0xbfa00000).toRat? = some (-5 / 4 : ℚ) := by
    rw [toRat?_eq]
    decide +kernel
  exact toRat?_mul _ _ (3 / 2) (-5 / 4) ha hb (by norm_num) (by norm_num)

/-- Positive test with a subnormal factor: multiplying the smallest positive subnormal
$2^{-149}$ by $2^{23}$ yields $2^{-126}$, the lower boundary of the normal range. -/
theorem mul_subnormal_hits_normal_lower_bound :
    (mul (ofBits 0x00000001) (ofBits 0x4b000000)).toRat? =
      some (fl 24 ((2 : ℚ) ^ (-149 : ℤ) * (2 : ℚ) ^ (23 : ℤ))) := by
  have ha : (ofBits 0x00000001).toRat? = some ((2 : ℚ) ^ (-149 : ℤ)) := by
    rw [toRat?_eq]
    decide +kernel
  have hb : (ofBits 0x4b000000).toRat? = some ((2 : ℚ) ^ (23 : ℤ)) := by
    rw [toRat?_eq]
    decide +kernel
  exact toRat?_mul _ _ ((2 : ℚ) ^ (-149 : ℤ)) ((2 : ℚ) ^ (23 : ℤ))
    ha hb (by norm_num) (by norm_num)

/-- Negative boundary test when the upper bound `hhi` is dropped: multiplying $2^{64}$ by $2^{64}$
satisfies `ha`, `hb`, and `hlo`, but overflows binary32 to infinity (`toRat? = none`), so the
equality `(mul a a).toRat? = some (fl 24 (x * x))` fails. -/
theorem mul_overflow_fails_without_upper_bound :
    let a := ofBits 0x5f800000
    let x : ℚ := (2 : ℚ) ^ (64 : ℤ)
    a.toRat? = some x ∧ (2 : ℚ) ^ (-126 : ℤ) ≤ |x * x| ∧
      (mul a a).toRat? ≠ some (fl 24 (x * x)) := by
  intro a x
  have ha : a.toRat? = some x := by
    rw [toRat?_eq]
    decide +kernel
  refine ⟨ha, by norm_num [x], ?_⟩
  have hmul : (mul a a).toRat? = none := by
    rw [toRat?_eq]
    decide +kernel
  rw [hmul]
  simp

end Float32.Model.Test
