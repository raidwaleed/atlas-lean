/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectPrimeReciprocalSumEulerianFormExponentEqOneOrMulPowFiveLt

/-! # Consequences of the refined Euler prime bound -/

open MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction
namespace OddPerfectPrimeReciprocalSumEulerianFormExponentEqOneOrMulPowFiveLt

example {n q m : ℕ} (h : EulerianForm n q 5 m) : 4601025 * q ^ 5 < 2 * m ^ 2 :=
  (eulerianForm_exponent_eq_one_or_mul_pow_five_lt n q 5 m h).resolve_left (by decide)

example {n q e m : ℕ} (h : EulerianForm n q e m) (hm : m ^ 2 ≤ 2300512 * q ^ 5) :
    e = 1 := by
  apply (eulerianForm_exponent_eq_one_or_mul_pow_five_lt n q e m h).resolve_right
  change ¬ 4601025 * q ^ 5 < 2 * m ^ 2
  omega

end OddPerfectPrimeReciprocalSumEulerianFormExponentEqOneOrMulPowFiveLt
end MathlibExtTest.NumberTheory.ArithmeticFunction
