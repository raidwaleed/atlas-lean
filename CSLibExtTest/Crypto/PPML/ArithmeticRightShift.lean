/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.ArithmeticRightShift

/-!
# Tests for `CSLibExt.Crypto.PPML.ArithmeticRightShift`

Covers `rdiv_pow_two_add_rdiv_pow_two_add_correction` with concrete positive nonzero wrap-around
and carry instances and a genuine negative boundary test dropping only `s < ℓ`.
-/

namespace CSLibExtTest.Crypto.PPML.ArithmeticRightShift

open Cslib.Crypto.PPML.ShareDivision

/-- Positive nonzero test with both a negative wrap-around (`corr = -1`) and a low-part carry
(`1`) in `ZMod (2 ^ 4)` shifted by $s = 2$: $a_0 = 7$, $a_1 = 7$, $a = 14$ (signed $-2$),
where `rdiv 7 4 = 1`, `rdiv 14 4 = -1`, `corr 14 7 7 = -1`, carry $= 1$, and
$1 + 1 + (-1 \cdot 4 + 1) = -1 \pmod{16}$. -/
example :
    rdiv (7 : ZMod (2 ^ 4)) ((2 : ℤ) ^ 2) + rdiv (7 : ZMod (2 ^ 4)) ((2 : ℤ) ^ 2) +
        ((corr (14 : ZMod (2 ^ 4)) 7 7 * (2 : ℤ) ^ (4 - 2) +
          (if 2 ^ 2 ≤ (7 : ZMod (2 ^ 4)).val % 2 ^ 2 + (7 : ZMod (2 ^ 4)).val % 2 ^ 2
            then 1 else 0) : ℤ) : ZMod (2 ^ 4)) =
      rdiv (14 : ZMod (2 ^ 4)) ((2 : ℤ) ^ 2) :=
  rdiv_pow_two_add_rdiv_pow_two_add_correction 4 2 (by omega) (by omega) 14 7 7 (by decide)

/-- Positive nonzero test with positive wrap-around (`corr = 1`) in `ZMod (2 ^ 4)` shifted by
$s = 1$: $a_0 = 11$, $a_1 = 9$, $a = 4$, with both shares negative and low-part carry $1$. -/
example :
    rdiv (11 : ZMod (2 ^ 4)) ((2 : ℤ) ^ 1) + rdiv (9 : ZMod (2 ^ 4)) ((2 : ℤ) ^ 1) +
        ((corr (4 : ZMod (2 ^ 4)) 11 9 * (2 : ℤ) ^ (4 - 1) +
          (if 2 ^ 1 ≤ (11 : ZMod (2 ^ 4)).val % 2 ^ 1 + (9 : ZMod (2 ^ 4)).val % 2 ^ 1
            then 1 else 0) : ℤ) : ZMod (2 ^ 4)) =
      rdiv (4 : ZMod (2 ^ 4)) ((2 : ℤ) ^ 1) :=
  rdiv_pow_two_add_rdiv_pow_two_add_correction 4 1 (by omega) (by omega) 4 11 9 (by decide)

/-- Genuine negative boundary test: dropping only `hsℓ : s < ℓ` at $\ell = 2$, $s = 3$
with $a_0 = 2$, $a_1 = 2$, $a = 0$ in `ZMod (2 ^ 2)` breaks the identity ($3 \ne 0 \pmod 4$). -/
example :
    (0 < 3) ∧
    ((2 : ZMod (2 ^ 2)) + (2 : ZMod (2 ^ 2)) = (0 : ZMod (2 ^ 2))) ∧
    rdiv (2 : ZMod (2 ^ 2)) ((2 : ℤ) ^ 3) + rdiv (2 : ZMod (2 ^ 2)) ((2 : ℤ) ^ 3) +
        ((corr (0 : ZMod (2 ^ 2)) 2 2 * (2 : ℤ) ^ (2 - 3) +
          (if 2 ^ 3 ≤ (2 : ZMod (2 ^ 2)).val % 2 ^ 3 + (2 : ZMod (2 ^ 2)).val % 2 ^ 3
            then 1 else 0) : ℤ) : ZMod (2 ^ 2)) ≠
      rdiv (0 : ZMod (2 ^ 2)) ((2 : ℤ) ^ 3) := by
  decide

end CSLibExtTest.Crypto.PPML.ArithmeticRightShift
