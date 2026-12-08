/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.VanDerWaerdenSymmetricFunctionsComplete

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.VanDerWaerdenSymmetricFunctionsComplete

/-- Positive test for `isVanishingFamily_sumAddMulProd_neg_one_prime_pow` at `p = 2, k = 1`
(`ZMod 2`), `m = 2`. -/
example :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < 2,
      sumAddMulProdFamily (-1 : ZMod (2 ^ 1)) l
        (fun i => (if (s + j * l + i) % 2 = 0 then (1 : ZMod (2 ^ 1)) else 0)) = 0 :=
  isVanishingFamily_sumAddMulProd_neg_one_prime_pow Nat.prime_two (by decide) 2 (by decide)
    (fun t => if t % 2 = 0 then 1 else 0)

/-- Positive test for `isVanishingFamily_sumAddMulProd_neg_one_prime_pow` at `p = 3, k = 2`
(`ZMod 9`), `m = 3`. -/
example :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < 3,
      sumAddMulProdFamily (-1 : ZMod (3 ^ 2)) l (fun i => ((s + j * l + i : ℕ) : ZMod (3 ^ 2))) =
        0 :=
  isVanishingFamily_sumAddMulProd_neg_one_prime_pow Nat.prime_three (by decide) 3 (by decide)
    (fun t => (t : ZMod (3 ^ 2)))

/-- Negative boundary test: dropping the prime-power hypothesis causes `IsVanishingFamily` to
fail for `sumAddMulProdFamily (-1 : ZMod n)`. At `n = 6` (the smallest composite with two
distinct prime factors), `F_{-1}` is not `2`-vanishing, hence not vanishing. -/
example : ¬ IsVanishingFamily (sumAddMulProdFamily (-1 : ZMod 6)) := by
  intro h
  exact (not_isMVanishingFamily_sumAddMulProd_six (m := 2) (by decide)).1 (h 2 (by decide))

end MathlibExtTest.Combinatorics.Additive.VanDerWaerdenSymmetricFunctionsComplete
