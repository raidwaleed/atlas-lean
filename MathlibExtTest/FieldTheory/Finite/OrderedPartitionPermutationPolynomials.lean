/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.OrderedPartitionPermutationPolynomials

/-!
# Tests for `prime_dvd_sum_compositions_mul_prod_pow`

Positive nonzero test checks `prime_dvd_sum_compositions_mul_prod_pow` at $p = 5$, $a = 3$,
$k = 21$, $s = 1$, $t = 1$, where the sum equals $180 > 0$ and is divisible by $5$. The negative
boundary test drops only $s \le p - 2$ at $p = 3$, $a = 1$, $k = 1$, $s = 2$, $t = 1$, where all
other hypotheses hold yet the sum is $1$ and $3 \nmid 1$.
-/

set_option autoImplicit false

namespace MetaMathlibExt.OrderedPartitionPermutationPolynomialsTest

/-- Positive nonzero test: at $p = 5, a = 3, k = 21, s = 1, t = 1$, the theorem yields
$5 \mid \text{sum}$, and the sum is concretely $180 \ne 0$. -/
example :
    (∑ j ∈ Finset.Icc 1 (3 * 21 * 1 / (5 - 1)),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin 1 => (Finset.Icc 1 21).image (3 * ·)).filter
          (fun ω => ∑ i, ω i = j * (5 - 1)),
        (∏ i, ω i) ^ 1) = 180 ∧
    5 ∣ ∑ j ∈ Finset.Icc 1 (3 * 21 * 1 / (5 - 1)),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin 1 => (Finset.Icc 1 21).image (3 * ·)).filter
          (fun ω => ∑ i, ω i = j * (5 - 1)),
        (∏ i, ω i) ^ 1 := by
  refine ⟨by decide, ?_⟩
  exact prime_dvd_sum_compositions_mul_prod_pow (p := 5) (by decide) (by decide)
    (a := 3) (k := 21) (s := 1) (t := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Negative boundary test dropping only `hsp : s ≤ p - 2`: at
$p = 3, a = 1, k = 1, s = 2, t = 1$, every other hypothesis holds, yet the sum equals $1$ and
$3 \nmid 1$. -/
example :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 0 < 1 ∧ Nat.Coprime 1 (3 - 1) ∧ 0 < 1 ∧ 0 < 2 ∧ 0 < 1 ∧
    1 ≡ 1 [MOD 3 * (3 - 1)] ∧ ((3 - 1) ∣ 1 → 3 ^ 2 ∣ 1 - 1) ∧ ¬ (2 ≤ 3 - 2) ∧
    ¬ (3 ∣ ∑ j ∈ Finset.Icc 1 (1 * 1 * 2 / (3 - 1)),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin 2 => (Finset.Icc 1 1).image (1 * ·)).filter
          (fun ω => ∑ i, ω i = j * (3 - 1)),
        (∏ i, ω i) ^ 1) := by
  decide

end MetaMathlibExt.OrderedPartitionPermutationPolynomialsTest
