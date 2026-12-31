/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Gcd of a geometric sum and its ratio minus one

`MathlibExt.gcd_geom_sum_sub_one` treats integer ratios, including zero and negative ratios.
-/

open Finset

namespace MathlibExt

/-- **Gcd of a geometric sum and the ratio minus one.** For an integer `q` and a positive
integer `n`, let `s` be the sum of the first `n` powers of `q`, starting at exponent zero.
Then `gcd(s, q - 1) = gcd(n, q - 1)`. At `q = 1` both `s` and the gcd equal `n`; otherwise
`s = (q ^ n - 1) / (q - 1)`. If `q - 1` divides `n - 1`, then `s` and `q - 1` are coprime,
in particular when `q ≥ 1` and `n = q`. The positivity hypothesis specifies a nonempty sum;
the calculation does not need it. -/
public theorem gcd_geom_sum_sub_one (q : ℤ) (n : ℕ) (_hn : 1 ≤ n) :
    let s := ∑ j ∈ range n, q ^ j
    Int.gcd s (q - 1) = Int.gcd n (q - 1) ∧
      (q = 1 → s = n ∧ Int.gcd s (q - 1) = n) ∧
      (q - 1 ∣ (n : ℤ) - 1 → IsCoprime s (q - 1)) ∧
      (1 ≤ q → (n : ℤ) = q → IsCoprime s (q - 1)) ∧
      (q ≠ 1 → s = (q ^ n - 1) / (q - 1)) := by
  intro s
  have hsum : s = n + (∑ i ∈ range n, ∑ j ∈ range i, q ^ j) * (q - 1) := by
    rw [sum_mul]
    simp_rw [geom_sum_mul]
    simp [s, sum_sub_distrib]
  have hg : Int.gcd s (q - 1) = Int.gcd n (q - 1) := by
    rw [hsum, Int.gcd_add_mul_right_left]
  have hcop (h : q - 1 ∣ (n : ℤ) - 1) : IsCoprime s (q - 1) := by
    rw [Int.isCoprime_iff_gcd_eq_one, hg, ← Int.gcd_sub_right_left_of_dvd (n : ℤ) h,
      sub_sub_cancel, Int.gcd_one_left]
  refine ⟨hg, ?_, hcop, fun _ h ↦ hcop (by rw [h]), ?_⟩
  · rintro rfl
    simp [s]
  · exact fun h ↦ Int.eq_ediv_of_mul_eq_left (sub_ne_zero.mpr h) (geom_sum_mul q n)

end MathlibExt
