/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-! # A reflected pair on the unit circle -/

open scoped ComplexConjugate

namespace MathlibExt

/-- **Real part of a reflected pair.** For a nonzero complex number `a` in the open unit
disk and a complex number `z` on the unit circle, the contributions `z / (z - a)` and
`z / (z - 1 / conj a)` from `a` and its reflection sum to a number with real part one. -/
public theorem re_reflected_pair_on_unit_circle (a z : ℂ) (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1)
    (hz : ‖z‖ = 1) : (z / (z - a) + z / (z - 1 / conj a)).re = 1 := by
  have hca : conj a ≠ 0 := norm_pos_iff.mp (by rwa [Complex.norm_conj])
  have h₁ : conj z - conj a ≠ 0 := by
    refine sub_ne_zero.mpr (ne_of_apply_ne (‖·‖) ?_)
    rw [Complex.norm_conj, Complex.norm_conj, hz]
    exact ha'.ne'
  have h₂ : z - 1 / conj a ≠ 0 := by
    refine sub_ne_zero.mpr (ne_of_apply_ne (‖·‖) ?_)
    rw [hz, norm_div, norm_one, Complex.norm_conj]
    exact (one_lt_one_div ha ha').ne
  have hunit : z * conj z = 1 := by simp [Complex.mul_conj', hz]
  have hpair : z / (z - 1 / conj a) = 1 - conj (z / (z - a)) := by
    rw [map_div₀, map_sub, one_sub_div h₁, div_eq_div_iff h₂ h₁, mul_sub, hunit,
      sub_right_comm (conj z), sub_self, zero_sub, neg_mul, mul_sub, mul_one_div_cancel hca,
      neg_sub, mul_comm]
  rw [hpair, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.conj_re,
    add_comm, sub_add_cancel]

end MathlibExt
