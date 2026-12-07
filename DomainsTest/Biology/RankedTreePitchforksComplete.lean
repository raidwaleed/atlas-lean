/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.RankedTreePitchforksComplete

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
open WantedExt.Biology.RankedTreePitchforksWanted

namespace DomainsTest.Biology.RankedTreePitchforksComplete

/-! ### Positive tests for `jointPolynomial_succ` -/

example :
    jointPolynomial 2 = MvPolynomial.X false * MvPolynomial.X true := by
  have h := jointPolynomial_succ 1 (by omega)
  dsimp only at h
  rw [h, jointPolynomial_one]
  have hp1 : MvPolynomial.pderiv true (MvPolynomial.X false : MvPolynomial Bool ℚ) = 0 := by
    simp [MvPolynomial.pderiv_X]
  have hp2 : MvPolynomial.pderiv false (MvPolynomial.X false : MvPolynomial Bool ℚ) = 1 := by
    simp [MvPolynomial.pderiv_X]
  rw [hp1, hp2]
  simp only [mul_zero, zero_add, mul_one, nsmul_eq_mul]
  ring

example :
    jointPolynomial 3 =
      MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.X false ^ 2 := by
  have h2 : jointPolynomial 2 = MvPolynomial.X false * MvPolynomial.X true := by
    have h := jointPolynomial_succ 1 (by omega)
    dsimp only at h
    rw [h, jointPolynomial_one]
    have hp1 : MvPolynomial.pderiv true (MvPolynomial.X false : MvPolynomial Bool ℚ) = 0 := by
      simp [MvPolynomial.pderiv_X]
    have hp2 : MvPolynomial.pderiv false (MvPolynomial.X false : MvPolynomial Bool ℚ) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [hp1, hp2]
    simp only [mul_zero, zero_add, mul_one, nsmul_eq_mul]
    ring
  have h3 := jointPolynomial_succ 2 (by omega)
  dsimp only at h3
  rw [h3, h2]
  have hpv : MvPolynomial.pderiv true
      (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool ℚ) =
      MvPolynomial.X false := by
    simp [MvPolynomial.pderiv_X]
  have hpx : MvPolynomial.pderiv false
      (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool ℚ) =
      MvPolynomial.X true := by
    simp [MvPolynomial.pderiv_X]
  rw [hpv, hpx]
  simp only [nsmul_eq_mul]
  ring

/-! ### Positive tests for `randomJoining_joint_eq_coeff` -/

example :
    ((randomJoining 2) {h : RankedHistory 2 | h.cherries = 1 ∧ h.pitchforks = 0}).toReal = 1 := by
  have h := randomJoining_joint_eq_coeff 1 1 0 (by omega)
  rw [h, jointPolynomial_one]
  have hc : (MvPolynomial.X false : MvPolynomial Bool ℚ).coeff (markDegrees 1 0) = 1 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
    have : Finsupp.single false 1 = markDegrees 1 0 := by simp [markDegrees]
    rw [ite_eq_left this]
  rw [hc]
  norm_num

example :
    ((randomJoining 3) {h : RankedHistory 3 | h.cherries = 1 ∧ h.pitchforks = 1}).toReal = 1 := by
  have h2 : jointPolynomial 2 = MvPolynomial.X false * MvPolynomial.X true := by
    have h := jointPolynomial_succ 1 (by omega)
    dsimp only at h
    rw [h, jointPolynomial_one]
    have hp1 : MvPolynomial.pderiv true (MvPolynomial.X false : MvPolynomial Bool ℚ) = 0 := by
      simp [MvPolynomial.pderiv_X]
    have hp2 : MvPolynomial.pderiv false (MvPolynomial.X false : MvPolynomial Bool ℚ) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [hp1, hp2]
    simp only [mul_zero, zero_add, mul_one, nsmul_eq_mul]
    ring
  have h := randomJoining_joint_eq_coeff 2 1 1 (by omega)
  rw [h, h2]
  have hmul : (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool ℚ) =
      MvPolynomial.monomial (markDegrees 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]; rfl
  rw [hmul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  norm_num

/-! ### Negative boundary test: omitting the `2^(m - k)` weighting factor fails at `m = 2` -/

example :
    ((randomJoining 3) {h : RankedHistory 3 | h.cherries = 1 ∧ h.pitchforks = 1}).toReal ≠
      (((jointPolynomial 2).coeff (markDegrees 1 1) : ℚ) : ℝ) / (2 : ℕ).factorial := by
  have h2 : jointPolynomial 2 = MvPolynomial.X false * MvPolynomial.X true := by
    have h := jointPolynomial_succ 1 (by omega)
    dsimp only at h
    rw [h, jointPolynomial_one]
    have hp1 : MvPolynomial.pderiv true (MvPolynomial.X false : MvPolynomial Bool ℚ) = 0 := by
      simp [MvPolynomial.pderiv_X]
    have hp2 : MvPolynomial.pderiv false (MvPolynomial.X false : MvPolynomial Bool ℚ) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [hp1, hp2]
    simp only [mul_zero, zero_add, mul_one, nsmul_eq_mul]
    ring
  have h := randomJoining_joint_eq_coeff 2 1 1 (by omega)
  rw [h, h2]
  have hmul : (MvPolynomial.X false * MvPolynomial.X true : MvPolynomial Bool ℚ) =
      MvPolynomial.monomial (markDegrees 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]; rfl
  rw [hmul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  norm_num

end DomainsTest.Biology.RankedTreePitchforksComplete
