/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import MathlibExt.Analysis.BrennanIntegrabilityBertilssonHistoricalRangeHolds

/-!
# Tests for the range of universal integrability

These tests use
`MathlibExt.Analysis.BrennanIntegrabilityWanted.bertilssonHistoricalRange_holds` to derive universal
integrability at exponents below and above `2`, up to and including `1711 / 500`, and a lower bound
for `MathlibExt.Analysis.BrennanIntegrabilityWanted.B_Bre`. They apply it to the Cayley map of the
upper half-plane onto the unit disk, an unbounded domain on which the derivative is not constant.
-/

namespace MathlibExtTest.Analysis.BrennanIntegrabilityBertilssonHistoricalRangeHolds

open MathlibExt.Analysis.BrennanIntegrabilityWanted
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

/-- Every exponent `p` with `4 / 3 < p ≤ 1711 / 500` is universally integrable. -/
theorem universalIntegrability_of_le {p : ℝ} (hp : 4 / 3 < p) (hp' : p ≤ 1711 / 500) :
    UniversalIntegrability p := by
  obtain ⟨p0, hp0, h⟩ := bertilssonHistoricalRange_holds
  exact h p hp (hp'.trans_lt hp0)

/-- An exponent close to the lower end `4 / 3`. -/
example : UniversalIntegrability (27 / 20) :=
  universalIntegrability_of_le (by norm_num) (by norm_num)

/-- An exponent above `3`. -/
example : UniversalIntegrability (17 / 5) :=
  universalIntegrability_of_le (by norm_num) (by norm_num)

/-- Brennan's exponent exceeds `17 / 5`. -/
example : ((17 / 5 : ℝ) : EReal) < B_Bre :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num : (17 / 5 : ℝ) < 1711 / 500))
    (le_sSup ⟨1711 / 500, universalIntegrability_of_le (by norm_num) le_rfl, rfl⟩)

/-- The upper half-plane. -/
def halfPlane : Set ℂ := {z | 0 < z.im}

/-- The Cayley map. -/
noncomputable def cayley (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

theorem add_I_ne_zero {z : ℂ} (hz : z ∈ halfPlane) : z + Complex.I ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 : 0 < z.im := hz
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h1
  linarith

theorem hasDerivAt_cayley {z : ℂ} (hz : z ∈ halfPlane) :
    HasDerivAt cayley (2 * Complex.I / (z + Complex.I) ^ 2) z := by
  have h := ((hasDerivAt_id z).sub_const Complex.I).div ((hasDerivAt_id z).add_const Complex.I)
    (add_I_ne_zero hz)
  refine h.congr_deriv ?_
  simp only [id]
  congr 1
  ring

theorem admissibleDomain_halfPlane : AdmissibleDomain halfPlane := by
  have hreal : ∀ x : ℝ, (((x : ℂ) : OnePoint ℂ)) ∈ extendedBoundary halfPlane := by
    intro x
    have h := OnePoint.isOpenEmbedding_coe (X := ℂ)
    have h1 := h.isOpenMap.preimage_frontier_eq_frontier_preimage h.continuous
      ((fun z : ℂ => (z : OnePoint ℂ)) '' halfPlane)
    rw [preimage_image_eq _ h.injective] at h1
    have h2 : (x : ℂ) ∈ frontier halfPlane := by
      rw [halfPlane, Complex.frontier_setOfPred_lt_im]
      simp
    rw [← h1] at h2
    exact h2
  refine ⟨isOpen_lt continuous_const Complex.continuous_im, ?_, _, hreal 0, _, hreal 1, ?_⟩
  · have : ContractibleSpace halfPlane :=
      (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
    exact inferInstanceAs (SimplyConnectedSpace halfPlane)
  · simp

/-- The Cayley map is a conformal map of the upper half-plane onto the unit disk. -/
theorem isConformalEquivToUnitDisk_cayley : IsConformalEquivToUnitDisk halfPlane cayley := by
  refine ⟨admissibleDomain_halfPlane, ⟨?_, ?_, ?_⟩, fun z hz => ?_⟩
  · intro z hz
    have h1 := add_I_ne_zero hz
    have h2 : 0 < z.im := hz
    rw [mem_ball_zero_iff, cayley, norm_div, div_lt_one (norm_pos_iff.2 h1)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    nlinarith
  · intro z hz w hw h
    have h1 := add_I_ne_zero hz
    have h2 := add_I_ne_zero hw
    simp only [cayley] at h
    rw [div_eq_div_iff h1 h2] at h
    have h3 : 2 * Complex.I * (z - w) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by simp))
  · intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have h1 : 1 - w ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at hw1
      exact lt_irrefl _ hw1
    refine ⟨Complex.I * (1 + w) / (1 - w), ?_, ?_⟩
    · have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h1
      have h3 : (Complex.I * (1 + w) / (1 - w)).im = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
        rw [Complex.div_im, Complex.sq_norm, Complex.normSq_apply w]
        simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
        field_simp
        ring
      change 0 < (Complex.I * (1 + w) / (1 - w)).im
      rw [h3]
      exact div_pos (by nlinarith [norm_nonneg w]) h2
    · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      simp only [cayley]
      have h4 : Complex.I * (1 + w) / (1 - w) + Complex.I = 2 * Complex.I / (1 - w) := by
        field_simp
        ring
      have h5 : Complex.I * (1 + w) / (1 - w) - Complex.I = 2 * Complex.I * w / (1 - w) := by
        field_simp
        ring
      rw [h4, h5]
      field_simp
  · have h1 := hasDerivAt_cayley hz
    refine ⟨h1.differentiableAt, ?_⟩
    rw [h1.deriv]
    exact div_ne_zero (by simp) (pow_ne_zero 2 (add_I_ne_zero hz))

/-- The bound for the Cayley map, written out: the exponent is `1711 / 500`. -/
example : ∫⁻ z in halfPlane,
    ENNReal.ofReal (‖2 * Complex.I / (z + Complex.I) ^ 2‖ ^ (1711 / 500 : ℝ)) < ∞ := by
  have h := universalIntegrability_of_le (p := 1711 / 500) (by norm_num) le_rfl halfPlane cayley
    isConformalEquivToUnitDisk_cayley
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine setLIntegral_congr_fun admissibleDomain_halfPlane.1.measurableSet fun z hz => ?_
  rw [(hasDerivAt_cayley hz).deriv]
  rfl

end MathlibExtTest.Analysis.BrennanIntegrabilityBertilssonHistoricalRangeHolds
