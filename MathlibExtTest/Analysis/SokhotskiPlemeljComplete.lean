/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SokhotskiPlemeljComplete
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for `MathlibExt.Analysis.SokhotskiPlemeljComplete`

Positive nonzero tests exercising `sokhotskiPlemelj_and_fourier` on smooth compactly supported
Schwartz bump functions: verifying nonzero jump `(uPlus - uMinus) ψ₀ = -2πi`, nonzero one-sided
Fourier transforms `(𝓕 uPlus) φ ≠ 0` and `(𝓕 pv) φ ≠ 0` with `(𝓕 uMinus) φ = 0` for `φ` supported
in `(0, ∞)`, and exact distributional supports; plus a genuine negative boundary test dropping only
`0 < ε` by taking `ε = -1`, where `uPlusEps (-1) (𝓕 φ) = 0` while the `ε > 0` Fourier density
formula evaluates to a strictly nonzero value.
-/

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MathlibExtTest.Analysis.SokhotskiPlemeljComplete

open MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistributionWanted
open MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

/-- Positive nonzero test: on a bump `ψ₀` with `ψ₀ 0 = 1`, the Sokhotski–Plemelj jump equals
`-2πi ≠ 0`; on a nonnegative bump `φ` supported in `(0, ∞)` with `φ 1 = 1`, `(𝓕 uPlus) φ ≠ 0`,
`(𝓕 uMinus) φ = 0`, `(𝓕 pv) φ ≠ 0`, `1 ∈ dsupport (𝓕 uPlus)`, and `-1 ∉ dsupport (𝓕 uPlus)`. -/
example :
    ∃ (pv : TemperedDistribution ℝ ℂ) (ψ₀ φ : SchwartzMap ℝ ℂ),
      (uPlus - uMinus) ψ₀ = -(2 * (π : ℂ) * Complex.I) ∧
      (uPlus - uMinus) ψ₀ ≠ 0 ∧
      (𝓕 uPlus) φ ≠ 0 ∧
      (𝓕 uMinus) φ = 0 ∧
      (𝓕 pv) φ ≠ 0 ∧
      (1 : ℝ) ∈ Distribution.dsupport (fun f : SchwartzMap ℝ ℂ => (𝓕 uPlus) f) ∧
      (-1 : ℝ) ∉ Distribution.dsupport (fun f : SchwartzMap ℝ ℂ => (𝓕 uPlus) f) := by
  obtain ⟨pv, _hlim, _huP, _huM, hjump, hFuP, hFuM, hsuppP, _hsuppM, hFpv, _hreg⟩ :=
    sokhotskiPlemelj_and_fourier
  -- Smooth bump ψ₀ with ψ₀ 0 = 1
  obtain ⟨u₀, _hu₀_supp, hu₀_comp, hu₀_cd, _hu₀_range, hu₀_one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_univ.mem_nhds (mem_univ (0 : ℝ)))
  let ψ₀ : SchwartzMap ℝ ℂ :=
    (hu₀_comp.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu₀_cd)
  -- Smooth nonnegative bump φ supported in (0, ∞) with φ 1 = 1
  obtain ⟨u, hu_supp, hu_comp, hu_cd, hu_range, hu_one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)))
  let φ : SchwartzMap ℝ ℂ :=
    (hu_comp.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_cd)
  have hjump_val : (uPlus - uMinus) ψ₀ = -(2 * (π : ℂ) * Complex.I) := by
    rw [hjump]
    change -(2 * (π : ℂ) * Complex.I) * ψ₀ 0 = _
    change -(2 * (π : ℂ) * Complex.I) * Complex.ofReal (u₀ 0) = _
    rw [hu₀_one]
    simp
  have hfac_ne : -(2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint_pos : 0 < ∫ w in Ioi (0 : ℝ), u w := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => (hu_range ⟨y, rfl⟩).1)
      (hu_cd.continuous.integrable_of_hasCompactSupport hu_comp).integrableOn]
    have hopen : IsOpen (Function.support u ∩ Ioi (0 : ℝ)) :=
      (isOpen_ne_fun hu_cd.continuous continuous_const).inter isOpen_Ioi
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact hopen.measure_pos volume ⟨1, by simp [Function.mem_support, hu_one], zero_lt_one⟩
  have hint_φ : (∫ w in Ioi (0 : ℝ), φ w) = Complex.ofReal (∫ w in Ioi (0 : ℝ), u w) := by
    change (∫ w in Ioi (0 : ℝ), Complex.ofRealCLM (u w)) =
      Complex.ofRealCLM (∫ w in Ioi (0 : ℝ), u w)
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (hu_cd.continuous.integrable_of_hasCompactSupport hu_comp).integrableOn
  have hFuP_ne : (𝓕 uPlus) φ ≠ 0 := by
    rw [hFuP, hint_φ]
    exact mul_ne_zero hfac_ne (by exact_mod_cast hint_pos.ne')
  have hFuM_zero : (𝓕 uMinus) φ = 0 := by
    rw [hFuM]
    have hzero : ∫ w in Iio (0 : ℝ), φ w = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      by_contra hne
      have hw_pos : 0 < w := hu_supp (tsupport_comp_subset (g := Complex.ofRealCLM) rfl u
        (subset_tsupport φ hne))
      linarith [mem_Iio.mp hw]
    rw [hzero, mul_zero]
  have hFpv_ne : (𝓕 pv) φ ≠ 0 := by
    rw [hFpv]
    have hsign_eq : (∫ w : ℝ, (Real.sign w : ℂ) * φ w) = ∫ w in Ioi (0 : ℝ), φ w := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext w
      by_cases hw : 0 < w
      · simp [indicator_of_mem (mem_Ioi.mpr hw), Real.sign_of_pos hw]
      · have hφ0 : φ w = 0 := by
          by_contra hne
          exact hw (hu_supp (tsupport_comp_subset (g := Complex.ofRealCLM) rfl u
            (subset_tsupport φ hne)))
        simp [indicator_of_notMem (show w ∉ Ioi (0 : ℝ) from hw), hφ0]
    rw [hsign_eq, hint_φ]
    have hfac2 : -((π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
    exact mul_ne_zero hfac2 (by exact_mod_cast hint_pos.ne')
  refine ⟨pv, ψ₀, φ, hjump_val, hjump_val ▸ hfac_ne, hFuP_ne, hFuM_zero, hFpv_ne, ?_, ?_⟩
  · rw [hsuppP]; exact mem_Ici.mpr zero_le_one
  · rw [hsuppP]; simp

/-- Genuine negative boundary test: dropping ONLY `0 < ε` by setting `ε = -1` violates the
regularized Fourier formula for `uPlusEps`: for a nonnegative bump `φ` supported in `(0, ∞)` with
`φ 1 = 1`, `uPlusEps (-1) (𝓕 φ) = uMinusEps 1 (𝓕 φ) = 0`, whereas the `ε > 0` formula
`-2πi ∫_{Ioi 0} exp(-2π(-1)w) φ(w) dw` is strictly nonzero. -/
example :
    ∃ φ : SchwartzMap ℝ ℂ,
      uPlusEps (-1) (𝓕 φ) ≠
        -(2 * (π : ℂ) * Complex.I) *
          (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * (-1 : ℝ) * w) : ℂ) * φ w) := by
  obtain ⟨_pv, _hlim, _huP, _huM, _hjump, _hFuP, _hFuM, _hsuppP, _hsuppM, _hFpv, hreg⟩ :=
    sokhotskiPlemelj_and_fourier
  obtain ⟨_uP1, uM1, _huP1, huM1, _hFuP1, hFuM1⟩ := hreg 1 zero_lt_one
  obtain ⟨u, hu_supp, hu_comp, hu_cd, hu_range, hu_one⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (zero_lt_one : (0 : ℝ) < 1)))
  let φ : SchwartzMap ℝ ℂ :=
    (hu_comp.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_cd)
  refine ⟨φ, ?_⟩
  -- At ε = -1, uPlusEps (-1) (𝓕 φ) = uMinusEps 1 (𝓕 φ) = 0 since tsupport φ ⊆ Ioi 0
  have hlhs : uPlusEps (-1) (𝓕 φ) = 0 := by
    have heq : uPlusEps (-1) (𝓕 φ) = uMinusEps 1 (𝓕 φ) := by
      unfold uPlusEps uMinusEps
      congr 1; ext x; push_cast; ring_nf
    rw [heq, ← huM1 (𝓕 φ)]
    change (𝓕 uM1) φ = 0
    rw [hFuM1 φ]
    have hzero : ∫ w in Iio (0 : ℝ), (Real.exp (2 * π * 1 * w) : ℂ) * φ w = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      have hφ0 : φ w = 0 := by
        by_contra hne
        have hw_pos : 0 < w := hu_supp (tsupport_comp_subset (g := Complex.ofRealCLM) rfl u
          (subset_tsupport φ hne))
        linarith [mem_Iio.mp hw]
      simp [hφ0]
    rw [hzero, mul_zero]
  rw [hlhs]
  -- Meanwhile the ε > 0 formula evaluates to a strictly nonzero integral on (0, ∞)
  have hfac_ne : -(2 * (π : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  refine Ne.symm (mul_ne_zero hfac_ne ?_)
  have hf_cont : Continuous (fun w : ℝ => Real.exp (-2 * π * (-1 : ℝ) * w) * u w) :=
    (by fun_prop : Continuous fun w : ℝ => Real.exp (-2 * π * (-1 : ℝ) * w)).mul hu_cd.continuous
  have hf_comp : HasCompactSupport (fun w : ℝ => Real.exp (-2 * π * (-1 : ℝ) * w) * u w) :=
    hu_comp.mul_left
  have hint_real : (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * (-1 : ℝ) * w) : ℂ) * φ w) =
      Complex.ofReal (∫ w in Ioi (0 : ℝ), Real.exp (-2 * π * (-1 : ℝ) * w) * u w) := by
    have hpt : (fun w : ℝ => (Real.exp (-2 * π * (-1 : ℝ) * w) : ℂ) * φ w) =
        fun w : ℝ => Complex.ofRealCLM (Real.exp (-2 * π * (-1 : ℝ) * w) * u w) := by
      ext w
      change (Real.exp (-2 * π * (-1 : ℝ) * w) : ℂ) * Complex.ofReal (u w) =
        Complex.ofReal (Real.exp (-2 * π * (-1 : ℝ) * w) * u w)
      exact (Complex.ofReal_mul _ _).symm
    rw [hpt]
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM
      (hf_cont.integrable_of_hasCompactSupport hf_comp).integrableOn
  rw [hint_real]
  have hpos : 0 < ∫ w in Ioi (0 : ℝ), Real.exp (-2 * π * (-1 : ℝ) * w) * u w := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun w => mul_nonneg (Real.exp_nonneg _) (hu_range ⟨w, rfl⟩).1)
      (hf_cont.integrable_of_hasCompactSupport hf_comp).integrableOn]
    have hopen : IsOpen (Function.support
        (fun w : ℝ => Real.exp (-2 * π * (-1 : ℝ) * w) * u w) ∩ Ioi (0 : ℝ)) :=
      (isOpen_ne_fun hf_cont continuous_const).inter isOpen_Ioi
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact hopen.measure_pos volume
      ⟨1, by simp [Function.mem_support, hu_one, (Real.exp_pos _).ne'], zero_lt_one⟩
  exact_mod_cast hpos.ne'

end MathlibExtTest.Analysis.SokhotskiPlemeljComplete
