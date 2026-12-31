/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.Periodic
public import MathlibExt.NumberTheory.ModularForms.RankinStripIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier series with polynomially bounded coefficients

A Fourier series `∑ cₙ qⁿ` with polynomially bounded coefficients is a holomorphic function of
moderate growth on the upper half-plane, and its Fourier coefficients are the numbers `cₙ`.
-/

open UpperHalfPlane ModularGroup Filter Topology
open scoped Real

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

@[expose] public section

-- Sequences which grow at most polynomially.
def PolyBdd (c : ℕ → ℂ) : Prop := ∃ C : ℝ, ∃ m : ℕ, ∀ n, ‖c n‖ ≤ C * (n + 1) ^ m

-- The Fourier series with the given coefficients: `MetaMathlibExt.qSeries` on the upper half-plane.
noncomputable def qser (c : ℕ → ℂ) (z : ℍ) : ℂ := MetaMathlibExt.qSeries c z

end

public section

private lemma qser_eq_tsum (c : ℕ → ℂ) (z : ℍ) : qser c z = ∑' n, c n * qq z ^ n := by
  refine tsum_congr fun n ↦ ?_
  rw [qq_eq, ← Complex.exp_nat_mul]
  congr 2
  ring

private lemma norm_qq_lt_one (z : ℍ) : ‖qq z‖ < 1 :=
  Function.Periodic.norm_qParam_lt_one one_pos z.im_pos

private lemma norm_qq_pos (z : ℍ) : 0 < ‖qq z‖ :=
  norm_pos_iff.mpr (Function.Periodic.qParam_ne_zero _)

private lemma pow_le_factorial_mul_choose (n m : ℕ) :
    ((n : ℝ) + 1) ^ m ≤ m.factorial * (n + m).choose m := by
  have h1 := Nat.pow_succ_le_ascFactorial (n + 1) m
  rw [← Nat.add_descFactorial_eq_ascFactorial, Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact_mod_cast h1

namespace PolyBdd

variable {c d : ℕ → ℂ}

private lemma exists_nonneg (hc : PolyBdd c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ n, ‖c n‖ ≤ C * (n + 1) ^ m := by
  obtain ⟨C, m, h⟩ := hc
  exact ⟨|C|, abs_nonneg C, m, fun n ↦ (h n).trans (by gcongr; exact le_abs_self C)⟩

private lemma summable_norm (hc : PolyBdd c) (z : ℍ) : Summable fun n ↦ ‖c n * qq z ^ n‖ := by
  obtain ⟨C, hC, m, h⟩ := hc.exists_nonneg
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_mul_geometric m (norm_qq_pos z) (norm_qq_lt_one z)).mul_left C)
  rw [norm_mul, norm_pow, ← mul_assoc]
  gcongr
  exact h n

-- A Fourier series with polynomially bounded coefficients converges.
lemma hasSum (hc : PolyBdd c) (z : ℍ) : HasSum (fun n ↦ c n * qq z ^ n) (qser c z) := by
  rw [qser_eq_tsum]; exact (hc.summable_norm z).of_norm.hasSum

-- A Fourier series has the same value at `z + 1` as at `z`.
lemma qser_T (c : ℕ → ℂ) (z : ℍ) : qser c (T • z) = qser c z := by
  have h : qq (T • z) = qq z := by
    rw [qq_eq, qq_eq, coe_T_smul, mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I,
      mul_one]
  rw [qser_eq_tsum, qser_eq_tsum, h]

-- A Fourier series with polynomially bounded coefficients is holomorphic.
lemma hol (hc : PolyBdd c) : Hol (qser c) := by
  obtain ⟨C, hC, m, h⟩ := hc.exists_nonneg
  refine Hol.of_eq (F := fun w ↦ ∑' n, c n * Complex.exp (2 * π * Complex.I * w) ^ n) ?_
    fun z ↦ by simp only [qser_eq_tsum, qq_eq]
  intro w hw
  set δ := w.im / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos hw
  set r := Real.exp (-2 * π * δ) with hr
  have hr1 : r < 1 := by
    have h0 : 0 < 2 * π * δ := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hU : IsOpen {w : ℂ | δ < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h1 : DifferentiableOn ℂ (fun w ↦ ∑' n, c n * Complex.exp (2 * π * Complex.I * w) ^ n)
      {w : ℂ | δ < w.im} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_pow_mul_geometric m (Real.exp_pos (-2 * π * δ)) hr1).mul_left C)
      (fun n ↦ by fun_prop) hU fun n u hu ↦ ?_
    rw [norm_mul, norm_pow, ← mul_assoc]
    have h2 : ‖Complex.exp (2 * π * Complex.I * u)‖ ≤ r := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have h3 : (2 * π * Complex.I * u).re = -2 * π * u.im := by simp
      rw [h3]
      have h4 : δ < u.im := hu
      nlinarith [Real.pi_pos]
    gcongr
    exact h n
  exact (h1.differentiableAt (hU.mem_nhds (by
    change δ < w.im; rw [hδ]; exact half_lt_self hw))).differentiableWithinAt

-- A Fourier series with polynomially bounded coefficients is moderate.
lemma umod (hc : PolyBdd c) : UMod fun _ : Unit ↦ qser c := by
  obtain ⟨C, hC, m, h⟩ := hc.exists_nonneg
  refine ⟨C * m.factorial * 2 ^ (m + 1), m + 1, fun _ z ↦ ?_⟩
  set r := ‖qq z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := norm_qq_lt_one z
  have hy := z.im_pos
  have h1 : ‖qser c z‖ ≤ C * (m.factorial * (1 / (1 - r) ^ (m + 1))) := by
    have h2 := ((hasSum_choose_mul_geometric_of_norm_lt_one m
      (by rwa [Real.norm_of_nonneg hr0] : ‖r‖ < 1)).mul_left (m.factorial : ℝ)).mul_left C
    rw [qser_eq_tsum]
    refine tsum_of_norm_bounded h2 fun n ↦ ?_
    rw [norm_mul, norm_pow, ← mul_assoc, ← mul_assoc]
    gcongr
    refine (h n).trans ?_
    rw [mul_assoc]
    gcongr
    exact pow_le_factorial_mul_choose n m
  have h2 : 1 / (1 - r) ≤ 2 * size z := by
    have h3 : r ≤ 1 / (1 + z.im) := by
      rw [hr, norm_qq, le_div_iff₀ (by linarith)]
      have h4 : 1 + z.im ≤ Real.exp (2 * π * z.im) := by
        have := Real.add_one_le_exp (2 * π * z.im)
        nlinarith [Real.pi_gt_three]
      calc _ ≤ Real.exp (-2 * π * z.im) * Real.exp (2 * π * z.im) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    have h4 : 1 / (1 - r) ≤ (1 + z.im) / z.im := by
      rw [div_le_div_iff₀ (by linarith) hy]
      rw [le_div_iff₀ (by linarith)] at h3
      nlinarith
    have h5 : (1 + z.im) / z.im = z.im⁻¹ + 1 := by field_simp
    rw [h5] at h4
    linarith [inv_im_le_size z, one_le_size z]
  have h3 : 0 ≤ 1 / (1 - r) := by have : 0 < 1 - r := by linarith
                                  positivity
  calc _ ≤ C * (m.factorial * (1 / (1 - r) ^ (m + 1))) := h1
    _ = C * m.factorial * (1 / (1 - r)) ^ (m + 1) := by rw [one_div_pow]; ring
    _ ≤ C * m.factorial * (2 * size z) ^ (m + 1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private lemma perHol (hc : PolyBdd c) : PerHol (qser c) :=
  hc.umod.perHol (fun _ ↦ hc.hol) (fun _ ↦ qser_T c) ()

-- The Fourier coefficients of a series with polynomially bounded coefficients `cₙ` are the `cₙ`.
lemma qc_qser (hc : PolyBdd c) (n : ℕ) : qc n (qser c) = c n := by
  have h := hc.perHol
  exact (qExpansion_coeff_unique (⟨qser c, h.hol.continuous⟩ : C(ℍ, ℂ)) one_pos h.analyticAt
    (fun z ↦ by simpa only [smul_eq_mul] using! hc.hasSum z) n).symm

end PolyBdd

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
