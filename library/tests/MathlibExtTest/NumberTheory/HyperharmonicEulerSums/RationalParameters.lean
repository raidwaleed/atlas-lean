/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HyperharmonicEulerSums.RationalParameters
import MathlibExt.NumberTheory.HyperharmonicEulerSumsHyperharmonicEulerSumEqIteratedDerivBeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Checks for hyperharmonic Euler sums with rational parameters
-/

open MetaMathlibExt Real

namespace MathlibExtTest.NumberTheory.HyperharmonicEulerSums.RationalParameters

private lemma Gamma_hasDerivAt {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z := by
  have h := (Complex.differentiableAt_Gamma z hz).hasDerivAt
  rwa [← mul_div_cancel₀ (deriv Complex.Gamma z) (Complex.Gamma_ne_zero hz), ← logDeriv_apply,
    ← Complex.digamma_def] at h

-- An explicit sum. The cotangent brings in `π`, unless `a` is a half-integer.
private theorem sum_depth_one {a : ℂ} (ha : ∀ m : ℤ, a ≠ m) (ha1 : a.re < 1) :
    hyperharmonicEulerSum 1 a 1 a = -(π / Complex.sin (π * a) *
      (Complex.digamma a + eulerMascheroniConstant + π * Complex.cot (π * a))) := by
  have h1 : ∀ m : ℕ, (a + 1 - a : ℂ) ≠ -m := fun m hm => by
    have : ((m + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination hm
    exact absurd (Nat.cast_eq_zero.mp this) (by omega)
  have h2 : ∀ m : ℕ, 1 - a ≠ -m := fun m hm => ha (m + 1) (by push_cast; linear_combination -hm)
  have hd := (((Gamma_hasDerivAt h2).comp_const_sub 1 a).const_mul (Complex.Gamma a)).fun_mul
    (((Gamma_hasDerivAt h1).comp_const_sub (a + 1) a).fun_inv (Complex.Gamma_ne_zero h1))
  have h := hyperharmonicEulerSum_eq_iteratedDeriv_beta 1 0 a a (by simpa using ha1)
    (fun m hm => ha (m + 1) (by push_cast; exact hm)) fun m => by simpa using ha (-m)
  simp only [iteratedDeriv_zero, iteratedDeriv_one, hd.deriv] at h
  rw [← Complex.Gamma_mul_Gamma_one_sub]
  simp [Complex.digamma_one_sub ha, Complex.digamma_one] at h
  rw [h]
  ring

private lemma quarter_ne (m : ℤ) : (1 / 4 : ℚ) ≠ m := fun h => by
  have h' : ((4 * m : ℤ) : ℚ) = 1 := by push_cast; rw [← h]; norm_num
  have : 4 * m = 1 := by exact_mod_cast h'
  omega

-- At `a = r = 1/4` the number `π` itself occurs, not only `π ^ 2`.
private theorem sum_quarter : hyperharmonicEulerSum 1 ((1 / 4 : ℚ) : ℂ) 1 ((1 / 4 : ℚ) : ℂ) =
    -(√2 * π * (Complex.digamma ((1 / 4 : ℚ) : ℂ) + eulerMascheroniConstant + π)) := by
  have hs : Complex.sin (π * ((1 / 4 : ℚ) : ℂ)) = (√2 / 2 : ℝ) := by
    rw [← sin_pi_div_four, Complex.ofReal_sin]
    push_cast
    ring_nf
  have hc : Complex.cos (π * ((1 / 4 : ℚ) : ℂ)) = (√2 / 2 : ℝ) := by
    rw [← cos_pi_div_four, Complex.ofReal_cos]
    push_cast
    ring_nf
  have h0 : ((√2 / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 / 2 : ℝ) ≠ 0)
  rw [sum_depth_one (fun m h => quarter_ne m (by exact_mod_cast h)) (by norm_num), Complex.cot, hs,
    hc, div_self h0, mul_one]
  congr 2
  rw [div_eq_iff h0, mul_right_comm, ← Complex.ofReal_mul]
  norm_num [← mul_div_assoc]

-- With `π ^ 2` in place of `π`, the theorem at these parameters would put `π` into the algebra.
example : let ζ : ℂ := Complex.exp (2 * π * Complex.I / (Nat.lcm (2 * 4) 4 : ℂ))
    let A := Algebra.adjoin (IntermediateField.adjoin ℚ {ζ + ζ⁻¹})
      ({Complex.digamma ((1 / 4 : ℚ) : ℂ) + eulerMascheroniConstant} ∪
        Set.range (fun j : ℕ => iteratedDeriv (j + 1) Complex.digamma ((1 / 4 : ℚ) : ℂ)) ∪
        {(π : ℂ) ^ 2} ∪ Set.range fun j : ℕ => riemannZeta (2 * j + 3))
    (∃ x ∈ A, hyperharmonicEulerSum 1 ((1 / 4 : ℚ) : ℂ) 1 ((1 / 4 : ℚ) : ℂ) = π * x) →
      (π : ℂ) ∈ A := by
  rintro ζ A ⟨x, hx, h⟩
  have hζ : ζ + ζ⁻¹ = (√2 : ℝ) := by
    have e : ζ = Complex.exp (π / 4 * Complex.I) := by
      norm_num [ζ, show Nat.lcm 8 4 = 8 by decide]
      ring_nf
    have h : √2 = 2 * cos (π / 4) := by rw [cos_pi_div_four]; ring
    rw [e, h, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]
    push_cast
    rfl
  have h2 : ((√2 : ℝ) : ℂ) ∈ IntermediateField.adjoin ℚ {ζ + ζ⁻¹} :=
    hζ ▸ IntermediateField.subset_adjoin ℚ _ rfl
  have h0 : ((√2 : ℝ) : ℂ) * π ≠ 0 := by exact_mod_cast (by positivity : √2 * π ≠ 0)
  have hπ : (π : ℂ) = -(((√2 : ℝ) : ℂ)⁻¹ * x) -
      (Complex.digamma ((1 / 4 : ℚ) : ℂ) + eulerMascheroniConstant) := by
    rw [sum_quarter] at h
    apply mul_left_cancel₀ h0
    linear_combination -h + π * x * mul_inv_cancel₀ (left_ne_zero_of_mul h0)
  rw [hπ]
  exact sub_mem (neg_mem (mul_mem (A.algebraMap_mem ⟨_, inv_mem h2⟩) hx))
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl))))

-- The theorem at these parameters, where the field is `ℚ(ω + ω⁻¹)` for `ω = exp (2πi / 8)`.
example : let ζ : ℂ := Complex.exp (2 * π * Complex.I / (Nat.lcm (2 * 4) 4 : ℂ))
    ∃ x ∈ Algebra.adjoin (IntermediateField.adjoin ℚ {ζ + ζ⁻¹})
        ({Complex.digamma ((1 / 4 : ℚ) : ℂ) + eulerMascheroniConstant} ∪
          Set.range (fun j : ℕ => iteratedDeriv (j + 1) Complex.digamma ((1 / 4 : ℚ) : ℂ)) ∪
          {(π : ℂ)} ∪ Set.range fun j : ℕ => riemannZeta (2 * j + 3)),
      hyperharmonicEulerSum 1 ((1 / 4 : ℚ) : ℂ) 1 ((1 / 4 : ℚ) : ℂ) = π * x := by
  simpa using (hyperharmonicEulerSum_rat_mem_pi_mul_adjoin_pi (1 / 4) (1 / 4) quarter_ne quarter_ne
    4 (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ 1 1 (by norm_num)).2

end MathlibExtTest.NumberTheory.HyperharmonicEulerSums.RationalParameters
