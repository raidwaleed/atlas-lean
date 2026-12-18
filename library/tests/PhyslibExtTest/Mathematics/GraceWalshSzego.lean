/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Mathematics.GraceWalshSzego
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `MathlibExt.Combinatorics.grace_walsh_szego_disc`
-/

namespace PhyslibExtTest.Mathematics.GraceWalshSzego

open MathlibExt.Combinatorics

/-- Positive test of `grace_walsh_szego_disc`: the symmetric multi-affine polynomial
`Q(z₀, z₁) = z₀ * z₁ - 1` vanishes at `(2/3, 3/2) ∈ D(0, 2)²`, and the theorem produces a
diagonal root `x` with `‖x‖ < 2` and `x² = 1`. -/
theorem grace_walsh_szego_product_sub_one :
    let Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    ∃ x : ℂ, ‖x‖ < 2 ∧ MvPolynomial.eval (fun _ ↦ x) Q = 0 ∧ x ^ 2 = 1 := by
  intro Q
  have hQ : Q.IsSymmetric := by
    intro σ
    dsimp only [Q]
    simp only [map_sub, map_mul, map_one, MvPolynomial.rename_X]
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases (show σ 0 = 0 ∨ σ 0 = 1 by omega) with h0 | h0 <;>
      rcases (show σ 1 = 0 ∨ σ 1 = 1 by omega) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rw [h0, h1]
    · rw [h0, h1]; ring
    · exact absurd (h0.trans h1.symm) h01
  have hQaff : StatMech.LeeYang.IsMultiAffine fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z Q := by
    intro i z t
    fin_cases i <;> simp [Q] <;> ring
  have hzero : ∃ w : Fin 2 → ℂ, (∀ j, ‖w j‖ < (2 : ℝ)) ∧ MvPolynomial.eval w Q = 0 := by
    refine ⟨![(2 / 3 : ℂ), (3 / 2 : ℂ)], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp [Q]
  obtain ⟨x, hx, hQx⟩ := grace_walsh_szego_disc 2 (by decide) 2 (by norm_num) Q hQ hQaff hzero
  refine ⟨x, hx, hQx, ?_⟩
  simp only [Q, map_sub, map_mul, map_one, MvPolynomial.eval_X] at hQx
  linear_combination hQx

/-- Negative boundary test when `IsMultiAffine` is dropped: `Q(z₀, z₁) = (z₀ - z₁)² + 4` is
symmetric and vanishes at `(I, -I) ∈ D(0, 2)²`, yet its diagonal restriction `Q(x, x) = 4` has no
zero anywhere. -/
theorem non_multiAffine_counterexample :
    let Q : MvPolynomial (Fin 2) ℂ := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 + 4
    Q.IsSymmetric ∧
      (∃ w : Fin 2 → ℂ, (∀ j, ‖w j‖ < (2 : ℝ)) ∧ MvPolynomial.eval w Q = 0) ∧
      ¬∃ x : ℂ, ‖x‖ < (2 : ℝ) ∧ MvPolynomial.eval (fun _ ↦ x) Q = 0 := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    dsimp only [Q]
    simp only [map_add, map_pow, map_sub, map_ofNat, MvPolynomial.rename_X]
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases (show σ 0 = 0 ∨ σ 0 = 1 by omega) with h0 | h0 <;>
      rcases (show σ 1 = 0 ∨ σ 1 = 1 by omega) with h1 | h1
    · exact absurd (h0.trans h1.symm) h01
    · rw [h0, h1]
    · rw [h0, h1]; ring
    · exact absurd (h0.trans h1.symm) h01
  · refine ⟨![Complex.I, -Complex.I], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num
    · simp only [Q, map_add, map_pow, map_sub, map_ofNat, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf
      rw [Complex.I_sq]
      ring
  · rintro ⟨x, _, hQx⟩
    simp only [Q, map_add, map_pow, map_sub, map_ofNat, MvPolynomial.eval_X, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hQx

end PhyslibExtTest.Mathematics.GraceWalshSzego
