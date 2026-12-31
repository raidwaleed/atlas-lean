/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiniteFieldGaussMagnitude
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import MathlibExt.Analysis.Fourier.FiniteAbelianDFT

/-!
# Gauss sums over additive subgroups

`FiniteField.norm_gaussSum_addSubgroup` bounds a twisted sum over an additive subgroup
by the square root of the size of the ambient field.
-/

open Finset MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

namespace FiniteField

/-- **Gauss sum bound on an additive subgroup.** In a finite field `E`, let `χ` be a
nontrivial complex multiplicative character, extended by zero at zero. For any additive
subgroup `V` and any complex additive character `ψ` of `V`, including the trivial character,
the sum of `χ x * ψ x` over `V` has magnitude at most `√|E|`.

This subgroup bound is derived here using `dft_inversion` and `FiniteField.norm_gaussSum_cases`.
-/
public theorem norm_gaussSum_addSubgroup {E : Type*} [Field E] [Fintype E]
    (χ : MulChar E ℂ) (hχ : χ ≠ 1) (V : AddSubgroup E) [Fintype V] (ψ : AddChar V ℂ) :
    ‖∑ x : V, χ (x : E) * ψ x‖ ≤ Real.sqrt (Fintype.card E) := by
  classical
  let w (η : AddChar E ℂ) := ∑ x : V, η (-(x : E)) * ψ x
  -- A character of the field contributes weight zero or the order of the subgroup.
  have hw (η : AddChar E ℂ) : (‖w η‖ : ℂ) = w η := by
    have he : w η = ∑ x : V, ((-η).compAddMonoidHom V.subtype + ψ) x := rfl
    rw [he, AddChar.sum_eq_ite]
    split <;> simp
  have hmass : ∑ η, ‖w η‖ = (Fintype.card E : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [hw]
    unfold w
    rw [sum_comm]
    simp_rw [← sum_mul, AddChar.sum_apply_eq_ite]
    simp [ite_mul]
  -- Invert on the whole field before summing over the subgroup.
  have hsum : (∑ x : V, χ (x : E) * ψ x) =
      (Fintype.card E : ℂ)⁻¹ * ∑ η : AddChar E ℂ, w η * gaussSum χ η := by
    simp only [w, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [dft_inversion (χ : E → ℂ) (x : E)]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun η _ ↦ ?_
    rw [AddChar.map_neg_eq_conj, starRingEnd_apply,
      show dftFun (χ : E → ℂ) η = gaussSum χ η from sum_congr rfl fun _ _ ↦ mul_comm _ _]
    ac_rfl
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card E : ℝ)⁻¹ * ∑ η, ‖w η‖ * Real.sqrt (Fintype.card E) := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      refine sum_le_sum fun η _ ↦ ?_
      rw [norm_mul, norm_gaussSum_cases]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simp only [ite_eq_right hχ]
      split
      · exact Real.sqrt_nonneg _
      · exact le_rfl
    _ = _ := by
      rw [← sum_mul, hmass, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end FiniteField
