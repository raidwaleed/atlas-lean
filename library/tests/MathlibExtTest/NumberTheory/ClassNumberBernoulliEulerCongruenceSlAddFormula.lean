/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassNumberBernoulliEulerCongruenceSlAddFormula

/-!
# Tests for the Eisenstein addition formula

The tests specialize the addition identity to the arguments `u` and `2u`, and
check the degree bound and the integral scaling of the correction coefficients.
-/

namespace MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceSlAddFormula

open MvPowerSeries

section

variable (S C : PowerSeries ℚ)
  (hS : PowerSeries.derivative S = C ^ 2)
  (hC : PowerSeries.derivative C = -(S ^ 2))
  (hS0 : PowerSeries.constantCoeff S = 0)
  (hC0 : PowerSeries.constantCoeff C = 1)

-- The unequal arguments keep the cleared denominator nonzero.
example :
    S.subst (3 * PowerSeries.X) *
      (S * (C.subst (2 * PowerSeries.X)) ^ 2 - S.subst (2 * PowerSeries.X) * C ^ 2) =
        S ^ 2 * C.subst (2 * PowerSeries.X) - (S.subst (2 * PowerSeries.X)) ^ 2 * C := by
  let w : Fin 2 → PowerSeries ℚ := ![PowerSeries.X, 2 * PowerSeries.X]
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero (by
    intro i
    fin_cases i <;> simp [w, PowerSeries.X])
  have hx (f : PowerSeries ℚ) (i : Fin 2) :
      substAlgHom hw (f.subst (X i : MvPowerSeries (Fin 2) ℚ)) = f.subst (w i) := by
    rw [coe_substAlgHom, PowerSeries.subst_def,
      subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hw]
    simp only [subst_X hw]
    rfl
  have hsum (f : PowerSeries ℚ) :
      substAlgHom hw (f.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ)) =
        f.subst (3 * PowerSeries.X) := by
    rw [coe_substAlgHom, PowerSeries.subst_def,
      subst_comp_subst_apply ((PowerSeries.HasSubst.X 0).add (.X 1)).const hw]
    simp only [subst_add hw, subst_X hw]
    have h : w 0 + w 1 = 3 * PowerSeries.X := by dsimp [w]; ring
    rw [h]
    rfl
  have h := congrArg (substAlgHom (R := ℚ) hw)
    (MetaMathlibExt.sl_add_formula S C hS hC hS0 hC0).1
  simpa only [map_mul, map_sub, map_pow, hx, hsum, w, Matrix.cons_val_zero,
    Matrix.cons_val_one, PowerSeries.X_subst] using h

example :
    4 ≤ (S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) -
      S.subst (X 0) - S.subst (X 1)).order ∧
    ∃ F : MvPowerSeries (Fin 2) ℚ,
      (∀ e, ∃ (k : ℕ) (z : ℤ), (3 : ℚ) ^ k * coeff e F = z) ∧
      S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) =
        S.subst (X 0) + S.subst (X 1) + F.subst ![S.subst (X 0), S.subst (X 1)] := by
  obtain ⟨F, hcoeff, hlow, heq⟩ := (MetaMathlibExt.sl_add_formula S C hS hC hS0 hC0).2
  have hF : (4 : ℕ∞) ≤ F.order := nat_le_order hlow
  let w : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![S.subst (X 0), S.subst (X 1)]
  have hw0 (i : Fin 2) : constantCoeff (w i) = 0 := by
    fin_cases i <;>
      simp [w, PowerSeries.constantCoeff_subst_of_constantCoeff_zero, hS0]
  have hw : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have ho : (1 : ℕ∞) ≤ ⨅ i, (w i).order := by
    apply le_iInf
    intro i
    exact one_le_order_iff_constCoeff_eq_zero.mpr (hw0 i)
  constructor
  · have hb : (4 : ℕ∞) ≤ (F.subst w).order := by
      have h := (mul_le_mul' ho hF).trans (le_order_subst hw F)
      simpa only [one_mul] using h
    have he : S.subst (X 0 + X 1 : MvPowerSeries (Fin 2) ℚ) -
        S.subst (X 0) - S.subst (X 1) = F.subst w := by rw [heq]; ring
    rwa [he]
  · refine ⟨F, ?_, heq⟩
    intro e
    obtain ⟨z, k, hz⟩ := hcoeff e
    refine ⟨k, z, ?_⟩
    rw [hz]
    field_simp

end

end MathlibExtTest.NumberTheory.ClassNumberBernoulliEulerCongruenceSlAddFormula
