/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicHomologyOne.ExactDifferentials
public import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Exact differentials and the polynomial class of X dY

Over ℚ[X,Y], d(X²) = 2X dX has zero class modulo exact differentials.
The mixed polynomial partial derivatives rule out a primitive for X dY.
-/

@[expose] public section

noncomputable section

open ModuleCat.Algebra.Hochschild
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.Hochschild.PolynomialExactDifferentialTests

abbrev A := MvPolynomial (Fin 2) ℚ
abbrev Ω := KaehlerDifferential ℚ A
abbrev X : A := MvPolynomial.X 0
abbrev Y : A := MvPolynomial.X 1

private lemma differential_class_zero (f : A) :
    kaehlerClass ℚ A (KaehlerDifferential.D ℚ A f) = 0 := by
  change (Submodule.Quotient.mk (KaehlerDifferential.D ℚ A f) :
    KaehlerExactQuotient ℚ A) = 0
  exact (Submodule.Quotient.mk_eq_zero
    (LinearMap.range (KaehlerDifferential.D ℚ A).toLinearMap)).mpr ⟨f, rfl⟩

/-- The polynomial form X dY is nonzero modulo exact differentials. -/
example :
    kaehlerClass ℚ A (X • KaehlerDifferential.D ℚ A Y) ≠ 0 := by
  intro hz
  change (Submodule.Quotient.mk (X • KaehlerDifferential.D ℚ A Y) :
    KaehlerExactQuotient ℚ A) = 0 at hz
  have hmem : X • KaehlerDifferential.D ℚ A Y ∈
      LinearMap.range (KaehlerDifferential.D ℚ A).toLinearMap :=
    (Submodule.Quotient.mk_eq_zero
      (LinearMap.range (KaehlerDifferential.D ℚ A).toLinearMap)).mp hz
  obtain ⟨f, hf⟩ := hmem
  change KaehlerDifferential.D ℚ A f = X • KaehlerDifferential.D ℚ A Y at hf
  have hx : MvPolynomial.pderiv (0 : Fin 2) f = 0 := by
    have h := congrArg
      (fun ω : Ω => (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).repr ω 0) hf
    simpa [KaehlerDifferential.mvPolynomialBasis_repr_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, X, Y] using h
  have hy : MvPolynomial.pderiv (1 : Fin 2) f = X := by
    have h := congrArg
      (fun ω : Ω => (KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).repr ω 1) hf
    simpa [KaehlerDifferential.mvPolynomialBasis_repr_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul, X, Y] using h
  have hc := MvPolynomial.pderiv_comm (0 : Fin 2) (1 : Fin 2) f
  rw [hy, hx] at hc
  have hOne : (1 : A) = 0 := by simpa [X] using hc
  exact one_ne_zero hOne

/-- The universal differential of `X²` is the form `2X dX`. -/
example : KaehlerDifferential.D ℚ A (X ^ 2) =
    (2 * X) • KaehlerDifferential.D ℚ A X := by
  rw [pow_two, (KaehlerDifferential.D ℚ A).leibniz, two_mul, add_smul]

/-- The exact differential `d(X²)` vanishes in the ground-linear quotient `Ω¹/dA`. -/
example : kaehlerClass ℚ A (KaehlerDifferential.D ℚ A (X ^ 2)) = 0 :=
  differential_class_zero (X ^ 2)

end MathlibExtTest.Algebra.Homology.Hochschild.PolynomialExactDifferentialTests
