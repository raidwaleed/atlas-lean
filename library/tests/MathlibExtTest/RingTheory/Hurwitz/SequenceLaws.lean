/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Hurwitz.SequenceLaws

open PrimitivePolynomialDual HurwitzSeries

-- A sequence with infinitely many nonzero entries. The degree-two product is 1 + 2 + 1.
example (a : Full ℤ) (ha : coeff a = fun _ => 1) : coeff (a * a) 2 = 4 := by
  have h (n : ℕ) : a (Polynomial.X ^ n) = 1 := congrFun ha n
  change (a * a) (Polynomial.X ^ 2) = 4
  rw [conv_power, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ, h]

example (a : Full ℤ) (ha : coeff a 0 = -1) : IsUnit a := by
  rw [HurwitzSeries.isUnit_iff, ha]
  exact isUnit_one.neg

example (a : Full ℤ) : coeff (shift ℤ a) 0 = coeff a 1 :=
  coeff_iterate_shift ℤ a 1 0

example (h : Full ℤ) (c : ℤ) :
    ∃! y : Full ℤ, coeff y 0 = c ∧ shift ℤ y + h * y = 0 := by
  simpa using existsUnique_monic (R := ℤ) (n := 1) le_rfl (fun _ => h) (fun _ => c)

example {A S : Type*} [CommRing A] [CommRing S] (d : Derivation ℤ A A) (f : A →+* S) :
    ∃! F : A →+* Full S, (∀ x, coeff (F x) 0 = f x) ∧ Function.Semiconj F d (shift S) := by
  refine ⟨lift d f, ⟨fun x => (lift_spec d f).1 x 0, (lift_spec d f).2⟩, ?_⟩
  rintro F ⟨h, hF⟩
  have he : liftEquiv d ⟨F, hF⟩ = f := RingHom.ext h
  exact congrArg Subtype.val ((liftEquiv d).eq_symm_apply.mpr he)

-- Compare the Cauchy product with the binomial sum without assuming that R is a field.
example {R : Type*} [CommRing R] [Algebra ℚ R] (a b : Full R) (n : ℕ) :
    (n.factorial : R) * (∑ j ∈ Finset.range (n + 1),
      ((j.factorial : ℚ)⁻¹ • coeff a j) * (((n - j).factorial : ℚ)⁻¹ • coeff b (n - j))) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * coeff a j * coeff b (n - j) := by
  have hs := congrArg (PowerSeries.coeff n) (map_mul factorialEquiv a b)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hs
  simp only [(factorialEquiv_spec a).1, (factorialEquiv_spec b).1,
    (factorialEquiv_spec (a * b)).1] at hs
  rw [← hs, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_inv_smul₀ (by exact_mod_cast Nat.factorial_ne_zero n)]
  have hv := congrArg (PowerSeries.coeff n) (values_mul R a b)
  rw [MetaMathlibExt.coeff_binomialProduct] at hv
  simp only [values, PowerSeries.coeff_mk] at hv
  exact hv

example (a : Full ℚ) : PowerSeries.coeff 2 (factorialEquiv a) = coeff a 2 / 2 := by
  rw [(factorialEquiv_spec a).1]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]
