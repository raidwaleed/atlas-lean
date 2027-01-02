/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Fibres
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import MathlibExt.FieldTheory.Hilbertian.Rational
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Permanence of Hilbert irreducibility

A finitely generated extension of a Hilbertian field of characteristic zero is Hilbertian
(`Hilbertian.of_fg`). In particular, every finitely generated extension of the rationals is
Hilbertian (`hilbertian_of_fg`), including all number fields.

## Proof overview

* `Fibres` normalizes the parameter line in the relative algebraic closure of its function
  field. `Integral` uses a monogenic order in this finite extension. Off its conductor, the
  prime fibres supplied by Hilbert irreducibility are also prime in the normalization.
* The relative algebraic closure leaves a regular field extension. The geometric integrality
  criterion in `GeometricFibres.SpreadingOut` yields prime fibres above a nonempty open of
  the normalized line. `Normalized` applies this to a finite enlargement of the algebra;
  `Descent` controls contraction outside finitely many scalar parameters.
* Localization can make a prime fibre empty but cannot introduce zero divisors in a nonempty
  one. Apply this to the root algebra of the given polynomial. Excluding the zeros of its
  leading coefficient makes the fibre nonempty, and `FibreAlgebra` identifies its primality
  with irreducibility. The parameters may thus be taken in the original field.

## References

* [M. D. Fried and M. Jarden, *Field Arithmetic* (2008)][friedJarden2008fieldArithmetic]
  (not read; unverified).
-/

@[expose] public section

open Polynomial

namespace MathlibExt.Hilbertian

open Internal

universe u v

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/- Specializing off the zeros of the leading coefficient preserves positive degree
    and gives a proper fibre of the root algebra. -/
private lemma proper_specialization {P : Polynomial L[X]} (hd : 0 < P.natDegree) {c : L}
    (hc : P.leadingCoeff.eval c ≠ 0) :
    P.map (evalRingHom c) ≠ 0 ∧ fibre (AdjoinRoot P) c ≠ ⊤ := by
  have hcoeff : (P.map (evalRingHom c)).coeff P.natDegree ≠ 0 := by
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
    exact hc
  have hne : P.map (evalRingHom c) ≠ 0 := fun e ↦ hcoeff (by rw [e, coeff_zero])
  have hdeg : (P.map (evalRingHom c)).degree ≠ 0 := by
    rw [degree_eq_natDegree hne]
    exact_mod_cast (hd.trans_le (Polynomial.le_natDegree_of_ne_zero hcoeff)).ne'
  have := AdjoinRoot.nontrivial _ hdeg
  have : Nontrivial (AdjoinRoot P ⧸ fibre (AdjoinRoot P) c) := (fibreEquiv P c).toEquiv.nontrivial
  exact ⟨hne, Ideal.Quotient.nontrivial_iff.mp this⟩

/- Infinitely many good specializations already over the ground field. -/
private theorem specialize_in_base [CharZero k] [Algebra.EssFiniteType k L] (hk : Hilbertian k)
    (P : Polynomial L[X]) (hp : Irreducible P) (hd : 0 < P.natDegree) :
    {c : k | Irreducible (P.map (evalRingHom (algebraMap k L c)))}.Infinite := by
  let ι := Polynomial.mapRingHom (algebraMap k L)
  let alg := ι.toAlgebra
  have hι : Function.Injective ι := Polynomial.map_injective _ (algebraMap k L).injective
  have ht : IsScalarTower k k[X] L[X] := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change C (algebraMap k L c) = (C c).map (algebraMap k L)
    rw [Polynomial.map_C]
  have : Algebra.EssFiniteType k L[X] := Algebra.EssFiniteType.comp k L L[X]
  have : Algebra.EssFiniteType k[X] L[X] := .of_comp k k[X] L[X]
  let B := AdjoinRoot P
  have : IsDomain B := AdjoinRoot.isDomain_of_prime hp.prime
  have : Algebra.EssFiniteType k[X] B := .comp k[X] L[X] B
  have hdeg : P.degree ≠ 0 := by rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast hd.ne'
  have hi : Function.Injective (algebraMap k[X] B) :=
    (AdjoinRoot.of.injective_of_degree_ne_zero hdeg).comp hι
  have he (c : k) : fibre B c = fibre B (algebraMap k L c) := by
    change Ideal.span {AdjoinRoot.of P ((X - C c).map (algebraMap k L))} =
      Ideal.span {AdjoinRoot.of P (X - C (algebraMap k L c))}
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hbad : {c : k | P.leadingCoeff.eval (algebraMap k L c) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr hp.ne_zero)).preimage
      (algebraMap k L).injective.injOn
  refine ((prime_or_empty_fibres hk B hi).sdiff hbad).mono ?_
  rintro c ⟨hc, hne⟩
  obtain ⟨h₀, hprop⟩ := proper_specialization hd (c := algebraMap k L c) hne
  change fibre B c ≠ ⊤ → (fibre B c).IsPrime at hc
  rw [he] at hc
  exact (irreducible_iff_fibre_prime h₀).mpr (hc hprop)

/- A field finitely generated over a Hilbertian field of characteristic zero is Hilbertian.
    In particular this includes finite extensions and purely transcendental extensions
    of finite transcendence degree. -/
private theorem of_essFiniteType (L : Type u) [Field L] [CharZero k] [Algebra k L]
    [Algebra.EssFiniteType k L] (hk : Hilbertian k) : Hilbertian L := by
  intro P hp hd
  refine ((specialize_in_base hk P hp hd).image (algebraMap k L).injective.injOn).mono ?_
  rintro _ ⟨c, hc, rfl⟩
  exact hc

/-- Every finitely generated extension of a Hilbertian field of characteristic zero is
Hilbertian. The fields need not live in the same universe.

Source: [M. D. Fried and M. Jarden, *Field Arithmetic* (2008)][friedJarden2008fieldArithmetic]
(not read; unverified). -/
theorem of_fg {K : Type v} [Field K] [CharZero K] (hk : Hilbertian K)
    {E : Type u} [Field E] [Algebra K E] (h : (⊤ : IntermediateField K E).FG) : Hilbertian E := by
  let F := (⊥ : IntermediateField K E)
  have := IntermediateField.fg_top_iff.mp h
  have : Algebra.EssFiniteType F E := .of_comp K F E
  have : CharZero F := ⟨fun m n e ↦ Nat.cast_injective (R := K)
    ((algebraMap K F).injective (by simpa using e))⟩
  exact of_essFiniteType E (of_equiv (IntermediateField.botEquiv K E).symm.toRingEquiv hk)

end MathlibExt.Hilbertian

namespace MathlibExt

/-- A field of characteristic zero finitely generated over the rationals is Hilbertian. -/
theorem hilbertian_of_fg {k : Type*} [Field k] [CharZero k]
    (h : (⊤ : IntermediateField ℚ k).FG) : Hilbertian k := by
  exact Hilbertian.of_fg hilbertian_rat h

end MathlibExt
