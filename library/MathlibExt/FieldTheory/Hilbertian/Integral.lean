/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Descent
public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.NormTrace

/-!
# Prime fibres of the normalization of a line

An integral primitive generator gives a monogenic order in the normalization of a
polynomial ring in a finite separable extension. Away from its conductor this order and
the normalization have the same fibres, so Hilbert irreducibility of the constant field
supplies infinitely many prime fibres of the normalization.
-/

@[expose] public section

open Polynomial
open scoped nonZeroDivisors IntermediateField

namespace MathlibExt.Hilbertian.Internal

section Generator

variable (A K L R : Type*) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [CommRing R] [Algebra A R] [Algebra R L] [IsScalarTower A R L] [IsIntegralClosure R A L]

include A in
/- Clear a denominator of a primitive generator in the relative extension. -/
lemma integral_generator : ∃ x : R, IntermediateField.adjoin K {algebraMap R L x} = ⊤ := by
  have := IsIntegralClosure.isLocalization A K L R
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨x, b, d, hd, rfl⟩, h⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid R A⁰) α
  have hd' : algebraMap A K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  change α * algebraMap R L (algebraMap A R d) = algebraMap R L x at h
  rw [← IsScalarTower.algebraMap_apply A R L, IsScalarTower.algebraMap_apply A K L] at h
  exact ⟨x, by rw [← h, IntermediateField.adjoin_simple_mul_algebraMap _ _ hd', hα]⟩

omit [Algebra.IsSeparable K L] in
/- Every integral element has a nonzero denominator in the order of an integral
    primitive generator: this is `multiple_mem_adjoin_of_mem_localization_adjoin` in `L`,
    pulled back along the inclusion of `R`. -/
lemma denominator_of_generator (x : R) (hx : IntermediateField.adjoin K {algebraMap R L x} = ⊤)
    (y : R) : ∃ d : A, d ≠ 0 ∧ d • y ∈ Algebra.adjoin A {x} := by
  let f := IsScalarTower.toAlgHom A R L
  have hgen : f y ∈ Algebra.adjoin K {f x} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) (f x)), show K⟮f x⟯ = ⊤ from hx]
    trivial
  obtain ⟨d, hd⟩ := multiple_mem_adjoin_of_mem_localization_adjoin A⁰ K {f x} (f y) hgen
  refine ⟨d, nonZeroDivisors.ne_zero d.2, ?_⟩
  rw [← Subalgebra.comap_map_eq_self_of_injective (f := f)
    (IsIntegralClosure.algebraMap_injective R A L) (Algebra.adjoin A {x}),
    AlgHom.map_adjoin_singleton, Subalgebra.mem_comap, map_smul]
  exact hd

end Generator

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k[X] R]
  [Module.Finite k[X] R] [Module.IsTorsionFree k[X] R]

/- Hilbert irreducibility on a monogenic order, with a finite set of bad fibres omitted. -/
lemma prime_fibres_of_conductor (hk : Hilbertian k) (x : R)
    (hden : ∀ y : R, ∃ d : k[X], d ≠ 0 ∧ d • y ∈ Algebra.adjoin k[X] {x}) :
    {c : k | (fibre R c).IsPrime}.Infinite := by
  let S := Algebra.adjoin k[X] {x}
  have hx : IsIntegral k[X] x := Algebra.IsIntegral.isIntegral x
  let pb := Algebra.adjoin.powerBasis' hx
  have hgen := pb.isIntegral_gen
  let P := minpoly k[X] pb.gen
  have hi := hk P (minpoly.irreducible hgen) (minpoly.natDegree_pos hgen)
  obtain ⟨d, hd, hmul⟩ := uniform_multiplier (k := k) S.toSubmodule
  have hcond : d ∈ (conductor k[X] x).comap (algebraMap k[X] R) := by
    rw [Ideal.mem_comap, mem_conductor_iff]
    exact fun y ↦ by rw [← Algebra.smul_def]; exact hmul y (hden y)
  refine (hi.sdiff (Polynomial.finite_setOfPred_isRoot hd)).mono ?_
  rintro c ⟨hc, hne⟩
  let I : Ideal k[X] := Ideal.span {X - C c}
  have hcop : (conductor k[X] x).comap (algebraMap k[X] R) ⊔ I = ⊤ := by
    obtain ⟨a, b, he⟩ := coprime_fibre (d := d) (c := c) hne
    rw [Ideal.eq_top_iff_one, ← he]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ a hcond)
      (I.mul_mem_left b (Ideal.mem_span_singleton_self _))
  have hq := quotAdjoinEquivQuotMap hcop (show Function.Injective (algebraMap S R) from
    Subtype.val_injective)
  let e : (k[X] ⧸ I) ≃+* k := (Polynomial.quotientSpanXSubCAlgEquiv c).toRingEquiv
  have hp : Irreducible (P.map (Ideal.Quotient.mk I)) := by
    rw [← MulEquiv.irreducible_iff (Polynomial.mapEquiv e)]
    change Irreducible ((P.map (Ideal.Quotient.mk I)).map e.toRingHom)
    rw [Polynomial.map_map, show e.toRingHom.comp (Ideal.Quotient.mk I) = evalRingHom c from
      RingHom.ext fun p ↦ Polynomial.quotientSpanXSubCAlgEquiv_mk c p]
    exact hc
  have hfield : IsField (k[X] ⧸ I) := e.isField (Field.toIsField k)
  let := hfield.toField
  have hd' : IsDomain ((k[X] ⧸ I)[X] ⧸ Ideal.span
      {(minpoly k[X] pb.gen).map (Ideal.Quotient.mk I)}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime)
  have hs : IsDomain (S ⧸ I.map (algebraMap k[X] S)) :=
    (pb.quotientEquivQuotientMinpolyMap I).toMulEquiv.isDomain _
  change (fibre R c).IsPrime
  rw [fibre_eq_map, ← Ideal.Quotient.isDomain_iff_prime]
  exact hq.symm.toMulEquiv.isDomain _

end MathlibExt.Hilbertian.Internal
