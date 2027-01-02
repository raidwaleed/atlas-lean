/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Normalized
public import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Hilbert specialization in arbitrary relative dimension

For a finite type domain dominating the line over a Hilbertian field of characteristic zero, the
fibres over infinitely many scalars of the field are integral. Passing to an arbitrary localization,
the same fibres are integral or empty. This permits specialization even when the new coefficient
field has positive transcendence degree.
-/

@[expose] public section

open Polynomial
open scoped nonZeroDivisors

namespace MathlibExt.Hilbertian.Internal

universe u

open scoped IntermediateField.algebraAdjoinAdjoin in
/- The relative algebraic closure in a field essentially of finite type is finite. -/
private theorem finite_relative_closure (k L : Type u) [Field k] [Field L] [CharZero k]
    [Algebra k L] [Algebra.EssFiniteType k L] : Module.Finite k (algebraicClosure k L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k L
  have : Finite s := finite_of_isTranscendenceBasis hs
  let t : s → L := Subtype.val
  let A := Algebra.adjoin k (Set.range t)
  let F := IntermediateField.adjoin k (Set.range t)
  let B := integralClosure A L
  have hA : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range t)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv hs.1.aevalEquiv.toRingEquiv
  have : Algebra.EssFiniteType F L := .of_comp k F L
  have : Algebra.IsAlgebraic F L := hs.isAlgebraic_field
  have : FiniteDimensional F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero F := by
    let ι := algebraMap k F
    exact ⟨fun m n e ↦ Nat.cast_injective (R := k) (ι.injective (by simpa using e))⟩
  have : Algebra.IsSeparable F L :=
    ⟨fun _ ↦ (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).separable⟩
  have : Module.Finite A B := IsIntegralClosure.finite A F L B
  let : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' rfl
  have : Algebra.FiniteType k B := hA.trans (inferInstanceAs (Algebra.FiniteType A B))
  let j : algebraicClosure k L →ₐ[k] B :=
    { toFun := fun x ↦ ⟨x, IsIntegral.tower_top (A := A) (mem_algebraicClosure_iff'.mp x.2)⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact finite_of_algHom_finiteType_of_isJacobsonRing j

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
private theorem relative_field_step (hk : Hilbertian k) (A K F : Type u)
    [CommRing A] [IsDomain A] [Algebra k[X] A] [Algebra.FiniteType k[X] A]
    [Field K] [CharZero K] [Algebra k[X] K] [IsFractionRing k[X] K]
    [Field F] [Algebra K F] [Algebra A F] [IsFractionRing A F]
    [Algebra k[X] F] [IsScalarTower k[X] A F] [IsScalarTower k[X] K F]
    [Algebra.EssFiniteType K F] : {c : k | (fibre A c).IsPrime}.Infinite := by
  let L := algebraicClosure K F
  have hfin : FiniteDimensional K L := finite_relative_closure K F
  have hsep : Algebra.IsSeparable K L :=
    ⟨fun _ ↦ (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).separable⟩
  let aL : Algebra k[X] L := ((algebraMap K L).comp (algebraMap k[X] K)).toAlgebra
  have hKL : IsScalarTower k[X] K L := .of_algebraMap_eq' rfl
  have hLF : IsScalarTower k[X] L F := .of_algebraMap_eq fun z ↦ by
    rw [IsScalarTower.algebraMap_apply k[X] K F, IsScalarTower.algebraMap_apply k[X] K L,
      ← IsScalarTower.algebraMap_apply K L F]
  let R := integralClosure k[X] L
  have hRF : Module.Finite k[X] R := IsIntegralClosure.finite k[X] K L R
  have hDed : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain k[X] K L R
  have hfrac : IsFractionRing R L := IsIntegralClosure.isFractionRing_of_finite_extension k[X] K L R
  let aR : Algebra R F := ((algebraMap L F).comp (algebraMap R L)).toAlgebra
  have ht : IsScalarTower R L F := .of_algebraMap_eq' rfl
  have ht' : IsScalarTower k[X] R F := .of_algebraMap_eq fun z ↦ by
    rw [IsScalarTower.algebraMap_apply k[X] L F, IsScalarTower.algebraMap_apply k[X] R L]
    rfl
  have hinj : Function.Injective (algebraMap k[X] R) := by
    have hi : Function.Injective (algebraMap k[X] L) :=
      (algebraMap K L).injective.comp (IsFractionRing.injective k[X] K)
    rw [IsScalarTower.algebraMap_eq k[X] R L] at hi
    exact fun x y e ↦ hi (congrArg (algebraMap R L) e)
  have : FaithfulSMul k[X] R := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.IsTorsionFree k[X] R := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : CharZero R := ⟨fun m n h ↦ Nat.cast_injective (R := K)
    ((algebraMap K L).injective (by simpa using congrArg (algebraMap R L) h))⟩
  have hclosed (x : F) (hx : IsAlgebraic L x) : x ∈ (algebraMap L F).range := by
    have h : x ∈ algebraicClosure (algebraicClosure K F) F := mem_algebraicClosure_iff.mpr hx
    rw [algebraicClosure.algebraicClosure_eq_bot] at h
    exact IntermediateField.mem_bot.mp h
  obtain ⟨x, hx⟩ := integral_generator k[X] K L R
  exact @prime_fibres_of_normalized k _ A R L F _ _ _ _ hDed _ hRF _ _ _ _ hfrac _ _ _ _ aR _
    ht ht' _ hclosed
    (prime_fibres_of_conductor hk x (denominator_of_generator k[X] K L R x hx))

/- An integral finite type algebra dominating the Hilbertian line has infinitely many
    prime scalar fibres. The fibres need not be zero-dimensional. -/
theorem prime_fibres (hk : Hilbertian k) (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k[X] A] [Algebra.FiniteType k[X] A]
    (hinj : Function.Injective (algebraMap k[X] A)) : {c : k | (fibre A c).IsPrime}.Infinite := by
  let K := FractionRing k[X]
  let F := FractionRing A
  have hi : Function.Injective (algebraMap k[X] F) := by
    rw [IsScalarTower.algebraMap_eq k[X] A F]
    exact (IsFractionRing.injective A F).comp hinj
  have : FaithfulSMul k[X] F := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  let := FractionRing.liftAlgebra k[X] F
  have := FractionRing.isScalarTower_liftAlgebra k[X] F
  have : Algebra.EssFiniteType A F := .of_isLocalization _ A⁰
  have : Algebra.EssFiniteType k[X] F := .comp k[X] A F
  have : Algebra.EssFiniteType K F := .of_comp k[X] K F
  have : CharZero K := ⟨fun m n h ↦ Nat.cast_injective (R := k[X])
    ((IsFractionRing.injective k[X] K) (by simpa using h))⟩
  exact relative_field_step hk A K F

/- For an essentially finite type domain, localization can remove a fibre but cannot
    introduce zero divisors in a nonempty prime fibre. -/
theorem prime_or_empty_fibres (hk : Hilbertian k) (B : Type u) [CommRing B] [IsDomain B]
    [Algebra k[X] B] [Algebra.EssFiniteType k[X] B] (hi : Function.Injective (algebraMap k[X] B)) :
    {c : k | fibre B c ≠ ⊤ → (fibre B c).IsPrime}.Infinite := by
  obtain ⟨A, M, hf, hl⟩ := (Algebra.essFiniteType_iff_exists_subalgebra k[X] B).mp
    (inferInstance : Algebra.EssFiniteType k[X] B)
  have hi' : Function.Injective (algebraMap k[X] A) := fun a b hab ↦ hi (congrArg Subtype.val hab)
  refine (prime_fibres hk A hi').mono ?_
  intro c hc hne
  have em : (fibre A c).map (algebraMap A B) = fibre B c := by
    rw [fibre_eq_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq k[X] A B, fibre_eq_map]
  rw [← em] at hne ⊢
  refine IsLocalization.isPrime_of_isPrime_disjoint M B _ hc (Set.disjoint_left.mpr ?_)
  intro x hx hx'
  exact hne (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx')
    (IsLocalization.map_units B (⟨x, hx⟩ : M)))

end MathlibExt.Hilbertian.Internal
