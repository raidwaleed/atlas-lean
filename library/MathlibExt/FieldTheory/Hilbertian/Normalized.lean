/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Hilbertian.Integral
import MathlibExt.RingTheory.GeometricFibres.SpreadingOut
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Prime fibres of finite type algebras over a Hilbertian line

Normalize the parameter line in the relative algebraic closure of its function field.
Over this new base generic integrality spreads to a nonempty open. The excluded divisors
lie over only finitely many scalar parameters. A finite extension of the original total
space carries the normalized parameter algebra, and fibrewise injectivity descends the
prime fibres back to the given algebra.
-/

@[expose] public section

open Polynomial
open scoped nonZeroDivisors

namespace MathlibExt.Hilbertian.Internal

universe u

variable {k : Type u} [Field k]

/- Exclude the image of the zero set of a nonzero element in a finite integral algebra. -/
private lemma avoid_finitely_many {R : Type*} [CommRing R] [IsDomain R] [Algebra k[X] R]
    [Module.Finite k[X] R] {r : R} (hr : r ≠ 0) :
    ∃ d : k[X], d ≠ 0 ∧ ∀ c : k, d.eval c ≠ 0 → (fibre R c).IsPrime → r ∉ fibre R c := by
  have he := Ideal.under_ne_bot_of_integral_mem (I := Ideal.span {r}) hr
    (Ideal.mem_span_singleton_self r) (Algebra.IsIntegral.isIntegral (R := k[X]) r)
  obtain ⟨d, hd, hd'⟩ := Set.not_subset.mp (show ¬
      (↑((Ideal.span {r}).under k[X]) : Set k[X]) ⊆ (↑(⊥ : Ideal k[X]) : Set k[X])
    from fun h ↦ he (le_bot_iff.mp h))
  have hd₀ : d ≠ 0 := fun e ↦ hd' (Ideal.mem_bot.mpr e)
  refine ⟨d, hd₀, fun c hc hp h ↦ ?_⟩
  have hdmem : algebraMap k[X] R d ∈ fibre R c :=
    (Ideal.span_singleton_le_iff_mem _).mpr h hd
  obtain ⟨a, b, hab⟩ := coprime_fibre hc
  have h₁ : (1 : R) ∈ fibre R c := by
    rw [← map_one (algebraMap k[X] R), ← hab, map_add, map_mul, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hdmem)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr h₁)

/- Adjoining the image of a finite algebra gives a finite extension even if one
    presents the image by all of its elements. -/
private lemma finite_enlargement {D A R F : Type*} [CommRing D] [CommRing A] [CommRing R]
    [CommRing F] [Algebra D R] [Module.Finite D R] [Algebra D F] [Algebra R F]
    [IsScalarTower D R F] [Algebra D A] [Algebra A F] [IsScalarTower D A F] :
    ∃ B : Subalgebra A F, Module.Finite A B ∧ ∀ r : R, algebraMap R F r ∈ B := by
  let j := IsScalarTower.toAlgHom D R F
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := D) (A := R)
  let B := Algebra.adjoin A (j '' (s : Set R))
  refine ⟨B, Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image j) ?_, ?_⟩
  · rintro _ ⟨r, _, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := D) r).map j).tower_top
  intro r
  have hle : (⊤ : Subalgebra D R) ≤ (B.restrictScalars D).comap j := by
    rw [← hs]
    exact Algebra.adjoin_le fun r hr ↦ Algebra.subset_adjoin (Set.mem_image_of_mem j hr)
  exact hle (show r ∈ (⊤ : Subalgebra D R) from Algebra.mem_top)

section Normalized

variable (A R L F : Type u) [CommRing A] [Algebra k[X] A]
  [Algebra.FiniteType k[X] A] [CommRing R] [IsDedekindDomain R] [Algebra k[X] R]
  [Module.Finite k[X] R] [CharZero R] [FaithfulSMul k[X] R]
  [Field L] [Algebra R L] [IsFractionRing R L]
  [Field F] [Algebra A F] [IsFractionRing A F] [Algebra L F]
  [Algebra R F] [Algebra k[X] F] [IsScalarTower R L F]
  [IsScalarTower k[X] R F] [IsScalarTower k[X] A F]

include L F R in
/- Prime fibres of the normalized base avoiding a further closed subset of the base
    lift to prime fibres on the total space. -/
lemma prime_fibres_of_normalized
    (hclosed : ∀ x : F, IsAlgebraic L x → x ∈ (algebraMap L F).range)
    (hprime : {c : k | (fibre R c).IsPrime}.Infinite) :
    {c : k | (fibre A c).IsPrime}.Infinite := by
  obtain ⟨B, hB, he⟩ := finite_enlargement (D := k[X]) (A := A) (R := R) (F := F)
  have hfi : FaithfulSMul B F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  have hfrac : IsFractionRing B F := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨a, b, _, h⟩ := IsFractionRing.div_surjective A x
    exact ⟨algebraMap A B a, algebraMap A B b, h.symm⟩
  let i : R →+* B := (algebraMap R F).codRestrict B.toSubring he
  let algRB := i.toAlgebra
  have hRF : IsScalarTower R B F := .of_algebraMap_eq fun _ ↦ rfl
  have hRB : IsScalarTower k[X] R B := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    apply Subtype.ext
    change algebraMap k[X] F a = algebraMap R F (algebraMap k[X] R a)
    exact IsScalarTower.algebraMap_apply _ _ _ _
  have hft : Algebra.FiniteType k[X] B := .trans (S := A) inferInstance inferInstance
  have hBR : Algebra.FiniteType R B := .of_restrictScalars_finiteType k[X] _ _
  obtain ⟨r, hr, hgood⟩ := @GeometricFibres.Internal.prime_fibres_on_open R B L F _ _ _ _ _
    algRB hBR _ _ _ _ _ _ _ _ hRF hfrac hclosed
  obtain ⟨d, hd, havoid⟩ := avoid_finitely_many (k := k) hr
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k[X] A
  have hi : Function.Injective (algebraMap A B) := fun a b h ↦
    IsFractionRing.injective A F (congrArg Subtype.val h)
  obtain ⟨g, hg, hcon⟩ := fibre_contraction (k := k) hi
  refine (hprime.sdiff ((finite_setOfPred_isRoot hd).union
    (finite_setOfPred_isRoot hg))).mono ?_
  rintro c ⟨hp, hc⟩
  have h₁ : fibre R c ≠ ⊥ := by
    exact mt Ideal.span_singleton_eq_bot.mp ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective k[X] R)).mpr (X_sub_C_ne_zero c))
  have h₂ := hgood _ hp h₁ (havoid c (fun e ↦ hc (.inl e)) hp)
  have hmap : (fibre R c).map (algebraMap R B) = fibre B c := by
    rw [fibre_eq_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq k[X] R B, fibre_eq_map]
  rw [hmap] at h₂
  change (fibre A c).IsPrime
  rw [← hcon c (fun e ↦ hc (.inr e))]
  exact h₂.comap _

end Normalized

end MathlibExt.Hilbertian.Internal
