/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import MathlibExt.NumberTheory.KummerRestrictedRamification

/-!
# Tests for `MathlibExt.NumberTheory.KummerRestrictedRamification`

For every finite set `S` of natural numbers, one finite extension of `ℚ` in `ℂ` contains every
quadratic field in `ℂ` whose discriminant has all its prime divisors in `S`. So there are only
finitely many such quadratic fields.
-/

public section

open IsDedekindDomain NumberField

/-- For every finite set `S` of natural numbers, one finite extension of `ℚ` in `ℂ` contains every
quadratic field in `ℂ` whose discriminant has all its prime divisors in `S`. -/
theorem exists_forall_quadraticField_le (S : Finset ℕ) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M), Module.finrank ℚ M = 2 →
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr M → p ∈ S) → M ≤ L := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  let S' : Set (HeightOneSpectrum ℤ) := {v | ∃ p ∈ S, v.asIdeal = Ideal.span {(p : ℤ)}}
  have hS' : S'.Finite := by
    refine Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
      ((S.finite_toSet.image fun p : ℕ ↦ Ideal.span {(p : ℤ)}).subset ?_)
      fun v _ w _ h ↦ HeightOneSpectrum.ext h
    rintro _ ⟨v, ⟨p, hp, hv⟩, rfl⟩
    exact ⟨p, hp, hv.symm⟩
  obtain ⟨L, hL, -, -, h⟩ := exists_finiteDimensional_forall_le (R := ℤ) (Ω := ℂ) hζ hS'
  refine ⟨L, hL, fun M _ h₂ hM ↦ ?_⟩
  have : Algebra.IsQuadraticExtension ℚ M := ⟨h₂⟩
  have hcard : Nat.card Gal(M/ℚ) = 2 := (IsGalois.card_aut_eq_finrank ℚ M).trans h₂
  refine h M inferInstance (.of_isCyclic ℚ M) (hcard ▸ Group.exponent_dvd_nat_card)
    fun v hv ↦ ?_
  obtain ⟨p, hp⟩ : ∃ p : ℕ, v.asIdeal = Ideal.span {(p : ℤ)} := by
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal v.asIdeal).principal
    exact ⟨a.natAbs, by rw [ha, Int.span_natAbs]⟩
  have hp' : Prime (p : ℤ) := by
    rw [← Ideal.span_singleton_prime, ← hp]
    · exact v.isPrime
    · intro h₀
      exact v.ne_bot (hp.trans (Ideal.span_singleton_eq_bot.2 h₀))
  rw [hp, ← not_dvd_discr_iff_isUnramifiedIn M _ hp']
  exact fun h₃ ↦ hv ⟨p, hM p (Nat.prime_iff_prime_int.2 hp') h₃, hp⟩

example (S : Finset ℕ) :
    {M : IntermediateField ℚ ℂ | ∃ _ : NumberField M, Module.finrank ℚ M = 2 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr M → p ∈ S}.Finite := by
  obtain ⟨L, _, h⟩ := exists_forall_quadraticField_le S
  have : Finite (IntermediateField ℚ L) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ L
      (Field.exists_primitive_element ℚ L)
  refine (Set.finite_range (IntermediateField.lift : IntermediateField ℚ L → _)).subset ?_
  rintro M ⟨hM, h₂, h₃⟩
  exact ⟨IntermediateField.restrict (h M hM h₂ h₃), IntermediateField.lift_restrict _⟩
