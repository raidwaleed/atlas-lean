/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Weakly nil clean rings

Each element of a weakly nil clean ring is a nilpotent plus or minus an idempotent.
The sign can depend on the element. In a product ring it must work in both coordinates.
-/

namespace MathlibExt

/-- A surjective unital homomorphism of commutative rings sends a weakly nil clean ring
onto a weakly nil clean ring, without any condition on the kernel. -/
public theorem weakNilClean_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (h : ∀ x : R, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (x = v + e ∨ x = v - e)) :
    ∀ y : S, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (y = v + e ∨ y = v - e) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨v, e, hv, he, hx⟩ := h x
  refine ⟨f v, f e, hv.map f, he.map f, ?_⟩
  rcases hx with rfl | rfl
  · exact Or.inl (map_add f v e)
  · exact Or.inr (map_sub f v e)

/-- The field `ZMod 3` is weakly nil clean, but its direct square is not. -/
public theorem weakNilClean_three_product :
    (∀ x : ZMod 3, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (x = v + e ∨ x = v - e)) ∧
    ¬ ∀ x : ZMod 3 × ZMod 3, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧
      (x = v + e ∨ x = v - e) := by
  constructor
  · intro x
    have cases₃ : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases cases₃ x with rfl | rfl | rfl
    · exact ⟨0, 0, .zero, .zero, Or.inl (zero_add 0).symm⟩
    · exact ⟨0, 1, .zero, .one, Or.inl (zero_add 1).symm⟩
    · exact ⟨0, 1, .zero, .one, Or.inr (by decide)⟩
  · intro h
    obtain ⟨v, e, hv, he, hx | hx⟩ := h (1, 2)
    · have h₂ : (2 : ZMod 3) = v.2 + e.2 := congrArg Prod.snd hx
      have hv₂ : v.2 = 0 := (hv.map (RingHom.snd _ _)).eq_zero
      have he₂ : e.2 = 0 ∨ e.2 = 1 := (he.map (RingHom.snd _ _)).eq_zero_or_one
      rcases he₂ with h | h <;> rw [hv₂, h] at h₂ <;> exact absurd h₂ (by decide)
    · have h₁ : (1 : ZMod 3) = v.1 - e.1 := congrArg Prod.fst hx
      have hv₁ : v.1 = 0 := (hv.map (RingHom.fst _ _)).eq_zero
      have he₁ : e.1 = 0 ∨ e.1 = 1 := (he.map (RingHom.fst _ _)).eq_zero_or_one
      rcases he₁ with h | h <;> rw [hv₁, h] at h₁ <;> exact absurd h₁ (by decide)

/-- If every element of an ideal `I` of a commutative ring `R` is nilpotent, then `R` is
weakly nil clean exactly when `R ⧸ I` is. The exponents need not be uniform. -/
public theorem weakNilClean_quotient_nil_iff {R : Type*} [CommRing R] (I : Ideal R)
    (hI : ∀ x ∈ I, IsNilpotent x) :
    (∀ x : R, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (x = v + e ∨ x = v - e)) ↔
    ∀ y : R ⧸ I, ∃ v e, IsNilpotent v ∧ IsIdempotentElem e ∧ (y = v + e ∨ y = v - e) := by
  refine ⟨weakNilClean_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ?_⟩
  intro h x
  obtain ⟨v, e, hv, he, hx⟩ := h (Ideal.Quotient.mk I x)
  obtain ⟨a, ha, rfl⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk I)
    (by rw [Ideal.mk_ker]; exact hI) e (Ideal.Quotient.mk_surjective e) he
  have liftNil (w : R) (hw : Ideal.Quotient.mk I w = v) : IsNilpotent w := by
    obtain ⟨n, hn⟩ := hv
    apply IsNilpotent.of_pow (m := n)
    apply hI
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, hw, hn]
  rcases hx with hx | hx
  · refine ⟨x - a, a, liftNil _ ?_, ha, Or.inl (sub_add_cancel x a).symm⟩
    rw [map_sub, hx, add_sub_cancel_right]
  · refine ⟨x + a, a, liftNil _ ?_, ha, Or.inr (add_sub_cancel_right x a).symm⟩
    rw [map_add, hx, sub_add_cancel]

end MathlibExt
