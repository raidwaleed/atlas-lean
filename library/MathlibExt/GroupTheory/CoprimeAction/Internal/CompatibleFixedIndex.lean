/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Triviality of a coprime action with at most nine fixed-subgroup cosets

Let an automorphism of a finite group preserve a `3`-subgroup `U` and have period dividing an
odd prime coprime to `|U|`. A map to nine values for which equal values at `x, y ∈ U` imply
that `x * y⁻¹` is fixed bounds the index of the fixed subgroup in `U` by nine. This index is
a power of three congruent to one modulo the prime, so the automorphism fixes `U` pointwise.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal

open Subgroup

private lemma one_of_small_three_power {r m : ℕ} [Fact r.Prime] (hr : Odd r) (hle : 3 ^ m ≤ 9)
    (h : 3 ^ m ≡ 1 [MOD r]) : 3 ^ m = 1 := by
  have hm : m ≤ 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mp hle
  have hd : r ∣ 3 ^ m - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp h.symm
  have hnd : ¬ r ∣ 2 := (Fact.out : r.Prime).coprime_iff_not_dvd.mp
    (Nat.coprime_two_right.mpr hr)
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
  · rfl
  · exact (hnd hd).elim
  · exact (hnd ((Fact.out : r.Prime).dvd_of_dvd_pow (show r ∣ 2 ^ 3 from hd))).elim

/- Let `b` preserve a finite `3`-subgroup `U` and have period dividing an odd prime coprime to
`|U|`. If `U` admits a map to nine values such that `b` fixes `x * y⁻¹` whenever `x` and `y`
have equal values, then `b` fixes `U` pointwise. -/
theorem fixed_of_nine_values {G : Type} [Group G] [Finite G] {r : ℕ} [Fact r.Prime]
    (U : Subgroup G) (b : MulAut G) (hU : IsPGroup 3 U) (hs : ∀ x ∈ U, b x ∈ U)
    (hr : Odd r) (hco : Nat.Coprime r (Nat.card U)) (hb : b ^ r = 1)
    (F : U → Fin 3 × Fin 3)
    (hF : ∀ x y : U, F x = F y → b ((x : G) * (y : G)⁻¹) = (x : G) * (y : G)⁻¹) :
    ∀ x ∈ U, b x = x := by
  classical
  let H : Subgroup U := (b.toMonoidHom.eqLocus (MonoidHom.id G)).subgroupOf U
  have hle : H.index ≤ 9 := by
    let φ : U ⧸ H → Fin 3 × Fin 3 := fun x => F x.out⁻¹
    have hi : Function.Injective φ := by
      intro x y h
      have hxy : x.out⁻¹ * y.out ∈ H := by
        have he := hF x.out⁻¹ y.out⁻¹ h
        rw [Subgroup.coe_inv, Subgroup.coe_inv, inv_inv] at he
        exact he
      exact (QuotientGroup.out_eq' x).symm.trans
        ((QuotientGroup.eq.mpr hxy).trans (QuotientGroup.out_eq' y))
    rw [index_eq_card]
    simpa using Nat.card_le_card_of_injective φ hi
  let f : U → U := fun x => ⟨b x, hs _ x.2⟩
  have hpow (n : ℕ) (x : U) : ((f^[n] x : U) : G) = (b ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih]
  have hid : f^[r ^ 1] = id := by
    funext x
    apply Subtype.ext
    rw [hpow, pow_one, hb, MulAut.one_apply]
    rfl
  let _ := Fintype.ofFinite U
  have hcard : Nat.card U ≡ Nat.card H [MOD r] := by
    have he : Function.fixedPoints f = (H : Set U) := by
      ext x
      exact ⟨fun h => congrArg Subtype.val (show f x = x from h), fun h => Subtype.ext h⟩
    have h := Equiv.Perm.card_fixedPoints_modEq hid
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, he] at h
    exact h
  have hmod : H.index ≡ 1 [MOD r] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (hco.coprime_dvd_right H.card_subgroup_dvd_card).gcd_eq_one
    rwa [card_mul_index, mul_one]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m, hm⟩ := hU.index H
  have ht : H = ⊤ := index_eq_one.mp (hm.trans (one_of_small_three_power hr (hm ▸ hle) (hm ▸ hmod)))
  exact fun x hx => show (⟨x, hx⟩ : U) ∈ H by rw [ht]; exact mem_top _

end MathlibExt.GroupTheory.CoprimeAction.Internal
