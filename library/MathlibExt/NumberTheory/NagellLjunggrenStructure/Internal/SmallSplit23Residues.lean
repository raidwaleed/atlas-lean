/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit
import Mathlib.Tactic.Ring

noncomputable section
open NumberField Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit

variable {X c W : ℕ} {L : Type*} [Field L]

-- The basic ratio, evaluated at a nontrivial 23rd root.
@[expose] public def frac (X : ℕ) (z : L) := ((X : L) - z) / ((X : L) - z⁻¹)

public lemma diff_ne [CharZero L] (hx : 2 ≤ X) {z : L} (hz : z ^ 23 = 1) :
    (X : L) - z ≠ 0 := by
  intro h
  have hpow := (congrArg (· ^ 23) (sub_eq_zero.mp h)).trans hz
  exact (Nat.one_lt_pow (by decide : 23 ≠ 0) hx).ne' (by exact_mod_cast hpow)

public lemma frac_ne [CharZero L] (hx : 2 ≤ X) {z : L} (hz : z ^ 23 = 1) : frac X z ≠ 0 :=
  div_ne_zero (diff_ne hx hz) (diff_ne hx (by rw [inv_pow, hz, inv_one]))

private lemma ratio_cancel {z : L} (hz : z ^ 23 = 1) {i : ℕ} (hi : i ≤ 23) :
    frac X (z ^ (23 - i)) = (frac X (z ^ i))⁻¹ := by
  have he : z ^ (23 - i) = (z ^ i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le hi, hz]
  rw [he, frac, frac, inv_div, inv_inv]

private def rest : Finset ℕ := {3, 4, 6, 8, 9, 12, 13, 16, 18}

-- The two half-sets meet at 1 and -2. Away from these two indices, negation
-- exchanges the two sets, so the other conjugate pairs cancel.
private lemma carry_product [CharZero L] (hx : 2 ≤ X) {ζ : L} (hz : IsPrimitiveRoot ζ 23) :
    (∏ i ∈ halfSet 23 (1, 9), frac X (ζ ^ i)) *
      (∏ i ∈ halfSet 23 (5, 7), frac X (ζ ^ i)) = (frac X ζ / frac X (ζ ^ 2)) ^ 2 := by
  let s := rest.image (23 - ·)
  have h₁ : halfSet 23 (1, 9) = insert 1 (insert 21 rest) := by decide
  have h₂ : halfSet 23 (5, 7) = insert 1 (insert 21 s) := by unfold s; decide
  have hrest : ∀ i ∈ rest, i ≤ 23 := by decide
  have hprod : (∏ i ∈ s, frac X (ζ ^ i)) = (∏ i ∈ rest, frac X (ζ ^ i))⁻¹ := by
    have hinj : Set.InjOn (23 - ·) (rest : Set ℕ) := by
      intro i hi j hj hij
      have := hrest i hi
      have := hrest j hj
      dsimp at hij
      omega
    rw [show s = rest.image (23 - ·) from rfl, prod_image hinj, ← prod_inv_distrib]
    exact prod_congr rfl fun i hi => ratio_cancel hz.pow_eq_one (hrest i hi)
  have hne : (∏ i ∈ rest, frac X (ζ ^ i)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact frac_ne hx (by rw [pow_right_comm, hz.pow_eq_one, one_pow])
  have hinv : frac X (ζ ^ 21) = (frac X (ζ ^ 2))⁻¹ :=
    ratio_cancel hz.pow_eq_one (by decide : 2 ≤ 23)
  rw [h₁, h₂, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by unfold s; decide), prod_insert (by unfold s; decide), hprod,
    hinv, pow_one, div_eq_mul_inv]
  generalize ∏ i ∈ rest, frac X (ζ ^ i) = P at hne ⊢
  rw [← mul_assoc (frac X ζ) _ P, ← mul_assoc (frac X ζ) _ P⁻¹,
    mul_mul_mul_comm _ P _ P⁻¹, mul_inv_cancel₀ hne, mul_one, ← pow_two]

variable [NumberField L] [IsCyclotomicExtension {23} ℚ L]

private lemma step_cube (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) {ζ : L} (hz : IsPrimitiveRoot ζ 23) :
    ∃ v : L, v ^ 3 = frac X ζ / frac X (ζ ^ 2) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [← Nat.geomSum_eq hx] at he
  have hhalf (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 23)
      (hcard : (halfSet 23 (a, b)).card * 2 = 23 - 1) :
      ∃ v : L, v ^ 3 = ∏ i ∈ halfSet 23 (a, b), frac X (ζ ^ i) := by
    refine half_quotient (by decide) hc Nat.prime_three (by decide) he hz ha hb hab _ ?_ hcard
    intro i hi
    obtain ⟨hir, hsel⟩ := mem_filter.mp hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.mp hir
    exact ⟨hi1, hi2, _, _, of_decide_eq_true hsel⟩
  obtain ⟨u, hu⟩ := hhalf 1 9 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, hv⟩ := hhalf 5 7 (by decide) (by decide) (by decide) (by decide)
  apply extract (u := u * v) (by decide) (by decide : Nat.Coprime 2 3)
  rw [mul_pow, hu, hv, carry_product hx hz]

-- All the translates indexed by powers of two are in the same class modulo cubes.
public lemma pow_two_cube (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) {ζ : L} (hz : IsPrimitiveRoot ζ 23) (k : ℕ) :
    ∃ v : L, v ^ 3 = frac X ζ / frac X (ζ ^ (2 ^ k)) := by
  induction k with
  | zero => exact ⟨1, by simp [div_self (frac_ne hx hz.pow_eq_one)]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have hp := hz.pow_of_coprime (2 ^ k) ((show Nat.Coprime 2 23 by decide).pow_left k)
    obtain ⟨u, hu⟩ := step_cube hx hc he hp
    refine ⟨v * u, ?_⟩
    rw [mul_pow, hv, hu, div_mul_div_cancel₀ (frac_ne hx hp.pow_eq_one),
      pow_succ (2 : ℕ), pow_mul]

-- The square of an automorphism acts on the roots by a quadratic residue mod 23.
public lemma square_aut_cube (hx : 2 ≤ X) (hc : c = 1 ∨ c = 23)
    (he : (X ^ 23 - 1) / (X - 1) = c * W ^ 3) {ζ : L} (hz : IsPrimitiveRoot ζ 23)
    (σ : L ≃+* L) : ∃ v : L, v ^ 3 = frac X ζ / frac X (σ (σ ζ)) := by
  obtain ⟨j, hj, hζ⟩ := hz.eq_pow_of_pow_eq_one (show σ ζ ^ 23 = 1 by
    rw [← map_pow, hz.pow_eq_one, map_one])
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (hz.map_of_injective σ.injective).ne_one (by decide) (hζ.symm.trans (pow_zero _))
  have hqr : ∀ i : Fin 23, i.val ≠ 0 → ∃ k : Fin 11, i.val * i.val % 23 = 2 ^ k.val % 23 :=
    by decide
  obtain ⟨k, hk⟩ := hqr ⟨j, hj⟩ hj0
  have hpow : σ (σ ζ) = ζ ^ (2 ^ k.val) := by
    rw [← hζ, map_pow, ← hζ, ← pow_mul]
    exact pow_eq_pow_of_modEq (show j * j ≡ 2 ^ k.val [MOD 23] from hk) hz.pow_eq_one
  rw [hpow]
  exact pow_two_cube hx hc he hz k.val

end MetaMathlibExt.NagellLjunggrenStructure.Internal.SmallSplit
