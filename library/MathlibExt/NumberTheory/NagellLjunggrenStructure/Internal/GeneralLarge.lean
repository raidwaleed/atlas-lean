/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveLarge

open scoped ComplexConjugate
open Finset Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Two points of the square have the same phase; their difference gives the relation.
private theorem square_relation {l : ℕ} (hl : 0 < l) {α β : ℂ}
    (hα : α ^ l = 1) (hβ : β ^ l = 1) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs + b.natAbs ≤ 2 * l.sqrt ∧ α ^ a * β ^ b = 1 := by
  classical
  let box := range (l.sqrt + 1) ×ˢ range (l.sqrt + 1)
  let f : ℕ × ℕ → ℂ := fun ij ↦ α ^ ij.1 * β ^ ij.2
  have hcard : (nthRootsFinset l (1 : ℂ)).card < box.card := by
    simp only [box, nthRootsFinset_def, card_product, card_range]
    exact ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _)).trans_lt (Nat.lt_succ_sqrt l)
  have hmap : Set.MapsTo f box (nthRootsFinset l (1 : ℂ)) := by
    intro ij _
    apply (mem_nthRootsFinset hl _).mpr
    dsimp [f]
    rw [mul_pow, pow_right_comm α, pow_right_comm β, hα, hβ, one_pow, one_pow, one_mul]
  obtain ⟨⟨i, j⟩, hij, ⟨k, m⟩, hkm, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  simp only [box, mem_product, mem_range, ne_eq, Prod.mk.injEq] at hij hkm hne
  refine ⟨(i : ℤ) - k, (j : ℤ) - m, by omega, by omega, ?_⟩
  have ha : α ≠ 0 := by rintro rfl; simp [hl.ne'] at hα
  have hb : β ≠ 0 := by rintro rfl; simp [hl.ne'] at hβ
  simp only [zpow_sub₀ ha, zpow_sub₀ hb, zpow_natCast, div_mul_div_comm]
  exact (div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))).mpr he

private theorem exponent_room {s p l : ℕ} (hp : 5 ≤ p) (hlarge : (2 * p) ^ p < l)
    (hs : s ≤ 2 * l.sqrt) : 2 * s < l ∧ (s + (p - 1)) * (p - 1) ≤ l := by
  have hd : 4 * p ≤ l.sqrt := by
    rw [Nat.le_sqrt']
    calc
      (4 * p) ^ 2 ≤ ((2 * p) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) _
      _ = (2 * p) ^ 4 := by rw [← pow_mul]
      _ ≤ (2 * p) ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ l := hlarge.le
  have hroom : (s + (p - 1)) * (p - 1) ≤ l := by
    calc
      _ ≤ 3 * l.sqrt * p := Nat.mul_le_mul (by omega) (by omega)
      _ = l.sqrt * (3 * p) := by ring
      _ ≤ l.sqrt * l.sqrt := Nat.mul_le_mul_left _ (by omega)
      _ ≤ l := Nat.sqrt_le _
  have hlow := Nat.mul_le_mul_left (s + (p - 1)) (show 2 ≤ p - 1 by omega)
  exact ⟨by omega, hroom⟩

private theorem weight_lt_square {X W p l s : ℕ} (hx : 2 ≤ X) (hw : 2 ≤ W) (hp : 5 ≤ p)
    (he : W ^ l ≤ (X + 1) ^ (p - 1)) (hs : (s + (p - 1)) * (p - 1) ≤ l) :
    W ^ s * 2 ^ (p - 3) < (X - 1) ^ 2 := by
  have hbound : W ^ s * 2 ^ (p - 1) ≤ X + 1 := by
    calc
      _ ≤ W ^ s * W ^ (p - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
      _ = W ^ (s + (p - 1)) := (pow_add _ _ _).symm
      _ ≤ X + 1 := by
        apply (Nat.pow_le_pow_iff_left (by omega : p - 1 ≠ 0)).mp
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by omega) hs).trans he
  rw [show p - 1 = p - 3 + 2 by omega, pow_add, ← mul_assoc, show (2 : ℕ) ^ 2 = 4 by rfl] at hbound
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (X - 1)
  omega

-- A small monomial at one place, with the trivial bounds at all remaining places.
public theorem general_large {X W l p : ℕ} {z u v : ℂ} (hx : 2 ≤ X) (hw : 2 ≤ W) (hp : 5 ≤ p)
    (hl : l.Prime) (hlarge : (2 * p) ^ p < l) (he : W ^ l ≤ (X + 1) ^ (p - 1))
    (hz : ‖z‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu' : u ^ l = ((X : ℂ) - z) / ((X : ℂ) - conj z))
    (hv' : v ^ l = ((X : ℂ) - z ^ 2) / ((X : ℂ) - conj (z ^ 2))) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      (W : ℝ) ^ (a.natAbs + b.natAbs) * ‖u ^ a * v ^ b - 1‖ ^ 2 * 2 ^ (p - 3) < 1 := by
  have hx' : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X from hx)
  obtain ⟨α, t, hα, eu, ht⟩ := exists_phase hx' hl.pos hz hu'
  obtain ⟨β, r, hβ, ev, hr⟩ := exists_phase hx' hl.pos (by rw [norm_pow, hz, one_pow]) hv'
  obtain ⟨a, b, hab, hs, hrel⟩ := square_relation hl.pos hα hβ
  obtain ⟨hshort, hroom⟩ := exponent_room hp hlarge hs
  have hsmall := small_at_first hx' hl.pos hu hv eu ev ht hr hshort hrel
  have hwt := weight_lt_square hx hw hp he hroom
  have hreal : (W : ℝ) ^ (a.natAbs + b.natAbs) * 2 ^ (p - 3) < ((X : ℝ) - 1) ^ 2 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ X)]
    exact_mod_cast hwt
  refine ⟨a, b, hab, ?_⟩
  calc
    _ ≤ (W : ℝ) ^ (a.natAbs + b.natAbs) * (1 / ((X : ℝ) - 1)) ^ 2 * 2 ^ (p - 3) := by gcongr
    _ < 1 := by
      have hx0 := sub_pos.mpr hx'
      field_simp
      linarith only [hreal]

end MetaMathlibExt.NagellLjunggrenStructure.Internal
