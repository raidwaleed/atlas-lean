/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveFrame
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveSplit
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveLarge
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDiagonal
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveNorm
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeSplit
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Algebra.Ring.GeomSum

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private def phiFive (x : ℕ) := x ^ 4 + x ^ 3 + x ^ 2 + x + 1

private theorem fifth_check (X W c : ℕ) (hx : 2 ≤ X) (hc : c = 1 ∨ c = 5)
    (he : phiFive X = c * W ^ 5) : 200 ≤ X := by
  by_contra! h
  have htab : ∀ t : Fin 200, 2 ≤ t.val → ∀ d : Fin 6, d.val = 1 ∨ d.val = 5 →
      let n := phiFive t.val
      d.val * Nat.nthRoot 5 (n / d.val) ^ 5 ≠ n := by decide +kernel
  have hd := htab ⟨X, h⟩ hx ⟨c, by omega⟩ hc
  change c * Nat.nthRoot 5 (phiFive X / c) ^ 5 ≠ phiFive X at hd
  rw [he, Nat.mul_div_cancel_left _ (by omega : 0 < c), Nat.nthRoot_pow (by decide)] at hd
  exact hd rfl

private theorem phiFive_avoid (X : ℕ) {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    ¬p ^ 2 ∣ phiFive X := by
  have ht : ∀ i : Fin 8, i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 →
      ∀ j : Fin (i.val ^ 2), ¬i.val ^ 2 ∣ phiFive j.val := by decide +kernel
  have hxp : X ≡ X % (p ^ 2) [MOD p ^ 2] := (Nat.mod_modEq _ _).symm
  have hq : phiFive X ≡ phiFive (X % (p ^ 2)) [MOD p ^ 2] :=
    ((((hxp.pow 4).add (hxp.pow 3)).add (hxp.pow 2)).add hxp).add (Nat.ModEq.refl 1)
  exact fun hd => ht ⟨p, by omega⟩ hp ⟨_, Nat.mod_lt X (pow_pos (by omega : 0 < p) 2)⟩
    ((hq.dvd_iff dvd_rfl).mp hd)

private theorem five_size {X W c l : ℕ} (hx : 2 ≤ X) (hc : c = 1 ∨ c = 5)
    (hl5 : 5 ≤ l) (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) :
    11 ≤ W ∧ (l = 5 → 200 ≤ X) ∧ (7 ≤ l → 50 ≤ X) := by
  have hw : 11 ≤ W := by
    by_contra! h
    by_cases hw1 : W ≤ 1
    · have hlo := Nat.pow_le_pow_left hx 4
      have hhi := Nat.mul_le_mul (show c ≤ 5 by omega) (Nat.pow_le_pow_left hw1 l)
      rw [one_pow] at hhi
      omega
    obtain ⟨p, hp, hd⟩ : ∃ p : ℕ, (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) ∧ p ∣ W := by
      by_cases h2 : 2 ∣ W
      · exact ⟨2, by omega, h2⟩
      by_cases h3 : 3 ∣ W
      · exact ⟨3, by omega, h3⟩
      exact ⟨W, by omega, dvd_rfl⟩
    apply phiFive_avoid X hp
    change _ ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1
    rw [he]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hd 2).trans (Nat.pow_dvd_pow W (by omega))) c
  refine ⟨hw, fun e => fifth_check X W c hx hc (e ▸ he), fun hl7 => ?_⟩
  by_contra! h
  have hu : X ≤ 49 := by omega
  have hlo := Nat.pow_le_pow_left hw 7
  have hhi := Nat.pow_le_pow_right (show 0 < W by omega) hl7
  have hh : W ^ l ≤ c * W ^ l := Nat.le_mul_of_pos_left _ (by omega)
  have := Nat.pow_le_pow_left hu 4
  have := Nat.pow_le_pow_left hu 3
  have := Nat.pow_le_pow_left hu 2
  omega

private theorem no_five {X W c l : ℕ} (hx : 2 ≤ X) (hc : c = 1 ∨ c = 5)
    (hl : l.Prime) (hl5 : 5 ≤ l) (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) : False := by
  obtain ⟨F⟩ := frame_exists
  obtain ⟨b, hb, ha⟩ := five_split F hx hc hl hl5 he
  obtain ⟨hw, h5, h7⟩ := five_size hx hc hl5 he
  apply five_norm F hw hc hb
  by_cases h : l = 5
  · subst l
    exact five_diagonal (h5 rfl) hw hc he ha
  have h6 : l ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hl)
  have hl7 : 7 ≤ l := by omega
  exact Or.inl (five_large (h7 hl7) hw hc hl hl7 he ha)

public theorem five_exclusion {x y n l : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n) (hl : l.Prime)
    (hl5 : 5 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l) : ¬ 5 ∣ n := by
  rintro ⟨k, rfl⟩
  have hk : 0 < k := by omega
  rw [mul_comm 5 k] at h
  obtain ⟨c, w, hc, he⟩ := prime_split hx hk Nat.prime_five (by decide) h
  have hxk := hx.trans (Nat.le_pow hk)
  rw [← Nat.geomSum_eq hxk] at he
  apply no_five (W := w) hxk hc hl hl5
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    add_comm, add_assoc, add_left_comm] using he

end MetaMathlibExt.NagellLjunggrenStructure.Internal
