/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPackingBound
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPackingCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {r X W c l : ℕ} {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {r} ℚ L] {ζ : L}

private theorem pack_bound (hr : r.Prime) (hr5 : 5 ≤ r) (hx : 256 ≤ X) (hw : 1 ≤ W)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ)
    (U : ℕ → L) (hU : ∀ i ∈ Icc 1 (r / 2), U i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹))
    (s : ℕ) (hcard : l < 1 + 2 * s * (r / 2) + s * (s - 1) * (r / 2) * (r / 2 - 1)) :
    1 ≤ (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3) ∧
    (c = 1 → (r : ℝ) ≤ (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3)) := by
  obtain ⟨ω, hω⟩ := choose_phases hr hx hl.pos hz φ U hU
  obtain ⟨a, ha, hw', hp⟩ := packed_relation hl.pos ω (fun i hi => (hω i hi).1) hcard
  exact pack_of_relation hr hr5 hx hw hc hl hl3 he hz φ U hU s ω hω a ha hw' hp

public theorem pack_bound_two (hr : r.Prime) (hr5 : 5 ≤ r) (hx : 256 ≤ X) (hw : 1 ≤ W)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ)
    (U : ℕ → L) (hU : ∀ i ∈ Icc 1 (r / 2), U i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹))
    (hcard : l < 1 + 2 * (r / 2) * (r / 2 + 1)) :
    1 ≤ (W : ℝ) ^ 4 * (84 / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3) ∧
    (c = 1 → (r : ℝ) ≤ (W : ℝ) ^ 4 * (84 / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (r - 3)) := by
  have h := pack_bound hr hr5 hx hw hc hl hl3 he hz φ U hU 2 (by
    generalize r / 2 = h at hcard ⊢
    cases h <;> simp at hcard ⊢ <;> nlinarith)
  norm_num at h
  exact h

private lemma square_bound {s d : ℕ} (hx : 256 ≤ X) (hl : 3 ≤ l) (hs : 42 * s ≤ 10 * l)
    (he : 1 ≤ (W : ℝ) ^ (2 * s) * (42 * s / (10 * (l : ℝ) * X)) ^ 2 * 2 ^ (d - 2)) :
    X ^ 2 ≤ W ^ (2 * s) * 2 ^ (d - 2) := by
  have hX : (0 : ℝ) < X := by positivity
  have hL : (0 : ℝ) < l := by positivity
  let e := 42 * (s : ℝ) / (10 * l * X)
  have hsmall : e * X ≤ 1 := by
    unfold e
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hX.le
  have hsq : (e * X) ^ 2 ≤ 1 := pow_le_one₀ (by unfold e; positivity) hsmall
  have ht : (X : ℝ) ^ 2 ≤ (W : ℝ) ^ (2 * s) * 2 ^ (d - 2) := by
    calc
      _ ≤ ((W : ℝ) ^ (2 * s) * e ^ 2 * 2 ^ (d - 2)) * X ^ 2 :=
        le_mul_of_one_le_left (by positivity) he
      _ = (W : ℝ) ^ (2 * s) * 2 ^ (d - 2) * (e * X) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsq
  exact_mod_cast ht

private lemma cutoff_contradiction {s d k : ℕ} (hd : 6 ≤ d) (hw : 16 ≤ W)
    (hk : d ≤ 8 * k) (hs : (s + k) * d ≤ l) (hW : W ^ l ≤ 2 * X ^ d)
    (hX : X ^ 2 ≤ W ^ (2 * s) * 2 ^ (d - 2)) : False := by
  have hup : W ^ (2 * s * d) * W ^ (2 * k * d) ≤ W ^ (2 * s * d) * 2 ^ (2 + (d - 2) * d) := by
    calc
      _ = W ^ (2 * ((s + k) * d)) := by rw [← pow_add]; congr 1; ring
      _ ≤ W ^ (2 * l) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 hs)
      _ = (W ^ l) ^ 2 := by rw [mul_comm 2 l, pow_mul]
      _ ≤ (2 * X ^ d) ^ 2 := Nat.pow_le_pow_left hW _
      _ = 2 ^ 2 * (X ^ 2) ^ d := by rw [mul_pow, pow_right_comm X]
      _ ≤ 2 ^ 2 * (W ^ (2 * s) * 2 ^ (d - 2)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
      _ = _ := by rw [mul_pow, pow_add, pow_mul W (2 * s), pow_mul 2 (d - 2)]; ac_rfl
  have hpow := Nat.le_of_mul_le_mul_left hup (pow_pos (show 0 < W by omega) _)
  have hlower : 2 ^ (d * d) ≤ W ^ (2 * k * d) := by
    calc
      _ ≤ 2 ^ (4 * (2 * k * d)) := Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_right d hk).trans_eq (by ring))
      _ = 16 ^ (2 * k * d) := by rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]
      _ ≤ _ := Nat.pow_le_pow_left hw _
  have hexp : 2 + (d - 2) * d < d * d := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right d hd
    omega
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp).not_ge (hlower.trans hpow)

public theorem pack_cutoff (hr : r.Prime) (hr7 : 7 ≤ r) (hx : 256 ≤ X) (hw : 16 ≤ W)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl3 : 3 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) (hz : IsPrimitiveRoot ζ r) (φ : L →+* ℂ)
    (U : ℕ → L) (hU : ∀ i ∈ Icc 1 (r / 2), U i ^ l = ((X : L) - ζ ^ i) / ((X : L) - (ζ ^ i)⁻¹))
    (hW : W ^ l ≤ 2 * X ^ (r - 1)) : l < (r - 1) * ((r - 1 + 7) / 8 + 2) := by
  let d := r - 1
  let k := (d + 7) / 8
  let s := l / d - k
  let h := r / 2
  have hd : 6 ≤ d := by omega
  have hd' : d = 2 * h := by
    obtain ⟨_, _⟩ := hr.odd_of_ne_two (by omega)
    omega
  have hpos : 0 < d := by omega
  by_contra! hlt
  have hlo : k + 2 ≤ l / d := (Nat.le_div_iff_mul_le hpos).mpr ((mul_comm _ _).le.trans hlt)
  have hs : 2 ≤ s := by omega
  have hsd : (s + k) * d ≤ l := by
    rw [show s + k = l / d by omega]
    exact Nat.div_mul_le_self _ _
  have hcard : l < 1 + 2 * s * h + s * (s - 1) * h * (h - 1) := by
    have hss : 2 ≤ s * (s - 1) := hs.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hkh : k + 1 ≤ h - 1 := by omega
    calc
      l < (s + k + 1) * d := (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
      _ = 2 * s * h + 2 * h * (k + 1) := by rw [hd']; ring
      _ ≤ _ := Nat.add_le_add (by omega) (Nat.mul_le_mul (Nat.mul_le_mul_right h hss) hkh)
  have hsmall : 42 * s ≤ 10 * l := by
    have h6 := Nat.mul_le_mul_left (s + k) hd
    omega
  have hbound := (pack_bound hr (by omega) hx (by omega) hc hl hl3 he hz φ U hU s hcard).1
  exact cutoff_contradiction hd hw (by omega) hsd hW (square_bound hx hl3 hsmall hbound)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
