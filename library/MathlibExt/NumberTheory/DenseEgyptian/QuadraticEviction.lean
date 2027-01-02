/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.ResidueEviction
import MathlibExt.NumberTheory.DenseEgyptian.TwoCofactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing a prime power with denominators quadratic in its size

The odd case uses two distinct cofactors; modulo two the only nonzero residue
needs one cofactor. Every output lies in its own lcm divisibility layer.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private theorem even_cofactors {q : ℕ} (hq : 4 ≤ q) (he : Even q) (a : ZMod 2) :
    ∃ M : Finset ℕ, M.card ≤ 1 ∧ (∀ m ∈ M, q ≤ 5 * m ∧ m < q ∧ ¬2 ∣ m) ∧
      (∑ m ∈ M, (m : ZMod 2)⁻¹) = a := by
  by_cases ha : a = 0
  · exact ⟨∅, by simp, by simp, by simp [ha]⟩
  have ha₁ : a = 1 := (by decide +kernel : ∀ z : ZMod 2, z ≠ 0 → z = 1) a ha
  obtain ⟨r, hr⟩ := he
  have hm : ((q - 1 : ℕ) : ZMod 2) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff _ 1 _).mpr
    change (q - 1) % 2 = 1 % 2
    omega
  refine ⟨{q - 1}, by simp, ?_, ?_⟩
  · intro m h
    rw [mem_singleton.mp h]
    omega
  · simp [hm, ha₁]

private theorem pick_cofactors {q : ℕ} (hq : 4 ≤ q) (a : ZMod q.minFac) :
    ∃ M : Finset ℕ, (Odd q → M.card = 2) ∧ (Even q → M.card ≤ 1) ∧
      (∀ m ∈ M, q ≤ 5 * m ∧ m < q ∧ ¬q.minFac ∣ m) ∧
      (∑ m ∈ M, (m : ZMod q.minFac)⁻¹) = a := by
  rcases Nat.even_or_odd q with he | ho
  · have h₂ := (Nat.minFac_eq_two_iff q).mpr (even_iff_two_dvd.mp he)
    revert a
    rw [h₂]
    intro a
    obtain ⟨M, hc, hmem, hs⟩ := even_cofactors hq he a
    exact ⟨M, fun h ↦ False.elim (Nat.not_odd_iff_even.mpr he h), fun _ ↦ hc, hmem, hs⟩
  · have h₅ : 5 ≤ q := by obtain ⟨s, hs⟩ := ho; omega
    obtain ⟨M, hc, hmem, hs⟩ := exists_two_cofactors h₅ ho (Nat.minFac_prime (by omega))
      (Nat.minFac_dvd q) a
    refine ⟨M, fun _ ↦ hc, fun he ↦ False.elim (Nat.not_odd_iff_even.mpr he ho), ?_, hs⟩
    intro m hm
    obtain ⟨h₁, h₂, h₃⟩ := hmem m hm
    exact ⟨by omega, h₂, h₃⟩

/-- If `q = j+1 ≥ 4` is a prime power and the reduced denominator of `r` divides the lcm
through `q`, subtracting reciprocals of a finite set `U` lowers the threshold to `j`.
Each denominator `n` satisfies `q² ≤ 5n`, `n ≤ q²`, and divides the lcm through `q` but
not the one through `j`. There are two denominators for odd `q` and at most one for even `q`.

Source: [G. Martin, *Denser Egyptian fractions* (pp. 249–250, Lemma 15)][martin2000denser]. -/
public theorem exists_quadratic_eviction {j : ℕ} (h₄ : 4 ≤ j + 1) (hq : IsPrimePow (j + 1))
    (r : ℚ) (hr : r.den ∣ (j + 1).lcmUpto) : ∃ U : Finset ℕ,
    (Odd (j + 1) → U.card = 2) ∧ (Even (j + 1) → U.card ≤ 1) ∧
    (∀ n ∈ U, (j + 1) ^ 2 ≤ 5 * n ∧ n ≤ (j + 1) ^ 2 ∧ n ∣ (j + 1).lcmUpto ∧ ¬n ∣ j.lcmUpto) ∧
    (r - ∑ n ∈ U, (1 : ℚ) / n).den ∣ j.lcmUpto := by
  let q := j + 1
  have hq₀ : 0 < q := Nat.succ_pos _
  obtain ⟨a, ha⟩ := exists_eviction_residue hq r hr
  obtain ⟨M, hodd, heven, hM, hsum⟩ := pick_cofactors h₄ a
  have hd {m : ℕ} (hm : m ∈ M) : m ∣ q.lcmUpto ∧ ¬q.minFac ∣ m := by
    obtain ⟨hl, hu, hnd⟩ := hM m hm
    exact ⟨dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, hu.le⟩), hnd⟩
  let e : ℕ ↪ ℕ := ⟨fun m ↦ q * m, fun _ _ h ↦ Nat.mul_left_cancel hq₀ h⟩
  refine ⟨M.map e, fun h ↦ (card_map _).trans (hodd h), fun h ↦ (card_map _).le.trans (heven h),
    ?_, ?_⟩
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    obtain ⟨hl, hu, _⟩ := hM m hm
    refine ⟨?_, ?_, (cofactor_product_layer hq (hd hm).1 (hd hm).2)⟩
    · change q ^ 2 ≤ 5 * (q * m)
      simpa only [pow_two, mul_left_comm q 5 m] using Nat.mul_le_mul_left q hl
    · change q * m ≤ q ^ 2
      rw [pow_two]
      exact Nat.mul_le_mul_left q hu.le
  · rw [sum_map]
    exact ha M (fun m hm ↦ hd hm) hsum

end MathlibExt.NumberTheory.DenseEgyptian
