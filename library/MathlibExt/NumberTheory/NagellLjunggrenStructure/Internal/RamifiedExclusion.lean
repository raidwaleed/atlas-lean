/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCube
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedSplit
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem lower {x p : ℕ} (hx : 2 ≤ x) (hp29 : 29 ≤ p) (hd : p ∣ x - 1) : 30 ≤ x := by
  have := Nat.le_of_dvd (show 0 < x - 1 by omega) hd
  omega

private theorem ramified_last {x y p k l : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (hp29 : 29 ≤ p) (hd : p ∣ x - 1) (hl : l = 3 ∨ l = 5) (hk : 0 < k)
    (hbig : l ^ (3 * p ^ 2) < x ^ (k * p ^ 2))
    (h : (x ^ (k * p ^ 3) - 1) / (x - 1) = y ^ l) : False := by
  obtain ⟨w, hw⟩ := ramified_split hx hk hp (by omega) hd rfl h 2 (by decide)
  have he : p ∣ x ^ (k * p ^ 2) - 1 := by
    have hh := ((Nat.modEq_iff_dvd' (show 1 ≤ x by omega)).mpr hd).pow (k * p ^ 2)
    rw [one_pow] at hh
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ x (by omega))).mp hh
  rw [← pow_mul x k] at hw
  exact Pure.no_pure_ramified hp hp29 hl hbig he hw

public theorem no_fifth_ramified {x y p : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (hp29 : 29 ≤ p) (hd : p ∣ x - 1) : (x ^ (p ^ 5) - 1) / (x - 1) ≠ y ^ 5 := by
  intro h
  have ht := lower hx hp29 hd
  have hbig : 5 ^ 3 < x ^ (p ^ 2) := by
    have := Nat.pow_le_pow_right (by omega : 0 < x) (show 2 ≤ p ^ 2 from
      (show 2 ≤ p by omega).trans (Nat.le_pow (by decide)))
    exact (show 5 ^ 3 < 30 ^ 2 by decide).trans_le ((Nat.pow_le_pow_left ht 2).trans this)
  apply ramified_last (k := p ^ 2) (y := y) hx hp hp29 hd (.inr rfl) (by positivity)
  · rw [pow_mul, pow_mul x]
    exact Nat.pow_lt_pow_left hbig (by positivity)
  · rwa [← pow_add]

public theorem no_cube_ramified {x y p : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (hp29 : 29 ≤ p) (hd : p ∣ x - 1) : (x ^ (p ^ 3) - 1) / (x - 1) ≠ y ^ 3 := by
  intro h
  apply ramified_last (k := 1) (y := y) hx hp hp29 hd (.inl rfl) (by decide)
  · rw [one_mul, pow_mul]
    exact Nat.pow_lt_pow_left ((show 3 ^ 3 < 30 by decide).trans_le (lower hx hp29 hd))
      (by positivity)
  · rwa [one_mul]

end MetaMathlibExt.NagellLjunggrenStructure.Internal
