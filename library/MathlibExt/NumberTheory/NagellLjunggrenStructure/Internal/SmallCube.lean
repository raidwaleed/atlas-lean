/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubePhase
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeSplit
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallPowersCheck
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.SmallSplit23

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Here r ≡ 5 modulo 6. The small-base check gives both X ≥ 256 and X ≥ 2·11^(r/6),
-- the bounds needed for the two phase counts.
private theorem cube_obstruction {r X W c : ℕ} (hr : r.Prime) (hx : 2 ≤ X)
    (hr' : r = 11 ∨ r = 17 ∨ r = 23) (hc : c = 1 ∨ c = r)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ 3) : False := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨hx', hx23⟩ := small_cube_check hx hr' hc he
  let K := CyclotomicField r ℚ
  have : IsCyclotomicExtension {r} ℚ K := CyclotomicField.isCyclotomicExtension r ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {r} ℚ K
  have hz := IsCyclotomicExtension.zeta_spec r ℚ K
  let z := IsCyclotomicExtension.zeta r ℚ K
  have hex : ∃ U : K, U ^ 3 = ((X : K) - z) / ((X : K) - z⁻¹) := by
    by_cases h23 : r = 23
    · subst r
      exact split_twenty_three_cube hx hc he K hz
    · exact small_split (by simp; omega) hx hc Nat.prime_three le_rfl (by omega)
        (fun h => (h23 h).elim) he K hz
  obtain ⟨U, hu⟩ := hex
  apply no_single_cube hr (by omega) (by omega) ⟨hx', ?_⟩ K hz hu
  rcases hr' with rfl | rfl | rfl
  · exact (by decide : 2 * 11 ^ (11 / 6) ≤ 256).trans hx'
  · exact (by decide : 2 * 11 ^ (17 / 6) ≤ 256).trans hx'
  · exact hx23 rfl

public theorem small_cube {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 7 ≤ n.minFac) : 29 ≤ n.minFac := by
  by_contra! hlt
  have h6 := cube_minFac_mod hx hy hn h hm
  have hr : n.minFac = 11 ∨ n.minFac = 17 ∨ n.minFac = 23 := by omega
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  rw [hk, mul_comm] at h
  obtain ⟨c, W, hc, he⟩ := prime_split hx hk' hp (by omega) h
  exact cube_obstruction hp (hx.trans (Nat.le_self_pow hk'.ne' x)) hr hc he

end MetaMathlibExt.NagellLjunggrenStructure.Internal
