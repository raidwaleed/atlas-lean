/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Int.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenCassels
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenProduct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenReduction

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- A common prime divisor would have to be p. But p divides X + 1,
-- whereas the sum of length d divides X - 1.
private theorem prime_part {x d p u l : ℕ} (hx : 2 ≤ x) (hX : 2 ≤ x ^ d)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hd : p ∣ x ^ d + 1)
    (hu : (x ^ (d * p) - 1) / (x - 1) = u ^ l) :
    ∃ U : ℕ, ((x ^ d) ^ p - 1) / (x ^ d - 1) = U ^ l := by
  let X := x ^ d
  let a := (X - 1) / (x - 1)
  let b := ∑ i ∈ range p, X ^ i
  have hX1 : 1 ≤ X := le_trans (by decide) hX
  have ha : a * (x - 1) = X - 1 := Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one x d)
  have hprod : b * a = u ^ l := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < x - 1)
    rw [mul_assoc, ha, ← hu, Nat.div_mul_cancel (Nat.sub_one_dvd_pow_sub_one x (d * p)), pow_mul]
    exact geom_sum_mul_of_one_le hX1 p
  have hmod : b ≡ p [MOD X - 1] := by
    simpa [b] using (Nat.ModEq.sum (s := range p) (f := fun i => X ^ i) (g := fun i => 1 ^ i)
      fun i _ => (Nat.modEq_sub hX1).pow i)
  have hnd : ¬p ∣ X - 1 := by
    intro h
    change p ∣ X + 1 at hd
    rw [show X + 1 = X - 1 + 2 by omega] at hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right h).mpr hd)
    omega
  have hc : Nat.Coprime b (X - 1) := hmod.gcd_eq.trans (hp.coprime_iff_not_dvd.mpr hnd)
  have hca : Nat.Coprime b a := hc.of_dvd_right ⟨x - 1, ha.symm⟩
  rw [← Nat.geomSum_eq hX]
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hca) hprod

public theorem even_exclusion {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (h3 : ¬3 ∣ n) (h4 : ¬4 ∣ n) (h5 : ¬5 ∣ n) : ¬2 ∣ n := by
  intro h2
  obtain ⟨m, u, v, rfl, hm, ho, -, hv, hu, he, hl5⟩ :=
    even_reduction hx hy hn hl hl3 h h3 h4 h5 h2
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨d, hmd⟩ := hpm
  rw [mul_comm] at hmd
  have hop := (Nat.odd_mul.mp (show Odd (d * p) from hmd ▸ ho)).2
  have hp7 : 7 ≤ p := by
    have hp3 : p ≠ 3 := by rintro rfl; apply h3; rw [hmd]; omega
    have hp5 : p ≠ 5 := by rintro rfl; apply h5; rw [hmd]; omega
    have := hp.two_le
    have := Nat.odd_iff.mp hop
    omega
  have hd : d ≠ 0 := by rintro rfl; simp at hmd; omega
  have hX : 2 ≤ x ^ d := hx.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < x) (show 1 ≤ d by omega))
  rw [hmd, pow_mul] at he
  rw [hmd] at hu
  have hpX : p ∣ x ^ d + 1 := by
    simpa only [hp.minFac_eq] using
      even_minFac_dvd hX hv hp.two_le hop hl (hl.odd_of_ne_two (by omega)) he
  obtain ⟨U, hU⟩ := prime_part hx hX hp hp7 hpX hu
  exact even_prime_exclusion hX hv hp hp7 hl hl5 hU he

end MetaMathlibExt.NagellLjunggrenStructure.Internal
