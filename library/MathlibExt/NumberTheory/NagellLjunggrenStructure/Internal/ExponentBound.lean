/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralSplit
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralLarge
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralNorm
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeSplit
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

open NumberField Finset
open scoped NumberField
namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem geom_bounds {X : ℕ} (hx : 2 ≤ X) (k : ℕ) :
    2 * k + 1 ≤ ∑ i ∈ range (k + 1), X ^ i ∧
      ∑ i ∈ range (k + 1), X ^ i ≤ (X + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', pow_succ (X + 1)]
    simp only [pow_succ', ← mul_sum, pow_zero]
    have hu := Nat.one_le_pow k (X + 1) (by omega)
    constructor
    · have ht := Nat.mul_le_mul hx ih.1
      omega
    · have ht := Nat.mul_le_mul_left X ih.2
      nlinarith only [ht, hu]

private theorem prime_factor_bounds {X p W c l : ℕ} (hx : 2 ≤ X) (hp : 2 ≤ p)
    (hc : c = 1 ∨ c = p) (he : (X ^ p - 1) / (X - 1) = c * W ^ l) :
    2 ≤ W ∧ W ^ l ≤ (X + 1) ^ (p - 1) := by
  have h := geom_bounds hx (p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.geomSum_eq hx, he] at h
  refine ⟨?_, (Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans h.2⟩
  by_contra! h1
  have hu := Nat.mul_le_mul (show c ≤ p by omega) (Nat.pow_le_pow_left (show W ≤ 1 by omega) l)
  rw [one_pow] at hu
  omega

private theorem normalized {L : Type*} [Field L] [NumberField L] {x y : 𝓞 L}
    (hy : y ≠ 0) (ψ : L →+* ℂ) (h : ‖ψ (x : L)‖ = ‖ψ (y : L)‖) :
    ‖ψ (x : L) / ψ (y : L)‖ = 1 := by
  have hy' : (y : L) ≠ 0 := by
    intro e
    exact hy (RingOfIntegers.coe_injective (e.trans (map_zero (algebraMap (𝓞 L) L)).symm))
  rw [norm_div, h, div_self (norm_ne_zero_iff.mpr ((map_ne_zero ψ).mpr hy'))]

private theorem exponent_bound {p X W c l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 2 ≤ X)
    (hc : c = 1 ∨ c = p) (hl : l.Prime) (he : (X ^ p - 1) / (X - 1) = c * W ^ l) :
    l ≤ (2 * p) ^ p := by
  by_contra! hlarge
  obtain ⟨hw, hu⟩ := prime_factor_bounds hx hp.two_le hc he
  let L := CyclotomicField p ℚ
  let : NeZero p := ⟨hp.ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  let φ := Classical.choice (inferInstance : Nonempty (L →+* ℂ))
  obtain ⟨σ, x, y, z, hy, hxy, hcross, habs, hz, h₁, h₂⟩ :=
    general_split hp hp5 hx hc hl hlarge he L φ
  have hy0 : y ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℤ)).mp
    (Int.natAbs_pos.mp (by rw [hy]; omega))
  let ψ := φ.comp σ.toRingHom
  obtain ⟨a, b, hab, hsmall⟩ := general_large hx hw hp5 hl hlarge hu hz
    (normalized hy0 φ (habs φ)) (normalized hy0 ψ (habs ψ)) h₁ h₂
  exact hsmall.not_ge (general_mono_norm hp5 L φ σ hw hy hxy hcross habs hab)

public theorem exponent_bound_of_dvd {x y n p l : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : p ∣ n) (hl : l.Prime)
    (h : (x ^ n - 1) / (x - 1) = y ^ l) : l ≤ (2 * p) ^ p := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  rw [mul_comm p k] at h
  obtain ⟨c, w, hc, he⟩ := prime_split hx hk hp (by omega) h
  exact exponent_bound hp hp5 (hx.trans (Nat.le_pow hk)) hc hl he

end MetaMathlibExt.NagellLjunggrenStructure.Internal
