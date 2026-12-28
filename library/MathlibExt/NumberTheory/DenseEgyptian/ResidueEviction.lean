/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.NumberTheory.DenseEgyptian.LcmEviction
public import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residue criterion for removing a prime-power threshold

Over the common denominator `lcm(1,…,q)`, the transition to the previous lcm
requires divisibility of the new numerator by just the prime underlying `q`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

private theorem cofactor_sum {q D : ℕ} (hq : 0 < q) (hD : 0 < D) (M : Finset ℕ)
    (hm : ∀ m ∈ M, m ∣ D) :
    (∑ m ∈ M, (1 : ℚ) / (q * m : ℕ)) = (∑ m ∈ M, D / m : ℕ) / ((q : ℚ) * D) := by
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro m hmem
  have hm₀ : m ≠ 0 := fun h ↦ hD.ne' (by simpa [h] using hm m hmem)
  have he : (↑(D / m) : ℚ) * m = D := by exact_mod_cast Nat.div_mul_cancel (hm m hmem)
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination -(q : ℚ) * he

private theorem cancel_at_common_den {p K q D : ℕ} [Fact p.Prime] (hp : 0 < p) (hK : 0 < K)
    (hq : 0 < q) (hD : 0 < D) (hL : q * D = K * p) (z : ℤ) (M : Finset ℕ)
    (hm : ∀ m ∈ M, m ∣ D ∧ ¬p ∣ m)
    (hcong : (D : ZMod p) * (∑ m ∈ M, (m : ZMod p)⁻¹) = z) :
    ((z : ℚ) / ((K : ℚ) * p) - ∑ m ∈ M, (1 : ℚ) / (q * m : ℕ)).den ∣ K := by
  let T := ∑ m ∈ M, D / m
  have hd : (T : ZMod p) = D * ∑ m ∈ M, (m : ZMod p)⁻¹ := by
    rw [mul_sum, show T = ∑ m ∈ M, D / m from rfl, Nat.cast_sum]
    apply sum_congr rfl
    intro m hmem
    rw [← div_eq_mul_inv]
    apply (eq_div_iff ((ZMod.natCast_eq_zero_iff _ _).not.mpr (hm m hmem).2)).mpr
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hm m hmem).1]
  have hz₀ : ((z - (T : ℤ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, hd, hcong, sub_self]
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz₀
  have hv' : (z : ℚ) - T = p * (v : ℚ) := by exact_mod_cast hv
  have hL' : (q : ℚ) * D = K * p := by exact_mod_cast hL
  rw [cofactor_sum hq hD M (fun m h ↦ (hm m h).1), hL']
  apply (den_dvd_iff_repr hK).mpr
  refine ⟨v, ?_⟩
  change (z : ℚ) / _ - T / _ = _
  rw [← sub_div, hv', mul_comm (K : ℚ) p]
  field_simp

/-- If `q = j + 1` is a prime power, `m` divides the lcm through `q`, and `q.minFac ∤ m`,
then `qm` divides that lcm but not the lcm through `j`. -/
public theorem cofactor_product_layer {j m : ℕ} (hq : IsPrimePow (j + 1))
    (hm : m ∣ (j + 1).lcmUpto) (hnd : ¬(j + 1).minFac ∣ m) :
    (j + 1) * m ∣ (j + 1).lcmUpto ∧ ¬(j + 1) * m ∣ j.lcmUpto := by
  have hcop := ((Nat.minFac_prime hq.ne_one).coprime_iff_not_dvd.mpr hnd).pow_left
    ((j + 1).factorization (j + 1).minFac)
  rw [hq.minFac_pow_factorization_eq] at hcop
  have hself : j + 1 ∣ (j + 1).lcmUpto := dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  refine ⟨hcop.mul_dvd_of_dvd_of_dvd hself hm, ?_⟩
  intro h
  have hj : 0 < j := by have h := hq.one_lt; omega
  have hbad := (dvd_lcmUpto_iff hj).mp (dvd_refl _) (j + 1) hq ((Nat.dvd_mul_right ..).trans h)
  omega

/-- Given a prime power `q = j + 1` and a rational with reduced denominator dividing
`lcm(1,…,q)`, there is a residue modulo the underlying prime such that every set of cofactors
whose inverses sum to it removes the threshold `q`. Each cofactor must divide the lcm through
`q` and be coprime to its prime. No bound on the cofactor set's cardinality is asserted. -/
public theorem exists_eviction_residue {j : ℕ} (hq : IsPrimePow (j + 1)) (r : ℚ)
    (hr : r.den ∣ (j + 1).lcmUpto) : ∃ a : ZMod (j + 1).minFac, ∀ M : Finset ℕ,
      (∀ m ∈ M, m ∣ (j + 1).lcmUpto ∧ ¬(j + 1).minFac ∣ m) →
      (∑ m ∈ M, (m : ZMod (j + 1).minFac)⁻¹) = a →
      (r - ∑ m ∈ M, (1 : ℚ) / ((j + 1) * m : ℕ)).den ∣ j.lcmUpto := by
  let q := j + 1
  let p := q.minFac
  let K := j.lcmUpto
  let D := q.lcmUpto / q
  have hp : p.Prime := Nat.minFac_prime hq.ne_one
  let primeMod : Fact p.Prime := ⟨hp⟩
  have hq₀ : 0 < q := Nat.succ_pos j
  have hqH : q ∣ q.lcmUpto := dvd_lcm (f := id) (mem_Icc.mpr ⟨hq₀, le_rfl⟩)
  have hdprod : q * D = q.lcmUpto := Nat.mul_div_cancel' hqH
  have hD : 0 < D := Nat.pos_of_ne_zero fun h ↦ (Nat.lcmUpto_ne_zero q) (by
    simpa [h] using hdprod.symm)
  have hK : 0 < K := Nat.lcmUpto_pos j
  have hjump : q.lcmUpto = K * p := by simp [q, K, p, lcmUpto_succ_ratio j, hq]
  have hpD : ¬p ∣ D := by
    intro h
    have he : q * p = p ^ (q.factorization p + 1) := by
      rw [pow_succ]; exact congrArg (· * p) hq.minFac_pow_factorization_eq.symm
    have hpq : IsPrimePow (q * p) := he ▸ hp.isPrimePow.pow (Nat.succ_ne_zero _)
    have hd := Nat.mul_dvd_mul_left q h
    rw [hdprod] at hd
    have hle := (dvd_lcmUpto_iff hq₀).mp (dvd_refl _) _ hpq hd
    exact (not_le_of_gt (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hq₀)) hle
  obtain ⟨z, hz⟩ := (den_dvd_iff_repr (Nat.lcmUpto_pos q)).mp hr
  refine ⟨(z : ZMod p) / D, ?_⟩
  intro M hM ha
  rw [hz, hjump, Nat.cast_mul]
  apply cancel_at_common_den (p := p) hp.pos hK hq₀ hD (hdprod.trans hjump) _ M
  · intro m hm
    have hd := (cofactor_product_layer hq (hM m hm).1 (hM m hm).2).1
    change q * m ∣ q.lcmUpto at hd
    rw [← hdprod] at hd
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hq₀ hd, (hM m hm).2⟩
  · rw [ha]
    field_simp [(ZMod.natCast_eq_zero_iff D p).not.mpr hpD]

end MathlibExt.NumberTheory.DenseEgyptian
