/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.FermatPsp
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.NumberTheory.StrongPseudoprime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import MathlibExt.NumberTheory.FermatPseudoprimeBaseCount
import MathlibExt.NumberTheory.StrongPseudoprimeBaseCount

/-!
# Subgroup criterion for strong pseudoprime bases

For an odd composite integer `n > 1`, the units `u` of `ZMod n` for which `n` is a strong
pseudoprime to base `u` form a subgroup of `(ZMod n)ˣ` if and only if either some prime divisor
`p ∣ n` satisfies `p % 4 = 3`, or `n` is a prime power. Equivalently, the number of strong
pseudoprime bases `1 ≤ b < n` divides the number of Fermat pseudoprime bases `1 ≤ b < n`, and
equivalently the least 2-adic valuation of `p - 1` over prime divisors `p ∣ n` is `1` or `n` has
a unique prime factor.

## Proof outline

* `(1) → (2)`: Any subgroup `H ≤ (ZMod n)ˣ` of strong pseudoprime bases lies inside the kernel
  of `u ↦ u ^ (n - 1)`, whose cardinality equals the Fermat pseudoprime base count; Lagrange's
  theorem gives divisibility.
* `(2) → (3)`: Comparing Monier's formula (`card_strongPseudoprime_bases`) and the Fermat base
  count (`card_fermatPsp_bases_eq_prod_gcd`) cancels the common odd part and forces
  `1 + ∑ i < v, 2 ^ (r * i)` to divide a power of `2`, which fails whenever `v ≥ 2` and `r ≥ 2`.
* `(3) → (1)`: When `v = 1`, a prime `p ≡ 3 (mod 4)` divides `n`, so `-1` is not a square modulo
  `n` and the strong pseudoprime units are the preimage of `{1, -1}` under `u ↦ u ^ d`. When
  `r = 1`, `(ZMod n)ˣ` is cyclic and every Fermat pseudoprime unit is a strong pseudoprime base.
* `(3) ↔ (4)`: Every prime factor `p` of an odd `n` is odd, so `(p - 1).factorization 2 ≥ 1`, with
  equality iff `p % 4 = 3`; and `n.primeFactors.card = 1 ↔ IsPrimePow n`.

## References

* Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024), Article A23,
  Theorem 4.
-/

namespace MetaMathlibExt

private theorem one_le_least_two_val {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    1 ≤ sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) := by
  obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hn
  refine le_csInf ⟨_, ⟨q, hq, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp2 : 2 ∣ p - 1 := by
    have := Nat.odd_iff.mp hp_odd
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization
    (by have := hp_prime.one_lt; omega)).mp hp2

private theorem strong_pow_pred_eq_one {n : ℕ} {b : ZMod n}
    (h : IsStrongPseudoprime n b) : b ^ (n - 1) = 1 := by
  obtain ⟨-, -, -, k, d, hkd, -, hb⟩ := h
  rcases hb with hb | ⟨i, hi, hb⟩
  · rw [hkd, mul_comm, pow_mul, hb, one_pow]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
    rw [hkd, hm, pow_add, pow_succ,
      show 2 ^ i * 2 * 2 ^ m * d = (2 ^ i * d) * 2 * 2 ^ m by ring,
      pow_mul, pow_mul, hb, neg_one_sq, one_pow]

private theorem dvd_of_subgroup {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime)
    (hH : ∃ H : Subgroup (ZMod n)ˣ,
      ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n)) :
    {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard := by
  obtain ⟨H, hH⟩ := hH
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  let K : Subgroup (ZMod n)ˣ := (powMonoidHom (α := (ZMod n)ˣ) (n - 1)).ker
  have hHK : H ≤ K := by
    intro u hu
    rw [MonoidHom.mem_ker]
    change u ^ (n - 1) = 1
    exact Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact strong_pow_pred_eq_one ((hH u).mp hu))
  have hcardH :
      {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard = Nat.card H := by
    let B : Set ℕ := {b | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}
    have hpow (b : B) : (b.val : ZMod n) ^ (n - 1) = 1 :=
      strong_pow_pred_eq_one b.prop.2.2
    have hu (b : B) : IsUnit (b.val : ZMod n) :=
      IsUnit.of_pow_eq_one (hpow b) (by omega)
    refine Nat.card_congr
      { toFun := fun b => ⟨(hu b).unit, (hH _).mpr (by
          simpa only [IsUnit.unit_spec] using b.prop.2.2)⟩
        invFun := fun u => ⟨(u.val : ZMod n).val, ?_⟩
        left_inv := fun b => Subtype.ext (by
          change ((hu b).unit : ZMod n).val = b.val
          rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt b.prop.2.1])
        right_inv := fun u => Subtype.ext (Units.ext (by
          rw [IsUnit.unit_spec, ZMod.natCast_zmod_val])) }
    have hpos : 1 ≤ (u.val : ZMod n).val := by
      have := (ZMod.val_eq_zero (u.val : ZMod n)).not.mpr u.val.ne_zero
      omega
    refine ⟨hpos, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact (hH u.val).mp u.prop
  have hcardK :
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard = Nat.card K := by
    let B : Set ℕ := {b | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}
    have hpow (b : B) : (b.val : ZMod n) ^ (n - 1) = 1 :=
      (Nat.probablePrime_iff_zmod_one n (by have := b.prop.1; omega)).mp b.prop.2.2.1
    have hu (b : B) : IsUnit (b.val : ZMod n) :=
      IsUnit.of_pow_eq_one (hpow b) (by omega)
    refine Nat.card_congr
      { toFun := fun b => ⟨(hu b).unit, by
          rw [MonoidHom.mem_ker]
          change (hu b).unit ^ (n - 1) = 1
          exact Units.ext (by
            rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one]
            exact hpow b)⟩
        invFun := fun u => ⟨(u.val : ZMod n).val, ?_⟩
        left_inv := fun b => Subtype.ext (by
          change ((hu b).unit : ZMod n).val = b.val
          rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt b.prop.2.1])
        right_inv := fun u => Subtype.ext (Units.ext (by
          rw [IsUnit.unit_spec, ZMod.natCast_zmod_val])) }
    have hpos : 1 ≤ (u.val : ZMod n).val := by
      have := (ZMod.val_eq_zero (u.val : ZMod n)).not.mpr u.val.ne_zero
      omega
    refine ⟨hpos, ZMod.val_lt _, ?_, hcomp, hn⟩
    rw [Nat.probablePrime_iff_zmod_one n (by omega), ZMod.natCast_zmod_val]
    have hu_mem : (u.val : (ZMod n)ˣ) ∈ K := u.prop
    rw [MonoidHom.mem_ker] at hu_mem
    change u.val ^ (n - 1) = 1 at hu_mem
    simpa [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu_mem
  rw [hcardH, hcardK]
  exact Subgroup.card_dvd_of_le hHK

private theorem gcd_odd_parts_local {a b i d : ℕ} (hb : Odd b) (hd : Odd d) :
    (2 ^ a * b).gcd (2 ^ i * d) = 2 ^ min i a * d.gcd b := by
  have hpow : (2 ^ a).gcd (2 ^ i) = 2 ^ min i a := by
    rcases le_total i a with h | h
    · rw [min_eq_left h, Nat.gcd_eq_right (pow_dvd_pow 2 h)]
    · rw [min_eq_right h, Nat.gcd_eq_left (pow_dvd_pow 2 h)]
  rw [((Nat.coprime_two_left.mpr hd).pow_left i).gcd_mul,
    ((Nat.coprime_two_left.mpr hd).pow_left a).gcd_mul_left_cancel,
    mul_comm (2 ^ a) b, ((Nat.coprime_two_right.mpr hb).pow_right i).gcd_mul_left_cancel,
    hpow, Nat.gcd_comm b d]

private theorem leastVal_or_card_of_dvd {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime)
    (hodd : Odd n)
    (hdvd : {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
      {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard) :
    sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ∨
      n.primeFactors.card = 1 := by
  let r := n.primeFactors.card
  let v := sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ))
  let P := ∏ p ∈ n.primeFactors, Nat.gcd (ordCompl[2] (n - 1)) (ordCompl[2] (p - 1))
  have hr_pos : 0 < r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hv_pos : 1 ≤ v := one_le_least_two_val hn hodd
  have hP_cop : Nat.Coprime 2 P := by
    refine Nat.coprime_prod_right_iff.mpr fun p _ => ?_
    exact (Nat.coprime_ordCompl Nat.prime_two (by omega : n - 1 ≠ 0)).of_dvd_right
      (Nat.gcd_dvd_left _ _)
  have hP_pos : 0 < P := (Nat.coprime_two_left.mp hP_cop).pos
  have hR_rat := card_strongPseudoprime_bases hn hcomp hodd
  dsimp only at hR_rat
  have hratio : (2 : ℚ) ^ r ≠ 1 := (one_lt_pow₀ (by norm_num) hr_pos.ne').ne'
  dsimp only [r] at hratio
  rw [mul_comm _ n.primeFactors.card, pow_mul, ← geom_sum_eq hratio] at hR_rat
  have hR_rat' : ({b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard : ℚ) =
      (((1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i) * P : ℕ) : ℚ) := by
    push_cast [P]
    exact hR_rat
  have hR_eq : {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard =
      (1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i) * P := by
    exact_mod_cast hR_rat'
  let S := ∑ p ∈ n.primeFactors, min ((p - 1).factorization 2) ((n - 1).factorization 2)
  have hF_eq : {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard = 2 ^ S * P := by
    rw [card_fermatPsp_bases_eq_prod_gcd hn hcomp]
    have hterm : ∀ p ∈ n.primeFactors, Nat.gcd (n - 1) (p - 1) =
        2 ^ min ((p - 1).factorization 2) ((n - 1).factorization 2) *
          Nat.gcd (ordCompl[2] (n - 1)) (ordCompl[2] (p - 1)) := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hb : Odd (ordCompl[2] (n - 1)) :=
        Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega))
      have hd : Odd (ordCompl[2] (p - 1)) :=
        Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two
          (by have := hp_prime.one_lt; omega))
      conv_lhs =>
        rw [← Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2,
          ← Nat.ordProj_mul_ordCompl_eq_self (p - 1) 2]
      exact (gcd_odd_parts_local hb hd).trans (by rw [Nat.gcd_comm])
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hR_eq, hF_eq] at hdvd
  have hM_dvd : 1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i ∣ 2 ^ S :=
    (mul_dvd_mul_iff_right hP_pos.ne').mp hdvd
  by_contra! hboth
  have hv2 : 2 ≤ v := by omega
  have hr2 : 2 ≤ r := by omega
  let q := 1 + ∑ i ∈ Finset.range (v - 1), (2 ^ r) ^ i * 2 ^ (r - 1)
  have hM_eq : 1 + ∑ i ∈ Finset.range v, (2 ^ r) ^ i = 2 * q := by
    have hv_succ : v = (v - 1) + 1 := by omega
    conv_lhs => rw [hv_succ, Finset.sum_range_succ']
    have hpow_r : ∀ i, (2 ^ r) ^ (i + 1) = 2 * ((2 ^ r) ^ i * 2 ^ (r - 1)) := by
      intro i
      have hr_succ : r = (r - 1) + 1 := by omega
      rw [pow_succ]
      conv_lhs => rhs; rw [hr_succ, pow_succ']
      ring
    simp_rw [hpow_r, ← Finset.mul_sum]
    dsimp only [q]
    rw [pow_zero]
    ring
  have hq_odd : Odd q := by
    have h2sum : 2 ∣ ∑ i ∈ Finset.range (v - 1), (2 ^ r) ^ i * 2 ^ (r - 1) := by
      refine Finset.dvd_sum fun i _ => ?_
      exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
    obtain ⟨m, hm⟩ := h2sum
    exact ⟨m, by dsimp only [q]; rw [hm]; ring⟩
  have hq_gt : 1 < q := by
    have h0 : 2 ^ (r - 1) ≤ ∑ i ∈ Finset.range (v - 1), (2 ^ r) ^ i * 2 ^ (r - 1) := by
      have hterm := Finset.single_le_sum (f := fun i => (2 ^ r) ^ i * 2 ^ (r - 1))
        (s := Finset.range (v - 1)) (a := 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
      calc 2 ^ (r - 1) = (2 ^ r) ^ 0 * 2 ^ (r - 1) := by rw [pow_zero, one_mul]
        _ ≤ ∑ i ∈ Finset.range (v - 1), (2 ^ r) ^ i * 2 ^ (r - 1) := hterm
    have h2le : 2 ≤ 2 ^ (r - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [q]
    omega
  rw [hM_eq] at hM_dvd
  have hq_dvd : q ∣ 2 ^ S := dvd_trans (dvd_mul_left q 2) hM_dvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hq_dvd
  cases j with
  | zero =>
    rw [pow_zero] at hj
    omega
  | succ j' =>
    have h2q : 2 ∣ q := hj ▸ dvd_pow_self 2 (Nat.succ_ne_zero j')
    exact (Nat.not_even_iff_odd.mpr hq_odd) (even_iff_two_dvd.mpr h2q)

private theorem subgroup_of_leastVal_or_card {n : ℕ} (hn : 1 < n) (hcomp : ¬n.Prime)
    (hodd : Odd n)
    (hvr : sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ∨
      n.primeFactors.card = 1) :
    ∃ H : Subgroup (ZMod n)ˣ,
      ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n) := by
  rcases hvr with hv | hr
  · obtain ⟨q, hq, hq_val⟩ := Nat.sInf_mem
      ((Nat.nonempty_primeFactors.mpr hn).to_set.image (fun p => (p - 1).factorization 2))
    rw [hv] at hq_val
    dsimp only at hq_val
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hndvd4 : ¬2 ^ 2 ∣ q - 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization
        (by have := hq_prime.one_lt; omega)).not.mpr (by omega)
    have hq4 : q % 4 = 3 := by
      have := Nat.odd_iff.mp hq_odd
      have := hq_prime.two_le
      omega
    have hnsq : ¬IsSquare (-1 : ZMod n) := fun hs =>
      Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq hs hq4
    let d := ordCompl[2] (n - 1)
    let k := (n - 1).factorization 2
    have hd : Odd d := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega))
    have hkd : n - 1 = 2 ^ k * d := (Nat.ordProj_mul_ordCompl_eq_self (n - 1) 2).symm
    have hk : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hkd
      have := Nat.odd_iff.mp hodd
      have := Nat.odd_iff.mp hd
      omega
    let signs : Subgroup (ZMod n)ˣ :=
      { carrier := {w | w = 1 ∨ w = -1}
        one_mem' := Or.inl rfl
        mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
        inv_mem' := by rintro a (rfl | rfl) <;> simp }
    refine ⟨signs.comap (powMonoidHom (α := (ZMod n)ˣ) d), fun u => ?_⟩
    rw [Subgroup.mem_comap]
    change u ^ d = 1 ∨ u ^ d = -1 ↔ IsStrongPseudoprime n (u : ZMod n)
    constructor
    · rintro (h | h)
      · refine ⟨hn, hcomp, hodd, k, d, hkd, hd, Or.inl ?_⟩
        simpa [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
      · refine ⟨hn, hcomp, hodd, k, d, hkd, hd, Or.inr ⟨0, hk, ?_⟩⟩
        simpa [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using congrArg Units.val h
    · rintro ⟨-, -, -, k', d', hkd', hd', hu⟩
      have hd'_eq : d = d' := by
        dsimp only [d]
        rw [hkd', Nat.ordCompl_pow_mul_of_not_dvd k' Nat.prime_two hd'.not_two_dvd_nat]
      rw [← hd'_eq] at hu
      rcases hu with h | ⟨i, _, hi⟩
      · exact Or.inl (Units.ext (by simpa [Units.val_pow_eq_pow_val, Units.val_one] using h))
      · cases i with
        | zero =>
          exact Or.inr (Units.ext (by
            simpa [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using hi))
        | succ j =>
          exfalso
          apply hnsq
          refine ⟨(u : ZMod n) ^ (2 ^ j * d), ?_⟩
          rw [← sq, ← pow_mul, show (2 ^ j * d) * 2 = 2 ^ (j + 1) * d by ring]
          exact hi.symm
  · obtain ⟨p, a, hp, ha, hpa⟩ :=
      (isPrimePow_nat_iff n).mp (isPrimePow_iff_card_primeFactors_eq_one.mpr hr)
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ n := hpa ▸ dvd_pow_self 2 ha.ne'
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    have hcyc : IsCyclic (ZMod (p ^ a))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 a
    rw [hpa] at hcyc
    have : NeZero n := ⟨by omega⟩
    have : Fact (2 < n) := ⟨by have := Nat.odd_iff.mp hodd; omega⟩
    refine ⟨(powMonoidHom (α := (ZMod n)ˣ) (n - 1)).ker, fun u => ?_⟩
    rw [MonoidHom.mem_ker]
    change u ^ (n - 1) = 1 ↔ IsStrongPseudoprime n (u : ZMod n)
    constructor
    · intro hu
      obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
      have hxk : (u ^ d) ^ 2 ^ k = 1 := by
        rw [← pow_mul, mul_comm d (2 ^ k), ← hkd, hu]
      obtain ⟨m, hmk, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hxk)
      cases m with
      | zero =>
        rw [pow_zero] at hm
        have hxd : u ^ d = 1 := orderOf_eq_one_iff.mp hm
        refine ⟨hn, hcomp, hodd, k, d, hkd, hd, Or.inl ?_⟩
        simpa [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hxd
      | succ i =>
        have hik : i < k := by omega
        set y := (u ^ d) ^ 2 ^ i
        have hy2 : y ^ 2 = 1 := by
          dsimp only [y]
          rw [← pow_mul, ← pow_succ, ← hm, pow_orderOf_eq_one]
        have hy1 : y ≠ 1 := by
          intro hy
          dsimp only [y] at hy
          have hdvd := orderOf_dvd_of_pow_eq_one hy
          rw [hm] at hdvd
          have hle := Nat.le_of_dvd (Nat.two_pow_pos i) hdvd
          have hlt : 2 ^ i < 2 ^ (i + 1) :=
            Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self i)
          omega
        have hyneg : y = -1 := by
          by_contra hyn
          let K2 := (powMonoidHom (α := (ZMod n)ˣ) 2).ker
          have hsub : ({y, 1, -1} : Set (ZMod n)ˣ) ⊆ (K2 : Set (ZMod n)ˣ) := by
            intro z hz
            change z ^ 2 = 1
            rcases hz with rfl | rfl | rfl
            · exact hy2
            · exact one_pow 2
            · exact neg_one_sq
          have hneg1 : (-1 : (ZMod n)ˣ) ≠ 1 := by
            intro h
            exact ZMod.neg_one_ne_one
              (by simpa [Units.val_neg, Units.val_one] using congrArg Units.val h)
          have h3 : ({y, 1, -1} : Set (ZMod n)ˣ).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [hy1, hyn]), Set.ncard_pair hneg1.symm]
          have hle2 : Nat.card K2 ≤ 2 := by
            dsimp only [K2]
            rw [IsCyclic.card_powMonoidHom_ker]
            exact Nat.gcd_le_right _ (by decide)
          have hle3 : 3 ≤ Nat.card K2 := by
            calc 3 = ({y, 1, -1} : Set (ZMod n)ˣ).ncard := h3.symm
              _ ≤ (K2 : Set (ZMod n)ˣ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ = Nat.card K2 := (Nat.card_coe_set_eq _).symm
          omega
        refine ⟨hn, hcomp, hodd, k, d, hkd, hd, Or.inr ⟨i, hik, ?_⟩⟩
        have hpow : u ^ (2 ^ i * d) = -1 := by
          calc u ^ (2 ^ i * d) = u ^ (d * 2 ^ i) := by rw [mul_comm]
            _ = (u ^ d) ^ 2 ^ i := pow_mul u d (2 ^ i)
            _ = -1 := hyneg
        simpa [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using congrArg Units.val hpow
    · intro h
      exact Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact strong_pow_pred_eq_one h)

private theorem leastVal_or_card_iff {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    (sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)) = 1 ∨
      n.primeFactors.card = 1) ↔
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3) ∨ IsPrimePow n := by
  refine or_congr ?_ isPrimePow_iff_card_primeFactors_eq_one.symm
  let S := (fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ)
  constructor
  · intro hv
    have hmem : 1 ∈ S := by
      rw [← hv]
      exact Nat.sInf_mem ((Nat.nonempty_primeFactors.mpr hn).to_set.image _)
    obtain ⟨p, hp, hp_val⟩ := hmem
    dsimp only at hp_val
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have hndvd4 : ¬2 ^ 2 ∣ p - 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization
        (by have := hp_prime.one_lt; omega)).not.mpr (by omega)
    refine ⟨p, hp_prime, hp_dvd, ?_⟩
    have := Nat.odd_iff.mp hp_odd
    have := hp_prime.two_le
    omega
  · rintro ⟨p, hp_prime, hp_dvd, hp4⟩
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
    have hp_ge : 1 ≤ (p - 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization
        (by have := hp_prime.one_lt; omega)).mp (by omega)
    have hp_le : (p - 1).factorization 2 ≤ 1 := by
      by_contra! h
      have hdvd4 := (Nat.prime_two.pow_dvd_iff_le_factorization
        (by have := hp_prime.one_lt; omega)).mpr (show 2 ≤ (p - 1).factorization 2 by omega)
      norm_num at hdvd4
      omega
    have hv_le : sInf S ≤ 1 := by
      have hval : (p - 1).factorization 2 = 1 := le_antisymm hp_le hp_ge
      exact Nat.sInf_le ⟨p, hp_mem, hval⟩
    exact le_antisymm hv_le (one_le_least_two_val hn hodd)

@[expose] public section

/-- **When the strong pseudoprime bases form a subgroup.** Let $n > 1$ be an odd number that is
not prime, let $r$ be the number of distinct prime factors of $n$, and let $v$ be the least
exponent of $2$ in $p - 1$ over the prime factors $p$ of $n$. Then the following are equivalent:
(a) there is a subgroup of the unit group $(\mathbb{Z}/n\mathbb{Z})^\times$ whose elements are
exactly the units $u$ such that $n$ is a strong pseudoprime to the base $u$; (b) the number of
$b$ with $1 \le b < n$ such that $n$ is a strong pseudoprime to the base $b$ divides the number
of $b$ with $1 \le b < n$ such that $n$ is a Fermat pseudoprime to the base $b$, that is,
$n \mid b^{n-1} - 1$; (c) $v = 1$ or $r = 1$; (d) some prime $p \equiv 3 \pmod 4$ divides $n$,
or $n$ is a prime power.

Source: Samuel S. Wagstaff, Jr., *Pseudoprimes and Fermat Numbers*, INTEGERS 24 (2024),
Article A23, Theorem 4 (`integers-2024-A23-thm-4`). -/
theorem strongPseudoprime_bases_subgroup_tfae {n : ℕ} (hn : 1 < n)
    (hcomp : ¬n.Prime) (hodd : Odd n) :
    let r := n.primeFactors.card
    let v := sInf ((fun p => (p - 1).factorization 2) '' (n.primeFactors : Set ℕ))
    [∃ H : Subgroup (ZMod n)ˣ, ∀ u : (ZMod n)ˣ, u ∈ H ↔ IsStrongPseudoprime n (u : ZMod n),
      {b : ℕ | 1 ≤ b ∧ b < n ∧ IsStrongPseudoprime n b}.ncard ∣
        {b : ℕ | 1 ≤ b ∧ b < n ∧ Nat.FermatPsp n b}.ncard,
      v = 1 ∨ r = 1,
      (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3) ∨ IsPrimePow n].TFAE := by
  dsimp only
  tfae_have 1 → 2 := dvd_of_subgroup hn hcomp
  tfae_have 2 → 3 := leastVal_or_card_of_dvd hn hcomp hodd
  tfae_have 3 → 1 := subgroup_of_leastVal_or_card hn hcomp hodd
  tfae_have 3 ↔ 4 := leastVal_or_card_iff hn hodd
  tfae_finish

end

end MetaMathlibExt
