/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LucasLehmer
public import MathlibExt.NumberTheory.LehmerCompanionMersenneDivisibility
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.ZMod.Coprime
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.LegendreSymbol
import MathlibExt.NumberTheory.LehmerCompanionMersennePrimality
import MathlibExt.NumberTheory.LucasLehmerAcceptableSeed

/-!
# Lucas–Lehmer primality test with rational seed `6 / 5`

We prove the Roettger–Williams primality criterion for Mersenne numbers `M_n = 2 ^ n - 1`
using the rational seed `6 * 5⁻¹` in `ZMod (mersenne n)`, and carry over the companion
sequence values `lehmerV_two_neg_one`.

For `n % 4 = 3`, `5` is a quadratic nonresidue modulo a prime `M_n`, so the companion parameters
`R = 16`, `Q = 5` directly satisfy both Jacobi conditions at index `2 ^ (n - 1)`, yielding
primality iff `n - 2` iterations from `6 * 5⁻¹` vanish.

For `n % 4 = 1`, `M_n ≡ 1 [MOD 5]` when `M_n` is prime, so `ZMod (mersenne n)` admits a
primitive fifth root of unity `ζ`. Setting `c = 2 * (ζ + ζ ^ 4) + 1` gives `c ^ 2 = 5`, and
`(ζ - ζ ^ 4 + ζ ^ 2 - ζ ^ 3) ^ 2 = -(5 + 2 * c)` forces the seed `4 * c⁻¹` (whose square minus
two is `6 * 5⁻¹`) to satisfy the classical Jacobi conditions, yielding vanishing after `n - 3`
iterations from `6 * 5⁻¹`. Sufficiency follows from the Frobenius order bound at index
`2 ^ (n - 2)`.

## References

* E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality Test*,
  Journal of Integer Sequences **28** (2025), Article 25.2.5, Theorem 17.
-/

@[expose] public section

namespace MetaMathlibExt

private theorem mersenne_cast_zmod_five (n : ℕ) :
    (mersenne n : ZMod 5) = (2 : ZMod 5) ^ (n % 4) - 1 := by
  have hpow : (2 : ZMod 5) ^ n = (2 : ZMod 5) ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
  have hadd : (mersenne n : ZMod 5) + 1 = (2 : ZMod 5) ^ (n % 4) := by
    calc
      (mersenne n : ZMod 5) + 1 = ((mersenne n + 1 : ℕ) : ZMod 5) := by push_cast; rfl
      _ = ((2 ^ n : ℕ) : ZMod 5) := by rw [succ_mersenne]
      _ = (2 : ZMod 5) ^ n := by push_cast; rfl
      _ = (2 : ZMod 5) ^ (n % 4) := hpow
  exact eq_sub_of_add_eq hadd

private theorem mersenne_mod_five_of_one {n : ℕ} (h4 : n % 4 = 1) : mersenne n % 5 = 1 := by
  have h : (mersenne n : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
    rw [mersenne_cast_zmod_five, h4]
    decide
  simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (mersenne n) 1 5).mp h

private theorem mersenne_mod_five_of_three {n : ℕ} (h4 : n % 4 = 3) : mersenne n % 5 = 2 := by
  have h : (mersenne n : ZMod 5) = ((2 : ℕ) : ZMod 5) := by
    rw [mersenne_cast_zmod_five, h4]
    decide
  simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (mersenne n) 2 5).mp h

private theorem coprime_five_mersenne {n : ℕ} (h4 : n % 4 = 3 ∨ n % 4 = 1) :
    Nat.Coprime 5 (mersenne n) := by
  refine (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => ?_
  have h0 : mersenne n % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  rcases h4 with h | h
  · have := mersenne_mod_five_of_three h
    omega
  · have := mersenne_mod_five_of_one h
    omega

open Polynomial.Chebyshev in
private theorem lehmerV_even_eq_chebyshev_mod {m : ℕ} (R Q : ℤ) (s : ZMod m)
    (hs : (Q : ZMod m) * s = (R : ZMod m) - 2 * (Q : ZMod m)) (k : ℕ) :
    (lehmerV R Q (2 * k) : ZMod m) = (Q : ZMod m) ^ k * (C (ZMod m) (k : ℤ)).eval s := by
  induction k using Nat.twoStepInduction with
  | zero => simp [lehmerV]
  | one => simpa [lehmerV] using hs.symm
  | more k ih₀ ih₁ =>
      rw [show 2 * (k + 2) = 2 * k + 4 by omega, lehmerV_add_four]
      push_cast
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, ih₀, ih₁,
        Nat.cast_add, Nat.cast_one, C_add_two,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ← hs]
      ring

open Polynomial.Chebyshev in
private theorem chebyshev_eval_two_pow_mod {K : Type*} [CommRing K] (s : K) (j : ℕ) :
    (C K (2 ^ j)).eval s = (fun x : K => x ^ 2 - 2)^[j] s := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', C_mul, Polynomial.eval_comp, C_two]
      simp [Function.iterate_succ_apply', ih]

private theorem mersenne_dvd_lehmerV_sixteen_five_iff {n j : ℕ}
    (h4 : n % 4 = 3 ∨ n % 4 = 1) :
    (mersenne n : ℤ) ∣ lehmerV 16 5 (2 * 2 ^ j) ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[j] (6 * 5⁻¹) = 0 := by
  let m := mersenne n
  have hcop : Nat.Coprime 5 m := coprime_five_mersenne h4
  have h5_unit : (5 : ZMod m) * 5⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 5 hcop
  have hs : ((5 : ℤ) : ZMod m) * (6 * 5⁻¹) =
      ((16 : ℤ) : ZMod m) - 2 * ((5 : ℤ) : ZMod m) := by
    push_cast
    calc
      (5 : ZMod m) * (6 * 5⁻¹) = 6 * ((5 : ZMod m) * 5⁻¹) := by ring
      _ = 6 := by rw [h5_unit, mul_one]
      _ = 16 - 2 * 5 := by ring
  have heq : (lehmerV 16 5 (2 * 2 ^ j) : ZMod m) =
      (5 : ZMod m) ^ (2 ^ j) * (fun x : ZMod m => x ^ 2 - 2)^[j] (6 * 5⁻¹) := by
    rw [lehmerV_even_eq_chebyshev_mod 16 5 (6 * 5⁻¹) hs (2 ^ j)]
    push_cast
    rw [chebyshev_eval_two_pow_mod]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, heq]
  constructor
  · intro hz
    calc
      (fun x : ZMod m => x ^ 2 - 2)^[j] (6 * 5⁻¹)
          = ((5 : ZMod m) * 5⁻¹) ^ (2 ^ j) *
            (fun x : ZMod m => x ^ 2 - 2)^[j] (6 * 5⁻¹) := by
            rw [h5_unit, one_pow, one_mul]
      _ = (5⁻¹ : ZMod m) ^ (2 ^ j) *
            ((5 : ZMod m) ^ (2 ^ j) * (fun x : ZMod m => x ^ 2 - 2)^[j] (6 * 5⁻¹)) := by
            ring
      _ = 0 := by rw [hz, mul_zero]
  · intro hz
    rw [hz, mul_zero]

private theorem intCast_lehmerV_even_eq_sum_powers_local {K : Type*} [CommRing K]
    (R Q : ℤ) (a b : K) (hs : a + b = (R : K) - 2 * Q) (hp : a * b = (Q : K) ^ 2)
    (k : ℕ) : (lehmerV R Q (2 * k) : K) = a ^ k + b ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [lehmerV.eq_1]
  | one =>
      simpa only [mul_one, lehmerV.eq_3, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
        pow_one] using hs.symm
  | more k ih₀ ih₁ =>
      rw [show 2 * (k + 2) = 2 * k + 4 by omega, lehmerV_add_four]
      push_cast
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, ih₀, ih₁, ← hs, ← hp]
      ring

open Polynomial in
private theorem mersenne_prime_of_dvd_lehmerV_half {n : ℕ} (h5 : 5 ≤ n)
    (R Q : ℤ) (hQ : Int.gcd (mersenne n) Q = 1)
    (hV : (mersenne n : ℤ) ∣ lehmerV R Q (2 ^ (n - 2))) :
    (mersenne n).Prime := by
  let p := (mersenne n).minFac
  have hM : 1 < mersenne n := one_lt_mersenne.mpr (by omega)
  have hp : p.Prime := Nat.minFac_prime hM.ne'
  have hpd : p ∣ mersenne n := Nat.minFac_dvd _
  have hp2 : 2 < p := by
    refine lt_of_le_of_ne hp.two_le ?_
    intro he
    exact (mersenne_odd.mpr (by omega)).not_two_dvd_nat (he.symm ▸ hpd)
  have hpd' : (p : ℤ) ∣ (mersenne n : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap _ _
  let : CharP K p := charP_of_injective_ringHom ι.injective p
  have hcop : IsCoprime (p : ℤ) Q :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hQ).of_isCoprime_of_dvd_left hpd'
  have hQp : (Q : ZMod p) ≠ 0 :=
    ZMod.ne_zero_of_gcd_eq_one hp (Int.isCoprime_iff_gcd_eq_one.mp hcop.symm)
  have hQK : (Q : K) ≠ 0 := by
    simpa only [map_intCast] using (_root_.map_ne_zero ι).2 hQp
  have hzero : (lehmerV R Q (2 ^ (n - 2)) : K) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpd'.trans hV)
    simpa only [map_intCast, map_zero] using congrArg ι h
  let s : ZMod p := ((R : ZMod p) - 2 * Q) / Q
  have hs : ι s * (Q : K) = (R : K) - 2 * Q := by
    simpa only [map_mul, map_sub, map_intCast, map_ofNat] using
      congrArg ι (div_mul_cancel₀ ((R : ZMod p) - 2 * Q) hQp)
  let f : K[X] := C 1 * X ^ 2 + C (-(ι s)) * X + C 1
  have hf : f.degree ≠ 0 := by
    dsimp only [f]
    rw [degree_quadratic one_ne_zero]
    decide
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root f hf
  have hu' : u ^ 2 - ι s * u + 1 = 0 := by
    simpa [IsRoot, f, sub_eq_add_neg] using hu
  let v := ι s - u
  have huv : u * v = 1 := by
    dsimp [v]
    linear_combination -hu'
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at huv
  have hsum : u + v = ι s := by
    dsimp [v]
    ring
  let k := 2 ^ (n - 3)
  have hidx : 2 ^ (n - 2) = 2 * k := by
    dsimp [k]
    rw [show n - 2 = n - 3 + 1 by omega, pow_succ']
  have htrace : u ^ k + v ^ k = 0 := by
    rw [hidx, intCast_lehmerV_even_eq_sum_powers_local R Q ((Q : K) * u) ((Q : K) * v)] at hzero
    · simp only [mul_pow, ← mul_add] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hQK)
    · rw [← mul_add, hsum, mul_comm, hs]
    · calc
        _ = (Q : K) ^ 2 * (u * v) := by ring
        _ = _ := by rw [huv, mul_one]
  have hminus : u ^ (2 ^ (n - 2)) = -1 := by
    have hprod : u ^ k * v ^ k = 1 := by rw [← mul_pow, huv, one_pow]
    rw [hidx, Nat.mul_comm 2, pow_mul, pow_two]
    linear_combination u ^ k * htrace - hprod
  have hneg : (-1 : K) ≠ 1 := by
    intro he
    have htwo : (2 : K) = 0 := by linear_combination -he
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) ((CharP.cast_eq_zero_iff K p 2).mp htwo)
  have horder : orderOf u = 2 ^ (n - 1) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ho := orderOf_eq_prime_pow (p := 2) (n := n - 2)
      (hminus ▸ hneg) (by rw [pow_succ, pow_mul, hminus]; norm_num)
    rwa [show n - 2 + 1 = n - 1 by omega] at ho
  have hfix : frobenius K p (ι s) = ι s := by
    rw [← ι.map_frobenius, ZMod.frobenius_zmod, RingHom.id_apply]
  have hroot : (u ^ p) ^ 2 - ι s * u ^ p + 1 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, hfix, frobenius_def] using
      congrArg (frobenius K p) hu'
  have hfactor : (u ^ p - u) * (u ^ p - v) = 0 := by
    linear_combination hroot - u ^ p * hsum + huv
  have hle : 2 ^ (n - 1) ≤ p + 1 := by
    rw [← horder]
    rcases (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp with he | he
    · have he' : u ^ (p - 1) = 1 := by
        apply mul_right_cancel₀ hu0
        rw [← pow_succ, show p - 1 + 1 = p by omega, he, one_mul]
      exact (orderOf_le_of_pow_eq_one (by omega) he').trans (by omega)
    · have he' : u ^ (p + 1) = 1 := by rw [pow_succ, he, mul_comm, huv]
      exact orderOf_le_of_pow_eq_one (by omega) he'
  by_contra hnot
  have hsq : p ^ 2 ≤ mersenne n := Nat.minFac_sq_le_self (mersenne_pos.mpr (by omega)) hnot
  have hlt : mersenne n < 2 ^ n := by
    rw [← succ_mersenne]
    omega
  have ht : 8 ≤ (2 ^ (n - 2) : ℤ) := by
    have : 2 ^ 3 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have h21 : (2 ^ (n - 1) : ℤ) = 2 * (2 ^ (n - 2) : ℤ) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    push_cast
  have h20 : (2 ^ n : ℤ) = 4 * (2 ^ (n - 2) : ℤ) := by
    rw [show n = (n - 2) + 2 by omega, pow_add]
    push_cast
    ring
  have hle' : (2 ^ (n - 1) : ℤ) ≤ (p : ℤ) + 1 := by exact_mod_cast hle
  have hsq' : (p : ℤ) ^ 2 < (2 ^ n : ℤ) := by exact_mod_cast lt_of_le_of_lt hsq hlt
  have hp0 : 0 ≤ (p : ℤ) := Int.natCast_nonneg p
  rw [h21] at hle'
  rw [h20] at hsq'
  nlinarith

private theorem mersenne_six_div_five_of_prime_one_mod_four {n : ℕ} (h3 : 3 ≤ n)
    (h4 : n % 4 = 1) (hp : (mersenne n).Prime) :
    (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 3] (6 * 5⁻¹) = 0 := by
  let m := mersenne n
  let : Fact m.Prime := ⟨hp⟩
  have h5_le : 5 ≤ n := by omega
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have hm5 : m % 5 = 1 := mersenne_mod_five_of_one h4
  have hcop : Nat.Coprime 5 m := coprime_five_mersenne (Or.inr h4)
  have h5_unit : (5 : ZMod m) * 5⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 5 hcop
  have h5_ne : (5 : ZMod m) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h5_unit
    exact zero_ne_one h5_unit
  have h5_dvd : 5 ∣ Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units m]
    exact Nat.dvd_iff_mod_eq_zero.mpr (by
      have := one_lt_mersenne.mpr (by omega : 1 < n)
      omega)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ζu, hζu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod m)ˣ) 5 h5_dvd
  let ζ : ZMod m := ζu
  have hζ5 : ζ ^ 5 = 1 := by
    have hu5 : ζu ^ 5 = 1 := hζu ▸ pow_orderOf_eq_one ζu
    simpa [ζ] using congrArg Units.val hu5
  have hζ1 : ζ ≠ 1 := by
    intro h
    have hu : ζu = 1 := Units.ext h
    rw [hu, orderOf_one] at hζu
    omega
  have hζ_sum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination hζ5
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ1)
  let c : ZMod m := 2 * (ζ + ζ ^ 4) + 1
  let A : ZMod m := ζ - ζ ^ 4
  let B : ZMod m := ζ ^ 2 - ζ ^ 3
  have hc_sq : c ^ 2 = 5 := by
    dsimp [c]
    linear_combination 4 * hζ_sum + (4 * ζ ^ 3 + 8) * hζ5
  have hAB_sq : (A + B) ^ 2 = -(5 + 2 * c) := by
    dsimp [A, B, c]
    linear_combination 3 * hζ_sum + (ζ ^ 3 + 2 * ζ ^ 2 - ζ - 4) * hζ5
  have hc_ne : c ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hc_sq
    exact h5_ne hc_sq.symm
  have hc_inv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc_ne
  let s₀ : ZMod m := 4 * c⁻¹
  have hs₀_sq : s₀ ^ 2 - 2 = 6 * 5⁻¹ := by
    have h1 : (5 : ZMod m) * (s₀ ^ 2 - 2) = 6 := by
      dsimp [s₀]
      calc
        (5 : ZMod m) * ((4 * c⁻¹) ^ 2 - 2) = 16 * (5 : ZMod m) * (c⁻¹) ^ 2 - 10 := by ring
        _ = 16 * c ^ 2 * (c⁻¹) ^ 2 - 10 := by rw [← hc_sq]
        _ = 16 * (c * c⁻¹) ^ 2 - 10 := by ring
        _ = 6 := by
          rw [hc_inv]
          ring
    calc
      s₀ ^ 2 - 2 = 5⁻¹ * ((5 : ZMod m) * (s₀ ^ 2 - 2)) := by
        rw [← mul_assoc, mul_comm (5⁻¹), h5_unit, one_mul]
      _ = 6 * 5⁻¹ := by
        rw [h1]
        ring
  let χ := quadraticChar (ZMod m)
  have htwo_ne : (2 : ZMod m) ≠ 0 := by
    change ((2 : ℕ) : ZMod m) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := one_lt_mersenne.mpr (by omega : 1 < n)
    omega
  have hχ2 : χ 2 = 1 := by
    simpa [χ, legendreSym] using legendreSym_mersenne_two (p := n) h3
  have hχneg1 : χ (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h (mersenne_mod_four (by omega)))
  have hχ5 : χ 5 = 1 := by
    rw [← hc_sq]
    exact quadraticChar_sq_one' hc_ne
  have hAB_ne : A + B ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hAB_sq
    have h5_add : 5 + 2 * c = 0 := neg_eq_zero.mp hAB_sq.symm
    have h25 : (25 : ZMod m) = 4 * 5 := by
      calc
        (25 : ZMod m) = (5 + 2 * c) * (5 - 2 * c) + 4 * c ^ 2 := by ring
        _ = 4 * 5 := by rw [h5_add, zero_mul, zero_add, hc_sq]
    exact h5_ne (by linear_combination h25)
  have hχAB : χ (5 + 2 * c) = -1 := by
    have heq : 5 + 2 * c = (-1 : ZMod m) * (A + B) ^ 2 := by
      rw [hAB_sq, neg_mul, one_mul, neg_neg]
    rw [heq, map_mul, hχneg1, quadraticChar_sq_one' hAB_ne, mul_one]
  have hχ_plus : χ (s₀ + 2) = -1 := by
    have hmul : 5 * (s₀ + 2) = 2 * (5 + 2 * c) := by
      dsimp [s₀]
      calc
        5 * (4 * c⁻¹ + 2) = 4 * 5 * c⁻¹ + 10 := by ring
        _ = 4 * c ^ 2 * c⁻¹ + 10 := by rw [← hc_sq]
        _ = 4 * (c * c⁻¹) * c + 10 := by ring
        _ = 2 * (5 + 2 * c) := by
          rw [hc_inv]
          ring
    have hχmul := congrArg χ hmul
    rw [map_mul, map_mul, hχ5, hχ2, hχAB, one_mul, one_mul] at hχmul
    exact hχmul
  have hχ_minus : χ (s₀ - 2) = 1 := by
    have hmul : 5 * ((s₀ + 2) * (s₀ - 2)) = (-1 : ZMod m) * 2 ^ 2 := by
      dsimp [s₀]
      calc
        5 * ((4 * c⁻¹ + 2) * (4 * c⁻¹ - 2)) = 16 * 5 * (c⁻¹) ^ 2 - 20 := by ring
        _ = 16 * c ^ 2 * (c⁻¹) ^ 2 - 20 := by rw [← hc_sq]
        _ = 16 * (c * c⁻¹) ^ 2 - 20 := by ring
        _ = (-1 : ZMod m) * 2 ^ 2 := by
          rw [hc_inv]
          ring
    have hχmul := congrArg χ hmul
    rw [map_mul, map_mul, map_mul, hχ5, hχ_plus, hχneg1,
      quadraticChar_sq_one' htwo_ne] at hχmul
    linarith
  obtain ⟨sz, hsz⟩ := ZMod.intCast_surjective s₀
  have hseed : jacobiSym (sz + 2) m = -1 ∧ jacobiSym (sz - 2) m = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym m (sz + 2),
      ← jacobiSym.legendreSym.to_jacobiSym m (sz - 2)]
    constructor
    · apply (legendreSym.eq_neg_one_iff m).mpr
      simpa only [Int.cast_add, Int.cast_ofNat, hsz] using
        quadraticChar_neg_one_iff_not_isSquare.mp hχ_plus
    · have hs_sub : ((sz - 2 : ℤ) : ZMod m) = s₀ - 2 := by simp [hsz]
      have hne : s₀ - 2 ≠ 0 := by
        intro hz
        have hzero : χ (s₀ - 2) = 0 := quadraticChar_eq_zero_iff.mpr hz
        exact zero_ne_one (hzero.symm.trans hχ_minus)
      apply (legendreSym.eq_one_iff m (a := sz - 2) (by rwa [hs_sub])).mpr
      rw [hs_sub]
      exact (quadraticChar_one_iff_isSquare hne).mp hχ_minus
  have hdiv := (acceptableSeed_of_jacobi n hodd h3 sz hseed).mp hp
  have hcast : Function.Semiconj (fun a : ℤ => (a : ZMod m))
      (fun a => a ^ 2 - 2) (fun a => a ^ 2 - 2) := by
    intro a
    simp
  have hzero : (fun a : ZMod m => a ^ 2 - 2)^[n - 2] s₀ = 0 := by
    rw [← hsz, ← hcast.iterate_right (n - 2) sz]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
  rwa [show n - 2 = (n - 3) + 1 by omega, Function.iterate_succ_apply, hs₀_sq] at hzero

/-- **Lucas–Lehmer test with the rational seed $6/5$.** Let $n \ge 3$, let $M_n = 2^n - 1$, and
define $s_1 = 6 \cdot 5^{-1}$ and $s_{k+1} = s_k^2 - 2$ in $\mathbb{Z}/M_n\mathbb{Z}$. If
$n \equiv 3 \pmod 4$, then $M_n$ is prime if and only if $s_{n-1} = 0$. If $n \equiv 1 \pmod 4$,
then $M_n$ is prime if and only if $s_{n-2} = 0$.

In both cases $n$ is odd, so $5$ does not divide $M_n$ and $5^{-1}$ is the inverse of $5$
modulo $M_n$.

Source: E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality
Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5, Theorem 17. -/
theorem mersenne_prime_iff_lucasLehmer_six_div_five {n : ℕ} (h3 : 3 ≤ n) :
    (n % 4 = 3 → ((mersenne n).Prime ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 2] (6 * 5⁻¹) = 0)) ∧
    (n % 4 = 1 → ((mersenne n).Prime ↔
      (fun x : ZMod (mersenne n) => x ^ 2 - 2)^[n - 3] (6 * 5⁻¹) = 0)) := by
  refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have hm_odd : Odd (mersenne n) := mersenne_odd.mpr (by omega)
    have hidx : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    rw [← mersenne_dvd_lehmerV_sixteen_five_iff (Or.inl h4), ← hidx]
    constructor
    · intro hp
      refine mersenne_dvd_lehmerV_of_jacobi hodd h3 hp 16 5 ?_ ?_
      · rw [show ((16 - 4 * 5) * 16 : ℤ) = (-1) * 4 ^ 3 by norm_num, jacobiSym.mul_left,
          jacobiSym.pow_left, jacobiSym.at_neg_one hm_odd,
          ZMod.χ₄_nat_three_mod_four (mersenne_mod_four (by omega)),
          jacobiSym.at_four hm_odd, one_pow, mul_one]
      · rw [show (5 * 16 : ℤ) = 5 * 4 ^ 2 by norm_num, jacobiSym.mul_left,
          jacobiSym.pow_left, jacobiSym.at_four hm_odd, one_pow, mul_one]
        change jacobiSym ((5 : ℕ) : ℤ) (mersenne n) = -1
        rw [jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (by decide) hm_odd,
          jacobiSym.mod_left, ← Int.natCast_mod, mersenne_mod_five_of_three h4]
        norm_num
    · intro hV
      have hcop : Int.gcd (mersenne n) 5 = 1 := by
        change Int.gcd (mersenne n : ℤ) ((5 : ℕ) : ℤ) = 1
        rw [Int.gcd_natCast_natCast]
        exact (coprime_five_mersenne (Or.inl h4)).symm
      exact mersenne_prime_of_dvd_lehmerV hodd h3 16 5 hcop hV
  · have h5 : 5 ≤ n := by omega
    have hidx : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    constructor
    · exact mersenne_six_div_five_of_prime_one_mod_four h3 h4
    · intro hz
      have hV : (mersenne n : ℤ) ∣ lehmerV 16 5 (2 ^ (n - 2)) := by
        rw [hidx, mersenne_dvd_lehmerV_sixteen_five_iff (Or.inr h4)]
        exact hz
      have hcop : Int.gcd (mersenne n) 5 = 1 := by
        change Int.gcd (mersenne n : ℤ) ((5 : ℕ) : ℤ) = 1
        rw [Int.gcd_natCast_natCast]
        exact (coprime_five_mersenne (Or.inr h4)).symm
      exact mersenne_prime_of_dvd_lehmerV_half h5 16 5 hcop hV

/-- **Lehmer's companion sequence for $R = 2$ and $Q = -1$.** For $R = 2$ and $Q = -1$, Lehmer's
companion sequence has $\bar V_2(2, -1) = 4$, $\bar V_4(2, -1) = 14$ and
$\bar V_8(2, -1) = 194$.

These are the parameters giving the seed $4$, and $14 = 4^2 - 2$ and $194 = 14^2 - 2$, as the
doubling formula (LehmerV2n) predicts.

Source: E. L. Roettger and H. C. Williams, *Some Remarks Concerning the Lucas-Lehmer Primality
Test*, Journal of Integer Sequences 28 (2025), Article 25.2.5, Section 2 (formula (LehmerV2n) and
the case `R = 2`, `Q = -1` after Theorem 6). -/
theorem lehmerV_two_neg_one :
    lehmerV 2 (-1) 2 = 4 ∧ lehmerV 2 (-1) 4 = 14 ∧ lehmerV 2 (-1) 8 = 194 := by
  decide

end MetaMathlibExt
