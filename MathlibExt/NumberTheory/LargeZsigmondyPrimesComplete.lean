/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.ArithmeticFunction.TotientSqrtLowerBound
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimeMul
public import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicPrimitiveDivisor
public import MathlibExt.NumberTheory.PrimitiveDivisor
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicMemIcc
public import MathlibExt.NumberTheory.LargeZsigmondyPrimesHomogenizedCyclotomicPrimePowMul

/-!
# Large Zsigmondy primes

Proves all six theorems from Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024),
Article A62:

* `padicValInt_homogenizedCyclotomic_odd` (Lemma 3 (iv))
* `prime_dvd_homogenizedCyclotomic_cases` (Lemma 4)
* `eq_sub_one_of_not_isLargeZsigmondyPrime` (Lemma 6)
* `exists_isLargeZsigmondyPrime_of_lt` (Lemma 7)
* `exists_isLargeZsigmondyPrime_of_not_mem` (Lemma 8)
* `exists_isLargeZsigmondyPrime_iff` (Theorem 1)
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Large Zsigmondy prime.** Let $a$, $b$, $n$ and $p$ be natural numbers. Then $p$ is a large
Zsigmondy prime for $(a, b, n)$ when $p$ is a primitive prime divisor of the term $a^n - b^n$ of
the integer sequence $(a^m - b^m)_{m \ge 0}$, that is, $n \ge 1$, $p$ is prime, $p$ divides
$a^n - b^n$ and $p$ divides no $a^m - b^m$ with $1 \le m < n$, and moreover $p^2$ divides
$a^n - b^n$ or $p > n + 1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Section 1
(definition after Theorem 1). -/
def IsLargeZsigmondyPrime (a b n p : ℕ) : Prop :=
  IntegerSequence.IsPrimitivePrimeDivisor (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n p ∧
    ((p : ℤ) ^ 2 ∣ (a : ℤ) ^ n - (b : ℤ) ^ n ∨ n + 1 < p)

/-- **$7$ is a large Zsigmondy prime for $(2, 1, 3)$.** The prime $7$ is a large Zsigmondy prime
for $(a, b, n) = (2, 1, 3)$: it divides $2^3 - 1 = 7$, divides neither $2^1 - 1$ nor $2^2 - 1$,
and $7 > 3 + 1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Section 1
(definition after Theorem 1). -/
theorem isLargeZsigmondyPrime_two_one_three_seven : IsLargeZsigmondyPrime 2 1 3 7 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, Or.inr (by norm_num)⟩
  intro s hs hs3
  interval_cases s <;> norm_num

/-! ### Lifting the Exponent (LTE) for odd primes and homogenized cyclotomic valuations -/

private theorem pow_sub_pow_dvd_iff_dvd {a b p k m : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b)
    (hk : 0 < k) (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ r, 0 < r → r < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ r - (b : ℤ) ^ r) :
    (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m ↔ k ∣ m := by
  have hmul : ∀ q : ℕ, (p : ℤ) ∣ (a : ℤ) ^ (k * q) - (b : ℤ) ^ (k * q) := by
    intro q
    rw [pow_mul, pow_mul]
    exact hpk.trans (sub_dvd_pow_sub_pow _ _ q)
  constructor
  · intro hm
    have hdiv : m = k * (m / k) + m % k := (Nat.div_add_mod m k).symm
    have hr_lt : m % k < k := Nat.mod_lt m hk
    have hdecomp : (a : ℤ) ^ m - (b : ℤ) ^ m =
        (a : ℤ) ^ (m % k) * ((a : ℤ) ^ (k * (m / k)) - (b : ℤ) ^ (k * (m / k))) +
        (b : ℤ) ^ (k * (m / k)) * ((a : ℤ) ^ (m % k) - (b : ℤ) ^ (m % k)) := by
      conv_lhs => rw [hdiv, pow_add, pow_add]
      ring
    rw [hdecomp] at hm
    have hd1 : (p : ℤ) ∣ (a : ℤ) ^ (m % k) *
        ((a : ℤ) ^ (k * (m / k)) - (b : ℤ) ^ (k * (m / k))) :=
      dvd_mul_of_dvd_right (hmul (m / k)) _
    have hd2 : (p : ℤ) ∣ (b : ℤ) ^ (k * (m / k)) * ((a : ℤ) ^ (m % k) - (b : ℤ) ^ (m % k)) :=
      (dvd_add_right hd1).mp hm
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpb' : ¬ (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
    have hpb_pow : ¬ (p : ℤ) ∣ (b : ℤ) ^ (k * (m / k)) := fun h => hpb' (hp'.dvd_of_dvd_pow h)
    have hr_dvd : (p : ℤ) ∣ (a : ℤ) ^ (m % k) - (b : ℤ) ^ (m % k) :=
      (hp'.dvd_or_dvd hd2).resolve_left hpb_pow
    by_contra hndvd
    have hr_pos : 0 < m % k := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    exact hkmin (m % k) hr_pos hr_lt hr_dvd
  · rintro ⟨q, rfl⟩
    exact hmul q

private theorem dvd_pred_of_min_pow_sub_pow {a b p k : ℕ} (hp : p.Prime)
    (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) (hk : 0 < k)
    (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ r, 0 < r → r < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ r - (b : ℤ) ^ r) :
    k ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← pow_sub_pow_dvd_iff_dvd hp hpb hk hpk hkmin]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h; exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h; exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  rw [ZMod.pow_card_sub_one_eq_one ha0, ZMod.pow_card_sub_one_eq_one hb0, sub_self]

private theorem int_modEq_sum {ι : Type*} {m : ℤ} {s : Finset ι} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem one_le_padicValInt {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hd : (p : ℤ) ∣ z) : 1 ≤ padicValInt p z := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValInt, ← Nat.factorization_def z.natAbs hp]
  have hd_nat : p ^ 1 ∣ z.natAbs := by simpa only [pow_one] using Int.natCast_dvd.mp hd
  exact (Nat.Prime.pow_dvd_iff_le_factorization hp (Int.natAbs_ne_zero.mpr hz)).mp hd_nat

private theorem padicValInt_lt_two {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hnd : ¬ (p : ℤ) ^ 2 ∣ z) : padicValInt p z < 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValInt, ← Nat.factorization_def z.natAbs hp]
  by_contra h2
  push Not at h2
  have hnat : p ^ 2 ∣ z.natAbs :=
    (Nat.Prime.pow_dvd_iff_le_factorization hp (Int.natAbs_ne_zero.mpr hz)).mpr h2
  have hint : ((p ^ 2 : ℕ) : ℤ) ∣ z := Int.natCast_dvd.mpr hnat
  push_cast at hint
  exact hnd hint

private theorem padicValInt_pow_sub_pow_prime_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {x y : ℤ} (hxy : x ≠ y) (hdvd : (p : ℤ) ∣ x - y) (hpy : ¬ (p : ℤ) ∣ y) :
    padicValInt p (x ^ p - y ^ p) = padicValInt p (x - y) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht⟩ := hdvd
  have hx : x = y + p * t := by linarith
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hfactor : x ^ p - y ^ p = (x - y) * ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i) := by
    have h := geom_sum₂_mul x y p
    linarith
  have hpow : ∀ i : ℕ, (y + (p : ℤ) * t) ^ i ≡
      y ^ i + (i : ℤ) * y ^ (i - 1) * ((p : ℤ) * t) [ZMOD (p : ℤ) ^ 2] := by
    intro i
    induction i with
    | zero => simp [Int.ModEq]
    | succ j ih =>
      have h1 := ih.mul_right (y + (p : ℤ) * t)
      have h2 : (y ^ j + (j : ℤ) * y ^ (j - 1) * ((p : ℤ) * t)) * (y + (p : ℤ) * t) =
          y ^ j * y + ((j : ℤ) * y ^ (j - 1) * y + y ^ j) * ((p : ℤ) * t) +
            (j : ℤ) * y ^ (j - 1) * t ^ 2 * (p : ℤ) ^ 2 := by ring
      have h3 : (y ^ j + (j : ℤ) * y ^ (j - 1) * ((p : ℤ) * t)) * (y + (p : ℤ) * t) ≡
          y ^ j * y + ((j : ℤ) * y ^ (j - 1) * y + y ^ j) * ((p : ℤ) * t)
            [ZMOD (p : ℤ) ^ 2] := by
        rw [h2, Int.modEq_iff_dvd]
        exact ⟨-((j : ℤ) * y ^ (j - 1) * t ^ 2), by ring⟩
      have h4 : ((j : ℤ) * y ^ (j - 1) * y + y ^ j) = ((j + 1 : ℕ) : ℤ) * y ^ j := by
        rcases j with _ | j'
        · simp
        · rw [Nat.add_sub_cancel, pow_succ y j']; push_cast; ring
      have h3' : (y ^ j + (j : ℤ) * y ^ (j - 1) * ((p : ℤ) * t)) * (y + (p : ℤ) * t) ≡
          y ^ (j + 1) + ((j + 1 : ℕ) : ℤ) * y ^ (j + 1 - 1) * ((p : ℤ) * t)
            [ZMOD (p : ℤ) ^ 2] := by
        rw [Nat.add_sub_cancel, pow_succ y j]
        rwa [h4] at h3
      rw [pow_succ (y + (p : ℤ) * t) j]
      exact h1.trans h3'
  have hsum_mod : ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i) ≡
      (p : ℤ) * y ^ (p - 1) [ZMOD (p : ℤ) ^ 2] := by
    have hterm : ∀ i ∈ Finset.range p,
        x ^ i * y ^ (p - 1 - i) ≡
          y ^ (p - 1) + (i : ℤ) * (p : ℤ) * t * y ^ (p - 2) [ZMOD (p : ℤ) ^ 2] := by
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      have hmul := (hx ▸ hpow i).mul_right (y ^ (p - 1 - i))
      have h5 : (y ^ i + (i : ℤ) * y ^ (i - 1) * ((p : ℤ) * t)) * y ^ (p - 1 - i) =
          y ^ (p - 1) + (i : ℤ) * (p : ℤ) * t * y ^ (p - 2) := by
        rcases i with _ | i'
        · simp
        · rw [add_mul, ← pow_add, show i' + 1 + (p - 1 - (i' + 1)) = p - 1 by omega,
            Nat.add_sub_cancel]
          have : y ^ i' * y ^ (p - 1 - (i' + 1)) = y ^ (p - 2) := by
            rw [← pow_add]; congr 1; omega
          linear_combination ((i' + 1 : ℕ) : ℤ) * ((p : ℤ) * t) * this
      rwa [h5] at hmul
    have hsum1 := int_modEq_sum hterm
    have hsum2 : ∑ i ∈ Finset.range p, (y ^ (p - 1) + (i : ℤ) * (p : ℤ) * t * y ^ (p - 2)) =
        (p : ℤ) * y ^ (p - 1) + (∑ i ∈ Finset.range p, (i : ℤ)) * (p : ℤ) * t * y ^ (p - 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    have htri : (p : ℤ) ∣ ∑ i ∈ Finset.range p, (i : ℤ) := by
      have hnat : (∑ i ∈ Finset.range p, i) * 2 = p * (p - 1) :=
        Finset.sum_range_id_mul_two p
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have h2dvd : 2 ∣ p - 1 := by rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
      obtain ⟨m, hm⟩ := h2dvd
      have hsum_nat : ∑ i ∈ Finset.range p, i = p * m := by
        have : (∑ i ∈ Finset.range p, i) * 2 = (p * m) * 2 := by rw [hnat, hm]; ring
        omega
      refine ⟨(m : ℤ), ?_⟩
      have hcast : (∑ i ∈ Finset.range p, (i : ℤ)) = ((∑ i ∈ Finset.range p, i : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, hsum_nat]; push_cast; rfl
    obtain ⟨c, hc⟩ := htri
    have hmod2 : (p : ℤ) * y ^ (p - 1) +
          (∑ i ∈ Finset.range p, (i : ℤ)) * (p : ℤ) * t * y ^ (p - 2) ≡
        (p : ℤ) * y ^ (p - 1) [ZMOD (p : ℤ) ^ 2] := by
      rw [hc, Int.modEq_iff_dvd]
      exact ⟨-(c * t * y ^ (p - 2)), by ring⟩
    exact hsum1.trans (by rw [hsum2]; exact hmod2)
  set S : ℤ := ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)
  have hpS : (p : ℤ) ∣ S := by
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ 2 := ⟨p, by ring⟩
    have h2 : (p : ℤ) ∣ S - (p : ℤ) * y ^ (p - 1) :=
      h1.trans (Int.modEq_iff_dvd.mp hsum_mod.symm)
    have h3 : (p : ℤ) ∣ (p : ℤ) * y ^ (p - 1) := dvd_mul_right _ _
    have h4 := dvd_add h2 h3
    simpa using h4
  have hp2S : ¬ (p : ℤ) ^ 2 ∣ S := by
    intro h
    have h1 : (p : ℤ) ^ 2 ∣ (p : ℤ) * y ^ (p - 1) :=
      (Int.ModEq.dvd_iff hsum_mod).mp h
    have h2 : (p : ℤ) ∣ y ^ (p - 1) := by
      obtain ⟨c, hc⟩ := h1
      refine ⟨c, ?_⟩
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      nlinarith
    exact hpy ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h2)
  have hS0 : S ≠ 0 := fun h => hp2S (by rw [h]; exact dvd_zero _)
  have hvS : padicValInt p S = 1 := by
    have hge : 1 ≤ padicValInt p S := one_le_padicValInt hp hS0 hpS
    have hlt : padicValInt p S < 2 := padicValInt_lt_two hp hS0 hp2S
    omega
  rw [hfactor, padicValInt.mul hxy0 hS0, hvS]

private theorem padicValInt_pow_sub_pow_coprime {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : ¬ p ∣ m) {x y : ℤ} (hxy : x ≠ y) (hdvd : (p : ℤ) ∣ x - y) (hpy : ¬ (p : ℤ) ∣ y) :
    padicValInt p (x ^ m - y ^ m) = padicValInt p (x - y) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfactor : x ^ m - y ^ m = (x - y) * ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) := by
    have h := geom_sum₂_mul x y m; linarith
  set S : ℤ := ∑ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i)
  have hxy_mod : x ≡ y [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using hdvd.neg_right)
  have hS_mod : S ≡ (m : ℤ) * y ^ (m - 1) [ZMOD (p : ℤ)] := by
    have hterm : ∀ i ∈ Finset.range m, x ^ i * y ^ (m - 1 - i) ≡ y ^ (m - 1) [ZMOD (p : ℤ)] := by
      intro i hi
      have him : i < m := Finset.mem_range.mp hi
      have h1 := (hxy_mod.pow i).mul_right (y ^ (m - 1 - i))
      rwa [← pow_add, show i + (m - 1 - i) = m - 1 by omega] at h1
    simpa [S, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using int_modEq_sum hterm
  have hpS : ¬ (p : ℤ) ∣ S := by
    intro h
    have h1 : (p : ℤ) ∣ (m : ℤ) * y ^ (m - 1) := (Int.ModEq.dvd_iff hS_mod).mp h
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp'.dvd_or_dvd h1 with hm' | hy'
    · exact hpm (by exact_mod_cast hm')
    · exact hpy (hp'.dvd_of_dvd_pow hy')
  have hS0 : S ≠ 0 := fun h => hpS (by rw [h]; exact dvd_zero _)
  have hvS : padicValInt p S = 0 := padicValInt.eq_zero_of_not_dvd hpS
  rw [hfactor, padicValInt.mul (sub_ne_zero.mpr hxy) hS0, hvS, add_zero]

private theorem padicValInt_pow_sub_pow_odd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m)
    {x y : ℤ} (hxy : x ≠ y) (hdvd : (p : ℤ) ∣ x - y) (hpy : ¬ (p : ℤ) ∣ y) :
    padicValInt p (x ^ m - y ^ m) = padicValInt p (x - y) + m.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hpm : p ∣ m
    · obtain ⟨r, rfl⟩ := hpm
      have hr : 0 < r := Nat.pos_of_ne_zero fun h => by subst h; simp at hm
      have hrm : r < p * r := lt_mul_of_one_lt_left hr hp.one_lt
      have hpow_ne : x ^ r ≠ y ^ r := by
        intro h
        have hsum : x ^ r = y ^ r := h
        have hpxy : (p : ℤ) ∣ x - y := hdvd
        have hr_even : x = -y := by
          have habs : x.natAbs ^ r = y.natAbs ^ r := by
            have := congrArg Int.natAbs hsum
            simpa [Int.natAbs_pow] using this
          have hna : x.natAbs = y.natAbs := Nat.pow_left_injective hr.ne' habs
          rcases Int.natAbs_eq_natAbs_iff.mp hna with rfl | hneg
          · exact absurd rfl hxy
          · exact hneg
        rw [hr_even] at hpxy
        have h2y : (p : ℤ) ∣ (2 : ℤ) * y := by
          have : (2 : ℤ) * y = -((-y) - y) := by ring
          rw [this]; exact hpxy.neg_right
        have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        rcases hp'.dvd_or_dvd h2y with h2 | hy
        · have : p ∣ 2 := by exact_mod_cast h2
          exact hp2 (Nat.le_antisymm (Nat.le_of_dvd two_pos this) hp.two_le)
        · exact hpy hy
      have hpxr : (p : ℤ) ∣ x ^ r - y ^ r := hdvd.trans (sub_dvd_pow_sub_pow x y r)
      have hpyr : ¬ (p : ℤ) ∣ y ^ r := fun h =>
        hpy ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
      have hval_mul : (p * r).factorization p = 1 + r.factorization p := by
        rw [Nat.factorization_mul hp.ne_zero hr.ne', Finsupp.add_apply, hp.factorization_self]
      rw [mul_comm, pow_mul, pow_mul,
        padicValInt_pow_sub_pow_prime_odd hp hp2 hpow_ne hpxr hpyr,
        ih r hrm hr, mul_comm, hval_mul]
      ring
    · rw [padicValInt_pow_sub_pow_coprime hp hm hpm hxy hdvd hpy,
        Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]

private theorem homogenizedCyclotomic_pos {a b n : ℕ} (hb : 0 < b) (hba : b < a) (hn : 0 < n) :
    0 < homogenizedCyclotomic n a b := by
  have h1 := (homogenizedCyclotomic_mem_Icc hb hba hn).1
  have hab : (1 : ℤ) ≤ (a : ℤ) - b := by omega
  exact lt_of_lt_of_le (pow_pos (by omega : (0 : ℤ) < (a : ℤ) - b) _) h1

private theorem padicValInt_finset_prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (f : ι → ℤ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValInt p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValInt p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValInt.mul ha0 hs0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **$p$-adic valuation of homogenized cyclotomic values at an odd prime.** Let $a > b$ be
positive integers, let $p$ be an odd prime dividing neither $a$ nor $b$, and let $k$ be the least
positive integer such that $p$ divides $a^k - b^k$. Write $v_p$ for the $p$-adic valuation and
$\Phi_n(a, b)$ for the homogenized cyclotomic value. Then for every positive integer $n$:
$v_p(\Phi_n(a, b)) = v_p(a^k - b^k)$ if $n = k$; $v_p(\Phi_n(a, b)) = 1$ if $n = p^\beta k$ for
some $\beta \ge 1$; and $v_p(\Phi_n(a, b)) = 0$ otherwise.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 3 (iv)
(quoted from reference [6]). -/
public theorem padicValInt_homogenizedCyclotomic_odd {a b n p k : ℕ} (hb : 0 < b)
    (hba : b < a) (hn : 0 < n) (hp : p.Prime) (hp2 : p ≠ 2) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b)
    (hk : 0 < k) (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m) :
    (n = k → padicValInt p (homogenizedCyclotomic n a b) =
        padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k)) ∧
      ((∃ β, 1 ≤ β ∧ n = p ^ β * k) → padicValInt p (homogenizedCyclotomic n a b) = 1) ∧
      (n ≠ k → (¬ ∃ β, 1 ≤ β ∧ n = p ^ β * k) →
        padicValInt p (homogenizedCyclotomic n a b) = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hkdvd : k ∣ p - 1 := dvd_pred_of_min_pow_sub_pow hp hpa hpb hk hpk hkmin
  have hpk_ndvd : ¬ p ∣ k := fun h => by
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (h.trans hkdvd)
    have h2 := hp.two_le
    omega
  have hsum_val : ∀ m, 0 < m →
      padicValInt p ((a : ℤ) ^ m - (b : ℤ) ^ m) =
        ∑ d ∈ m.divisors, padicValInt p (homogenizedCyclotomic d a b) := by
    intro m hm
    rw [← prod_divisors_homogenizedCyclotomic hm (a : ℤ) (b : ℤ)]
    exact padicValInt_finset_prod m.divisors _ fun d hd =>
      (homogenizedCyclotomic_pos hb hba (Nat.pos_of_mem_divisors hd)).ne'
  have hpow_ne : ∀ m, 0 < m → (a : ℤ) ^ m ≠ (b : ℤ) ^ m := by
    intro m hm h
    have h1 : a ^ m = b ^ m := by exact_mod_cast h
    have : b ^ m < a ^ m := Nat.pow_lt_pow_left hba hm.ne'
    omega
  have hpb_pow : ∀ m, ¬ (p : ℤ) ∣ (b : ℤ) ^ m := fun m h =>
    (show ¬ (p : ℤ) ∣ (b : ℤ) by exact_mod_cast hpb)
      ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  -- Strong induction on `n`:
  revert hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hnot_k : ∀ d, 0 < d → ¬ k ∣ d → padicValInt p (homogenizedCyclotomic d a b) = 0 := by
      intro d hd hnd
      have hndvd : ¬ (p : ℤ) ∣ (a : ℤ) ^ d - (b : ℤ) ^ d :=
        mt (pow_sub_pow_dvd_iff_dvd hp hpb hk hpk hkmin).mp hnd
      have h0 : padicValInt p ((a : ℤ) ^ d - (b : ℤ) ^ d) = 0 :=
        padicValInt.eq_zero_of_not_dvd hndvd
      rw [hsum_val d hd] at h0
      exact Finset.sum_eq_zero_iff.mp h0 d (Nat.mem_divisors_self d hd.ne')
    refine ⟨?_, ?_, ?_⟩
    · intro hnk
      subst n
      rw [hsum_val k hk, ← Finset.add_sum_erase _ _ (Nat.mem_divisors_self k hk.ne')]
      have hrest : ∑ d ∈ k.divisors.erase k, padicValInt p (homogenizedCyclotomic d a b) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne := Finset.ne_of_mem_erase hd
        have hd_pos := Nat.pos_of_mem_divisors hd_mem
        have hd_lt : d < k :=
          lt_of_le_of_ne (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hd_mem)) hd_ne
        exact hnot_k d hd_pos (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)
      rw [hrest, add_zero]
    · rintro ⟨β, hβ, rfl⟩
      have hvpβ : (p ^ β).factorization p = β := by
        rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
      have hval_tot : padicValInt p ((a : ℤ) ^ (p ^ β * k) - (b : ℤ) ^ (p ^ β * k)) =
          padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) + β := by
        rw [mul_comm, pow_mul, pow_mul,
          padicValInt_pow_sub_pow_odd hp hp2 (pow_pos hp.pos β) (hpow_ne k hk) hpk (hpb_pow k),
          hvpβ]
      rw [hsum_val (p ^ β * k) hn] at hval_tot
      let S : Finset ℕ := (Finset.range (β + 1)).image (fun j => p ^ j * k)
      have hSsub : S ⊆ (p ^ β * k).divisors := by
        intro d hd
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
        have hjle : j ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (pow_dvd_pow p hjle) k, hn.ne'⟩
      have houtside : ∀ d ∈ (p ^ β * k).divisors, d ∉ S →
          padicValInt p (homogenizedCyclotomic d a b) = 0 := by
        intro d hd hdS
        have hdpos := Nat.pos_of_mem_divisors hd
        by_cases hkd : k ∣ d
        · obtain ⟨m, rfl⟩ := hkd
          have hmdvd : m ∣ p ^ β := by
            have := Nat.dvd_of_mem_divisors hd
            rw [mul_comm (p ^ β) k] at this
            exact (Nat.mul_dvd_mul_iff_left hk).mp this
          obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow hp).mp hmdvd
          exact False.elim (hdS (Finset.mem_image.mpr
            ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), mul_comm _ _⟩))
        · exact hnot_k d hdpos hkd
      rw [← Finset.sum_subset hSsub houtside] at hval_tot
      have hinj : Set.InjOn (fun j => p ^ j * k) (Finset.range (β + 1)) := by
        intro i _ j _ hij
        have : p ^ i = p ^ j := Nat.eq_of_mul_eq_mul_right hk hij
        exact Nat.pow_right_injective hp.two_le this
      rw [Finset.sum_image (fun i hi j hj hij => hinj hi hj hij), Finset.sum_range_succ] at hval_tot
      have h0 : p ^ 0 * k < p ^ β * k := by
        rw [pow_zero, one_mul]
        exact lt_mul_of_one_lt_left hk (one_lt_pow₀ hp.one_lt (by omega))
      have hv0 : padicValInt p (homogenizedCyclotomic (p ^ 0 * k) a b) =
          padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) := by
        rw [pow_zero, one_mul]
        exact (ih k (by simpa using h0) hk).1 rfl
      have hmid : ∑ j ∈ Finset.range (β - 1),
          padicValInt p (homogenizedCyclotomic (p ^ (j + 1) * k) a b) = β - 1 := by
        have : ∀ j ∈ Finset.range (β - 1),
            padicValInt p (homogenizedCyclotomic (p ^ (j + 1) * k) a b) = 1 := by
          intro j hj
          have hjl : j + 1 < β := by have := Finset.mem_range.mp hj; omega
          have hlt : p ^ (j + 1) * k < p ^ β * k :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt hjl) hk
          exact (ih _ hlt (Nat.mul_pos (pow_pos hp.pos _) hk)).2.1 ⟨j + 1, by omega, rfl⟩
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hβeq : β = (β - 1) + 1 := by omega
      have hval2 : ∑ x ∈ Finset.range β, padicValInt p (homogenizedCyclotomic (p ^ x * k) a b) =
          padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) + (β - 1) := by
        conv_lhs => rw [hβeq, Finset.sum_range_succ']
        rw [hmid, hv0]; ring
      rw [hval2] at hval_tot
      omega
    · intro hne hnotpow
      by_cases hkd : k ∣ n
      · obtain ⟨m, rfl⟩ := hkd
        have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; simp at hn
        set β := m.factorization p
        have hval_tot : padicValInt p ((a : ℤ) ^ (k * m) - (b : ℤ) ^ (k * m)) =
            padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) + β := by
          rw [pow_mul, pow_mul,
            padicValInt_pow_sub_pow_odd hp hp2 hm (hpow_ne k hk) hpk (hpb_pow k)]
        rw [hsum_val (k * m) hn] at hval_tot
        let S : Finset ℕ := (Finset.range (β + 1)).image (fun j => p ^ j * k)
        have hpβ_dvd : p ^ β ∣ m := Nat.ordProj_dvd m p
        have hSsub : S ⊆ (k * m).divisors := by
          intro d hd
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
          have hjle : j ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : p ^ j * k ∣ p ^ β * k := Nat.mul_dvd_mul_right (pow_dvd_pow p hjle) k
          have h2 : p ^ β * k ∣ k * m := by
            rw [mul_comm k m]; exact Nat.mul_dvd_mul_right hpβ_dvd k
          exact Nat.mem_divisors.mpr ⟨h1.trans h2, hn.ne'⟩
        have hnotmem : k * m ∉ S := by
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          rcases j with _ | j'
          · rw [pow_zero, one_mul] at hj; exact hne hj.symm
          · exact hnotpow ⟨j' + 1, by omega, hj.symm⟩
        have hinj : Set.InjOn (fun j => p ^ j * k) (Finset.range (β + 1)) := by
          intro i _ j _ hij
          exact Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right hk hij)
        have hSsum : ∑ d ∈ S, padicValInt p (homogenizedCyclotomic d a b) =
            padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) + β := by
          rw [Finset.sum_image (fun i hi j hj hij => hinj hi hj hij), Finset.sum_range_succ']
          have hlt0 : k < k * m := by
            have hm1 : 1 < m := by
              by_contra h
              have : m = 1 := by omega
              subst this; exact hne (mul_one k)
            exact lt_mul_of_one_lt_right hk hm1
          have hv0 : padicValInt p (homogenizedCyclotomic (p ^ 0 * k) a b) =
              padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) := by
            rw [pow_zero, one_mul]; exact (ih k hlt0 hk).1 rfl
          have hrest : ∑ j ∈ Finset.range β,
              padicValInt p (homogenizedCyclotomic (p ^ (j + 1) * k) a b) = β := by
            have : ∀ j ∈ Finset.range β,
                padicValInt p (homogenizedCyclotomic (p ^ (j + 1) * k) a b) = 1 := by
              intro j hj
              have hjl : j + 1 ≤ β := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
              have hdvd_j : p ^ (j + 1) * k ∣ k * m := by
                rw [mul_comm k m]
                exact Nat.mul_dvd_mul_right ((pow_dvd_pow p hjl).trans hpβ_dvd) k
              have hne_j : p ^ (j + 1) * k ≠ k * m := fun h => hnotpow ⟨j + 1, by omega, h.symm⟩
              have hlt_j : p ^ (j + 1) * k < k * m :=
                lt_of_le_of_ne (Nat.le_of_dvd hn hdvd_j) hne_j
              exact (ih _ hlt_j (Nat.mul_pos (pow_pos hp.pos _) hk)).2.1 ⟨j + 1, by omega, rfl⟩
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul,
              mul_one]
          rw [hv0, hrest]; ring
        have hkm_mem : k * m ∈ (k * m).divisors \ S :=
          Finset.mem_sdiff.mpr ⟨Nat.mem_divisors_self (k * m) hn.ne', hnotmem⟩
        have hsplit := Finset.sum_sdiff hSsub
          (f := fun d => padicValInt p (homogenizedCyclotomic d a b))
        rw [hSsum, ← hval_tot] at hsplit
        have hsdiff0 : ∑ d ∈ (k * m).divisors \ S,
            padicValInt p (homogenizedCyclotomic d a b) = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp hsdiff0 _ hkm_mem
      · exact hnot_k n hn hkd

/-- **Prime divisors of homogenized cyclotomic values.** Let $a > b$ be coprime positive
integers, let $n \ge 2$, let $\Phi_n(a, b)$ be the homogenized cyclotomic value, let $p$ be a
prime dividing $\Phi_n(a, b)$, and let $k$ be the least positive integer such that $p$ divides
$a^k - b^k$. Then one of the following holds: (i) $p = 2$ and $n = 2^\beta$ for some
$\beta \ge 1$; (ii) $p \ge 3$, $n = k$, and $p$ is a primitive prime divisor of the term
$a^n - b^n$ of the sequence $(a^m - b^m)_{m \ge 0}$; (iii) $p$ is the greatest prime factor of
$n$, $p > 2$, $n = p^\beta k$ for some $\beta \ge 1$, and the $p$-adic valuation of
$\Phi_n(a, b)$ is $1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 4. -/
public theorem prime_dvd_homogenizedCyclotomic_cases {a b n p k : ℕ} (hb : 0 < b)
    (hba : b < a) (hab : a.Coprime b) (hn : 2 ≤ n) (hp : p.Prime)
    (hpΦ : (p : ℤ) ∣ homogenizedCyclotomic n a b) (hk : 0 < k)
    (hpk : (p : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k)
    (hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m) :
    (p = 2 ∧ ∃ β, 1 ≤ β ∧ n = 2 ^ β) ∨
      (3 ≤ p ∧ n = k ∧
        IntegerSequence.IsPrimitivePrimeDivisor (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n p) ∨
      (p ∈ n.primeFactors ∧ (∀ r ∈ n.primeFactors, r ≤ p) ∧ 2 < p ∧
        (∃ β, 1 ≤ β ∧ n = p ^ β * k) ∧ padicValInt p (homogenizedCyclotomic n a b) = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : 0 < n := by omega
  have hΦpos : 0 < homogenizedCyclotomic n a b := homogenizedCyclotomic_pos hb hba hn0
  have hp_anbn : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
    rw [← prod_divisors_homogenizedCyclotomic hn0 (a : ℤ) (b : ℤ)]
    exact hpΦ.trans (Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn0.ne'))
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpa : ¬ p ∣ a := by
    intro ha
    have ha' : (p : ℤ) ∣ (a : ℤ) ^ n := (show (p : ℤ) ∣ a by exact_mod_cast ha).trans
      (dvd_pow_self _ hn0.ne')
    have hb' : (p : ℤ) ∣ (b : ℤ) ^ n := by
      have := dvd_sub ha' hp_anbn; simpa using this
    have hpb : p ∣ b := by exact_mod_cast hp'.dvd_of_dvd_pow hb'
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha hpb)
  have hpb : ¬ p ∣ b := by
    intro hb_d
    have hb' : (p : ℤ) ∣ (b : ℤ) ^ n := (show (p : ℤ) ∣ b by exact_mod_cast hb_d).trans
      (dvd_pow_self _ hn0.ne')
    have ha' : (p : ℤ) ∣ (a : ℤ) ^ n := by
      have := dvd_add hp_anbn hb'; simpa using this
    have hpa' : p ∣ a := by exact_mod_cast hp'.dvd_of_dvd_pow ha'
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa' hb_d)
  have hv_pos : 0 < padicValInt p (homogenizedCyclotomic n a b) :=
    one_le_padicValInt hp hΦpos.ne' hpΦ
  by_cases hp2 : p = 2
  · subst hp2
    left
    have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
    have hb_odd : Odd b := Nat.odd_iff.mpr (by omega)
    have h2 := (padicValInt_two_homogenizedCyclotomic hb hba ha_odd hb_odd hn0).2.2.2
    have hex : ∃ β, n = 2 ^ β := by
      by_contra hno
      have := h2 hno
      omega
    obtain ⟨β, rfl⟩ := hex
    refine ⟨rfl, β, ?_, rfl⟩
    by_contra h0
    have : β = 0 := by omega
    subst this; simp at hn
  · right
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hodd := padicValInt_homogenizedCyclotomic_odd hb hba hn0 hp hp2 hpa hpb hk hpk hkmin
    by_cases hnk : n = k
    · left
      subst hnk
      refine ⟨hp3, rfl, hp, hn0, ?_, hpk, hkmin⟩
      have : (b : ℤ) ^ n < (a : ℤ) ^ n := by
        exact_mod_cast Nat.pow_lt_pow_left hba hn0.ne'
      omega
    · right
      have hex : ∃ β, 1 ≤ β ∧ n = p ^ β * k := by
        by_contra hno
        have := hodd.2.2 hnk hno
        omega
      obtain ⟨β, hβ, rfl⟩ := hex
      have hkdvd : k ∣ p - 1 := dvd_pred_of_min_pow_sub_pow hp hpa hpb hk hpk hkmin
      have hpmem : p ∈ (p ^ β * k).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) k, hn0.ne'⟩
      have hmax : ∀ r ∈ (p ^ β * k).primeFactors, r ≤ p := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := Nat.dvd_of_mem_primeFactors hr
        rcases hrp.dvd_mul.mp hrd with h1 | h2
        · exact (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h1) ▸ le_rfl
        · have : r ≤ p - 1 := Nat.le_of_dvd (by omega) (h2.trans hkdvd)
          omega
      exact ⟨hpmem, hmax, by omega, ⟨β, hβ, rfl⟩, hodd.2.1 ⟨β, hβ, rfl⟩⟩

/-- **A Zsigmondy prime $q$ that is not large satisfies $n = q - 1$.** Let $a > b$ be coprime
positive integers and let $n \ge 2$. If $q$ is a primitive prime divisor of the term $a^n - b^n$
of the integer sequence $(a^m - b^m)_{m \ge 0}$ and $q$ is not a large Zsigmondy prime for
$(a, b, n)$, then $n = q - 1$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 6. -/
public theorem eq_sub_one_of_not_isLargeZsigmondyPrime {a b n q : ℕ} (hb : 0 < b)
    (hba : b < a) (hcop : a.Coprime b) (hn : 2 ≤ n)
    (hq : IntegerSequence.IsPrimitivePrimeDivisor (fun m => (a : ℤ) ^ m - (b : ℤ) ^ m) n q)
    (hql : ¬ IsLargeZsigmondyPrime a b n q) :
    n = q - 1 := by
  have _ : 0 < b ∧ b < a := ⟨hb, hba⟩
  have hn0 : 0 < n := by omega
  have hqp : q.Prime := hq.prime
  have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
  have hqa : ¬ q ∣ a := by
    intro ha
    have ha' : (q : ℤ) ∣ (a : ℤ) ^ n := (show (q : ℤ) ∣ a by exact_mod_cast ha).trans
      (dvd_pow_self _ hn0.ne')
    have hb' : (q : ℤ) ∣ (b : ℤ) ^ n := by have := dvd_sub ha' hq.dvd; simpa using this
    exact hqp.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd ha (by exact_mod_cast hq'.dvd_of_dvd_pow hb'))
  have hqb : ¬ q ∣ b := by
    intro hb_d
    have hb' : (q : ℤ) ∣ (b : ℤ) ^ n := (show (q : ℤ) ∣ b by exact_mod_cast hb_d).trans
      (dvd_pow_self _ hn0.ne')
    have ha' : (q : ℤ) ∣ (a : ℤ) ^ n := by have := dvd_add hq.dvd hb'; simpa using this
    exact hqp.not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (by exact_mod_cast hq'.dvd_of_dvd_pow ha') hb_d)
  have hndvd : n ∣ q - 1 := dvd_pred_of_min_pow_sub_pow hqp hqa hqb hn0 hq.dvd hq.2.2.2.2
  have hle : n ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hqp.one_lt) hndvd
  have hnotgt : ¬ n + 1 < q := fun h => hql ⟨hq, Or.inr h⟩
  omega

private theorem homogenizedCyclotomic_swap_ge_two {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hn : 2 ≤ n) : homogenizedCyclotomic n b a = homogenizedCyclotomic n a b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : 0 < n := by omega
    have hprod := prod_divisors_homogenizedCyclotomic hn0 (b : ℤ) (a : ℤ)
    have hprod' := prod_divisors_homogenizedCyclotomic hn0 (a : ℤ) (b : ℤ)
    have hneg : (b : ℤ) ^ n - (a : ℤ) ^ n = -((a : ℤ) ^ n - (b : ℤ) ^ n) := by ring
    rw [hneg, ← hprod'] at hprod
    have h1mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0.ne'
    have hnmem : n ∈ n.divisors.erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n hn0.ne'⟩
    rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ hnmem] at hprod
    conv_rhs at hprod =>
      rw [← Finset.mul_prod_erase _ _ h1mem, ← Finset.mul_prod_erase _ _ hnmem]
    have h1eq : homogenizedCyclotomic 1 (b : ℤ) (a : ℤ) =
        -homogenizedCyclotomic 1 (a : ℤ) (b : ℤ) := by
      rw [homogenizedCyclotomic_one, homogenizedCyclotomic_one]; ring
    have hrest : ∏ d ∈ (n.divisors.erase 1).erase n, homogenizedCyclotomic d (b : ℤ) (a : ℤ) =
        ∏ d ∈ (n.divisors.erase 1).erase n, homogenizedCyclotomic d (a : ℤ) (b : ℤ) := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd_ne_n : d ≠ n := Finset.ne_of_mem_erase hd
      have hd_mem1 := Finset.mem_of_mem_erase hd
      have hd_ne_1 : d ≠ 1 := Finset.ne_of_mem_erase hd_mem1
      have hd_mem := Finset.mem_of_mem_erase hd_mem1
      have hd_pos := Nat.pos_of_mem_divisors hd_mem
      have hd_lt : d < n :=
        lt_of_le_of_ne (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_divisors hd_mem)) hd_ne_n
      exact ih d hd_lt (by omega)
    rw [h1eq, hrest] at hprod
    have hne1 : homogenizedCyclotomic 1 (a : ℤ) (b : ℤ) ≠ 0 :=
      (homogenizedCyclotomic_pos hb hba one_pos).ne'
    have hne_rest : ∏ d ∈ (n.divisors.erase 1).erase n,
        homogenizedCyclotomic d (a : ℤ) (b : ℤ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun d hd =>
        (homogenizedCyclotomic_pos hb hba
          (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)))).ne'
    have hne_prod : -(homogenizedCyclotomic 1 (a : ℤ) (b : ℤ) *
        ∏ d ∈ (n.divisors.erase 1).erase n, homogenizedCyclotomic d (a : ℤ) (b : ℤ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hne1 hne_rest)
    apply mul_left_cancel₀ hne_prod
    linear_combination hprod

private theorem isLargeZsigmondyPrime_swap {a b n p : ℕ} :
    IsLargeZsigmondyPrime a b n p ↔ IsLargeZsigmondyPrime b a n p := by
  have hneg : ∀ m : ℕ, (a : ℤ) ^ m - (b : ℤ) ^ m = -((b : ℤ) ^ m - (a : ℤ) ^ m) := fun m => by ring
  unfold IsLargeZsigmondyPrime IntegerSequence.IsPrimitivePrimeDivisor
    IntegerSequence.IsPrimitiveDivisor
  simp only [hneg, dvd_neg]

/-- **A size criterion for a large Zsigmondy prime.** Let $a$ and $b$ be distinct coprime
positive integers and let $n \ge 3$. If $(n + 1) q < \Phi_n(a, b)$ for every prime factor $q$ of
$n$, where $\Phi_n(a, b)$ is the homogenized cyclotomic value, then there is a large Zsigmondy
prime for $(a, b, n)$.

Equivalently, the hypothesis asks that $n + 1$ times the greatest prime factor of $n$ be less
than $\Phi_n(a, b)$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 7. -/
public theorem exists_isLargeZsigmondyPrime_of_lt {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hcop : a.Coprime b) (hn : 3 ≤ n)
    (hlt : ∀ q ∈ n.primeFactors, ((n + 1) * q : ℤ) < homogenizedCyclotomic n a b) :
    ∃ p, IsLargeZsigmondyPrime a b n p := by
  -- Reduce to `b < a`:
  suffices hmain : ∀ {a b : ℕ}, 0 < b → b < a → a.Coprime b →
      (∀ q ∈ n.primeFactors, ((n + 1) * q : ℤ) < homogenizedCyclotomic n a b) →
      ∃ p, IsLargeZsigmondyPrime a b n p by
    rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
    · obtain ⟨p, hp⟩ := hmain ha hlt_ab hcop.symm fun q hq => by
        rw [← homogenizedCyclotomic_swap_ge_two ha hlt_ab (by omega)]; exact hlt q hq
      exact ⟨p, isLargeZsigmondyPrime_swap.mpr hp⟩
    · exact hmain hb hgt_ab hcop hlt
  intro a b hb hba hcop hlt
  have hn0 : 0 < n := by omega
  have hΦpos : 0 < homogenizedCyclotomic n a b := homogenizedCyclotomic_pos hb hba hn0
  set M : ℕ := (homogenizedCyclotomic n a b).toNat
  have hMcast : (M : ℤ) = homogenizedCyclotomic n a b := Int.toNat_of_nonneg hΦpos.le
  have hMpos : 0 < M := by omega
  -- Let `qmax` be the greatest prime factor of `n`:
  have hne_pf : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨qmax, hqmax_mem, hqmax_ge⟩ := Finset.exists_max_image n.primeFactors id hne_pf
  have hqmax_le : qmax ≤ n := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqmax_mem)
  have hqmax_ne : qmax ≠ n + 1 := by omega
  by_contra hno
  push Not at hno
  -- Every prime `p ∣ M` satisfies `p ∈ {n + 1, qmax}` and `padicValNat p M = 1`:
  have hpf : ∀ p ∈ M.primeFactors, (p = n + 1 ∨ p = qmax) ∧ M.factorization p ≤ 1 := by
    intro p hpM
    have hp := Nat.prime_of_mem_primeFactors hpM
    have : Fact p.Prime := ⟨hp⟩
    have hpM_dvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpM
    have hpΦ : (p : ℤ) ∣ homogenizedCyclotomic n a b := by
      rw [← hMcast]; exact_mod_cast hpM_dvd
    have hp_anbn : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
      rw [← prod_divisors_homogenizedCyclotomic hn0 (a : ℤ) (b : ℤ)]
      exact hpΦ.trans (Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn0.ne'))
    have hex_k : ∃ m, 0 < m ∧ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m := ⟨n, hn0, hp_anbn⟩
    classical
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m := by
      intro m hm hlt_m hdvd
      exact Nat.find_min hex_k hlt_m ⟨hm, hdvd⟩
    have hfac_eq : M.factorization p = padicValInt p (homogenizedCyclotomic n a b) := by
      rw [← hMcast, padicValInt.of_nat, Nat.factorization_def M hp]
    rcases prime_dvd_homogenizedCyclotomic_cases hb hba hcop (by omega) hp hpΦ
        hk_spec.1 hk_spec.2 hkmin with
        ⟨rfl, β, hβ, hn_eq⟩ | ⟨_, _, hprim⟩ | ⟨hpmem, hpmax, _, _, hv1⟩
    · -- Case (i): `p = 2` and `n = 2 ^ β` (`β ≥ 2` since `3 ≤ n`)
      have hβ2 : 2 ≤ β := by
        by_contra hlt2
        have : β = 1 := by omega
        subst this; simp at hn_eq; omega
      have ha_odd : Odd a := by
        by_contra hev
        have h2a : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        have h2b : 2 ∣ b := by
          have : (2 : ℤ) ∣ (a : ℤ) ^ n := (show (2 : ℤ) ∣ a by exact_mod_cast h2a).trans
            (dvd_pow_self _ hn0.ne')
          have hb' : (2 : ℤ) ∣ (b : ℤ) ^ n := by have := dvd_sub this hp_anbn; simpa using this
          exact_mod_cast (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow hb'
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2b)
      have hb_odd : Odd b := by
        by_contra hev
        have h2b : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
        have h2a : 2 ∣ a := by
          have : (2 : ℤ) ∣ (b : ℤ) ^ n := (show (2 : ℤ) ∣ b by exact_mod_cast h2b).trans
            (dvd_pow_self _ hn0.ne')
          have ha' : (2 : ℤ) ∣ (a : ℤ) ^ n := by have := dvd_add hp_anbn this; simpa using this
          exact_mod_cast (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow ha'
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2b)
      have hv1 : padicValInt 2 (homogenizedCyclotomic n a b) = 1 :=
        (padicValInt_two_homogenizedCyclotomic hb hba ha_odd hb_odd hn0).2.2.1 ⟨β, hβ2, hn_eq⟩
      have hq2 : qmax = 2 := by
        have h1 : qmax ∣ 2 ^ β := hn_eq ▸ Nat.dvd_of_mem_primeFactors hqmax_mem
        exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hqmax_mem)
          Nat.prime_two).mp ((Nat.prime_of_mem_primeFactors hqmax_mem).dvd_of_dvd_pow h1)
      exact ⟨Or.inr hq2.symm, by rw [hfac_eq, hv1]⟩
    · -- Case (ii): `p` is a primitive prime divisor of `a^n - b^n`
      have hnl : ¬ IsLargeZsigmondyPrime a b n p := hno p
      have hpn : n = p - 1 :=
        eq_sub_one_of_not_isLargeZsigmondyPrime hb hba hcop (by omega) hprim hnl
      have hp_eq : p = n + 1 := by have := hp.two_le; omega
      have hnot2 : ¬ (p : ℤ) ^ 2 ∣ homogenizedCyclotomic n a b := by
        intro h2
        apply hnl
        refine ⟨hprim, Or.inl ?_⟩
        rw [← prod_divisors_homogenizedCyclotomic hn0 (a : ℤ) (b : ℤ)]
        exact h2.trans (Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self n hn0.ne'))
      have hv_lt2 : M.factorization p < 2 := by
        by_contra hge2
        push Not at hge2
        have h2 : p ^ 2 ∣ M := (Nat.Prime.pow_dvd_iff_le_factorization hp hMpos.ne').mpr hge2
        exact hnot2 (by rw [← hMcast]; exact_mod_cast h2)
      exact ⟨Or.inl hp_eq, by omega⟩
    · -- Case (iii): `p = qmax` and `padicValInt p Φ_n = 1`
      have hpq : p = qmax := le_antisymm (hqmax_ge p hpmem) (hpmax qmax hqmax_mem)
      exact ⟨Or.inr hpq, by rw [hfac_eq, hv1]⟩
  -- Therefore `M ∣ (n + 1) * qmax`, so `M ≤ (n + 1) * qmax`, contradicting `hlt qmax`:
  have hMdvd : M ∣ (n + 1) * qmax := by
    have hfac_eq : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M :=
      Nat.prod_factorization_pow_eq_self hMpos.ne'
    rw [← hfac_eq]
    have hsub : M.primeFactors ⊆ {n + 1, qmax} := by
      intro p hp
      rcases (hpf p hp).1 with rfl | rfl <;> simp
    have hprod_le : ∏ p ∈ M.primeFactors, p ^ M.factorization p ∣
        ∏ p ∈ M.primeFactors, p :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        have hle := (hpf p hp).2
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · rw [h0, pow_zero]; exact one_dvd p
        · rw [h1, pow_one]
    have hprod2 : ∏ p ∈ M.primeFactors, p ∣ ∏ p ∈ ({n + 1, qmax} : Finset ℕ), p :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hpair : ∏ p ∈ ({n + 1, qmax} : Finset ℕ), p = (n + 1) * qmax := by
      rw [Finset.prod_pair hqmax_ne.symm]
    exact hprod_le.trans (hpair ▸ hprod2)
  have hMle : M ≤ (n + 1) * qmax :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.prime_of_mem_primeFactors hqmax_mem).pos) hMdvd
  have hlt' := hlt qmax hqmax_mem
  rw [← hMcast] at hlt'
  have hlt_nat : (n + 1) * qmax < M := by exact_mod_cast hlt'
  omega

/-! ### Universal lower bound `(a * b) ^ φ(n) < Φ_n(a, b) ^ 2` and totient bounds -/

private theorem homogenizedCyclotomic_sq_gt_mul_pow {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hn : 2 ≤ n) : ((a : ℤ) * b) ^ n.totient < (homogenizedCyclotomic n a b) ^ 2 := by
  have hn0 : 0 < n := by omega
  have hbC : ((b : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hcast := homogenizedCyclotomic_cast (K := ℂ) n (a : ℤ) (b : ℤ) hbC
  have hprim : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n hn0.ne'⟩
  have hcyc : Polynomial.cyclotomic n ℂ =
      ∏ ζ ∈ primitiveRoots n ℂ, (Polynomial.X - Polynomial.C ζ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim.choose_spec
  have hcard : (primitiveRoots n ℂ).card = n.totient := by
    have hdeg := congrArg Polynomial.natDegree hcyc
    rw [Polynomial.natDegree_cyclotomic,
      Polynomial.natDegree_prod _ _ (fun ζ _ => Polynomial.X_sub_C_ne_zero ζ)] at hdeg
    simpa [Polynomial.natDegree_X_sub_C] using hdeg.symm
  have hprod_ab : ((homogenizedCyclotomic n a b : ℤ) : ℂ) =
      ∏ ζ ∈ primitiveRoots n ℂ, ((a : ℂ) - (b : ℂ) * ζ) := by
    rw [hcast, hcyc, Polynomial.eval_prod]
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ζ _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    have hbC' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp [hbC']
  have hprod_one : (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : ℂ) =
      ∏ ζ ∈ primitiveRoots n ℂ, ((1 : ℂ) - ζ) := by
    have h1 : (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : ℂ) =
        (Polynomial.cyclotomic n ℂ).eval 1 := by
      rw [← Polynomial.map_cyclotomic_int n ℂ]
      simpa using (Polynomial.eval_map_apply (Int.castRingHom ℂ) (1 : ℤ)
        (p := Polynomial.cyclotomic n ℤ)).symm
    rw [h1, hcyc, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun ζ _ => by simp
  have hnorm_ab : ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 =
      ∏ ζ ∈ primitiveRoots n ℂ, Complex.normSq ((a : ℂ) - (b : ℂ) * ζ) := by
    have h := congrArg Complex.normSq hprod_ab
    simpa only [map_prod, Complex.normSq_apply, Complex.intCast_re, Complex.intCast_im,
      mul_zero, add_zero, sq] using h
  have hnorm_one : (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : ℝ) ^ 2 =
      ∏ ζ ∈ primitiveRoots n ℂ, Complex.normSq ((1 : ℂ) - ζ) := by
    have h := congrArg Complex.normSq hprod_one
    simpa only [map_prod, Complex.normSq_apply, Complex.intCast_re, Complex.intCast_im,
      mul_zero, add_zero, sq] using h
  have hstep : ∀ ζ ∈ primitiveRoots n ℂ,
      (a : ℝ) * b * Complex.normSq ((1 : ℂ) - ζ) < Complex.normSq ((a : ℂ) - (b : ℂ) * ζ) := by
    intro ζ hζ
    have hpr : IsPrimitiveRoot ζ n := (mem_primitiveRoots hn0).mp hζ
    have hζ1 : Complex.normSq ζ = 1 := by
      have hpow : (Complex.normSq ζ) ^ n = 1 := by
        rw [← map_pow, hpr.pow_eq_one, map_one]
      have hnn : 0 ≤ Complex.normSq ζ := Complex.normSq_nonneg ζ
      have h1 : Complex.normSq ζ ≤ 1 := by
        by_contra hgt; push Not at hgt
        have := one_lt_pow₀ hgt hn0.ne'; linarith
      have h2 : 1 ≤ Complex.normSq ζ := by
        by_contra hlt; push Not at hlt
        have := pow_lt_one₀ hnn hlt hn0.ne'; linarith
      linarith
    have hre_im : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, sq] using hζ1
    have hdiff : Complex.normSq ((a : ℂ) - (b : ℂ) * ζ) -
        (a : ℝ) * b * Complex.normSq ((1 : ℂ) - ζ) = ((a : ℝ) - b) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im,
        zero_mul, sub_zero, zero_sub, add_zero]
      linear_combination ((b : ℝ) ^ 2 - (a : ℝ) * b) * hre_im
    have hpos : (0 : ℝ) < ((a : ℝ) - b) ^ 2 := by
      have : (b : ℝ) < a := by exact_mod_cast hba
      positivity
    linarith
  have hne : (primitiveRoots n ℂ).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.totient_pos.mpr hn0
  have hlt_real : ((a : ℝ) * b) ^ n.totient *
      (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : ℝ) ^ 2 <
      ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 := by
    rw [hnorm_ab, hnorm_one, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have hprod_lt : ∀ (s : Finset ℂ), s.Nonempty →
        (∀ ζ ∈ s, 0 ≤ (a : ℝ) * b * Complex.normSq ((1 : ℂ) - ζ)) →
        (∀ ζ ∈ s, (a : ℝ) * b * Complex.normSq ((1 : ℂ) - ζ) <
          Complex.normSq ((a : ℂ) - (b : ℂ) * ζ)) →
        ∏ ζ ∈ s, (a : ℝ) * b * Complex.normSq ((1 : ℂ) - ζ) <
          ∏ ζ ∈ s, Complex.normSq ((a : ℂ) - (b : ℂ) * ζ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert x t hx ih =>
        intro _ hnn hlt
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        rcases t.eq_empty_or_nonempty with rfl | htne
        · simpa using hlt x (Finset.mem_insert_self x ∅)
        · exact mul_lt_mul'' (hlt x (Finset.mem_insert_self x t))
            (ih htne (fun y hy => hnn y (Finset.mem_insert_of_mem hy))
              (fun y hy => hlt y (Finset.mem_insert_of_mem hy)))
            (hnn x (Finset.mem_insert_self x t))
            (Finset.prod_nonneg fun y hy => hnn y (Finset.mem_insert_of_mem hy))
    exact hprod_lt _ hne (fun ζ _ => mul_nonneg (by positivity) (Complex.normSq_nonneg _)) hstep
  have heval1_ne : (Polynomial.cyclotomic n ℤ).eval 1 ≠ 0 := by
    intro h0
    have h0C : (Polynomial.cyclotomic n ℂ).eval 1 = 0 := by
      rw [← Polynomial.map_cyclotomic_int n ℂ]
      have hev := (Polynomial.eval_map_apply (Int.castRingHom ℂ) (1 : ℤ)
        (p := Polynomial.cyclotomic n ℤ)).symm
      rw [show (Int.castRingHom ℂ) 1 = (1 : ℂ) by simp] at hev
      rw [← hev, h0, map_zero]
    rw [hcyc, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0C
    obtain ⟨ζ, hζ, hζ0⟩ := h0C
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hζ0
    have hpr : IsPrimitiveRoot (1 : ℂ) n := hζ0 ▸ (mem_primitiveRoots hn0).mp hζ
    have hdvd1 : n ∣ 1 := hpr.dvd_of_pow_eq_one 1 (by simp)
    have : n ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
    omega
  have heval1_sq : (1 : ℝ) ≤ (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ ((Polynomial.cyclotomic n ℤ).eval 1) ^ 2 := by
      have : 0 < ((Polynomial.cyclotomic n ℤ).eval 1) ^ 2 := sq_pos_of_ne_zero heval1_ne
      omega
    exact_mod_cast h1
  have hlt_real2 : ((a : ℝ) * b) ^ n.totient < ((homogenizedCyclotomic n a b : ℤ) : ℝ) ^ 2 := by
    have hmul : ((a : ℝ) * b) ^ n.totient * 1 ≤
        ((a : ℝ) * b) ^ n.totient * (((Polynomial.cyclotomic n ℤ).eval 1 : ℤ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left heval1_sq (by positivity)
    linarith
  exact_mod_cast hlt_real2

private theorem two_mul_sq_le_nine_mul_totient_cube (n : ℕ) :
    2 * n ^ 2 ≤ 9 * n.totient ^ 3 := by
  let w (m : ℕ) : ℕ := (if 2 ∣ m then 4 else 1) * (if 3 ∣ m then 9 else 1)
  let d (m : ℕ) : ℕ := if 3 ∣ m then 8 else 1
  have hmain : d n * n ^ 2 ≤ n.totient ^ 3 * w n := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      rw [Nat.totient_prime_pow_succ hp]
      have h2_iff : 2 ∣ p ^ (k + 1) ↔ p = 2 := by
        constructor
        · intro h
          exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)
            |>.symm
        · rintro rfl; exact dvd_pow_self 2 (by omega)
      have h3_iff : 3 ∣ p ^ (k + 1) ↔ p = 3 := by
        constructor
        · intro h
          exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
            (Nat.prime_three.dvd_of_dvd_pow h) |>.symm
        · rintro rfl; exact dvd_pow_self 3 (by omega)
      by_cases hp2 : p = 2
      · subst hp2
        simp only [d, w, h2_iff, h3_iff, ↓reduceIte,
          show (2 : ℕ) ≠ 3 by decide, one_mul, mul_one]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : (2 ^ (k + 1)) ^ 2 = 4 * (2 ^ k) ^ 2 := by rw [pow_succ]; ring
        rw [h2]; nlinarith
      · by_cases hp3 : p = 3
        · subst hp3
          simp only [d, w, h2_iff, h3_iff, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide, one_mul]
          have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
          have h2 : 8 * (3 ^ (k + 1)) ^ 2 = 72 * (3 ^ k) ^ 2 := by rw [pow_succ]; ring
          have h3 : (3 ^ k * (3 - 1)) ^ 3 * 9 = 72 * (3 ^ k) ^ 3 := by ring
          rw [h2, h3]; nlinarith
        · simp only [d, w, h2_iff, h3_iff, hp2, hp3, ↓reduceIte, one_mul, mul_one]
          have hp5 : 5 ≤ p := by
            have := hp.two_le; rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩ <;> omega
          have h1 : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
          have h2 : p ^ 2 ≤ (p - 1) ^ 3 := by
            obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            nlinarith
          calc (p ^ (k + 1)) ^ 2 = (p ^ k) ^ 2 * p ^ 2 := by rw [pow_succ]; ring
            _ ≤ (p ^ k) ^ 3 * (p - 1) ^ 3 :=
                Nat.mul_le_mul (by nlinarith) h2
            _ = (p ^ k * (p - 1)) ^ 3 := by ring
    | zero => simp [d, w]
    | one => simp [d, w]
    | coprime a b _ _ hab iha ihb =>
      rw [Nat.totient_mul hab, mul_pow, mul_pow]
      have hd_mul : d (a * b) = d a * d b := by
        dsimp only [d]
        by_cases ha3 : 3 ∣ a
        · have hb3 : ¬ 3 ∣ b := fun hb3 =>
            Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha3 hb3)
          simp [ha3, hb3, dvd_mul_of_dvd_left ha3]
        · by_cases hb3 : 3 ∣ b
          · simp [ha3, hb3, dvd_mul_of_dvd_right hb3]
          · simp [ha3, hb3, Nat.prime_three.dvd_mul]
      have hw_mul : w (a * b) = w a * w b := by
        dsimp only [w]
        have h2 : (if 2 ∣ a * b then 4 else 1) =
            (if 2 ∣ a then 4 else 1) * (if 2 ∣ b then 4 else 1) := by
          by_cases ha2 : 2 ∣ a
          · have hb2 : ¬ 2 ∣ b := fun hb2 =>
              Nat.prime_two.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha2 hb2)
            simp [ha2, hb2, dvd_mul_of_dvd_left ha2]
          · by_cases hb2 : 2 ∣ b
            · simp [ha2, hb2, dvd_mul_of_dvd_right hb2]
            · simp [ha2, hb2, Nat.prime_two.dvd_mul]
        have h3 : (if 3 ∣ a * b then 9 else 1) =
            (if 3 ∣ a then 9 else 1) * (if 3 ∣ b then 9 else 1) := by
          by_cases ha3 : 3 ∣ a
          · have hb3 : ¬ 3 ∣ b := fun hb3 =>
              Nat.prime_three.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha3 hb3)
            simp [ha3, hb3, dvd_mul_of_dvd_left ha3]
          · by_cases hb3 : 3 ∣ b
            · simp [ha3, hb3, dvd_mul_of_dvd_right hb3]
            · simp [ha3, hb3, Nat.prime_three.dvd_mul]
        rw [h2, h3]; ring
      rw [hd_mul, hw_mul]
      calc d a * d b * (a ^ 2 * b ^ 2) = (d a * a ^ 2) * (d b * b ^ 2) := by ring
        _ ≤ (a.totient ^ 3 * w a) * (b.totient ^ 3 * w b) := Nat.mul_le_mul iha ihb
        _ = a.totient ^ 3 * b.totient ^ 3 * (w a * w b) := by ring
  dsimp only [d, w] at hmain
  split_ifs at hmain <;> omega

private theorem eighteen_mul_pow_five_lt_two_pow {t : ℕ} (ht : 29 ≤ t) :
    18 * t ^ 5 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have hstep : 18 * (k + 1) ^ 5 ≤ 2 * (18 * k ^ 5) := by
      have hk1 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hk2 : k ^ 2 ≤ k ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hk3 : k ^ 3 ≤ k ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have h10_3 : 10 * k ^ 3 ≤ k ^ 4 :=
        calc 10 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 4 := by ring
      have h10_2 : 10 * k ^ 2 ≤ k ^ 4 := (Nat.mul_le_mul_left 10 hk2).trans h10_3
      have h5_1 : 5 * k ≤ k ^ 4 := by
        have : 5 * k ≤ 10 * k ^ 2 := by nlinarith
        exact this.trans h10_2
      have h1k : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ (by omega)
      have h9 : 9 * k ^ 4 ≤ k ^ 5 :=
        calc 9 * k ^ 4 ≤ k * k ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = k ^ 5 := by ring
      have hexp : (k + 1) ^ 5 = k ^ 5 + 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 := by ring
      linarith
    linarith

private theorem le_105_of_totient_le_28 {n : ℕ} (hn : 0 < n) (ht : n.totient ≤ 28) :
    n ≤ 105 := by
  have hprod_dvd : ∏ p ∈ n.primeFactors, (p - 1) ∣ n.totient := by
    have h1 : n.totient = n.factorization.prod (fun p k => p ^ (k - 1) * (p - 1)) := by
      rw [Nat.totient_eq_prod_factorization hn.ne']
    rw [h1, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => dvd_mul_left _ _
  have hprod_le : ∏ p ∈ n.primeFactors, (p - 1) ≤ 28 :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hn) hprod_dvd).trans ht
  -- `n * ∏_{p ∈ pf} (p - 1) = n.totient * ∏_{p ∈ pf} p`:
  have htot_eq : n * ∏ p ∈ n.primeFactors, (p - 1) = n.totient * ∏ p ∈ n.primeFactors, p := by
    rw [Nat.totient_eq_prod_factorization hn.ne', Finsupp.prod, Nat.support_factorization]
    conv_lhs =>
      arg 1
      rw [← Nat.prod_factorization_pow_eq_self hn.ne', Finsupp.prod, Nat.support_factorization]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : 1 ≤ n.factorization p := by
      have hne : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
      omega
    have hpow : p ^ (n.factorization p - 1) * p = p ^ n.factorization p := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    calc p ^ n.factorization p * (p - 1) = (p ^ (n.factorization p - 1) * p) * (p - 1) := by
          rw [hpow]
      _ = p ^ (n.factorization p - 1) * (p - 1) * p := by ring
  let big : Finset ℕ := n.primeFactors \ {2, 3, 5}
  have hbig_ge7 : ∀ p ∈ big, 7 ≤ p := by
    intro p hp
    have hmem := (Finset.mem_sdiff.mp hp).1
    have hnot := (Finset.mem_sdiff.mp hp).2
    have hpr := Nat.prime_of_mem_primeFactors hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have := hpr.two_le
    rcases hpr.eq_two_or_odd' with rfl | ⟨m, rfl⟩
    · exact absurd rfl hnot.1
    · have : 2 * m + 1 ≠ 3 := hnot.2.1; have : 2 * m + 1 ≠ 5 := hnot.2.2; omega
  have hbig_card : big.card ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_sdiff.mp hp).1
      · exact (Finset.mem_sdiff.mp hq).1
    have hle := Finset.prod_le_prod_of_subset_of_one_le hsub (f := fun r => r - 1) fun r hr _ => by
      have := (Nat.prime_of_mem_primeFactors hr).two_le; omega
    rw [Finset.prod_pair hpq] at hle
    have hp6 : 6 ≤ p - 1 := by have := hbig_ge7 p hp; omega
    have hq6 : 6 ≤ q - 1 := by have := hbig_ge7 q hq; omega
    nlinarith
  have hratio : 4 * ∏ p ∈ n.primeFactors, p ≤ 15 * ∏ p ∈ n.primeFactors, (p - 1) := by
    have hsplit : n.primeFactors = (n.primeFactors ∩ {2, 3, 5}) ∪ big := by
      ext x; simp [big]
    have hdisj : Disjoint (n.primeFactors ∩ {2, 3, 5}) big :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj]
    by_cases hb0 : big = ∅
    · rw [hb0, Finset.prod_empty, mul_one, Finset.prod_empty, mul_one]
      have hsub : n.primeFactors ∩ {2, 3, 5} ⊆ {2, 3, 5} := Finset.inter_subset_right
      have hmul_le : ∀ s : Finset ℕ, s ⊆ ({2, 3, 5} : Finset ℕ) →
          4 * ∏ p ∈ s, p ≤ 15 * ∏ p ∈ s, (p - 1) := by
        intro s hs
        have hmem : s ∈ ({2, 3, 5} : Finset ℕ).powerset := Finset.mem_powerset.mpr hs
        revert s hmem; decide
      exact hmul_le _ hsub
    · have hcard1 : big.card = 1 := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb0)
        omega
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      rw [hp_eq, Finset.prod_singleton, Finset.prod_singleton]
      have hp_big : p ∈ big := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hp7 : 7 ≤ p := hbig_ge7 p hp_big
      have hnot35 : ¬ (3 ∈ n.primeFactors ∧ 5 ∈ n.primeFactors) := by
        rintro ⟨h3, h5⟩
        have hsub : ({3, 5, p} : Finset ℕ) ⊆ n.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact h3
          · exact h5
          · exact (Finset.mem_sdiff.mp hp_big).1
        have hle := Finset.prod_le_prod_of_subset_of_one_le hsub (f := fun r => r - 1)
          fun r hr _ => by have := (Nat.prime_of_mem_primeFactors hr).two_le; omega
        have h35 : (3 : ℕ) ∉ ({5, p} : Finset ℕ) := by simp; omega
        have h5p : (5 : ℕ) ∉ ({p} : Finset ℕ) := by simp; omega
        rw [Finset.prod_insert h35, Finset.prod_insert h5p, Finset.prod_singleton] at hle
        have hp6 : 6 ≤ p - 1 := by omega
        nlinarith
      have hsmall : 2 * ∏ r ∈ n.primeFactors ∩ {2, 3, 5}, r ≤
          6 * ∏ r ∈ n.primeFactors ∩ {2, 3, 5}, (r - 1) := by
        have hsub : n.primeFactors ∩ {2, 3, 5} ⊆ {2, 3, 5} := Finset.inter_subset_right
        have hnot35' : ¬ (3 ∈ n.primeFactors ∩ {2, 3, 5} ∧ 5 ∈ n.primeFactors ∩ {2, 3, 5}) := by
          rintro ⟨h3, h5⟩; exact hnot35 ⟨(Finset.mem_inter.mp h3).1, (Finset.mem_inter.mp h5).1⟩
        have hdec : ∀ s ∈ ({2, 3, 5} : Finset ℕ).powerset,
            ¬ (3 ∈ s ∧ 5 ∈ s) → 2 * ∏ r ∈ s, r ≤ 6 * ∏ r ∈ s, (r - 1) := by decide
        exact hdec _ (Finset.mem_powerset.mpr hsub) hnot35'
      have hp_rat : 6 * p ≤ 7 * (p - 1) := by omega
      calc 4 * ((∏ r ∈ n.primeFactors ∩ {2, 3, 5}, r) * p)
          = (2 * ∏ r ∈ n.primeFactors ∩ {2, 3, 5}, r) * (2 * p) := by ring
        _ ≤ (6 * ∏ r ∈ n.primeFactors ∩ {2, 3, 5}, (r - 1)) * (2 * p) :=
            Nat.mul_le_mul_right _ hsmall
        _ = (2 * ∏ r ∈ n.primeFactors ∩ {2, 3, 5}, (r - 1)) * (6 * p) := by ring
        _ ≤ (2 * ∏ r ∈ n.primeFactors ∩ {2, 3, 5}, (r - 1)) * (7 * (p - 1)) :=
            Nat.mul_le_mul_left _ hp_rat
        _ = 14 * ((∏ r ∈ n.primeFactors ∩ {2, 3, 5}, (r - 1)) * (p - 1)) := by ring
        _ ≤ 15 * ((∏ r ∈ n.primeFactors ∩ {2, 3, 5}, (r - 1)) * (p - 1)) := by omega
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have h4n : 4 * n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      15 * n.totient * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc 4 * n * ∏ p ∈ n.primeFactors, (p - 1)
        = 4 * (n * ∏ p ∈ n.primeFactors, (p - 1)) := by ring
      _ = 4 * (n.totient * ∏ p ∈ n.primeFactors, p) := by rw [htot_eq]
      _ = n.totient * (4 * ∏ p ∈ n.primeFactors, p) := by ring
      _ ≤ n.totient * (15 * ∏ p ∈ n.primeFactors, (p - 1)) := Nat.mul_le_mul_left _ hratio
      _ = 15 * n.totient * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  have h4n' : 4 * n ≤ 15 * n.totient := Nat.le_of_mul_le_mul_right h4n hprod_pos
  omega

private theorem isLargeZsigmondyPrime_of_zmod {a b n p : ℕ} (_hb : 0 < b) (_hba : b < a)
    (hn : 2 ≤ n) (hp : p.Prime) (hgt : n + 1 < p)
    (_hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b)
    (hdvd : (a : ZMod p) ^ n = (b : ZMod p) ^ n)
    (hmin : ∀ q : Fin (n + 1), q.val ∣ n → q.val.Prime →
      (a : ZMod p) ^ (n / q.val) ≠ (b : ZMod p) ^ (n / q.val)) :
    IsLargeZsigmondyPrime a b n p := by
  have hn0 : 0 < n := by omega
  have hdvd_int : (p : ℤ) ∣ (a : ℤ) ^ n - (b : ℤ) ^ n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact sub_eq_zero.mpr hdvd
  refine ⟨⟨hp, hn0, hp.two_le, hdvd_int, ?_⟩, Or.inr hgt⟩
  intro s hs hs_lt hps
  classical
  have hex : ∃ m, 0 < m ∧ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m := ⟨s, hs, hps⟩
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hkmin : ∀ m, 0 < m → m < k → ¬ (p : ℤ) ∣ (a : ℤ) ^ m - (b : ℤ) ^ m :=
    fun m hm hlt hd => Nat.find_min hex hlt ⟨hm, hd⟩
  have hkn : k ∣ n := (pow_sub_pow_dvd_iff_dvd hp hpb hk_spec.1 hk_spec.2 hkmin).mp hdvd_int
  have hkle : k ≤ s := Nat.find_min' hex ⟨hs, hps⟩
  have hklt : k < n := lt_of_le_of_lt hkle hs_lt
  obtain ⟨m, hm⟩ := hkn
  have hm1 : 1 < m := by
    by_contra h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp at hm <;> omega
  obtain ⟨q, hqp, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hqn : q ∣ n := hqm.trans ⟨k, by rw [hm, mul_comm]⟩
  have hqle : q ≤ n := Nat.le_of_dvd hn0 hqn
  have hkdiv : k ∣ n / q := by
    obtain ⟨r, rfl⟩ := hqm
    have : n / q = k * r := by
      rw [hm, show k * (q * r) = q * (k * r) by ring, Nat.mul_div_cancel_left _ hqp.pos]
    rw [this]; exact dvd_mul_right k r
  have hdiv_int : (p : ℤ) ∣ (a : ℤ) ^ (n / q) - (b : ℤ) ^ (n / q) :=
    (pow_sub_pow_dvd_iff_dvd hp hpb hk_spec.1 hk_spec.2 hkmin).mpr hkdiv
  have hdiv_zmod : (a : ZMod p) ^ (n / q) = (b : ZMod p) ^ (n / q) := by
    rw [← sub_eq_zero]
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdiv_int
    simpa using h0
  exact hmin ⟨q, by omega⟩ hqn hqp hdiv_zmod

private lemma le_of_mem_primeFactors_dvd {n m q : ℕ}
    (hdiv : ∀ r : Fin (n + 1), r.val ∣ n → r.val.Prime → r.val ≤ m)
    (hq : q ∈ n.primeFactors) : q ≤ m :=
  hdiv ⟨q, by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hq).2.2)
      (Nat.dvd_of_mem_primeFactors hq)
    omega⟩ (Nat.dvd_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hq)

private theorem exists_of_mul_pow_gt {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 3 ≤ n)
    (hgt : ∀ q ∈ n.primeFactors, ((n + 1) * q) ^ 2 ≤ (a * b) ^ n.totient) :
    ∃ p, IsLargeZsigmondyPrime a b n p := by
  apply exists_isLargeZsigmondyPrime_of_lt (hb.trans hba) hb hba.ne' hcop hn
  intro q hq
  have h1 : ((a : ℤ) * b) ^ n.totient < (homogenizedCyclotomic n a b) ^ 2 :=
    homogenizedCyclotomic_sq_gt_mul_pow hb hba (by omega)
  have h2 : (((n + 1) * q : ℤ)) ^ 2 ≤ ((a : ℤ) * b) ^ n.totient := by
    exact_mod_cast hgt q hq
  have hΦ : 0 < homogenizedCyclotomic n a b := homogenizedCyclotomic_pos hb hba (by omega)
  nlinarith

private theorem totient_le_28_mem :
    ∀ n : Fin 106, 3 ≤ n.val → n.val.totient ≤ 28 →
      n.val ∉ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
        20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ) →
      n.val ∈ ({19, 23, 25, 27, 29, 32, 33, 35, 39, 40, 44, 45, 46, 48, 50,
        52, 54, 56, 58, 66, 70, 72, 78, 84, 90} : Finset ℕ) := by
  intro ⟨n, hn⟩ h3 htot hnot
  have h1 : ∀ k : Fin 54, 3 ≤ k.val → k.val.totient ≤ 28 →
      k.val ∉ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
        20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ) →
      k.val ∈ ({19, 23, 25, 27, 29, 32, 33, 35, 39, 40, 44, 45, 46, 48, 50,
        52, 54, 56, 58, 66, 70, 72, 78, 84, 90} : Finset ℕ) := by decide
  have h2 : ∀ k : Fin 26, (54 + k.val).totient ≤ 28 →
      (54 + k.val) ∉ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
        20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ) →
      (54 + k.val) ∈ ({19, 23, 25, 27, 29, 32, 33, 35, 39, 40, 44, 45, 46, 48, 50,
        52, 54, 56, 58, 66, 70, 72, 78, 84, 90} : Finset ℕ) := by decide
  have h3' : ∀ k : Fin 26, (80 + k.val).totient ≤ 28 →
      (80 + k.val) ∉ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
        20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ) →
      (80 + k.val) ∈ ({19, 23, 25, 27, 29, 32, 33, 35, 39, 40, 44, 45, 46, 48, 50,
        52, 54, 56, 58, 66, 70, 72, 78, 84, 90} : Finset ℕ) := by decide
  by_cases hlt1 : n < 54
  · exact h1 ⟨n, hlt1⟩ h3 htot hnot
  · by_cases hlt2 : n < 80
    · have heq : 54 + (n - 54) = n := by omega
      have hres := h2 ⟨n - 54, by omega⟩ (by simpa [heq] using htot) (by simpa [heq] using hnot)
      simpa [heq] using hres
    · have heq : 80 + (n - 80) = n := by omega
      have hres := h3' ⟨n - 80, by omega⟩ (by simpa [heq] using htot) (by simpa [heq] using hnot)
      simpa [heq] using hres

private theorem small_n_two_pow_gt :
    ∀ n ∈ ({19, 23, 25, 27, 29, 32, 33, 35, 39, 40, 44, 45, 46, 48, 50,
      52, 54, 56, 58, 66, 70, 72, 78, 84, 90} : Finset ℕ),
      ∀ q : Fin (n + 1), q.val ∣ n → q.val.Prime →
        ((n + 1) * q.val) ^ 2 ≤ 2 ^ n.totient := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Large Zsigmondy primes for exponents $n > 1$ outside six values.** Let $a > b$ be coprime
positive integers and let $n > 1$ with $n \notin \{2, 4, 6, 10, 12, 18\}$. Then there is a
large Zsigmondy prime for $(a, b, n)$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Lemma 8. -/
public theorem exists_isLargeZsigmondyPrime_of_not_mem {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 1 < n) (hn' : n ∉ ({2, 4, 6, 10, 12, 18} : Finset ℕ)) :
    ∃ p, IsLargeZsigmondyPrime a b n p := by
  have hn3 : 3 ≤ n := by
    have : n ≠ 2 := fun h => hn' (by simp [h])
    omega
  have hab2 : 2 ≤ a * b := by nlinarith
  by_cases ht : 29 ≤ n.totient
  · apply exists_of_mul_pow_gt hb hba hcop hn3
    intro q hq
    have hq_le : q ≤ n.totient + 1 := by
      have hqdvd : q - 1 ∣ n.totient := by
        rw [← Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)]
        exact Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hqdvd
      omega
    have hn1_sq : (n + 1) ^ 2 ≤ 9 * n.totient ^ 3 := by
      have hsq := two_mul_sq_le_nine_mul_totient_cube n
      have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      omega
    have hq_sq : q ^ 2 ≤ 2 * n.totient ^ 2 := by nlinarith
    have hprod : ((n + 1) * q) ^ 2 ≤ 18 * n.totient ^ 5 := by
      calc ((n + 1) * q) ^ 2 = (n + 1) ^ 2 * q ^ 2 := by ring
        _ ≤ (9 * n.totient ^ 3) * (2 * n.totient ^ 2) := Nat.mul_le_mul hn1_sq hq_sq
        _ = 18 * n.totient ^ 5 := by ring
    exact hprod.trans ((eighteen_mul_pow_five_lt_two_pow ht).le.trans
      (Nat.pow_le_pow_left hab2 _))
  · push Not at ht
    have hn105 : n ≤ 105 := le_105_of_totient_le_28 (by omega) (by omega)
    by_cases hsmall : n ∈ ({3, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17,
        20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ)
    · -- Handle the 23 small values of `n`:
      have hhelper : ∀ (abmax : ℕ),
          (∀ q : Fin (n + 1), q.val ∣ n → q.val.Prime →
            ((n + 1) * q.val) ^ 2 ≤ (abmax + 1) ^ n.totient) →
          (a * b ≤ abmax → ∃ p, IsLargeZsigmondyPrime a b n p) →
          ∃ p, IsLargeZsigmondyPrime a b n p := by
        intro abmax hgt hle
        by_cases h : a * b ≤ abmax
        · exact hle h
        · exact exists_of_mul_pow_gt hb hba hcop hn3 fun q hq =>
            (hgt ⟨q, by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega⟩
              (Nat.dvd_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hq)).trans
              (Nat.pow_le_pow_left (by omega) _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
      rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- n = 3
        by_cases h21 : a = 2 ∧ b = 1
        · rcases h21 with ⟨rfl, rfl⟩; exact ⟨7, isLargeZsigmondyPrime_two_one_three_seven⟩
        · apply exists_isLargeZsigmondyPrime_of_lt (hb.trans hba) hb hba.ne' hcop (by decide)
          have hΦ3 : homogenizedCyclotomic 3 (a : ℤ) (b : ℤ) =
              (a : ℤ) ^ 2 + (a : ℤ) * b + (b : ℤ) ^ 2 := by
            have h1 := prod_divisors_homogenizedCyclotomic (by decide : 0 < 3) (a : ℤ) (b : ℤ)
            have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
            rw [hdiv, Finset.prod_pair (by decide), homogenizedCyclotomic_one] at h1
            have hab_ne : (a : ℤ) - b ≠ 0 := by omega
            apply mul_left_cancel₀ hab_ne
            linear_combination h1
          intro q hq
          have hqle : q ≤ 3 := le_of_mem_primeFactors_dvd (by decide) hq
          rw [hΦ3]
          have ha3 : (3 : ℤ) ≤ a := by exact_mod_cast (by omega : 3 ≤ a)
          have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
          have hq3 : (q : ℤ) ≤ 3 := by exact_mod_cast hqle
          have h1 : (9 : ℤ) ≤ (a : ℤ) ^ 2 := by nlinarith
          have h2 : (3 : ℤ) ≤ (a : ℤ) * b := by nlinarith
          have h3 : (1 : ℤ) ≤ (b : ℤ) ^ 2 := by nlinarith
          push_cast; linarith
      · -- n = 5
        refine hhelper 5 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1) ∨ (a = 5 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨31, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨11, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨11, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨11, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 7
        refine hhelper 3 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨127, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨1093, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 8
        refine hhelper 4 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨17, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨41, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨257, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 9
        refine hhelper 3 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨73, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨757, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 11
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨23, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 13
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨8191, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 14
        refine hhelper 4 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨43, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨547, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨29, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 15
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨151, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 16
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨257, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 17
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨131071, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 20
        refine hhelper 3 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨41, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨1181, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 21
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨337, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 22
        refine hhelper 3 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨683, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨67, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 24
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨241, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 26
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨2731, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 28
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨113, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 30
        refine hhelper 3 (by decide) fun hab => ?_
        have : (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 1) := by
          have : b = 1 := by nlinarith
          subst this; omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨331, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
        · exact ⟨271, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 34
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨43691, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 36
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨109, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 38
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨174763, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 42
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨5419, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
      · -- n = 60
        refine hhelper 2 (by decide) fun hab => ?_
        obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by
          have : b = 1 := by nlinarith
          subst this; omega
        exact ⟨1321, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
          (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
    · -- `n ≤ 105`, `n ≥ 3`, and `n` not in any of the 28 small cases:
      have hnot28 : n ∉ ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
          20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ) := by
        intro hmem
        have hsub : ({3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
            20, 21, 22, 24, 26, 28, 30, 34, 36, 38, 42, 60} : Finset ℕ) ⊆
            ({3, 5, 7, 8, 9, 11, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 28, 30,
              34, 36, 38, 42, 60} : Finset ℕ) ∪ ({2, 4, 6, 10, 12, 18} : Finset ℕ) := by decide
        exact (Finset.mem_union.mp (hsub hmem)).elim hsmall hn'
      have hmem25 := totient_le_28_mem ⟨n, by omega⟩ hn3 (by dsimp; omega) hnot28
      exact exists_of_mul_pow_gt hb hba hcop hn3 fun q hq =>
        (small_n_two_pow_gt n hmem25
          ⟨q, by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega⟩
          (Nat.dvd_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hq)).trans
          (Nat.pow_le_pow_left hab2 _)

private theorem not_exists_lzp_of_concrete {a b n : ℕ} (_hb : 0 < b) (hba : b < a)
    (hn : 2 ≤ n) (facs : List (ℕ × ℕ))
    (hfacs : (facs.map fun pe => pe.1 ^ pe.2).prod = a ^ n - b ^ n)
    (hpr : ∀ pe ∈ facs, pe.1.Prime)
    (hbad : ∀ pe ∈ facs,
      (∃ s ∈ Finset.Ico 1 n, (pe.1 : ℤ) ∣ (a : ℤ) ^ s - (b : ℤ) ^ s) ∨
        (¬ (pe.1 : ℤ) ^ 2 ∣ (a : ℤ) ^ n - (b : ℤ) ^ n ∧ pe.1 ≤ n + 1)) :
    ¬ ∃ p, IsLargeZsigmondyPrime a b n p := by
  rintro ⟨p, hprim, hlg⟩
  have hlt : b ^ n < a ^ n := Nat.pow_lt_pow_left hba (by omega)
  have hcast : ((a ^ n - b ^ n : ℕ) : ℤ) = (a : ℤ) ^ n - (b : ℤ) ^ n := by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl
  have hp_dvd_nat : p ∣ (facs.map fun pe => pe.1 ^ pe.2).prod := by
    rw [hfacs]
    have : (p : ℤ) ∣ ((a ^ n - b ^ n : ℕ) : ℤ) := hcast.symm ▸ hprim.dvd
    exact_mod_cast this
  have hex_mem : ∀ l : List (ℕ × ℕ), (∀ pe ∈ l, pe.1.Prime) →
      p ∣ (l.map fun pe => pe.1 ^ pe.2).prod → ∃ pe ∈ l, p = pe.1 := by
    intro l
    induction l with
    | nil =>
      intro _ hd
      simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
      exact absurd hd hprim.prime.ne_one
    | cons hd tl ih =>
      intro hprl hdvd
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hprim.prime.dvd_mul.mp hdvd with h1 | h2
      · have hpe : hd.1.Prime := hprl hd (List.mem_cons_self ..)
        exact ⟨hd, List.mem_cons_self ..,
          (Nat.prime_dvd_prime_iff_eq hprim.prime hpe).mp (hprim.prime.dvd_of_dvd_pow h1)⟩
      · obtain ⟨pe, hmem, hpeq⟩ := ih (fun x hx => hprl x (List.mem_cons_of_mem _ hx)) h2
        exact ⟨pe, List.mem_cons_of_mem _ hmem, hpeq⟩
  obtain ⟨pe, hpe_mem, hpe_eq⟩ := hex_mem facs hpr hp_dvd_nat
  subst hpe_eq
  rcases hbad pe hpe_mem with ⟨s, hs, hps⟩ | ⟨hnsq, hle⟩
  · exact hprim.2.2.2.2 s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2 hps
  · rcases hlg with hsq | hgt
    · exact hnsq hsq
    · omega

/-- **Avcı's classification of large Zsigmondy primes.** Let $a > b$ be coprime positive
integers and let $n > 1$. There is a large Zsigmondy prime for $(a, b, n)$ if and only if none
of the following holds: $n = 2$ and $a + b = 2^s$ or $a + b = 3 \cdot 2^s$ for some natural
number $s$; $n = 4$ and $(a, b) \in \{(2, 1), (3, 1)\}$; $n = 6$ and
$(a, b) \in \{(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)\}$; $n = 10$ and
$(a, b) \in \{(2, 1), (3, 2)\}$; $n = 12$ and $(a, b) = (2, 1)$; $n = 18$ and $(a, b) = (2, 1)$.

Source: Ömer Avcı, *Large Zsigmondy Primes*, INTEGERS 24 (2024), Article A62, Theorem 1
(the converse is the classification in the proof of Theorem 1). -/
public theorem exists_isLargeZsigmondyPrime_iff {a b n : ℕ} (hb : 0 < b) (hba : b < a)
    (hcop : a.Coprime b) (hn : 1 < n) :
    (∃ p, IsLargeZsigmondyPrime a b n p) ↔
      ¬ ((n = 2 ∧ ∃ s : ℕ, a + b = 2 ^ s ∨ a + b = 3 * 2 ^ s) ∨
        (n = 4 ∧ (a, b) ∈ ({(2, 1), (3, 1)} : Finset (ℕ × ℕ))) ∨
        (n = 6 ∧ (a, b) ∈ ({(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)} : Finset (ℕ × ℕ))) ∨
        (n = 10 ∧ (a, b) ∈ ({(2, 1), (3, 2)} : Finset (ℕ × ℕ))) ∨
        (n = 12 ∧ (a, b) = (2, 1)) ∨ (n = 18 ∧ (a, b) = (2, 1))) := by
  by_cases hn_exc : n ∈ ({2, 4, 6, 10, 12, 18} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn_exc
    rcases hn_exc with rfl | rfl | rfl | rfl | rfl | rfl
    · -- n = 2
      simp only [true_and, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 6 by decide,
        show (2 : ℕ) ≠ 10 by decide, show (2 : ℕ) ≠ 12 by decide, show (2 : ℕ) ≠ 18 by decide,
        false_and, or_false]
      have hgcd2 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ a + b → ¬ p ∣ a - b := by
        intro p hp hp2 hadd hsub
        have h2a : p ∣ 2 * a := by
          have : 2 * a = (a + b) + (a - b) := by omega
          rw [this]; exact Nat.dvd_add hadd hsub
        have hpa : p ∣ a := (hp.dvd_mul.mp h2a).resolve_left fun h =>
          hp2 (Nat.le_antisymm (Nat.le_of_dvd two_pos h) hp.two_le)
        have hpb : p ∣ b := (Nat.dvd_add_right hpa).mp hadd
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      constructor
      · rintro ⟨p, hprim, hlg⟩ ⟨s, hs | hs⟩
        · have hp_dvd_ab : (p : ℤ) ∣ ((a + b : ℕ) : ℤ) := by
            have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
            have h1 := hprim.dvd
            rw [hfac] at h1
            have hnot1 : ¬ (p : ℤ) ∣ (a : ℤ) - b := by
              simpa using hprim.2.2.2.2 1 le_rfl (by decide)
            have h2 := ((Nat.prime_iff_prime_int.mp hprim.prime).dvd_or_dvd h1).resolve_left hnot1
            push_cast; exact h2
          have hp_nat : p ∣ 2 ^ s := by rw [← hs]; exact_mod_cast hp_dvd_ab
          have hp2 : p = 2 :=
            (Nat.prime_dvd_prime_iff_eq hprim.prime Nat.prime_two).mp
              (hprim.prime.dvd_of_dvd_pow hp_nat)
          subst hp2
          have hnot1 : ¬ (2 : ℤ) ∣ (a : ℤ) - b := by
            simpa using hprim.2.2.2.2 1 le_rfl (by decide)
          have h2add : (2 : ℤ) ∣ (a : ℤ) + b := by push_cast at hp_dvd_ab; exact hp_dvd_ab
          have h2sub : (2 : ℤ) ∣ (a : ℤ) - b := by
            have : (a : ℤ) - b = ((a : ℤ) + b) - 2 * b := by ring
            rw [this]; exact dvd_sub h2add (dvd_mul_right 2 _)
          exact hnot1 h2sub
        · have hp_dvd_ab : (p : ℤ) ∣ ((a + b : ℕ) : ℤ) := by
            have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
            have h1 := hprim.dvd; rw [hfac] at h1
            have hnot1 : ¬ (p : ℤ) ∣ (a : ℤ) - b := by
              simpa using hprim.2.2.2.2 1 le_rfl (by decide)
            have h2 := ((Nat.prime_iff_prime_int.mp hprim.prime).dvd_or_dvd h1).resolve_left hnot1
            push_cast; exact h2
          have hp_nat : p ∣ 3 * 2 ^ s := by rw [← hs]; exact_mod_cast hp_dvd_ab
          rcases hprim.prime.dvd_mul.mp hp_nat with h3 | h2s
          · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hprim.prime Nat.prime_three).mp h3
            subst hp3
            rcases hlg with h9 | hgt
            · have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
              rw [hfac] at h9
              have hnot3 : ¬ (3 : ℤ) ∣ (a : ℤ) - b := by
                simpa using hprim.2.2.2.2 1 le_rfl (by decide)
              have hcop3 : IsCoprime ((3 : ℤ) ^ 2) ((a : ℤ) - b) := by
                have hc : IsCoprime (3 : ℤ) ((a : ℤ) - b) :=
                  (Nat.prime_iff_prime_int.mp Nat.prime_three).coprime_iff_not_dvd.mpr hnot3
                exact hc.pow_left
              have h9add : (3 : ℤ) ^ 2 ∣ (a : ℤ) + b := hcop3.dvd_of_dvd_mul_left h9
              have h9nat : 9 ∣ 3 * 2 ^ s := by
                rw [← hs]; exact_mod_cast (show ((9 : ℕ) : ℤ) ∣ ((a + b : ℕ) : ℤ) by
                  push_cast; convert h9add using 1; ring)
              have h3_2s : 3 ∣ 2 ^ s := by omega
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
                (Nat.prime_three.dvd_of_dvd_pow h3_2s)
              omega
            · omega
          · have hp2 : p = 2 :=
              (Nat.prime_dvd_prime_iff_eq hprim.prime Nat.prime_two).mp
                (hprim.prime.dvd_of_dvd_pow h2s)
            subst hp2
            have hnot1 : ¬ (2 : ℤ) ∣ (a : ℤ) - b := by
              simpa using hprim.2.2.2.2 1 le_rfl (by decide)
            have h2add : (2 : ℤ) ∣ (a : ℤ) + b := by push_cast at hp_dvd_ab; exact hp_dvd_ab
            have h2sub : (2 : ℤ) ∣ (a : ℤ) - b := by
              have : (a : ℤ) - b = ((a : ℤ) + b) - 2 * b := by ring
              rw [this]; exact dvd_sub h2add (dvd_mul_right 2 _)
            exact hnot1 h2sub
      · intro hno
        -- Let `m = (a + b) / 2 ^ s` where `s = (a + b).factorization 2` (odd, `m ≠ 1, 3`).
        set s := (a + b).factorization 2
        have h2s_dvd : 2 ^ s ∣ a + b := Nat.ordProj_dvd (a + b) 2
        obtain ⟨m, hm⟩ := h2s_dvd
        have hm_odd : ¬ 2 ∣ m := by
          intro h2m
          obtain ⟨r, rfl⟩ := h2m
          have hpow : 2 ^ (s + 1) ∣ a + b := ⟨r, by rw [hm, pow_succ]; ring⟩
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
          omega
        have hm_ne1 : m ≠ 1 := fun h => hno ⟨s, Or.inl (by rw [hm, h, mul_one])⟩
        have hm_ne3 : m ≠ 3 := fun h => hno ⟨s, Or.inr (by rw [hm, h, mul_comm])⟩
        by_cases h9 : 9 ∣ a + b
        · refine ⟨3, ⟨Nat.prime_three, by decide, by decide, ?_, ?_⟩, Or.inl ?_⟩
          · have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
            dsimp only; rw [hfac]
            have h3 : (3 : ℤ) ∣ ((a + b : ℕ) : ℤ) := by exact_mod_cast (show 3 ∣ a + b by omega)
            push_cast at h3; exact dvd_mul_of_dvd_right h3 _
          · intro r hr hr2 h3r
            have hr1 : r = 1 := by omega
            subst hr1
            have h3sub : 3 ∣ a - b := by
              have : (3 : ℤ) ∣ ((a - b : ℕ) : ℤ) := by rw [Nat.cast_sub hba.le]; simpa using h3r
              exact_mod_cast this
            exact hgcd2 3 Nat.prime_three (by decide) (by omega) h3sub
          · have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
            rw [hfac]
            have h9' : (3 : ℤ) ^ 2 ∣ ((a + b : ℕ) : ℤ) := by
              have : ((9 : ℕ) : ℤ) ∣ ((a + b : ℕ) : ℤ) := by exact_mod_cast h9
              simpa [show ((9 : ℕ) : ℤ) = (3 : ℤ) ^ 2 by norm_num] using this
            push_cast at h9'; exact dvd_mul_of_dvd_right h9' _
        · -- Since `m` is odd, `m ≠ 1`, `m ≠ 3`, and `¬ 9 ∣ m`, `m` has a prime factor `p ≥ 5`:
          have hm_gt : ∃ p, p.Prime ∧ p ∣ m ∧ 5 ≤ p := by
            by_contra hall
            push Not at hall
            have hpf_sub : m.primeFactors ⊆ {3} := by
              intro p hp
              have hpr := Nat.prime_of_mem_primeFactors hp
              have hpd := Nat.dvd_of_mem_primeFactors hp
              have hlt5 : p < 5 := by
                by_contra h5; exact absurd (hall p hpr hpd) (by omega)
              have hp2 : p ≠ 2 := fun h => hm_odd (h ▸ hpd)
              have : p = 3 := by
                have := hpr.two_le
                interval_cases p <;>
                  first | rfl | exact absurd hpr (by decide) | exact absurd rfl hp2
              simp [this]
            have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
            have hfac_m : m = 3 ^ m.factorization 3 := by
              conv_lhs =>
                rw [← Nat.prod_factorization_pow_eq_self hm0, Finsupp.prod,
                  Nat.support_factorization]
              by_cases h3m : 3 ∈ m.primeFactors
              · have heq : m.primeFactors = {3} := Finset.Subset.antisymm hpf_sub
                  (Finset.singleton_subset_iff.mpr h3m)
                rw [heq, Finset.prod_singleton]
              · have heq : m.primeFactors = ∅ := by
                  ext x; simp only [Finset.notMem_empty, iff_false]
                  intro hx
                  have hx3 := Finset.mem_singleton.mp (hpf_sub hx)
                  exact h3m (hx3 ▸ hx)
                rw [heq, Finset.prod_empty]
                have : m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
                  fun h => h3m (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, hm0⟩)
                rw [this, pow_zero]
            have he2 : m.factorization 3 < 2 := by
              by_contra h2; push Not at h2
              have : 9 ∣ m := by
                have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm0).mpr h2
                simpa using this
              exact h9 (this.trans ⟨2 ^ s, by rw [hm, mul_comm]⟩)
            have : m.factorization 3 = 0 ∨ m.factorization 3 = 1 := by omega
            rcases this with h0 | h1
            · rw [h0, pow_zero] at hfac_m; exact hm_ne1 hfac_m
            · rw [h1, pow_one] at hfac_m; exact hm_ne3 hfac_m
          obtain ⟨p, hp, hpm, hp5⟩ := hm_gt
          have hp_add : p ∣ a + b := hpm.trans ⟨2 ^ s, by rw [hm, mul_comm]⟩
          refine ⟨p, ⟨hp, by decide, hp.two_le, ?_, ?_⟩, Or.inr (by omega)⟩
          · have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 = ((a : ℤ) - b) * ((a : ℤ) + b) := by ring
            dsimp only; rw [hfac]
            have h1 : (p : ℤ) ∣ ((a + b : ℕ) : ℤ) := by exact_mod_cast hp_add
            push_cast at h1; exact dvd_mul_of_dvd_right h1 _
          · intro r hr hr2 hpr
            have hr1 : r = 1 := by omega
            subst hr1
            have hpsub : p ∣ a - b := by
              have : (p : ℤ) ∣ ((a - b : ℕ) : ℤ) := by rw [Nat.cast_sub hba.le]; simpa using hpr
              exact_mod_cast this
            exact hgcd2 p hp (by omega) hp_add hpsub
    · -- n = 4
      simp only [show (4 : ℕ) ≠ 2 by decide, true_and, show (4 : ℕ) ≠ 6 by decide,
        show (4 : ℕ) ≠ 10 by decide, show (4 : ℕ) ≠ 12 by decide, show (4 : ℕ) ≠ 18 by decide,
        false_and, or_false, false_or]
      constructor
      · intro hex hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide) [(3, 1), (5, 1)]
            (by decide) (by decide) (by decide) hex
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide) [(2, 4), (5, 1)]
            (by decide) (by decide) (by decide) hex
      · intro hnot
        by_cases hab : 10 < a * b
        · exact exists_of_mul_pow_gt hb hba hcop (by decide) fun q hq => by
            have hq2 : q ≤ 2 := le_of_mem_primeFactors_dvd (by decide) hq
            have : (4 : ℕ).totient = 2 := by decide
            rw [this]; nlinarith
        · have hcases : (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) ∨ (a = 5 ∧ b = 1) ∨ (a = 5 ∧ b = 2) ∨
              (a = 6 ∧ b = 1) ∨ (a = 7 ∧ b = 1) ∨ (a = 8 ∧ b = 1) ∨ (a = 9 ∧ b = 1) ∨
              (a = 10 ∧ b = 1) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
            have : a ≤ 10 := by nlinarith
            have : b ≤ 3 := by nlinarith
            interval_cases b <;> interval_cases a <;> simp_all [Nat.Coprime]
          -- Note for all these pairs, `a ^ 2 + b ^ 2 > 10 = (4 + 1) * 2`:
          apply exists_isLargeZsigmondyPrime_of_lt (hb.trans hba) hb hba.ne' hcop (by decide)
          have hΦ4 : homogenizedCyclotomic 4 (a : ℤ) (b : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
            have h1 := prod_divisors_homogenizedCyclotomic (by decide : 0 < 4) (a : ℤ) (b : ℤ)
            have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
            rw [hdiv, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
              homogenizedCyclotomic_one, homogenizedCyclotomic_two] at h1
            have hne : ((a : ℤ) - b) * ((a : ℤ) + b) ≠ 0 := by nlinarith
            apply mul_left_cancel₀ hne
            linear_combination h1
          intro q hq
          have hq2 : q ≤ 2 := le_of_mem_primeFactors_dvd (by decide) hq
          have hq2' : (q : ℤ) ≤ 2 := by exact_mod_cast hq2
          rw [hΦ4]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;> omega
    · -- n = 6
      simp only [show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide, true_and,
        show (6 : ℕ) ≠ 10 by decide, show (6 : ℕ) ≠ 12 by decide, show (6 : ℕ) ≠ 18 by decide,
        false_and, or_false, false_or]
      constructor
      · intro hex hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide) [(3, 2), (7, 1)]
            (by decide) (by decide) (by decide) hex
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
            [(2, 3), (7, 1), (13, 1)] (by decide) (by decide) (by decide) hex
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
            [(5, 1), (7, 1), (19, 1)] (by decide) (by decide) (by decide) hex
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
            [(2, 3), (3, 2), (7, 1), (31, 1)] (by decide) (by decide) (by decide) hex
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
            [(3, 3), (7, 1), (61, 1)] (by decide) (by decide) (by decide) hex
      · intro hnot
        have hΦ6 : homogenizedCyclotomic 6 (a : ℤ) (b : ℤ) =
            (a : ℤ) ^ 2 - (a : ℤ) * b + (b : ℤ) ^ 2 := by
          have h1 := prod_divisors_homogenizedCyclotomic (by decide : 0 < 6) (a : ℤ) (b : ℤ)
          have h3 := prod_divisors_homogenizedCyclotomic (by decide : 0 < 3) (a : ℤ) (b : ℤ)
          have hdiv6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
          have hdiv3 : (3 : ℕ).divisors = {1, 3} := by decide
          rw [hdiv6, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_pair (by decide), homogenizedCyclotomic_one,
            homogenizedCyclotomic_two] at h1
          rw [hdiv3, Finset.prod_pair (by decide), homogenizedCyclotomic_one] at h3
          have hne : ((a : ℤ) + b) * ((a : ℤ) ^ 3 - (b : ℤ) ^ 3) ≠ 0 :=
            mul_ne_zero (by omega) (by
              have : (b : ℤ) ^ 3 < (a : ℤ) ^ 3 := by
                exact_mod_cast Nat.pow_lt_pow_left hba (by decide)
              omega)
          apply mul_left_cancel₀ hne
          linear_combination h1 - ((a : ℤ) + b) * homogenizedCyclotomic 6 (a : ℤ) (b : ℤ) * h3
        by_cases hgt21 : 21 < (a : ℤ) ^ 2 - (a : ℤ) * b + (b : ℤ) ^ 2
        · apply exists_isLargeZsigmondyPrime_of_lt (hb.trans hba) hb hba.ne' hcop (by decide)
          intro q hq
          have hqle : q ≤ 3 := le_of_mem_primeFactors_dvd (by decide) hq
          have hq3 : (q : ℤ) ≤ 3 := by exact_mod_cast hqle
          rw [hΦ6]; push_cast; linarith
        · have ha5 : a ≤ 5 := by
            by_contra h6; push Not at h6
            have h1 : (a : ℤ) ^ 2 - (a : ℤ) * b + (b : ℤ) ^ 2 =
                ((a : ℤ) - b) ^ 2 + (a : ℤ) * b := by ring
            have h2 : (6 : ℤ) ≤ a := by exact_mod_cast (by omega : 6 ≤ a)
            -- Minimum over `1 ≤ b < a` at `b = a / 2` is `3 * a ^ 2 / 4 ≥ 27 > 21`.
            have h3 : 3 * (a : ℤ) ^ 2 ≤ 4 * ((a : ℤ) ^ 2 - (a : ℤ) * b + (b : ℤ) ^ 2) := by
              nlinarith [sq_nonneg ((a : ℤ) - 2 * b)]
            nlinarith
          have hcases : (a = 4 ∧ b = 1) ∨ (a = 4 ∧ b = 3) ∨ (a = 5 ∧ b = 2) ∨ (a = 5 ∧ b = 3) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
            interval_cases a <;> interval_cases b <;> simp_all [Nat.Coprime]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨13, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨13, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨19, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨19, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
    · -- n = 10
      simp only [show (10 : ℕ) ≠ 2 by decide, show (10 : ℕ) ≠ 4 by decide,
        show (10 : ℕ) ≠ 6 by decide, true_and, show (10 : ℕ) ≠ 12 by decide,
        show (10 : ℕ) ≠ 18 by decide, false_and, or_false, false_or]
      constructor
      · intro hex hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
            [(3, 1), (11, 1), (31, 1)] (by decide) (by decide) (by decide) hex
        · exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
            [(5, 2), (11, 1), (211, 1)] (by decide)
            (by intro pe hpe; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
                rcases hpe with rfl | rfl | rfl <;> norm_num)
            (by decide) hex
      · intro hnot
        by_cases hab : 8 ≤ a * b
        · exact exists_of_mul_pow_gt hb hba hcop (by decide) fun q hq => by
            have hqle : q ≤ 5 := le_of_mem_primeFactors_dvd (by decide) hq
            have htot : (10 : ℕ).totient = 4 := by decide
            rw [htot]
            have h84 : ((10 + 1) * q) ^ 2 ≤ 8 ^ 4 := by nlinarith
            exact h84.trans (Nat.pow_le_pow_left hab 4)
        · have hcases : (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1) ∨ (a = 5 ∧ b = 1) ∨
              (a = 6 ∧ b = 1) ∨ (a = 7 ∧ b = 1) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
            have : a ≤ 7 := by nlinarith
            have : b ≤ 2 := by nlinarith
            interval_cases b <;> interval_cases a <;> simp_all [Nat.Coprime]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨61, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨41, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨521, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨101, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨191, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
    · -- n = 12
      simp only [show (12 : ℕ) ≠ 2 by decide, show (12 : ℕ) ≠ 4 by decide,
        show (12 : ℕ) ≠ 6 by decide, show (12 : ℕ) ≠ 10 by decide, true_and,
        show (12 : ℕ) ≠ 18 by decide, false_and, or_false, false_or]
      constructor
      · intro hex hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
          [(3, 2), (5, 1), (7, 1), (13, 1)] (by decide) (by decide) (by decide) hex
      · intro hnot
        by_cases hab : 7 ≤ a * b
        · exact exists_of_mul_pow_gt hb hba hcop (by decide) fun q hq => by
            have hqle : q ≤ 3 := le_of_mem_primeFactors_dvd (by decide) hq
            have htot : (12 : ℕ).totient = 4 := by decide
            rw [htot]
            have h74 : ((12 + 1) * q) ^ 2 ≤ 7 ^ 4 := by nlinarith
            exact h74.trans (Nat.pow_le_pow_left hab 4)
        · have hcases : (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 4 ∧ b = 1) ∨
              (a = 5 ∧ b = 1) ∨ (a = 6 ∧ b = 1) := by
            have : a ≤ 6 := by nlinarith
            have : b ≤ 2 := by nlinarith
            interval_cases b <;> interval_cases a <;> simp_all [Nat.Coprime]
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨73, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨61, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨241, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨601, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
          · exact ⟨97, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
              (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
    · -- n = 18
      simp only [show (18 : ℕ) ≠ 2 by decide, show (18 : ℕ) ≠ 4 by decide,
        show (18 : ℕ) ≠ 6 by decide, show (18 : ℕ) ≠ 10 by decide, show (18 : ℕ) ≠ 12 by decide,
        true_and, false_and, false_or]
      constructor
      · intro hex hmem
        rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩
        exact not_exists_lzp_of_concrete (by omega) (by omega) (by decide)
          [(3, 3), (7, 1), (19, 1), (73, 1)] (by decide) (by decide) (by decide) hex
      · intro hnot
        by_cases hab : 4 ≤ a * b
        · exact exists_of_mul_pow_gt hb hba hcop (by decide) fun q hq => by
            have hqle : q ≤ 3 := le_of_mem_primeFactors_dvd (by decide) hq
            have htot : (18 : ℕ).totient = 6 := by decide
            rw [htot]
            have h46 : ((18 + 1) * q) ^ 2 ≤ 4 ^ 6 := by nlinarith
            exact h46.trans (Nat.pow_le_pow_left hab 6)
        · obtain ⟨rfl, rfl⟩ : a = 3 ∧ b = 1 := by
            have : a ≤ 3 := by nlinarith
            have : b = 1 := by nlinarith
            subst this
            have : a ≠ 2 := fun h => hnot (by subst h; rfl)
            omega
          exact ⟨37, isLargeZsigmondyPrime_of_zmod (by omega) (by omega) (by omega)
            (by norm_num) (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  · -- `n ∉ {2, 4, 6, 10, 12, 18}`:
    have hnot_rhs : ¬ ((n = 2 ∧ ∃ s : ℕ, a + b = 2 ^ s ∨ a + b = 3 * 2 ^ s) ∨
        (n = 4 ∧ (a, b) ∈ ({(2, 1), (3, 1)} : Finset (ℕ × ℕ))) ∨
        (n = 6 ∧ (a, b) ∈ ({(2, 1), (3, 1), (3, 2), (5, 1), (5, 4)} : Finset (ℕ × ℕ))) ∨
        (n = 10 ∧ (a, b) ∈ ({(2, 1), (3, 2)} : Finset (ℕ × ℕ))) ∨
        (n = 12 ∧ (a, b) = (2, 1)) ∨ (n = 18 ∧ (a, b) = (2, 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn_exc
      tauto
    exact iff_of_true (exists_isLargeZsigmondyPrime_of_not_mem hb hba hcop hn hn_exc) hnot_rhs

end

end MetaMathlibExt
