/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EulerPrime
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simproc.Factors

/-!
# A refined fifth-power bound for the Euler prime

For an odd perfect number in Eulerian form `n = q ^ e * m ^ 2`,
`MetaMathlibExt.eulerianForm_exponent_eq_one_or_mul_pow_five_lt` shows that `e = 1` or
`4601025 * q ^ 5 < 2 * m ^ 2`.

Perfectness gives a positive integer `k` with `k * σ(q ^ e) = 2 * m ^ 2`. If the bound
fails at `e = 5`, then `k ≤ 4601025`. Starting with the divisor `3` of `m`, successive
prime-power divisor sums force a larger value of `k`. For `e ≥ 9`, the failed bound leaves
only finitely many pairs `(q, e)`, which the squarefree divisors of `σ(q ^ e) / 2` rule out.

## References

* Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd Perfect or Odd
  Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59, Proposition 12.
-/

namespace MetaMathlibExt

open ArithmeticFunction

private abbrev bound : ℕ := 4601025

private def geom (p a : ℕ) := (p ^ (a + 1) - 1) / (p - 1)

private lemma geom_mul {p : ℕ} (hp : 1 < p) (a : ℕ) :
    geom p a * (p - 1) + 1 = p ^ (a + 1) := by
  have h := geom_sum_mul_of_one_le (le_of_lt hp) (a + 1)
  have hpow : 0 < p ^ (a + 1) := pow_pos (by omega) _
  unfold geom
  rw [← h, Nat.mul_div_cancel _ (by omega : 0 < p - 1), h]
  omega

private lemma sigma_geom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) = geom p a := by
  rw [sigma_one_apply_prime_pow hp]
  unfold geom
  rw [← geom_sum_mul_of_one_le hp.one_le, Nat.mul_div_cancel _ (by have := hp.one_lt; omega)]

private lemma geom_gt {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : p ^ a < geom p a := by
  rw [← sigma_geom hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr ha)
  simp only [pow_zero] at h
  omega

private structure ComponentData (q e m k : ℕ) : Prop where
  prime : q.Prime
  residue : q % 4 = 1
  pos : 0 < k
  square : k * geom q e = 2 * m ^ 2
  sigma_eq : sigma 1 (m ^ 2) = k * q ^ e

private lemma exists_componentData {n q e m : ℕ} (h : EulerianForm n q e m) :
    ∃ k, ComponentData q e m k := by
  obtain ⟨hperf, _, hq, hn, hq4, _, hcop⟩ := h
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [← sigma_one_apply, hn, isMultiplicative_sigma.map_mul_of_coprime (hcop.pow e 2),
    sigma_geom hq] at hs
  have hg := geom_mul hq.one_lt e
  have hc : (geom q e).Coprime q := by
    apply (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    have hp := dvd_pow_self q (Nat.succ_ne_zero e)
    rw [← hg] at hp
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_left hd (q - 1))).mp hp
    exact hq.not_dvd_one this
  have hd : geom q e ∣ q ^ e * (2 * m ^ 2) :=
    ⟨_, (by ac_rfl : q ^ e * (2 * m ^ 2) = 2 * (q ^ e * m ^ 2)).trans hs.symm⟩
  obtain ⟨k, hk⟩ := (hc.pow_right e).dvd_of_dvd_mul_left hd
  have hm : 0 < m := by
    have := hperf.2
    contrapose! this
    simp [hn, Nat.eq_zero_of_le_zero this]
  have hgpos : 0 < geom q e := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul, zero_add] at hg
    exact (one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero e)).ne hg
  refine ⟨k, hq, hq4, ?_, by simpa [mul_comm] using hk.symm, ?_⟩
  · by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, hm.ne'] at hk
  · apply Nat.eq_of_mul_eq_mul_left hgpos
    calc
      geom q e * sigma 1 (m ^ 2) = q ^ e * (2 * m ^ 2) := hs.trans (by ac_rfl)
      _ = geom q e * (k * q ^ e) := by rw [hk]; ac_rfl

-- Lift only the sixth roots that can still occur for a cofactor at most B.
private def residues (p B : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | r + 1 =>
    let d := p ^ r
    (residues p B r).flatMap fun u =>
      ((List.range (min p (B / d + 1))).map (fun i => u + d * i)).filter fun x =>
        x ≤ B && ((p - 1) * x) ^ 6 % (d * p) == 1 % (d * p)

private lemma mem_residues {p B c : ℕ} (hp : 0 < p) (hc : c ≤ B) (r : ℕ)
    (h : ((p - 1) * c) ^ 6 ≡ 1 [MOD p ^ r]) : c % p ^ r ∈ residues p B r := by
  induction r with
  | zero => simp [residues, Nat.mod_one]
  | succ r ih =>
    let d := p ^ r
    have hd : 0 < d := pow_pos hp _
    let x := c % (d * p)
    have hx : x ≤ B := (Nat.mod_le ..).trans hc
    have hi : x / d < min p (B / d + 1) := by
      refine lt_min ((Nat.div_lt_iff_lt_mul hd).2 ?_) ?_
      · simpa [x, mul_comm] using Nat.mod_lt c (Nat.mul_pos hd hp)
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right hx)
    have hsmall : c % d ∈ residues p B r :=
      ih (h.of_dvd (pow_dvd_pow p (Nat.le_succ r)))
    have hxmod : x % d = c % d := Nat.mod_mod_of_dvd c (dvd_mul_right d p)
    have hdecomp : c % d + d * (x / d) = x := hxmod ▸ Nat.mod_add_div x d
    have hxcon : x ≡ c [MOD d * p] := Nat.mod_modEq ..
    have htest := (((Nat.ModEq.refl (p - 1)).mul hxcon).pow 6).trans h
    change x ∈ (residues p B r).flatMap _
    apply List.mem_flatMap.mpr
    refine ⟨c % d, hsmall, List.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact List.mem_map.mpr ⟨_, List.mem_range.mpr hi, hdecomp⟩
    · simp only [decide_eq_true hx, Bool.true_and, beq_iff_eq]
      exact htest

private lemma component_congruence {q m k p a c v : ℕ} (data : ComponentData q 5 m k)
    (hp : p.Prime) (hpa : p ^ a ∣ m ^ 2) (hs : geom p a = c * q ^ v) :
    k * (((p - 1) * c) ^ 6) ≡ k [MOD p ^ a] := by
  let R := ZMod (p ^ a)
  have hzero : ((p ^ a : ℕ) : R) = 0 := (ZMod.natCast_eq_zero_iff ..).2 dvd_rfl
  have hm : ((m ^ 2 : ℕ) : R) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hpa
  have hsq := congrArg (Nat.cast : ℕ → R) data.square
  simp only [Nat.cast_mul, Nat.cast_ofNat, hm, mul_zero] at hsq
  have hg := congrArg (Nat.cast : ℕ → R) (geom_mul data.prime.one_lt 5)
  push_cast at hg
  have hkq : (k : R) * q ^ 6 = k := by
    rw [← hg, mul_add, ← mul_assoc, hsq, zero_mul, zero_add, mul_one]
  have hkv (i : ℕ) : (k : R) * (q ^ 6) ^ i = k := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, hkq]
  have hg' := geom_mul hp.one_lt a
  rw [hs, pow_succ] at hg'
  have heq := congrArg (Nat.cast : ℕ → R) hg'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at heq
  simp only [Nat.cast_pow] at hzero
  rw [hzero, zero_mul] at heq
  let x : R := ((p - 1 : ℕ) : R) * c
  have hx : x * (q : R) ^ v = -1 := by
    change _ * _ * _ = _
    exact eq_neg_of_add_eq_zero_left (by simpa only [mul_comm, mul_left_comm, mul_assoc] using heq)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  change (k : R) * x ^ 6 = k
  calc
    _ = ((k : R) * (q ^ 6) ^ v) * x ^ 6 := by rw [hkv]
    _ = k * (x * q ^ v) ^ 6 := by
      rw [mul_pow x, ← pow_mul, ← pow_mul, Nat.mul_comm 6 v]
      ac_rfl
    _ = k := by rw [hx]; ring

private lemma exp_lt_of_residues {p B a r L k c : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hL : k < p ^ (L + 1)) (hr : residues p B r = []) (hc : c ≤ B)
    (h : k * (((p - 1) * c) ^ 6) ≡ k [MOD p ^ a]) (hpos : 0 < c) :
    a < L + r := by
  by_contra! ha
  let y := ((p - 1) * c) ^ 6
  have hy : 1 ≤ y := Nat.succ_le_of_lt (pow_pos (Nat.mul_pos (by have := hp.one_lt; omega) hpos) _)
  have hky : k ≤ k * y := Nat.le_mul_of_pos_right _ hy
  have hd : p ^ (L + r) ∣ k * (y - 1) := by
    rw [Nat.mul_sub, mul_one]
    exact (pow_dvd_pow p ha).trans ((Nat.modEq_iff_dvd' hky).mp h.symm)
  obtain ⟨u, w, hu, hw, huw⟩ := Nat.dvd_mul.mp hd
  have hu' : u ∣ p ^ (L + r) := by rw [← huw]; exact dvd_mul_right ..
  have hw' : w ∣ p ^ (L + r) := by rw [← huw]; exact dvd_mul_left ..
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu'
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hw'
  have hij : L + r = i + j := by
    apply Nat.pow_right_injective hp.one_lt
    exact huw.symm.trans (pow_add p i j).symm
  have hi : i ≤ L := by
    by_contra! hi
    exact (not_le_of_gt hL) ((Nat.pow_le_pow_right hp.pos hi).trans (Nat.le_of_dvd hk hu))
  have hd' := (pow_dvd_pow p (show r ≤ j by omega)).trans hw
  have hmem := mem_residues hp.pos hc r ((Nat.modEq_iff_dvd' hy).mpr hd').symm
  simp [hr] at hmem

local macro "squarefree_num" : tactic =>
  `(tactic| (rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide)]; simp +decide))

private lemma forced_dvd {q e m k d s : ℕ} (data : ComponentData q e m k)
    (hg : geom q e = 2 * (d * s)) (hs : Squarefree d) (hc : d.Coprime s) : d ∣ k := by
  have heq : d * (k * s) = m ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← data.square, hg]
    ac_rfl
  have hd : d ∣ m := hs.isRadical 2 _ ⟨_, heq.symm⟩
  obtain ⟨t, rfl⟩ := hd
  have hks : k * s = d * t ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero)
    exact heq.trans (by ring)
  exact hc.dvd_of_dvd_mul_right ⟨_, hks⟩

private def exceptions : List ℕ := [13, 61, 757, 1093, 3221, 30941, 398581, 797161]

private lemma thirteen_impossible {m k : ℕ} (data : ComponentData 13 5 m k) (hk : k ≤ bound) :
    False := by
  have heq : 201117 * k = m ^ 2 := by
    have := data.square
    change k * 402234 = 2 * m ^ 2 at this
    omega
  obtain ⟨t, rfl⟩ := (by squarefree_num : Squarefree (201117 : ℕ)).isRadical 2 _ ⟨k, heq.symm⟩
  have hkt : k = 201117 * t ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 201117)
    exact heq.trans (by ring)
  have ht : t < 5 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    change k ≤ 4601025 at hk
    omega
  have htpos := data.pos
  have ht0 : t ≠ 0 := by rintro rfl; simp [hkt] at htpos
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
  have hdiv : 19 ∣ k * 13 ^ 5 := by
    rw [← data.sigma_eq, show 201117 * t = 7 * (28731 * t) by ring, mul_pow]
    have hc : Nat.Coprime 7 (28731 * t) := by interval_cases t <;> decide
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2),
      sigma_geom (by decide : Nat.Prime 7)]
    exact dvd_mul_of_dvd_left (by decide : 19 ∣ geom 7 2) _
  rw [hkt] at hdiv
  interval_cases t <;> norm_num at hdiv

private lemma not_exception {q m k : ℕ} (data : ComponentData q 5 m k) (hk : k ≤ bound) :
    q ∉ exceptions := by
  intro hq
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thirteen_impossible data hk
  · have hd := forced_dvd (d := 429336453) (s := 1) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 429336453).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)
  · have hd := forced_dvd (d := 8459062833) (s := 14713) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 8459062833).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)
  · have hd := forced_dvd (d := 654071421) (s := 1193557) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 654071421).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)
  · have hd := forced_dvd (d := 618840053) (s := 280207701) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 618840053).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)
  · have hd := forced_dvd (d := 792046631) (s := 17902142871363) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 792046631).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)
  · have hd := forced_dvd (d := 969152133) (s := 5189937168658112341) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 969152133).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)
  · have hd := forced_dvd (d := 19094403) (s := 8429361536643899900101) data (by decide)
      (by squarefree_num) (by decide)
    exact (by decide : bound < 19094403).not_ge ((Nat.le_of_dvd data.pos hd).trans hk)

-- Removing p^b from m multiplies D by the divisor sum of p^(2b).
private def Chain (q m k D U : ℕ) : Prop :=
  ∃ t j, m = U * t ∧ k = D * j ∧ sigma 1 (t ^ 2) = j * q ^ 5

private def candidateTest (p D b q : ℕ) : Bool :=
  let s := geom p (2 * b)
  decide (q % 4 ≠ 1 ∨ bound <
    (D * (s / s.gcd (q ^ 5))).lcm (p ^ (2 * b) / (p ^ (2 * b)).gcd (geom q 5)) ∨
    q ∈ exceptions)

-- Row b lists the prime factors, with multiplicity, of the divisor sum of p^(2b).
private def factors3 : List (List ℕ) :=
  [[], [13], [11, 11], [1093], [13, 757], [23, 3851], [797161], [11, 11, 13, 4561],
    [1871, 34511], [1597, 363889], [13, 1093, 368089], [47, 1001523179],
    [11, 11, 8951, 391151], [13, 109, 433, 757, 8209], [59, 28537, 20381027]]

private def factors5 : List (List ℕ) :=
  [[], [31], [11, 71], [19531], [19, 31, 829], [12207031]]

private def factors7 : List (List ℕ) :=
  [[], [3, 19], [2801], [29, 4733], [3, 3, 19, 37, 1063], [1123, 293459]]

private def factors11 : List (List ℕ) :=
  [[], [7, 19], [5, 3221], [43, 45319], [7, 19, 1772893], [15797, 1806113]]

private def factors13 : List (List ℕ) :=
  [[], [3, 61], [30941], [5229043], [3, 3, 61, 1609669], [23, 419, 859, 18041]]

private def factors19 : List (List ℕ) :=
  [[], [3, 127], [151, 911], [701, 70841]]

private def factors23 : List (List ℕ) :=
  [[], [7, 79], [292561], [29, 5336717]]

private def factors61 : List (List ℕ) :=
  [[], [3, 13, 97], [5, 131, 21491], [52379047267]]

private def factors1093 : List (List ℕ) :=
  [[], [3, 398581], [11, 31, 4189129561]]

private def factors30941 : List (List ℕ) :=
  [[], [157, 433, 14083]]

private def factors797161 : List (List ℕ) :=
  [[], [3, 61, 151, 22996651]]

private def smallFactors : List ℕ :=
  [3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 43, 47, 59, 61, 71, 79, 97, 109, 127, 131, 151, 157,
    419, 433, 701, 757, 829, 859, 911, 1063, 1093, 1123, 1597, 1871, 2801, 3221, 3851, 4561,
    4733, 8209, 8951, 14083, 15797, 18041, 19531, 21491, 28537, 30941, 34511, 45319, 70841,
    292561, 293459, 363889, 368089, 391151, 398581, 797161]

private lemma smallFactors_prime : ∀ q ∈ smallFactors, Nat.Prime q := by
  norm_num [smallFactors, List.forall_mem_cons]

private def largeFactors : List ℕ :=
  [1609669, 1772893, 1806113, 5229043, 5336717, 12207031,
    20381027, 22996651, 1001523179, 4189129561, 52379047267]

private lemma prime_of_mem_largeFactors {q : ℕ} (h : q ∈ largeFactors) : q.Prime := by
  simp only [largeFactors, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 3, 61, 733] }])
  · primality (cert := .witnesses [
      .lucas { root := 17, primeFactors := [2, 3, 11, 37] }])
  · primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 7, 11, 733] }])
  · primality (cert := .witnesses [
      .lucas { root := 26, primeFactors := [2, 3, 7, 13, 61, 157] }])
  · primality (cert := .witnesses [
      .lucas { root := 3, primeFactors := [2, 7, 11, 17327] }])
      [(by norm_num : Nat.Prime 17327)]
  · primality (cert := .witnesses [
      .lucas { root := 6, primeFactors := [2, 3, 5, 11, 71, 521] }])
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 29, 351397] }])
      [(by norm_num : Nat.Prime 351397)]
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 5, 19, 8069] }])
      [(by norm_num : Nat.Prime 8069)]
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 23, 29, 37, 103, 197] }])
  · primality (cert := .witnesses [
      .lucas { root := 13, primeFactors := [2, 3, 5, 7, 11, 21589] }])
      [(by norm_num : Nat.Prime 21589)]
  · primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2, 3, 7, 13, 31, 61, 97, 523] }])

private def primeTest (q : ℕ) : Bool :=
  decide (q ∈ largeFactors ∨ q ∈ smallFactors)

private lemma prime_of_test {q : ℕ} (h : primeTest q) : q.Prime := by
  simp only [primeTest, decide_eq_true_eq] at h
  exact h.elim prime_of_mem_largeFactors (smallFactors_prime q)

private def candidatesChecked (p D top : ℕ) (rows : List (List ℕ)) : Bool :=
  (List.range top).all fun b =>
    let fs := (rows[b]?).getD []
    fs.prod == geom p (2 * b) && fs.all primeTest && fs.all (candidateTest p D b)

private lemma candidate_of_checked {p D top b q : ℕ} {rows : List (List ℕ)}
    (h : candidatesChecked p D top rows)
    (hb : b < top) (hq : q ∈ (geom p (2 * b)).primeFactorsList) : candidateTest p D b q := by
  have hc := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hperm := Nat.primeFactorsList_unique hc.1.1
    (fun r hr => prime_of_test (List.all_eq_true.mp hc.1.2 r hr))
  exact List.all_eq_true.mp hc.2 q (hperm.mem_iff.mpr hq)

private lemma cancel_gcd {x y z : ℕ} (hx : 0 < x) (h : x ∣ y * z) :
    x / x.gcd z ∣ y := by
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left x z) (Nat.gcd_pos_of_pos_left _ hx)).mpr
  rw [mul_comm]
  exact dvd_mul_gcd_of_dvd_mul h

private lemma three_dvd {q m k : ℕ} (data : ComponentData q 5 m k) : 3 ∣ m := by
  have hq : ¬ 3 ∣ q := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three data.prime).mp hd
    have := data.residue
    omega
  have hsum : geom q 5 = ∑ i ∈ Finset.range 6, q ^ i := by
    rw [← sigma_geom data.prime, sigma_one_apply_prime_pow data.prime]
  have hd : 3 ∣ geom q 5 := by
    rw [hsum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    have hm : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hm with hm | hm <;> simp [Nat.add_mod, Nat.pow_mod q, hm]
  have hd' : 3 ∣ 2 * m ^ 2 := data.square ▸ dvd_mul_of_dvd_right hd k
  exact Nat.prime_three.dvd_of_dvd_pow
    ((Nat.prime_three.dvd_mul.mp hd').resolve_left (by decide))

-- These two finite checks bound the exponent of p and test every candidate Euler prime
-- dividing the corresponding divisor sum.
private abbrev componentChecks (p D r L : ℕ) (rows : List (List ℕ)) : Prop :=
  residues p (bound / D) r = [] ∧ candidatesChecked p D ((L + r + 1) / 2) rows

private lemma descend {q m k D U p r L : ℕ} {rows : List (List ℕ)}
    (data : ComponentData q 5 m k) (hk : k ≤ bound)
    (st : Chain q m k D U) (checks : componentChecks p D r L rows) (last : ℕ)
    (hp : p.Prime) (hp2 : ¬ p ∣ 2)
    (hforce : p = 3 ∨ p ∣ D) (hU : ¬ p ∣ U) (hL : bound < p ^ (L + 1))
    (hstop : bound < D * p ^ (2 * (last + 1))) :
    ∃ b, 0 < b ∧ b ≤ last ∧ Chain q m k (D * geom p (2 * b)) (U * p ^ b) := by
  obtain ⟨t, j, hm, hk', hsig⟩ := st
  have hpm : p ∣ m := by
    rcases hforce with rfl | hD
    · exact three_dvd data
    · have hd := (dvd_mul_of_dvd_left (hD.trans (show D ∣ k from ⟨j, hk'⟩)) (geom q 5))
      rw [data.square] at hd
      exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left hp2)
  have hpt : p ∣ t := (hp.dvd_mul.mp (hm ▸ hpm)).resolve_left hU
  have hgpos := geom_gt data.prime (by decide : 0 < 5)
  have hmt : 0 < m := by
    by_contra! hz
    have hh := data.square
    simp [Nat.eq_zero_of_le_zero hz, data.pos.ne', (Nat.zero_lt_of_lt hgpos).ne'] at hh
  have ht : t ≠ 0 := by rintro rfl; simp [hm] at hmt
  let b := t.factorization p
  let u := ordCompl[p] t
  have hb : 0 < b := hp.factorization_pos_of_dvd ht hpt
  have htu : p ^ b * u = t := Nat.ordProj_mul_ordCompl_eq_self t p
  have hpu := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp ht)
  have hmul : geom p (2 * b) * sigma 1 (u ^ 2) = j * q ^ 5 := by
    rw [← hsig, ← htu, mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      ((hpu.pow_left b).pow 2 2), ← pow_mul, mul_comm b 2, sigma_geom hp]
  let s := geom p (2 * b)
  have hsd : s ∣ j * q ^ 5 := ⟨_, hmul.symm⟩
  obtain ⟨c, w, hc, hw, hcw⟩ := Nat.dvd_mul.mp hsd
  obtain ⟨v, _, rfl⟩ := (Nat.dvd_prime_pow data.prime).mp hw
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos (show D ∣ k from ⟨j, hk'⟩) data.pos
  have hjpos : 0 < j := by
    have := data.pos
    by_contra! hz
    simp [hk', Nat.eq_zero_of_le_zero hz] at this
  have hspos : 0 < s := Nat.zero_lt_of_lt (geom_gt hp (by omega : 0 < 2 * b))
  have hcpos : 0 < c := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hcw; omega
  have hj : j ≤ bound / D := (Nat.le_div_iff_mul_le hDpos).mpr (by simpa [hk', mul_comm] using hk)
  have hpa : p ^ (2 * b) ∣ m ^ 2 := by
    rw [mul_comm 2 b, pow_mul]
    apply pow_dvd_pow_of_dvd _ 2
    exact (show p ^ b ∣ t from ⟨u, htu.symm⟩).trans ⟨U, hm.trans (mul_comm ..)⟩
  have hbound := exp_lt_of_residues hp data.pos (hk.trans_lt hL) checks.1
    ((Nat.le_of_dvd hjpos hc).trans hj) (component_congruence data hp hpa hcw.symm) hcpos
  have hqns : ¬ q ∣ s := by
    intro hqs
    have hqmem := (Nat.mem_primeFactorsList hspos.ne').mpr ⟨data.prime, hqs⟩
    have htest := candidate_of_checked checks.2 (by omega) hqmem
    simp only [candidateTest, decide_eq_true_eq] at htest
    have hsk := Nat.mul_dvd_mul_left D (cancel_gcd hspos hsd)
    rw [← hk'] at hsk
    have hpk : p ^ (2 * b) ∣ k * geom q 5 := data.square ▸ dvd_mul_of_dvd_right hpa 2
    have hle := (Nat.le_of_dvd data.pos
      (Nat.lcm_dvd hsk (cancel_gcd (pow_pos hp.pos _) hpk))).trans hk
    exact htest.elim (fun h => h data.residue) (fun h => h.elim hle.not_gt (not_exception data hk))
  have hsj := ((data.prime.coprime_iff_not_dvd.mpr hqns).symm.pow_right 5).dvd_of_dvd_mul_right hsd
  obtain ⟨i, hi⟩ := hsj
  have hb' : b ≤ last := by
    by_contra! hgt
    have hle := Nat.mul_le_mul_left D ((Nat.pow_le_pow_right hp.pos
      (Nat.mul_le_mul_left 2 hgt)).trans ((geom_gt hp (by omega : 0 < 2 * b)).le.trans
      (Nat.le_of_dvd hjpos (show s ∣ j from ⟨i, hi⟩))))
    exact hstop.not_ge (hle.trans (hk' ▸ hk))
  refine ⟨b, hb, hb', u, i, ?_, ?_, ?_⟩
  · rw [hm, ← htu, mul_assoc]
  · rw [hk', hi, mul_assoc]
  · apply Nat.eq_of_mul_eq_mul_left hspos
    exact hmul.trans (by rw [hi, mul_assoc])

section

-- The first residue lift for p = 1093 filters a list of 1093 entries.
set_option maxRecDepth 10000

private lemma checks_3_1 : componentChecks 3 1 16 13 factors3 := by
  decide +kernel

private lemma checks_13_13 : componentChecks 13 13 6 5 factors13 := by
  decide +kernel

private lemma checks_61_2379 : componentChecks 61 2379 4 3 factors61 := by
  decide +kernel

private lemma checks_30941_402233 : componentChecks 30941 402233 2 1 factors30941 := by
  decide +kernel

private lemma checks_11_121 : componentChecks 11 121 6 6 factors11 := by
  decide +kernel

private lemma checks_7_16093 : componentChecks 7 16093 4 7 factors7 := by
  decide +kernel

private lemma checks_19_917301 : componentChecks 19 917301 2 5 factors19 := by
  decide +kernel

private lemma checks_5_1948705 : componentChecks 5 1948705 2 9 factors5 := by
  decide +kernel

private lemma checks_1093_1093 : componentChecks 1093 1093 3 2 factors1093 := by
  decide +kernel

private lemma checks_13_9841 : componentChecks 13 9841 4 5 factors13 := by
  decide +kernel

private lemma checks_61_1800903 : componentChecks 61 1800903 2 3 factors61 := by
  decide +kernel

private lemma checks_23_88573 : componentChecks 23 88573 3 4 factors23 := by
  decide +kernel

private lemma checks_797161_797161 : componentChecks 797161 797161 2 1 factors797161 := by
  decide +kernel

end

local macro "component_cases " data:ident hk:ident st:ident checks:ident last:num
    child:ident : tactic => `(tactic|
  (obtain ⟨b, hb, hlast, $child⟩ := descend $data $hk $st $checks $last
     (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
   interval_cases b <;> norm_num [geom] at $child:ident))

-- Each row chooses a forced prime, a residue-lifting depth, and the last
-- exponent that leaves enough of the cofactor for another component.
private lemma five_impossible {q m k : ℕ} (data : ComponentData q 5 m k) (hk : k ≤ bound) :
    False := by
  have root : Chain q m k 1 1 := ⟨m, k, by simp, by simp, data.sigma_eq⟩
  component_cases data hk root checks_3_1 6 a
  · component_cases data hk a checks_13_13 2 b
    · component_cases data hk b checks_61_2379 0 c
    · component_cases data hk b checks_30941_402233 0 c
  · component_cases data hk a checks_11_121 2 b
    · component_cases data hk b checks_7_16093 1 c
      component_cases data hk c checks_19_917301 0 d
    · component_cases data hk b checks_5_1948705 0 c
  · component_cases data hk a checks_1093_1093 0 b
  · component_cases data hk a checks_13_9841 1 b
    component_cases data hk b checks_61_1800903 0 c
  · component_cases data hk a checks_23_88573 0 b
  · component_cases data hk a checks_797161_797161 0 b

private lemma large_exponent {q e m k : ℕ} (data : ComponentData q e m k)
    (he : 9 ≤ e) (he4 : e % 4 = 1) (small : 2 * m ^ 2 ≤ bound * q ^ 5) : False := by
  have hq4 := data.residue
  have hprime := data.prime
  have hq5 : 5 ≤ q := by have := hprime.two_le; omega
  have hpow : q ^ (e - 5) < bound := by
    by_contra! hc
    have hle := Nat.mul_le_mul_right (q ^ 5) hc
    rw [← pow_add, Nat.sub_add_cancel (by omega)] at hle
    have hgt := geom_gt hprime (by omega : 0 < e)
    have hks : geom q e ≤ k * geom q e := Nat.le_mul_of_pos_left _ data.pos
    rw [data.square] at hks
    omega
  have he17 : e < 17 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left hq5 12
    have h₂ := Nat.pow_le_pow_right hprime.pos (by omega : 12 ≤ e - 5)
    change q ^ (e - 5) < 4601025 at hpow
    omega
  have hq47 : q < 47 := by
    by_contra! h
    have h₁ := Nat.pow_le_pow_left h 4
    have h₂ := Nat.pow_le_pow_right hprime.pos (by omega : 4 ≤ e - 5)
    change q ^ (e - 5) < 4601025 at hpow
    omega
  have eh : e = 9 ∨ e = 13 := by omega
  have qh : q = 5 ∨ q = 13 ∨ q = 17 ∨ q = 29 ∨ q = 37 ∨ q = 41 := by
    by_contra! h
    have : q = 9 ∨ q = 21 ∨ q = 25 ∨ q = 33 ∨ q = 45 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hprime
  rcases eh with rfl | rfl <;> rcases qh with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (exfalso; exact (by decide : ¬ _ < bound) hpow)
  · have hd := forced_dvd (d := 1220703) (s := 1) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 5 9) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 1220703 * geom 5 9 ≤ bound * 5 ^ 5) (hle.trans small)
  · have hd := forced_dvd (d := 185647) (s := 30941) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 13 9) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 185647 * geom 13 9 ≤ bound * 13 ^ 5) (hle.trans small)
  · have hd := forced_dvd (d := 781) (s := 80665569) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 17 9) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 781 * geom 17 9 ≤ bound * 17 ^ 5) (hle.trans small)
  · have hd := forced_dvd (d := 33) (s := 227655429275) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 29 9) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 33 * geom 29 9 ≤ bound * 29 ^ 5) (hle.trans small)
  · have hd := forced_dvd (d := 11) (s := 6071444914669) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 37 9) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 11 * geom 37 9 ≤ bound * 37 ^ 5) (hle.trans small)
  · have hd := forced_dvd (d := 3) (s := 55927747125635) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 41 9) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 3 * geom 41 9 ≤ bound * 41 ^ 5) (hle.trans small)
  · have hd := forced_dvd (d := 87) (s := 8769419) data (by decide)
      (by squarefree_num) (by decide)
    have hle := Nat.mul_le_mul_right (geom 5 13) (Nat.le_of_dvd data.pos hd)
    rw [data.square] at hle
    exact (by decide : ¬ 87 * geom 5 13 ≤ bound * 5 ^ 5) (hle.trans small)

@[expose] public section

/-- **Refined fifth-power bound on the Euler prime of an odd perfect number.** If $(n, q, e, m)$
is in Eulerian form, that is, $n$ is an odd perfect number, $q$ is a prime coprime to $m$,
$n = q^e m^2$ and $q \equiv e \equiv 1 \pmod 4$, then $e = 1$ or
$3^2 \cdot 5^2 \cdot 11^2 \cdot 13^2 \cdot q^5 < 2m^2$, that is,
$q < \left(2/(3^2 \cdot 5^2 \cdot 11^2 \cdot 13^2)\right)^{1/5} m^{2/5}$.

Source: Joshua Zelinsky, *The Sum of the Reciprocals of the Prime Divisors of an Odd
Perfect or Odd Primitive Non-deficient Number*, INTEGERS 25 (2025), Article A59,
Proposition 12 (`integers-2025-A59-prop-12`). -/
public theorem eulerianForm_exponent_eq_one_or_mul_pow_five_lt
    (n q e m : ℕ) (h : EulerianForm n q e m) :
    e = 1 ∨ 3 ^ 2 * 5 ^ 2 * 11 ^ 2 * 13 ^ 2 * q ^ 5 < 2 * m ^ 2 := by
  have he4 := EulerianForm_mod4_k h
  obtain ⟨k, data⟩ := exists_componentData h
  by_cases he : e = 1
  · exact Or.inl he
  right
  by_contra! small
  change 2 * m ^ 2 ≤ bound * q ^ 5 at small
  have he5 : 5 ≤ e := by omega
  have hlt := geom_gt data.prime (by omega : 0 < e)
  have hp := Nat.pow_le_pow_right data.prime.pos he5
  have hk : k ≤ bound := by
    by_contra! hbig
    have := Nat.mul_lt_mul_of_lt_of_le hbig (hp.trans hlt.le) (Nat.zero_lt_of_lt hlt)
    rw [data.square] at this
    omega
  by_cases h5 : e = 5
  · subst e
    exact five_impossible data hk
  · exact large_exponent data (by omega) he4 small

end

end MetaMathlibExt
