/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Recurrences.FibonacciIntegerFactorial
public import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitivePart
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Padics.FibonomialPrimePowerValuation
import MathlibExt.NumberTheory.Recurrences.FibonacciPrimeDivisibility
import MathlibExt.NumberTheory.Recurrences.FibonacciPrimitiveDivisor

/-!
# Factorials that are Fibonacci integers

Proofs of Theorem 1 and Lemma 2 from Florian Luca,
*`F_4 F_5^6 F_7 F_8^4 F_9 F_{10}^2 F_{12}^5 F_{14} F_{15}^{-1} F_{18} F_{24} F_{30} = 36!`*,
*INTEGERS* 24 (2024), Article A72.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Entry-point and primitive-divisor helpers -/

private lemma dvd_fib_fibEntryPoint' {k : ℕ} (hk : 0 < fibEntryPoint k) :
    k ∣ Nat.fib (fibEntryPoint k) := by
  have hne : {m : ℕ | 0 < m ∧ k ∣ Nat.fib m}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [fibEntryPoint, h] at hk
  exact (Nat.sInf_mem hne).2

private lemma dvd_fib_iff_fibEntryPoint_dvd' {k : ℕ} (hk : 0 < fibEntryPoint k) (n : ℕ) :
    k ∣ Nat.fib n ↔ fibEntryPoint k ∣ n := by
  constructor
  · intro h
    have hg : k ∣ Nat.fib (Nat.gcd (fibEntryPoint k) n) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd (dvd_fib_fibEntryPoint' hk) h
    have hle : fibEntryPoint k ≤ Nat.gcd (fibEntryPoint k) n :=
      Nat.sInf_le ⟨Nat.gcd_pos_of_pos_left n hk, hg⟩
    exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.gcd_le_left n hk) hle)
  · intro h
    exact (dvd_fib_fibEntryPoint' hk).trans (Nat.fib_dvd _ _ h)

private lemma fibEntryPoint_le_succ' {p : ℕ} (hp : p.Prime) : fibEntryPoint p ≤ p + 1 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [fibEntryPoint_two]
  rcases eq_or_ne p 5 with rfl | hp5
  · rw [fibEntryPoint_five]; omega
  have : Fact p.Prime := ⟨hp⟩
  have h := fib_prime_dvd_fib_of_legendre_sub p hp5 (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  have h2 := hp.two_le
  have hmem : ∀ m, 0 < m → p ∣ Nat.fib m → fibEntryPoint p ≤ m := fun m hm hdvd =>
    Nat.sInf_le ⟨hm, hdvd⟩
  split_ifs at h
  · exact (hmem _ (by omega) h).trans (by omega)
  · exact hmem _ (by omega) h

/-- Every index `m > 12` admits a prime `q` with `fibEntryPoint q = m` and `m - 1 ≤ q`. -/
private lemma exists_prime_fibEntryPoint_eq {m : ℕ} (hm : 12 < m) :
    ∃ q : ℕ, q.Prime ∧ fibEntryPoint q = m ∧ m - 1 ≤ q := by
  obtain ⟨q, hq⟩ := exists_isPrimitiveDivisor_fib (n := m) (by omega) (by omega)
  have hpp : IntegerSequence.IsPrimitivePrimeDivisor (fun k => (Nat.fib k : ℤ)) m q := by
    refine ⟨hq.prime, hq.pos, hq.prime.two_le, hq.dvd_term, ?_⟩
    intro s hs hsm
    exact hq.not_dvd_prior (Finset.mem_Ico.mpr ⟨hs, hsm⟩)
  have hzm : fibEntryPoint q = m := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨hq.pos, Int.natCast_dvd_natCast.mp hq.dvd_term⟩
    · refine le_csInf ⟨m, hq.pos, Int.natCast_dvd_natCast.mp hq.dvd_term⟩ ?_
      rintro k ⟨hk, hdvd⟩
      exact hpp.toIsPrimitiveDivisor.le_of_dvd hk (Int.natCast_dvd_natCast.mpr hdvd)
  have hmod := primitive_prime_dvd_fib_modEq_one_or_neg_one hm hpp
  have hqge : m - 1 ≤ q := by
    rcases hmod with h1 | h2
    · have hdvd : m ∣ q - 1 := (Nat.modEq_iff_dvd' hq.prime.pos).mp h1.symm
      have hpos : 0 < q - 1 := by
        have := hq.prime.two_le
        omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    · have hdvd : m ∣ q + 1 := Nat.modEq_zero_iff_dvd.mp h2
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  exact ⟨q, hq.prime, hzm, hqge⟩

/-! ### Valuations of `Φ_m`, `Ψ_m`, and `n!` -/

private lemma fib_div_ne_zero' {a d : ℕ} (hd : d ∈ a.divisors) : (Nat.fib (a / d) : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr
    (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd))).ne'

private lemma fibCyclotomicValue_ne_zero' (m : ℕ) : fibCyclotomicValue m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hd => zpow_ne_zero _ (fib_div_ne_zero' hd)

private lemma fibPrimitivePart_pos' (m : ℕ) : 0 < fibPrimitivePart m :=
  Finset.prod_pos fun _ hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _

private lemma padicValRat_multiset_prod' (p : ℕ) [Fact p.Prime] (s : Multiset ℚ)
    (hs : ∀ x ∈ s, x ≠ 0) : padicValRat p s.prod = (s.map (padicValRat p)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      padicValRat.mul (hs a (Multiset.mem_cons_self a s))
        (Multiset.prod_ne_zero fun h => hs 0 (Multiset.mem_cons_of_mem h) rfl),
      ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)]

private lemma sum_moebius' (c : ℕ) :
    ∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) = if c = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f c)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

private lemma sum_moebius_mul_multiplicity' {p : ℕ} (hp : p.Prime) (c : ℕ) :
    ∑ d ∈ c.divisors, (ArithmeticFunction.moebius d : ℤ) * (multiplicity p (c / d) : ℤ) =
      if c ≠ 1 ∧ c = p ^ multiplicity p c then 1 else 0 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have key : ∀ n > 0, ∑ i ∈ n.divisors,
      (if i ≠ 1 ∧ i = p ^ multiplicity p i then (1 : ℤ) else 0) = (multiplicity p n : ℤ) := by
    intro n hn
    have hfilter : n.divisors.filter (fun i => i ≠ 1 ∧ i = p ^ multiplicity p i) =
        (Finset.Icc 1 (multiplicity p n)).image (p ^ ·) := by
      ext i
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hin, -⟩, hi1, hip⟩
        refine ⟨multiplicity p i, ⟨?_, ?_⟩, hip.symm⟩
        · rcases Nat.eq_zero_or_pos (multiplicity p i) with h0 | h0
          · exact absurd (by rw [hip, h0, pow_zero]) hi1
          · exact h0
        · rw [← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hn.ne', ← hip]
          exact hin
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        refine ⟨⟨(pow_dvd_pow p hkn).trans (pow_multiplicity_dvd p n), hn.ne'⟩, ?_, ?_⟩
        · exact (Nat.one_lt_pow (by omega) hp.one_lt).ne'
        · rw [multiplicity_base_pow hp.one_lt]
    rw [Finset.sum_boole, hfilter,
      Finset.card_image_of_injective _ (Nat.pow_right_injective hp.two_le), Nat.card_Icc,
      Nat.add_sub_cancel]
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp key) c hc
  simp only [Int.cast_id] at h
  rw [Nat.sum_divisorsAntidiagonal
    (fun x y => (ArithmeticFunction.moebius x : ℤ) * (multiplicity p y : ℤ))] at h
  exact h

private lemma sum_moebius_mul_of_dvd' {z : ℕ} (hz : 0 < z) (f h : ℕ → ℤ)
    (hf : ∀ n, 0 < n → f n = if z ∣ n then h (n / z) else 0) (a : ℕ) :
    ∑ d ∈ a.divisors, (ArithmeticFunction.moebius d : ℤ) * f (a / d) =
      if z ∣ a then ∑ d ∈ (a / z).divisors, (ArithmeticFunction.moebius d : ℤ) * h (a / z / d)
      else 0 := by
  have hpos : ∀ d ∈ a.divisors, 0 < a / d := fun d hd =>
    Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
  rw [Finset.sum_congr rfl fun d hd => by rw [hf _ (hpos d hd)]]
  split_ifs with hza
  · obtain ⟨c, rfl⟩ := hza
    rw [Nat.mul_div_cancel_left c hz]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    have hsub : c.divisors ⊆ (z * c).divisors :=
      Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_left c z)
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdc : d ∣ c := Nat.dvd_of_mem_divisors hd
      rw [Nat.mul_div_assoc z hdc, ite_eq_left (dvd_mul_right z _), Nat.mul_div_cancel_left _ hz]
    · intro d hd hdc
      rw [ite_eq_right, mul_zero]
      rintro ⟨k, hk⟩
      apply hdc
      have hdzc : d ∣ z * c := Nat.dvd_of_mem_divisors hd
      have hzc : z * c = z * (d * k) := by
        rw [← Nat.mul_div_cancel' hdzc, hk]; ring
      exact Nat.mem_divisors.mpr ⟨⟨k, Nat.eq_of_mul_eq_mul_left hz hzc⟩, hc.ne'⟩
  · refine Finset.sum_eq_zero fun d hd => ?_
    rw [ite_eq_right, mul_zero]
    exact fun h' => hza (h'.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))

private lemma multiplicity_fib_of_ne_two' {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : 0 < fibEntryPoint p) {n : ℕ} (hn : 0 < n) :
    multiplicity p (Nat.fib n) =
      if fibEntryPoint p ∣ n then
        multiplicity p (Nat.fib (fibEntryPoint p)) + multiplicity p (n / fibEntryPoint p)
      else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have key := padicValNat_fib_mul p hp2 (fibEntryPoint p) hz (dvd_fib_fibEntryPoint' hz) j hj
    rw [Nat.mul_div_cancel_left j hz]
    simpa only [Nat.padicValNat_def] using key
  · exact multiplicity_eq_zero_of_not_dvd (by rwa [dvd_fib_iff_fibEntryPoint_dvd' hz])

private def IsEntryPow (p a : ℕ) : Prop :=
  fibEntryPoint p ∣ a ∧ a ≠ fibEntryPoint p ∧
    a / fibEntryPoint p = p ^ multiplicity p (a / fibEntryPoint p)

private noncomputable instance (p : ℕ) : DecidablePred (IsEntryPow p) :=
  fun _ => Classical.propDecidable _

private lemma padicValRat_fibCyclotomicValue_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : 0 < fibEntryPoint p) (a : ℕ) :
    padicValRat p (fibCyclotomicValue a) =
      if a = fibEntryPoint p then (multiplicity p (Nat.fib (fibEntryPoint p)) : ℤ)
      else if IsEntryPow p a then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmob : padicValRat p (fibCyclotomicValue a) =
      ∑ d ∈ a.divisors,
        (ArithmeticFunction.moebius d : ℤ) * (multiplicity p (Nat.fib (a / d)) : ℤ) := by
    unfold fibCyclotomicValue
    rw [padicValRat_finset_prod p _ _ fun d hd => zpow_ne_zero _ (fib_div_ne_zero' hd)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [padicValRat.zpow, padicValRat.of_nat]
  rw [hmob, sum_moebius_mul_of_dvd' hz (fun n => (multiplicity p (Nat.fib n) : ℤ))
    (fun m => (multiplicity p (Nat.fib (fibEntryPoint p)) : ℤ) + (multiplicity p m : ℤ))
    (fun n hn => by rw [multiplicity_fib_of_ne_two' hp hp2 hz hn]; split_ifs <;> simp)]
  by_cases hdvd : fibEntryPoint p ∣ a
  · rw [ite_eq_left hdvd]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_moebius',
      sum_moebius_mul_multiplicity' hp]
    by_cases heq : a = fibEntryPoint p
    · rw [ite_eq_left heq, heq, Nat.div_self hz]
      simp
    · have hne1 : a / fibEntryPoint p ≠ 1 := fun h => heq (by
        rw [← Nat.mul_div_cancel' hdvd, h, mul_one])
      rw [ite_eq_right hne1, zero_mul, zero_add, ite_eq_right heq]
      by_cases hpow : a / fibEntryPoint p = p ^ multiplicity p (a / fibEntryPoint p)
      · have hP : IsEntryPow p a := ⟨hdvd, heq, hpow⟩
        rw [ite_eq_left ⟨hne1, hpow⟩, ite_eq_left hP]
      · have hnotP : ¬ IsEntryPow p a := fun h => hpow h.2.2
        rw [ite_eq_right (fun h => hpow h.2), ite_eq_right hnotP]
  · have hnotP : ¬ IsEntryPow p a := fun h => hdvd h.1
    rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd (by rw [h])), ite_eq_right hnotP]

private lemma padicValRat_fibPrimitivePart_eq {p : ℕ} (hp : p.Prime)
    (hz : 0 < fibEntryPoint p) (m : ℕ) :
    padicValRat p (fibPrimitivePart m : ℚ) =
      if fibEntryPoint p = m then (multiplicity p (Nat.fib m) : ℤ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_nat]
  by_cases hzm : fibEntryPoint p = m
  · rw [ite_eq_left hzm]
    have hpos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
    have hp_mem : p ∈ (Nat.fib m).primeFactors.filter (fun q => fibEntryPoint q = m) := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hzm ▸ dvd_fib_fibEntryPoint' hz, hpos.ne'⟩, hzm⟩
    have hsplit : fibPrimitivePart m = p ^ (Nat.fib m).factorization p *
        ∏ q ∈ ((Nat.fib m).primeFactors.filter (fun q => fibEntryPoint q = m)).erase p,
          q ^ (Nat.fib m).factorization q := by
      unfold fibPrimitivePart
      exact (Finset.mul_prod_erase _ _ hp_mem).symm
    have hcop : ¬ p ∣
        ∏ q ∈ ((Nat.fib m).primeFactors.filter (fun q => fibEntryPoint q = m)).erase p,
          q ^ (Nat.fib m).factorization q := by
      intro hdvd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
      have hq' := Finset.mem_erase.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq'.2).1
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)).symm
    have hfac : (Nat.fib m).factorization p = multiplicity p (Nat.fib m) :=
      (multiplicity_eq_of_dvd_of_not_dvd (Nat.ordProj_dvd _ _)
        (Nat.pow_succ_factorization_not_dvd hpos.ne' hp)).symm
    have hprod_ne : (∏ q ∈ ((Nat.fib m).primeFactors.filter
        (fun q => fibEntryPoint q = m)).erase p, q ^ (Nat.fib m).factorization q) ≠ 0 :=
      (Finset.prod_pos fun q hq => pow_pos
        (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1).pos _).ne'
    rw [hsplit, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hprod_ne,
      multiplicity_base_pow hp.one_lt, multiplicity_eq_zero_of_not_dvd hcop, add_zero, hfac]
  · rw [ite_eq_right hzm]
    suffices ¬ p ∣ fibPrimitivePart m by
      rw [multiplicity_eq_zero_of_not_dvd this, Nat.cast_zero]
    intro hdvd
    unfold fibPrimitivePart at hdvd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
    rw [Finset.mem_filter] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq.1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)] at hzm
    exact hzm hq.2

private lemma padicValRat_fibDelta_eq_one_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : 0 < fibEntryPoint p) (m : ℕ) :
    padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) = 1 ↔ IsEntryPow p m := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.div (fibCyclotomicValue_ne_zero' m)
      (Nat.cast_ne_zero.mpr (fibPrimitivePart_pos' m).ne'),
    padicValRat_fibCyclotomicValue_odd hp hp2 hz m, padicValRat_fibPrimitivePart_eq hp hz m]
  by_cases hzm : m = fibEntryPoint p
  · rw [ite_eq_left hzm, ite_eq_left hzm.symm, hzm, sub_self]
    exact ⟨by omega, fun h => (h.2.1 rfl).elim⟩
  · rw [ite_eq_right hzm, ite_eq_right (Ne.symm hzm), sub_zero]
    split_ifs with hP
    · exact ⟨fun _ => hP, fun _ => rfl⟩
    · exact ⟨by omega, fun h => absurd h hP⟩

/-- Legendre's upper bound: `(multiplicity p n! : ℚ) < n / (p - 1)` for `n ≥ 1`. -/
private lemma multiplicity_factorial_lt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (multiplicity p n.factorial : ℚ) < (n : ℚ) / ((p : ℚ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hval : (multiplicity p n.factorial : ℚ) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℚ) := by
    have h := multiplicity_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
    exact_mod_cast h
  rw [hval]
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℚ) ≤
      ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℚ) * ((1 / (p : ℚ)) ^ i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hppos : (0 : ℚ) < (p : ℚ) ^ i := pow_pos hp_pos i
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hppos]
    exact_mod_cast Nat.div_mul_le_self n (p ^ i)
  have hgeom : ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((1 / (p : ℚ)) ^ i) <
      1 / ((p : ℚ) - 1) := by
    let b := Nat.log p n + 1
    have hb1 : 1 ≤ b := Nat.succ_pos _
    have hshift : ∑ i ∈ Finset.Ico 1 b, ((1 / (p : ℚ)) ^ i) =
        (1 / (p : ℚ)) * ∑ j ∈ Finset.range (b - 1), ((1 / (p : ℚ)) ^ j) := by
      have h1 : Finset.Ico 1 b = (Finset.range (b - 1)).image (· + 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hk1, hkb⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [h1, Finset.sum_image (by intro x _ y _ h; dsimp at h; omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    have hlt1 : (1 / (p : ℚ)) < 1 := by rw [div_lt_one hp_pos]; linarith
    rw [hshift, geom_sum_eq (by linarith)]
    have hpow_pos : (0 : ℚ) < (1 / (p : ℚ)) ^ (b - 1) := pow_pos (by positivity) _
    have hne : (1 / (p : ℚ) - 1) ≠ 0 := by linarith
    have h1sub : (1 : ℚ) - p ≠ 0 := by linarith
    have hsimp : (1 / (p : ℚ)) * (((1 / (p : ℚ)) ^ (b - 1) - 1) / (1 / (p : ℚ) - 1)) =
        (1 - (1 / (p : ℚ)) ^ (b - 1)) / ((p : ℚ) - 1) := by
      field_simp [hp_pos.ne', hp1.ne', hne, h1sub]
      ring
    rw [hsimp]
    exact div_lt_div_of_pos_right (by linarith) hp1
  calc ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℚ)
      ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), (n : ℚ) * ((1 / (p : ℚ)) ^ i) := hle
    _ = (n : ℚ) * ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), ((1 / (p : ℚ)) ^ i) := by
        rw [← Finset.mul_sum]
    _ < (n : ℚ) * (1 / ((p : ℚ) - 1)) := mul_lt_mul_of_pos_left hgeom hn_pos
    _ = (n : ℚ) / ((p : ℚ) - 1) := by ring

/-- Geometric sum bound over positive powers of `r ≥ 2`:
`∑ k ∈ S, (1 / r^k) < 1 / (r - 1)` for any finite set `S` of positive integers. -/
private lemma sum_inv_pow_lt {r : ℕ} (hr : 2 ≤ r) (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, (1 : ℚ) / ((r : ℚ) ^ k) < 1 / ((r : ℚ) - 1) := by
  let M := S.sup id + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hsub : S ⊆ Finset.Ico 1 M := by
    intro k hk
    rw [Finset.mem_Ico]
    exact ⟨hS k hk, Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)⟩
  have hle : ∑ k ∈ S, (1 : ℚ) / ((r : ℚ) ^ k) ≤
      ∑ k ∈ Finset.Ico 1 M, ((1 / (r : ℚ)) ^ k) := by
    calc ∑ k ∈ S, (1 : ℚ) / ((r : ℚ) ^ k)
        = ∑ k ∈ S, ((1 / (r : ℚ)) ^ k) :=
          Finset.sum_congr rfl fun k _ => by rw [one_div, one_div, inv_pow]
      _ ≤ ∑ k ∈ Finset.Ico 1 M, ((1 / (r : ℚ)) ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hrpos : (0 : ℚ) < r := by linarith
  have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hshift : ∑ k ∈ Finset.Ico 1 M, ((1 / (r : ℚ)) ^ k) =
      (1 / (r : ℚ)) * ∑ j ∈ Finset.range (M - 1), ((1 / (r : ℚ)) ^ j) := by
    have h1 : Finset.Ico 1 M = (Finset.range (M - 1)).image (· + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hk1, hkM⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [h1, Finset.sum_image (by intro x _ y _ h; dsimp at h; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  have hlt1 : (1 / (r : ℚ)) < 1 := by rw [div_lt_one hrpos]; linarith
  have hlt : ∑ k ∈ Finset.Ico 1 M, ((1 / (r : ℚ)) ^ k) < 1 / ((r : ℚ) - 1) := by
    rw [hshift, geom_sum_eq (by linarith)]
    have hpow_pos : (0 : ℚ) < (1 / (r : ℚ)) ^ (M - 1) := pow_pos (by positivity) _
    have hne : (1 / (r : ℚ) - 1) ≠ 0 := by linarith
    have h1sub : (1 : ℚ) - r ≠ 0 := by linarith
    have hsimp : (1 / (r : ℚ)) * (((1 / (r : ℚ)) ^ (M - 1) - 1) / (1 / (r : ℚ) - 1)) =
        (1 - (1 / (r : ℚ)) ^ (M - 1)) / ((r : ℚ) - 1) := by
      field_simp [hrpos.ne', hr1.ne', hne, h1sub]
      ring
    rw [hsimp]
    exact div_lt_div_of_pos_right (by linarith) hr1
  exact lt_of_le_of_lt hle hlt

/-! ### Simultaneous descending induction for `I_p` and `J_p` (Lemma 2) -/

private lemma padicValRat_eq_of_hfact {n : ℕ} (I J : Multiset ℕ)
    (hfact : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hz : 0 < fibEntryPoint p) :
    (multiplicity p n.factorial : ℤ) =
      (I.count (fibEntryPoint p) : ℤ) * (multiplicity p (Nat.fib (fibEntryPoint p)) : ℤ) +
        ((I.filter (IsEntryPow p)).card : ℤ) -
      ((J.count (fibEntryPoint p) : ℤ) * (multiplicity p (Nat.fib (fibEntryPoint p)) : ℤ) +
        ((J.filter (IsEntryPow p)).card : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hΦ : ∀ s : Multiset ℕ, ∀ x ∈ s.map fibCyclotomicValue, x ≠ 0 := by
    intro s x hx
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.mp hx
    exact fibCyclotomicValue_ne_zero' m
  have hsum : ∀ s : Multiset ℕ, (s.map fun a => padicValRat p (fibCyclotomicValue a)).sum =
      (s.count (fibEntryPoint p) : ℤ) * (multiplicity p (Nat.fib (fibEntryPoint p)) : ℤ) +
        ((s.filter (IsEntryPow p)).card : ℤ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, padicValRat_fibCyclotomicValue_odd hp hp2 hz a]
      by_cases hza : a = fibEntryPoint p
      · have hnot : ¬ IsEntryPow p a := fun h => h.2.1 hza
        rw [ite_eq_left hza, hza, Multiset.count_cons_self,
          Multiset.filter_cons_of_neg _ (hza ▸ hnot)]
        push_cast; ring
      · rw [ite_eq_right hza, Multiset.count_cons_of_ne (Ne.symm hza)]
        by_cases hP : IsEntryPow p a
        · rw [ite_eq_left hP, Multiset.filter_cons_of_pos _ hP, Multiset.card_cons]
          push_cast; ring
        · rw [ite_eq_right hP, Multiset.filter_cons_of_neg _ hP]
          ring
  have h1 := congrArg (padicValRat p) hfact
  rw [padicValRat.of_nat, padicValRat.div
      (Multiset.prod_ne_zero fun h => hΦ I 0 h rfl)
      (Multiset.prod_ne_zero fun h => hΦ J 0 h rfl),
    padicValRat_multiset_prod' p _ (hΦ I), padicValRat_multiset_prod' p _ (hΦ J),
    Multiset.map_map, Multiset.map_map] at h1
  change (multiplicity p n.factorial : ℤ) =
    (I.map fun a => padicValRat p (fibCyclotomicValue a)).sum -
      (J.map fun a => padicValRat p (fibCyclotomicValue a)).sum at h1
  rw [hsum I, hsum J] at h1
  exact h1

/-- Simultaneous upper bounds on `|I.filter (IsEntryPow p)|` and `|J.filter (IsEntryPow p)|`
for every prime `p` with `12 < fibEntryPoint p`. -/
private lemma card_filter_isEntryPow_J_step {n : ℕ} (hn : 1 ≤ n)
    (I J : Multiset ℕ) (hIJ : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hfact : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    {p : ℕ} (hp : p.Prime) (hz : 12 < fibEntryPoint p)
    (ihI : ∀ {q : ℕ}, q.Prime → fibEntryPoint p < fibEntryPoint q →
      ((I.filter (IsEntryPow q)).card : ℚ) < 2 * n / (fibEntryPoint q * ((q : ℚ) - 2))) :
    ((J.filter (IsEntryPow p)).card : ℚ) < 2 * n / (fibEntryPoint p * p * ((p : ℚ) - 2)) := by
  classical
  set z := fibEntryPoint p
  have hp12 : p ≠ 12 := fun h => by subst h; revert hp; decide
  have hp13 : 13 ≤ p := by have := fibEntryPoint_le_succ' hp; omega
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hz_pos : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp_sub2 : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (13 : ℚ) ≤ p := by exact_mod_cast hp13
    linarith
  have hdecomp : ∀ a, IsEntryPow p a → 1 ≤ multiplicity p (a / z) ∧
      a = p ^ multiplicity p (a / z) * z := by
    rintro a ⟨hdvd, hne, hpow⟩
    have hk : 1 ≤ multiplicity p (a / z) := by
      rcases Nat.eq_zero_or_pos (multiplicity p (a / z)) with h0 | hpos
      · rw [h0, pow_zero] at hpow
        exact absurd (by rw [← Nat.mul_div_cancel' hdvd, hpow, mul_one]) hne
      · exact hpos
    exact ⟨hk, by rw [← hpow, Nat.div_mul_cancel hdvd]⟩
  let T := (J.filter (IsEntryPow p)).toFinset
  have hcard_sum : ((J.filter (IsEntryPow p)).card : ℚ) = ∑ m ∈ T, (J.count m : ℚ) := by
    have h1 : (J.filter (IsEntryPow p)).card = ∑ m ∈ T, (J.filter (IsEntryPow p)).count m :=
      (Multiset.toFinset_sum_count_eq (J.filter (IsEntryPow p))).symm
    rw [h1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Multiset.count_filter_of_pos (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hm)).2]
  rw [hcard_sum]
  have hterm : ∀ m ∈ T, (J.count m : ℚ) ≤
      (3 * (n : ℚ) / ((z : ℚ) ^ 2)) * (1 / (((p ^ 2 : ℕ) : ℚ) ^ multiplicity p (m / z))) := by
    intro m hmT
    have hmF := Multiset.mem_toFinset.mp hmT
    have hmJ : m ∈ J := (Multiset.mem_filter.mp hmF).1
    have hmP : IsEntryPow p m := (Multiset.mem_filter.mp hmF).2
    obtain ⟨hk1, hmeq⟩ := hdecomp m hmP
    have hm_ge : 169 ≤ m := by
      have : p ≤ p ^ multiplicity p (m / z) := Nat.le_self_pow (by omega) p
      have : 13 * 13 ≤ p * z := by nlinarith
      nlinarith
    obtain ⟨q, hq, hzq, hqge⟩ := exists_prime_fibEntryPoint_eq (by omega : 12 < m)
    have hq2 : q ≠ 2 := by omega
    have hval := padicValRat_eq_of_hfact I J hfact hq hq2 (by omega)
    have hm_notI : I.count m = 0 :=
      Multiset.count_eq_zero.mpr fun haI => hIJ m haI m hmJ rfl
    have hmult_ge1 : 1 ≤ multiplicity q (Nat.fib m) := by
      have hdvd : q ∣ Nat.fib m := hzq ▸ dvd_fib_fibEntryPoint' (by omega)
      have h1 : q ^ 1 ∣ Nat.fib m := by simpa using hdvd
      exact (Nat.pow_dvd_iff_le_multiplicity hq.ne_one (Nat.fib_pos.mpr (by omega)).ne').mp h1
    have hJcount_le : (J.count m : ℚ) ≤ ((I.filter (IsEntryPow q)).card : ℚ) := by
      have h1 : (J.count m : ℤ) ≤ ((I.filter (IsEntryPow q)).card : ℤ) := by
        rw [hzq, hm_notI, Nat.cast_zero, zero_mul, zero_add] at hval
        have h2 : (J.count m : ℤ) ≤ (J.count m : ℤ) * (multiplicity q (Nat.fib m) : ℤ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hmult_ge1)
        have h3 : (0 : ℤ) ≤ (multiplicity q n.factorial : ℤ) := Nat.cast_nonneg _
        have h4 : (0 : ℤ) ≤ ((J.filter (IsEntryPow q)).card : ℤ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast h1
    have hzq_gt : z < m := by
      have : 2 ≤ p ^ multiplicity p (m / z) := by
        calc 2 ≤ p := hp.two_le
          _ ≤ p ^ multiplicity p (m / z) := Nat.le_self_pow (by omega) p
      nlinarith
    have hIH := ihI hq (by rw [hzq]; exact hzq_gt)
    rw [hzq] at hIH
    have h2 : 2 * (n : ℚ) / ((m : ℚ) * ((q : ℚ) - 2)) ≤ 3 * (n : ℚ) / ((m : ℚ) ^ 2) := by
      have hmQ : (169 : ℚ) ≤ m := by exact_mod_cast hm_ge
      have h1' : ((m - 1 : ℕ) : ℚ) ≤ q := by exact_mod_cast hqge
      have h2' : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hqQ : (m : ℚ) - 1 ≤ q := by linarith
      have hq_sub2_pos : (0 : ℚ) < (q : ℚ) - 2 := by linarith
      have hm_pos : (0 : ℚ) < m := by linarith
      rw [div_le_div_iff₀ (mul_pos hm_pos hq_sub2_pos) (sq_pos_of_pos hm_pos)]
      have hlin : 2 * (m : ℚ) ≤ 3 * ((q : ℚ) - 2) := by linarith
      have hnm : (0 : ℚ) ≤ (n : ℚ) * m := by positivity
      calc 2 * (n : ℚ) * (m : ℚ) ^ 2 = (n : ℚ) * (m : ℚ) * (2 * (m : ℚ)) := by ring
        _ ≤ (n : ℚ) * (m : ℚ) * (3 * ((q : ℚ) - 2)) := mul_le_mul_of_nonneg_left hlin hnm
        _ = 3 * (n : ℚ) * ((m : ℚ) * ((q : ℚ) - 2)) := by ring
    have h3 : 3 * (n : ℚ) / ((m : ℚ) ^ 2) =
        (3 * (n : ℚ) / ((z : ℚ) ^ 2)) *
          (1 / (((p ^ 2 : ℕ) : ℚ) ^ multiplicity p (m / z))) := by
      have hmQ : (m : ℚ) = (p : ℚ) ^ multiplicity p (m / z) * z := by exact_mod_cast hmeq
      rw [hmQ, Nat.cast_pow, ← pow_mul, mul_pow, ← pow_mul, mul_comm 2]
      ring
    linarith
  have hsum_le : ∑ m ∈ T, (J.count m : ℚ) ≤
      (3 * (n : ℚ) / ((z : ℚ) ^ 2)) *
        ∑ k ∈ T.image (fun m => multiplicity p (m / z)),
          (1 : ℚ) / (((p ^ 2 : ℕ) : ℚ) ^ k) := by
    calc ∑ m ∈ T, (J.count m : ℚ)
        ≤ ∑ m ∈ T, (3 * (n : ℚ) / ((z : ℚ) ^ 2)) *
            (1 / (((p ^ 2 : ℕ) : ℚ) ^ multiplicity p (m / z))) := Finset.sum_le_sum hterm
      _ = (3 * (n : ℚ) / ((z : ℚ) ^ 2)) *
            ∑ m ∈ T, (1 / (((p ^ 2 : ℕ) : ℚ) ^ multiplicity p (m / z))) := by
          rw [← Finset.mul_sum]
      _ = (3 * (n : ℚ) / ((z : ℚ) ^ 2)) *
            ∑ k ∈ T.image (fun m => multiplicity p (m / z)),
              (1 / (((p ^ 2 : ℕ) : ℚ) ^ k)) := by
          congr 1
          symm
          refine Finset.sum_image fun a ha b hb hab => ?_
          have ha' := (hdecomp a (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2).2
          have hb' := (hdecomp b (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hb)).2).2
          rw [ha', hb', hab]
  have hp2_ge2 : 2 ≤ p ^ 2 := by nlinarith
  have hgeom := sum_inv_pow_lt hp2_ge2 (T.image (fun m => multiplicity p (m / z))) (by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact (hdecomp m (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hm)).2).1)
  have hlt : (3 * (n : ℚ) / ((z : ℚ) ^ 2)) *
      ∑ k ∈ T.image (fun m => multiplicity p (m / z)), (1 : ℚ) / (((p ^ 2 : ℕ) : ℚ) ^ k) <
      (3 * (n : ℚ) / ((z : ℚ) ^ 2)) * (1 / (((p ^ 2 : ℕ) : ℚ) - 1)) :=
    mul_lt_mul_of_pos_left hgeom (by positivity)
  have hcmp : (3 * (n : ℚ) / ((z : ℚ) ^ 2)) * (1 / (((p ^ 2 : ℕ) : ℚ) - 1)) ≤
      2 * (n : ℚ) / ((z : ℚ) * p * ((p : ℚ) - 2)) := by
    have hpQ : (13 : ℚ) ≤ p := by exact_mod_cast hp13
    have hzQ : (13 : ℚ) ≤ z := by exact_mod_cast hz
    have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 - 1 := by nlinarith [hpQ]
    have hcomb : (3 * (n : ℚ) / ((z : ℚ) ^ 2)) * (1 / (((p ^ 2 : ℕ) : ℚ) - 1)) =
        3 * (n : ℚ) / ((z : ℚ) ^ 2 * ((p : ℚ) ^ 2 - 1)) := by
      push_cast
      field_simp [hz_pos.ne', hp2_pos.ne']
    rw [hcomb, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hz_pos) hp2_pos)
      (mul_pos (mul_pos hz_pos hp_pos) hp_sub2)]
    have hstep : 3 * ((p : ℚ) * ((p : ℚ) - 2)) ≤ 2 * (z : ℚ) * ((p : ℚ) ^ 2 - 1) := by
      have h1 : (p : ℚ) * ((p : ℚ) - 2) ≤ (p : ℚ) ^ 2 - 1 := by nlinarith [hpQ]
      have h2 : (3 : ℚ) ≤ 2 * z := by linarith
      calc 3 * ((p : ℚ) * ((p : ℚ) - 2)) ≤ 3 * ((p : ℚ) ^ 2 - 1) := by linarith
        _ ≤ 2 * (z : ℚ) * ((p : ℚ) ^ 2 - 1) := mul_le_mul_of_nonneg_right h2 hp2_pos.le
    have hnz : (0 : ℚ) ≤ (n : ℚ) * z := by positivity
    calc 3 * (n : ℚ) * ((z : ℚ) * (p : ℚ) * ((p : ℚ) - 2))
        = (n : ℚ) * (z : ℚ) * (3 * ((p : ℚ) * ((p : ℚ) - 2))) := by ring
      _ ≤ (n : ℚ) * (z : ℚ) * (2 * (z : ℚ) * ((p : ℚ) ^ 2 - 1)) :=
          mul_le_mul_of_nonneg_left hstep hnz
      _ = 2 * (n : ℚ) * ((z : ℚ) ^ 2 * ((p : ℚ) ^ 2 - 1)) := by ring
  linarith

private lemma card_filter_isEntryPow_lt {n : ℕ} (hn : 1 ≤ n)
    (I J : Multiset ℕ) (hIJ : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hfact : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod) :
    ∀ {p : ℕ}, p.Prime → 12 < fibEntryPoint p →
      ((I.filter (IsEntryPow p)).card : ℚ) < 2 * n / (fibEntryPoint p * ((p : ℚ) - 2)) ∧
      ((J.filter (IsEntryPow p)).card : ℚ) < 2 * n / (fibEntryPoint p * p * ((p : ℚ) - 2)) := by
  classical
  let Kmax : ℕ := (I + J).toFinset.sup id + 1
  have hbound : ∀ x ∈ I + J, x < Kmax := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx))
  suffices hmain : ∀ d : ℕ, ∀ {p : ℕ}, p.Prime → 12 < fibEntryPoint p →
      Kmax - fibEntryPoint p ≤ d →
      ((I.filter (IsEntryPow p)).card : ℚ) < 2 * n / (fibEntryPoint p * ((p : ℚ) - 2)) ∧
      ((J.filter (IsEntryPow p)).card : ℚ) < 2 * n / (fibEntryPoint p * p * ((p : ℚ) - 2)) by
    intro p hp hz
    exact hmain (Kmax - fibEntryPoint p) hp hz le_rfl
  intro d
  induction d with
  | zero =>
    intro p hp hz hd
    have hp12 : p ≠ 12 := fun h => by subst h; revert hp; decide
    have hp13 : 13 ≤ p := by have := fibEntryPoint_le_succ' hp; omega
    have hK_le : Kmax ≤ fibEntryPoint p := by omega
    have hI0 : (I.filter (IsEntryPow p)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro a ha hP
      have hlt : a < Kmax := hbound a (Multiset.mem_add.mpr (Or.inl ha))
      have hge : fibEntryPoint p ≤ a := Nat.le_of_dvd (by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · exact absurd hP.2.2 (by simp)
        · exact hpos) hP.1
      omega
    have hJ0 : (J.filter (IsEntryPow p)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro b hb hP
      have hlt : b < Kmax := hbound b (Multiset.mem_add.mpr (Or.inr hb))
      have hge : fibEntryPoint p ≤ b := Nat.le_of_dvd (by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · exact absurd hP.2.2 (by simp)
        · exact hpos) hP.1
      omega
    rw [hI0, hJ0, Nat.cast_zero]
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
    have hz_pos : (0 : ℚ) < fibEntryPoint p := by exact_mod_cast (show 0 < fibEntryPoint p by omega)
    have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by
      have : (13 : ℚ) ≤ p := by exact_mod_cast hp13
      linarith
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    constructor <;> positivity
  | succ d ih =>
    intro p hp hz hd
    set z := fibEntryPoint p
    have hp12 : p ≠ 12 := fun h => by subst h; revert hp; decide
    have hp13 : 13 ≤ p := by have := fibEntryPoint_le_succ' hp; omega
    have hp2_ne : p ≠ 2 := by omega
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
    have hz_pos : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp_sub2 : (0 : ℚ) < (p : ℚ) - 2 := by
      have : (13 : ℚ) ≤ p := by exact_mod_cast hp13
      linarith
    have hdecomp : ∀ a, IsEntryPow p a → 1 ≤ multiplicity p (a / z) ∧
        a = p ^ multiplicity p (a / z) * z := by
      rintro a ⟨hdvd, hne, hpow⟩
      have hk : 1 ≤ multiplicity p (a / z) := by
        rcases Nat.eq_zero_or_pos (multiplicity p (a / z)) with h0 | hpos
        · rw [h0, pow_zero] at hpow
          exact absurd (by rw [← Nat.mul_div_cancel' hdvd, hpow, mul_one]) hne
        · exact hpos
      exact ⟨hk, by rw [← hpow, Nat.div_mul_cancel hdvd]⟩
    -- Part 1: bound |I.filter (IsEntryPow p)|
    have hI_bound : ((I.filter (IsEntryPow p)).card : ℚ) < 2 * n / (z * ((p : ℚ) - 2)) := by
      let S := (I.filter (IsEntryPow p)).toFinset
      have hcard_sum : ((I.filter (IsEntryPow p)).card : ℚ) =
          ∑ a ∈ S, (I.count a : ℚ) := by
        have h1 : (I.filter (IsEntryPow p)).card = ∑ a ∈ S, (I.filter (IsEntryPow p)).count a := by
          exact (Multiset.toFinset_sum_count_eq (I.filter (IsEntryPow p))).symm
        rw [h1, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Multiset.count_filter_of_pos (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2]
      rw [hcard_sum]
      have hterm : ∀ a ∈ S, (I.count a : ℚ) ≤
          (3 * (n : ℚ) / (2 * (z : ℚ))) * (1 / ((p : ℚ) ^ multiplicity p (a / z))) := by
        intro a haS
        have haF := Multiset.mem_toFinset.mp haS
        have haI : a ∈ I := (Multiset.mem_filter.mp haF).1
        have haP : IsEntryPow p a := (Multiset.mem_filter.mp haF).2
        obtain ⟨hk1, haeq⟩ := hdecomp a haP
        have ha_ge : 169 ≤ a := by
          have : p ≤ p ^ multiplicity p (a / z) := Nat.le_self_pow (by omega) p
          have : 13 * 13 ≤ p * z := by nlinarith
          nlinarith
        have ha_lt_K : a < Kmax := hbound a (Multiset.mem_add.mpr (Or.inl haI))
        obtain ⟨r, hr, hzr, hrge⟩ := exists_prime_fibEntryPoint_eq (by omega : 12 < a)
        have hr2 : r ≠ 2 := by omega
        have hval := padicValRat_eq_of_hfact I J hfact hr hr2 (by omega)
        have ha_notJ : J.count a = 0 :=
          Multiset.count_eq_zero.mpr fun hbJ => hIJ a haI a hbJ rfl
        have hmult_ge1 : 1 ≤ multiplicity r (Nat.fib a) := by
          have hdvd : r ∣ Nat.fib a := hzr ▸ dvd_fib_fibEntryPoint' (by omega)
          have h1 : r ^ 1 ∣ Nat.fib a := by simpa using hdvd
          exact (Nat.pow_dvd_iff_le_multiplicity hr.ne_one (Nat.fib_pos.mpr (by omega)).ne').mp h1
        have hIcount_le : (I.count a : ℚ) ≤
            (multiplicity r n.factorial : ℚ) + ((J.filter (IsEntryPow r)).card : ℚ) := by
          have h1 : (I.count a : ℤ) ≤
              (multiplicity r n.factorial : ℤ) + ((J.filter (IsEntryPow r)).card : ℤ) := by
            rw [hzr, ha_notJ, Nat.cast_zero, zero_mul, zero_add] at hval
            have h2 : (I.count a : ℤ) ≤
                (I.count a : ℤ) * (multiplicity r (Nat.fib a) : ℤ) :=
              le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hmult_ge1)
            have h3 : (0 : ℤ) ≤ ((I.filter (IsEntryPow r)).card : ℤ) := Nat.cast_nonneg _
            linarith
          exact_mod_cast h1
        have hleg : (multiplicity r n.factorial : ℚ) < (n : ℚ) / ((r : ℚ) - 1) :=
          multiplicity_factorial_lt hr hn
        have hzr_gt : z < a := by
          have : 2 ≤ p ^ multiplicity p (a / z) := by
            calc 2 ≤ p := hp.two_le
              _ ≤ p ^ multiplicity p (a / z) := Nat.le_self_pow (by omega) p
          nlinarith
        have hIH := (ih hr (by omega) (by omega)).2
        rw [hzr] at hIH
        have hr_sub1 : (a : ℚ) - 2 ≤ (r : ℚ) - 1 := by
          have h1' : ((a - 1 : ℕ) : ℚ) ≤ r := by exact_mod_cast hrge
          have h2' : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          linarith
        have ha_sub2_pos : (0 : ℚ) < (a : ℚ) - 2 := by
          have : (169 : ℚ) ≤ a := by exact_mod_cast ha_ge
          linarith
        have h1 : (n : ℚ) / ((r : ℚ) - 1) ≤ (n : ℚ) / ((a : ℚ) - 2) :=
          div_le_div_of_nonneg_left (by positivity) ha_sub2_pos hr_sub1
        have h2 : 2 * (n : ℚ) / ((a : ℚ) * r * ((r : ℚ) - 2)) ≤ (n : ℚ) / (4 * ((a : ℚ) - 2)) := by
          have haQ : (169 : ℚ) ≤ a := by exact_mod_cast ha_ge
          have hrQ : (168 : ℚ) ≤ r := by
            have : 168 ≤ r := by omega
            exact_mod_cast this
          have hrr : (168 : ℚ) * 166 ≤ (r : ℚ) * ((r : ℚ) - 2) := by nlinarith
          have hden : 2 * (4 * ((a : ℚ) - 2)) ≤ (a : ℚ) * r * ((r : ℚ) - 2) := by
            nlinarith [mul_le_mul_of_nonneg_left hrr (show (0 : ℚ) ≤ a by linarith)]
          rw [div_le_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
            (by linarith)]
          have : 2 * (n : ℚ) * (4 * ((a : ℚ) - 2)) = (n : ℚ) * (2 * (4 * ((a : ℚ) - 2))) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hden hn_pos.le
        have h3 : (n : ℚ) / ((a : ℚ) - 2) + (n : ℚ) / (4 * ((a : ℚ) - 2)) ≤
            3 * (n : ℚ) / (2 * (a : ℚ)) := by
          have haQ : (169 : ℚ) ≤ a := by exact_mod_cast ha_ge
          have hcomb : (n : ℚ) / ((a : ℚ) - 2) + (n : ℚ) / (4 * ((a : ℚ) - 2)) =
              5 * (n : ℚ) / (4 * ((a : ℚ) - 2)) := by
            field_simp [ha_sub2_pos.ne']
            ring
          rw [hcomb, div_le_div_iff₀ (by linarith) (by linarith)]
          have hden : 5 * (2 * (a : ℚ)) ≤ 3 * (4 * ((a : ℚ) - 2)) := by linarith
          calc 5 * (n : ℚ) * (2 * (a : ℚ)) = (n : ℚ) * (5 * (2 * (a : ℚ))) := by ring
            _ ≤ (n : ℚ) * (3 * (4 * ((a : ℚ) - 2))) := mul_le_mul_of_nonneg_left hden hn_pos.le
            _ = 3 * (n : ℚ) * (4 * ((a : ℚ) - 2)) := by ring
        have h4 : 3 * (n : ℚ) / (2 * (a : ℚ)) =
            (3 * (n : ℚ) / (2 * (z : ℚ))) * (1 / ((p : ℚ) ^ multiplicity p (a / z))) := by
          have haQ : (a : ℚ) = (p : ℚ) ^ multiplicity p (a / z) * z := by exact_mod_cast haeq
          rw [haQ]; ring
        linarith
      have hsum_le : ∑ a ∈ S, (I.count a : ℚ) ≤
          (3 * (n : ℚ) / (2 * (z : ℚ))) *
            ∑ k ∈ S.image (fun a => multiplicity p (a / z)), (1 : ℚ) / ((p : ℚ) ^ k) := by
        calc ∑ a ∈ S, (I.count a : ℚ)
            ≤ ∑ a ∈ S, (3 * (n : ℚ) / (2 * (z : ℚ))) *
                (1 / ((p : ℚ) ^ multiplicity p (a / z))) := Finset.sum_le_sum hterm
          _ = (3 * (n : ℚ) / (2 * (z : ℚ))) *
                ∑ a ∈ S, (1 / ((p : ℚ) ^ multiplicity p (a / z))) := by rw [← Finset.mul_sum]
          _ = (3 * (n : ℚ) / (2 * (z : ℚ))) *
                ∑ k ∈ S.image (fun a => multiplicity p (a / z)), (1 / ((p : ℚ) ^ k)) := by
              congr 1
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (hdecomp a (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2).2
              have hb' := (hdecomp b (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hb)).2).2
              rw [ha', hb', hab]
      have hgeom := sum_inv_pow_lt hp.two_le (S.image (fun a => multiplicity p (a / z))) (by
        intro k hk
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
        exact (hdecomp a (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2).1)
      have hlt : (3 * (n : ℚ) / (2 * (z : ℚ))) *
          ∑ k ∈ S.image (fun a => multiplicity p (a / z)), (1 : ℚ) / ((p : ℚ) ^ k) <
          (3 * (n : ℚ) / (2 * (z : ℚ))) * (1 / ((p : ℚ) - 1)) :=
        mul_lt_mul_of_pos_left hgeom (by positivity)
      have hcmp : (3 * (n : ℚ) / (2 * (z : ℚ))) * (1 / ((p : ℚ) - 1)) ≤
          2 * (n : ℚ) / ((z : ℚ) * ((p : ℚ) - 2)) := by
        have hpQ : (13 : ℚ) ≤ p := by exact_mod_cast hp13
        have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
        have hcomb : (3 * (n : ℚ) / (2 * (z : ℚ))) * (1 / ((p : ℚ) - 1)) =
            3 * (n : ℚ) / (2 * (z : ℚ) * ((p : ℚ) - 1)) := by
          field_simp [hz_pos.ne', hp1_ne]
        rw [hcomb, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hz_pos) (by linarith))
          (mul_pos hz_pos hp_sub2)]
        have hden : 3 * ((p : ℚ) - 2) ≤ 2 * (2 * ((p : ℚ) - 1)) := by linarith
        have hnz : (0 : ℚ) ≤ (n : ℚ) * z := by positivity
        calc 3 * (n : ℚ) * ((z : ℚ) * ((p : ℚ) - 2))
            = (n : ℚ) * (z : ℚ) * (3 * ((p : ℚ) - 2)) := by ring
          _ ≤ (n : ℚ) * (z : ℚ) * (2 * (2 * ((p : ℚ) - 1))) := mul_le_mul_of_nonneg_left hden hnz
          _ = 2 * (n : ℚ) * (2 * (z : ℚ) * ((p : ℚ) - 1)) := by ring
      linarith
    -- Part 2: bound |J.filter (IsEntryPow p)|
    have hJ_bound : ((J.filter (IsEntryPow p)).card : ℚ) <
        2 * n / (z * p * ((p : ℚ) - 2)) :=
      card_filter_isEntryPow_J_step hn I J hIJ hfact hp hz fun {q} hq hzq =>
        (ih hq (by omega) (by omega)).1
    exact ⟨hI_bound, hJ_bound⟩

/-- **Bound on denominator indices of $p$-adic valuation one.** Let $n \ge 37$ and let $I$ and $J$
be finite multisets of natural numbers, every element of which is at least $3$ and different from
$6$ and $12$, such that no element of $I$ equals an element of $J$ and
$n! = \prod_{a \in I} \Phi_a / \prod_{b \in J} \Phi_b$, where $\Phi_m$ is the $m$-th Fibonacci
cyclotomic value. Let $p$ be a prime whose Fibonacci entry point $z(p)$ exceeds $12$, and let
$N_p$ be the number of elements $m$ of $J$, counted with multiplicity, such that the $p$-adic
valuation of $\Phi_m / \Psi_m$ is $1$, where $\Psi_m$ is the primitive part of the Fibonacci
number $F_m$. Then $N_p < \frac{2n}{z(p)\, p\, (p - 2)}$.

Source: Florian Luca, *`F_4 F_5^6 F_7 F_8^4 F_9 F_{10}^2 F_{12}^5 F_{14} F_{15}^{-1}
F_{18} F_{24} F_{30} =
36!`*, INTEGERS 24 (2024), Article A72, Lemma 2 (`integers-2024-A72-lem-2`). -/
public theorem card_padicValRat_fibDelta_eq_one_lt {n : ℕ} (hn : 37 ≤ n)
    (I J : Multiset ℕ) (hI : ∀ n ∈ I, 3 ≤ n ∧ n ≠ 6 ∧ n ≠ 12)
    (hJ : ∀ m ∈ J, 3 ≤ m ∧ m ≠ 6 ∧ m ≠ 12) (hIJ : ∀ a ∈ I, ∀ b ∈ J, a ≠ b)
    (hfact : (n.factorial : ℚ) =
      (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
    {p : ℕ} (hp : p.Prime) (hz : 12 < fibEntryPoint p) :
    ((J.filter fun m => padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) = 1).card : ℚ) <
      2 * n / (fibEntryPoint p * p * ((p : ℚ) - 2)) := by
  let _ := hI
  let _ := hJ
  have hp2 : p ≠ 2 := by have := fibEntryPoint_le_succ' hp; omega
  have hfilt : (J.filter fun m => padicValRat p (fibCyclotomicValue m / fibPrimitivePart m) = 1) =
      J.filter (IsEntryPow p) := by
    refine Multiset.filter_congr fun m _ => ?_
    exact padicValRat_fibDelta_eq_one_iff hp hp2 (by omega) m
  rw [hfilt]
  exact (card_filter_isEntryPow_lt (by omega) I J hIJ hfact hp hz).2

/-! ### Cyclotomic factorization of Fibonacci integers (Theorem 1) -/

/-- Möbius inversion: `F_m = ∏_{d ∣ m} Φ_d` for every `m ≥ 1`. -/
private lemma prod_fibCyclotomicValue_divisors {m : ℕ} (hm : 0 < m) :
    ∏ d ∈ m.divisors, fibCyclotomicValue d = (Nat.fib m : ℚ) := by
  have hpos : ∀ d ∈ m.divisors, (Nat.fib d : ℚ) ≠ 0 := fun d hd =>
    Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
  have h1 : ∏ d ∈ m.divisors, fibCyclotomicValue d =
      ∏ x ∈ m.divisors, (Nat.fib x : ℚ) ^
        (∑ e ∈ (m / x).divisors, (ArithmeticFunction.moebius e : ℤ)) := by
    unfold fibCyclotomicValue
    rw [Finset.prod_sigma']
    let S := (m.divisors).sigma (fun d => d.divisors)
    let T := (m.divisors).sigma (fun x => (m / x).divisors)
    let φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
    have hbij : Finset.prod S (fun p => (Nat.fib (p.1 / p.2) : ℚ) ^
        (ArithmeticFunction.moebius p.2 : ℤ)) =
        Finset.prod T (fun q => (Nat.fib q.1 : ℚ) ^ (ArithmeticFunction.moebius q.2 : ℤ)) := by
      refine Finset.prod_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S, T, φ, Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨hd, -⟩, ⟨he, hd0⟩⟩
        have hpos_x : 0 < p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) he)
          (Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_dvd_iff] at he; exact hd0 he))
        have hdvd_x : p.1 / p.2 ∣ m := (Nat.div_dvd_of_dvd he).trans hd
        refine ⟨⟨hdvd_x, hm.ne'⟩, ?_, (Nat.div_pos (Nat.le_of_dvd hm hdvd_x) hpos_x).ne'⟩
        have hmul : (p.1 / p.2) * p.2 = p.1 := Nat.div_mul_cancel he
        obtain ⟨k, hk⟩ := hd
        refine ⟨k, ?_⟩
        have hm_eq : m = (p.1 / p.2) * (p.2 * k) := by rw [hk, ← mul_assoc, hmul]
        exact Nat.eq_of_mul_eq_mul_left hpos_x (by rw [Nat.mul_div_cancel' hdvd_x, hm_eq])
      · intro p1 hp1 p2 hp2 hfeq
        simp only [S, Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
        simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at hfeq
        rcases p1 with ⟨d1, e1⟩; rcases p2 with ⟨d2, e2⟩
        dsimp at hfeq
        have h1 : d1 = (d1 / e1) * e1 := (Nat.div_mul_cancel hp1.2.1).symm
        have h2 : d2 = (d2 / e2) * e2 := (Nat.div_mul_cancel hp2.2.1).symm
        rw [hfeq.1, hfeq.2] at h1
        exact Sigma.ext (h1.trans h2.symm) (by simp [hfeq.2])
      · intro q hq
        simp only [S, T, φ, Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
        rcases hq with ⟨⟨hx, -⟩, ⟨he, hmx0⟩⟩
        have hx0 : q.1 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hx; exact hm.ne' hx
        have he0 : q.2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at he; exact hmx0 he
        refine ⟨⟨q.1 * q.2, q.2⟩, ⟨⟨?_, hm.ne'⟩, dvd_mul_left q.2 q.1, mul_ne_zero hx0 he0⟩, ?_⟩
        · obtain ⟨k, hk⟩ := he
          refine ⟨k, ?_⟩
          have := Nat.mul_div_cancel' hx
          rw [hk] at this
          linarith
        · exact Sigma.ext (Nat.mul_div_cancel q.1 (Nat.pos_of_ne_zero he0)) (by simp)
      · intro p _; rfl
    rw [hbij]
    dsimp only [T]
    rw [Finset.prod_sigma]
    refine Finset.prod_congr rfl fun x hx => ?_
    have hzp : ∀ s : Finset ℕ,
        ∏ e ∈ s, (Nat.fib x : ℚ) ^ (ArithmeticFunction.moebius e : ℤ) =
          (Nat.fib x : ℚ) ^ (∑ e ∈ s, (ArithmeticFunction.moebius e : ℤ)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add₀ (hpos x hx)]
    exact hzp ((m / x).divisors)
  rw [h1, Finset.prod_eq_single m]
  · simp [Nat.div_self hm]
  · intro x hx hxm
    have hne1 : m / x ≠ 1 := fun h => hxm (by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hx)
      rw [h, mul_one] at this; exact this)
    simp [sum_moebius', hne1]
  · intro h; exact absurd (Nat.mem_divisors_self m hm.ne') h

private lemma fibCyclotomicValue_one : fibCyclotomicValue 1 = 1 := by
  have h : Nat.divisors 1 = {1} := by decide
  simp [fibCyclotomicValue, h]

private lemma fibCyclotomicValue_three : fibCyclotomicValue 3 = 2 := by
  have h : Nat.divisors 3 = {1, 3} := by decide
  simp [fibCyclotomicValue, h, ArithmeticFunction.moebius_apply_prime Nat.prime_three,
    show Nat.fib 3 = 2 by decide]

private lemma fibCyclotomicValue_four : fibCyclotomicValue 4 = 3 := by
  have h : Nat.divisors 4 = {1, 2, 4} := by decide
  have h4 : ArithmeticFunction.moebius 4 = 0 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by omega)
  simp [fibCyclotomicValue, h, ArithmeticFunction.moebius_apply_prime Nat.prime_two, h4,
    show Nat.fib 4 = 3 by decide]

private lemma fibCyclotomicValue_six : fibCyclotomicValue 6 = fibCyclotomicValue 3 ^ 2 := by
  have h := prod_fibCyclotomicValue_divisors (m := 6) (by omega)
  have hd : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    fibCyclotomicValue_one, fibCyclotomicValue_two, fibCyclotomicValue_three] at h
  rw [show Nat.fib 6 = 8 by decide] at h
  rw [fibCyclotomicValue_three]; push_cast at h ⊢; linarith

private lemma fibCyclotomicValue_twelve :
    fibCyclotomicValue 12 = fibCyclotomicValue 3 * fibCyclotomicValue 4 := by
  have h := prod_fibCyclotomicValue_divisors (m := 12) (by omega)
  have hd : Nat.divisors 12 = {1, 2, 3, 4, 6, 12} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    fibCyclotomicValue_one, fibCyclotomicValue_two, fibCyclotomicValue_six,
    fibCyclotomicValue_three, fibCyclotomicValue_four] at h
  rw [show Nat.fib 12 = 144 by decide] at h
  rw [fibCyclotomicValue_three, fibCyclotomicValue_four]; push_cast at h ⊢; linarith

/-- Rewrite any `Φ_d` as a product of `Φ_k` with `k ≥ 3, k ≠ 6, k ≠ 12`. -/
private lemma exists_multiset_of_fibCyclotomicValue (d : ℕ) (hd : 1 ≤ d) :
    ∃ I : Multiset ℕ, (∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12) ∧
      (I.map fibCyclotomicValue).prod = fibCyclotomicValue d := by
  by_cases h1 : d = 1
  · exact ⟨0, by simp, by simp [h1, fibCyclotomicValue_one]⟩
  by_cases h2 : d = 2
  · exact ⟨0, by simp, by simp [h2, fibCyclotomicValue_two]⟩
  by_cases h6 : d = 6
  · refine ⟨{3, 3}, ?_, ?_⟩
    · intro a ha; simp at ha; omega
    · simp [h6, fibCyclotomicValue_six, sq]
  by_cases h12 : d = 12
  · refine ⟨{3, 4}, ?_, ?_⟩
    · intro a ha; simp at ha; omega
    · simp [h12, fibCyclotomicValue_twelve]
  exact ⟨{d}, by intro a ha; simp at ha; omega, by simp⟩

/-- Every element of the Fibonacci subgroup `G_F` is a reduced ratio of `Φ_a`'s
with indices `≥ 3, ≠ 6, ≠ 12`. -/
private lemma exists_multiset_of_mem_fibSubgroup {u : ℚˣ}
    (hu : u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m}) :
    ∃ I J : Multiset ℕ,
      (∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12) ∧ (∀ b ∈ J, 3 ≤ b ∧ b ≠ 6 ∧ b ≠ 12) ∧
      (∀ a ∈ I, ∀ b ∈ J, a ≠ b) ∧
      (u : ℚ) = (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod := by
  classical
  -- First build (possibly overlapping) multisets I, J by Subgroup.closure_induction
  have hraw : ∃ I J : Multiset ℕ,
      (∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12) ∧ (∀ b ∈ J, 3 ≤ b ∧ b ≠ 6 ∧ b ≠ 12) ∧
      (u : ℚ) = (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod := by
    refine Subgroup.closure_induction (p := fun (u : ℚˣ) _ =>
      ∃ I J : Multiset ℕ,
        (∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12) ∧ (∀ b ∈ J, 3 ≤ b ∧ b ≠ 6 ∧ b ≠ 12) ∧
        (u : ℚ) = (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod)
      ?_ ?_ ?_ ?_ hu
    · rintro x ⟨m, hm, hxm⟩
      have hdiv : ∀ s : Finset ℕ, (∀ d ∈ s, 1 ≤ d) →
          ∃ I : Multiset ℕ, (∀ a ∈ I, 3 ≤ a ∧ a ≠ 6 ∧ a ≠ 12) ∧
            (I.map fibCyclotomicValue).prod = ∏ d ∈ s, fibCyclotomicValue d := by
        intro s
        induction s using Finset.induction with
        | empty => intro _; exact ⟨0, by simp, by simp⟩
        | insert d s hds ih =>
          intro hpos
          obtain ⟨I1, hI1, hp1⟩ := exists_multiset_of_fibCyclotomicValue d
            (hpos d (Finset.mem_insert_self d s))
          obtain ⟨I2, hI2, hp2⟩ := ih fun x hx => hpos x (Finset.mem_insert_of_mem hx)
          refine ⟨I1 + I2, ?_, ?_⟩
          · intro a ha; rcases Multiset.mem_add.mp ha with h | h
            · exact hI1 a h
            · exact hI2 a h
          · rw [Multiset.map_add, Multiset.prod_add, hp1, hp2, Finset.prod_insert hds]
      obtain ⟨I, hI, hprod⟩ := hdiv m.divisors fun d hd => Nat.pos_of_mem_divisors hd
      refine ⟨I, 0, hI, by simp, ?_⟩
      rw [hxm, ← prod_fibCyclotomicValue_divisors hm, hprod]; simp
    · exact ⟨0, 0, by simp, by simp, by simp⟩
    · rintro x y _ _ ⟨I1, J1, hI1, hJ1, hx⟩ ⟨I2, J2, hI2, hJ2, hy⟩
      refine ⟨I1 + I2, J1 + J2, ?_, ?_, ?_⟩
      · intro a ha; rcases Multiset.mem_add.mp ha with h | h
        · exact hI1 a h
        · exact hI2 a h
      · intro b hb; rcases Multiset.mem_add.mp hb with h | h
        · exact hJ1 b h
        · exact hJ2 b h
      · rw [Units.val_mul, hx, hy, Multiset.map_add, Multiset.prod_add,
          Multiset.map_add, Multiset.prod_add, div_mul_div_comm]
    · rintro x _ ⟨I, J, hI, hJ, hx⟩
      refine ⟨J, I, hJ, hI, ?_⟩
      rw [Units.val_inv_eq_inv_val, hx, inv_div]
  obtain ⟨I, J, hI, hJ, hratio⟩ := hraw
  -- Cancel common elements via I' = I - J and J' = J - I
  refine ⟨I - J, J - I, fun a ha => hI a (Multiset.mem_of_le (Multiset.sub_le_self I J) ha),
    fun b hb => hJ b (Multiset.mem_of_le (Multiset.sub_le_self J I) hb), ?_, ?_⟩
  · intro a ha b hb hab
    subst hab
    have h1 : 0 < (I - J).count a := Multiset.count_pos.mpr ha
    have h2 : 0 < (J - I).count a := Multiset.count_pos.mpr hb
    rw [Multiset.count_sub] at h1 h2
    omega
  · have hcancel : I - J + (I ∩ J) = I ∧ J - I + (I ∩ J) = J := by
      constructor <;> (ext a; simp only [Multiset.count_add, Multiset.count_sub,
        Multiset.count_inter]; omega)
    have hne : ((I ∩ J).map fibCyclotomicValue).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h => by
        obtain ⟨m, -, hm⟩ := Multiset.mem_map.mp h
        exact fibCyclotomicValue_ne_zero' m hm
    calc (u : ℚ) = (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod := hratio
      _ = ((I - J + (I ∩ J)).map fibCyclotomicValue).prod /
            ((J - I + (I ∩ J)).map fibCyclotomicValue).prod := by rw [hcancel.1, hcancel.2]
      _ = ((I - J).map fibCyclotomicValue).prod / ((J - I).map fibCyclotomicValue).prod := by
            rw [Multiset.map_add, Multiset.prod_add, Multiset.map_add, Multiset.prod_add,
              mul_div_mul_right _ _ hne]

/-! ### Explicit membership of all `n!` for `n ≤ 36` -/

private lemma fib_mem_fibSubgroup {m : ℕ} (hm : 0 < m) :
    Units.mk0 (Nat.fib m : ℚ) (Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hm).ne') ∈
      Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m} :=
  Subgroup.subset_closure ⟨m, hm, rfl⟩

private lemma prime_le_36_mem_fibSubgroup {p : ℕ} (hp : p.Prime) (hp36 : p ≤ 36) :
    ∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
      (u : ℚ) = (p : ℚ) := by
  let G := Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m}
  let F : ∀ m, 0 < m → ℚˣ := fun m hm =>
    Units.mk0 (Nat.fib m : ℚ) (Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr hm).ne')
  have hF : ∀ m (hm : 0 < m), F m hm ∈ G := fun m hm => fib_mem_fibSubgroup hm
  have hmem : ∀ (u : ℚˣ), u ∈ G → (u : ℚ) = (p : ℚ) → ∃ u ∈ G, (u : ℚ) = (p : ℚ) :=
    fun u hu heq => ⟨u, hu, heq⟩
  interval_cases p
  all_goals try (exfalso; revert hp; decide)
  · exact hmem (F 3 (by omega)) (hF 3 (by omega)) (by simp [F, show Nat.fib 3 = 2 by decide])
  · exact hmem (F 4 (by omega)) (hF 4 (by omega)) (by simp [F, show Nat.fib 4 = 3 by decide])
  · exact hmem (F 5 (by omega)) (hF 5 (by omega)) (by simp [F, show Nat.fib 5 = 5 by decide])
  · exact hmem (F 8 (by omega) * (F 4 (by omega))⁻¹)
      (G.mul_mem (hF 8 (by omega)) (G.inv_mem (hF 4 (by omega))))
      (by simp [F, show Nat.fib 8 = 21 by decide, show Nat.fib 4 = 3 by decide]; norm_num)
  · exact hmem (F 10 (by omega) * (F 5 (by omega))⁻¹)
      (G.mul_mem (hF 10 (by omega)) (G.inv_mem (hF 5 (by omega))))
      (by simp [F, show Nat.fib 10 = 55 by decide, show Nat.fib 5 = 5 by decide]; norm_num)
  · exact hmem (F 7 (by omega)) (hF 7 (by omega)) (by simp [F, show Nat.fib 7 = 13 by decide])
  · exact hmem (F 9 (by omega) * (F 3 (by omega))⁻¹)
      (G.mul_mem (hF 9 (by omega)) (G.inv_mem (hF 3 (by omega))))
      (by simp [F, show Nat.fib 9 = 34 by decide, show Nat.fib 3 = 2 by decide]; norm_num)
  · exact hmem (F 18 (by omega) * ((F 3 (by omega)) ^ 2)⁻¹ * (F 9 (by omega))⁻¹)
      (G.mul_mem (G.mul_mem (hF 18 (by omega)) (G.inv_mem (G.pow_mem (hF 3 (by omega)) 2)))
        (G.inv_mem (hF 9 (by omega))))
      (by simp [F, show Nat.fib 18 = 2584 by decide, show Nat.fib 3 = 2 by decide,
        show Nat.fib 9 = 34 by decide]; norm_num)
  · exact hmem (F 24 (by omega) * ((F 3 (by omega)) ^ 5)⁻¹ * (F 4 (by omega))⁻¹ *
        (F 8 (by omega))⁻¹)
      (G.mul_mem (G.mul_mem (G.mul_mem (hF 24 (by omega))
        (G.inv_mem (G.pow_mem (hF 3 (by omega)) 5)))
        (G.inv_mem (hF 4 (by omega)))) (G.inv_mem (hF 8 (by omega))))
      (by simp [F, show Nat.fib 24 = 46368 by decide, show Nat.fib 3 = 2 by decide,
        show Nat.fib 4 = 3 by decide, show Nat.fib 8 = 21 by decide]; norm_num)
  · exact hmem (F 14 (by omega) * (F 7 (by omega))⁻¹)
      (G.mul_mem (hF 14 (by omega)) (G.inv_mem (hF 7 (by omega))))
      (by simp [F, show Nat.fib 14 = 377 by decide, show Nat.fib 7 = 13 by decide]; norm_num)
  · exact hmem (F 30 (by omega) * (F 15 (by omega))⁻¹ * ((F 3 (by omega)) ^ 2)⁻¹ *
        (F 10 (by omega))⁻¹ * F 5 (by omega))
      (G.mul_mem (G.mul_mem (G.mul_mem (G.mul_mem (hF 30 (by omega))
        (G.inv_mem (hF 15 (by omega)))) (G.inv_mem (G.pow_mem (hF 3 (by omega)) 2)))
        (G.inv_mem (hF 10 (by omega)))) (hF 5 (by omega)))
      (by simp [F, show Nat.fib 30 = 832040 by decide, show Nat.fib 15 = 610 by decide,
        show Nat.fib 3 = 2 by decide, show Nat.fib 10 = 55 by decide,
        show Nat.fib 5 = 5 by decide]; norm_num)

private lemma nat_le_36_mem_fibSubgroup : ∀ k : ℕ, 0 < k → k ≤ 36 →
    ∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
      (u : ℚ) = (k : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkpos hk36
    by_cases hk1 : k = 1
    · exact ⟨1, Subgroup.one_mem _, by simp [hk1]⟩
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      have hp36 : p ≤ 36 := (Nat.le_of_dvd hkpos hpk).trans hk36
      obtain ⟨up, hup, hup_eq⟩ := prime_le_36_mem_fibSubgroup hp hp36
      obtain ⟨uq, huq, huq_eq⟩ := ih (k / p) (Nat.div_lt_self hkpos hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hkpos hpk) hp.pos) ((Nat.div_le_self k p).trans hk36)
      refine ⟨up * uq, Subgroup.mul_mem _ hup huq, ?_⟩
      rw [Units.val_mul, hup_eq, huq_eq, ← Nat.cast_mul, Nat.mul_div_cancel' hpk]

/-! ### Entry points of `37` and `113` -/

private lemma fibEntryPoint_37 : fibEntryPoint 37 = 19 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by decide⟩
  · refine le_csInf ⟨19, by norm_num, by decide⟩ ?_
    rintro m ⟨hm, hdvd⟩
    by_contra h
    interval_cases m <;> revert hdvd <;> decide

private lemma fibEntryPoint_113 : fibEntryPoint 113 = 19 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by decide⟩
  · refine le_csInf ⟨19, by norm_num, by decide⟩ ?_
    rintro m ⟨hm, hdvd⟩
    by_contra h
    interval_cases m <;> revert hdvd <;> decide

/-- **The largest factorial that is a Fibonacci integer is $36!$.** For every natural number $n$,
the factorial $n!$ lies in the subgroup of the multiplicative group $\mathbb{Q}^\times$ generated
by the Fibonacci numbers $F_m$ with $m \ge 1$ if and only if $n \le 36$.

Calling a positive integer in this subgroup a Fibonacci integer, the statement records both the
paper's claim that $36!$ is a Fibonacci integer and that no $n!$ with $n \ge 37$ is.

Source: Florian Luca, *`F_4 F_5^6 F_7 F_8^4 F_9 F_{10}^2 F_{12}^5 F_{14} F_{15}^{-1}
F_{18} F_{24} F_{30} = 36!`*, INTEGERS 24 (2024), Article A72, Theorem 1
(`integers-2024-A72-thm-1`). -/
public theorem factorial_mem_fibonacciIntegers_iff (n : ℕ) :
    (∃ u ∈ Subgroup.closure {u : ℚˣ | ∃ m : ℕ, 0 < m ∧ (u : ℚ) = Nat.fib m},
      (u : ℚ) = n.factorial) ↔ n ≤ 36 := by
  constructor
  · rintro ⟨u, hu, huf⟩
    by_contra hlt
    have hn : 37 ≤ n := by omega
    obtain ⟨I, J, _, _, hIJ, hratio⟩ := exists_multiset_of_mem_fibSubgroup hu
    have hfact : (n.factorial : ℚ) =
        (I.map fibCyclotomicValue).prod / (J.map fibCyclotomicValue).prod :=
      huf.symm.trans hratio
    have hp37 : Nat.Prime 37 := by decide
    have hp113 : Nat.Prime 113 := by decide
    have hI37 := (card_filter_isEntryPow_lt (by omega) I J hIJ hfact hp37
      (by rw [fibEntryPoint_37]; omega)).1
    have hJ113 := (card_filter_isEntryPow_lt (by omega) I J hIJ hfact hp113
      (by rw [fibEntryPoint_113]; omega)).2
    rw [fibEntryPoint_37] at hI37
    rw [fibEntryPoint_113] at hJ113
    have hv37 := padicValRat_eq_of_hfact I J hfact hp37 (by decide)
      (by rw [fibEntryPoint_37]; omega)
    have hv113 := padicValRat_eq_of_hfact I J hfact hp113 (by decide)
      (by rw [fibEntryPoint_113]; omega)
    rw [fibEntryPoint_37] at hv37
    rw [fibEntryPoint_113] at hv113
    have hm37 : multiplicity 37 (Nat.fib 19) = 1 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    have hm113 : multiplicity 113 (Nat.fib 19) = 1 :=
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
    rw [hm37] at hv37
    rw [hm113] at hv113
    simp only [Nat.cast_one, mul_one] at hv37 hv113
    -- Lower bound on v_37(n!): n / 37 ≤ multiplicity 37 n!
    have hv37_lo : n / 37 ≤ multiplicity 37 n.factorial := by
      have : Fact (Nat.Prime 37) := ⟨hp37⟩
      have h := multiplicity_factorial (p := 37) (n := n) (b := Nat.log 37 n + 1)
        (Nat.lt_succ_self _)
      rw [h]
      have h1mem : 1 ∈ Finset.Ico 1 (Nat.log 37 n + 1) := by
        rw [Finset.mem_Ico]
        exact ⟨le_rfl, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) (by omega))⟩
      calc n / 37 = n / 37 ^ 1 := by simp
        _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log 37 n + 1), n / 37 ^ i :=
            Finset.single_le_sum (f := fun i => n / 37 ^ i) (fun _ _ => Nat.zero_le _) h1mem
    -- Relate v_37(n!) to v_113(n!) + |J_113| + |I_37|
    have hkey : (multiplicity 37 n.factorial : ℚ) ≤
        (multiplicity 113 n.factorial : ℚ) +
          ((J.filter (IsEntryPow 113)).card : ℚ) +
          ((I.filter (IsEntryPow 37)).card : ℚ) := by
      have hZ : (multiplicity 37 n.factorial : ℤ) ≤
          (multiplicity 113 n.factorial : ℤ) +
            ((J.filter (IsEntryPow 113)).card : ℤ) +
            ((I.filter (IsEntryPow 37)).card : ℤ) := by
        by_cases h19 : 19 ∈ I
        · have hnotJ : J.count 19 = 0 :=
            Multiset.count_eq_zero.mpr fun hb => hIJ 19 h19 19 hb rfl
          rw [hnotJ, Nat.cast_zero, zero_add] at hv37 hv113
          have h1 : (0 : ℤ) ≤ ((J.filter (IsEntryPow 37)).card : ℤ) := Nat.cast_nonneg _
          have h2 : (0 : ℤ) ≤ ((I.filter (IsEntryPow 113)).card : ℤ) := Nat.cast_nonneg _
          linarith
        · have hnotI : I.count 19 = 0 := Multiset.count_eq_zero.mpr h19
          rw [hnotI, Nat.cast_zero, zero_add] at hv37
          have h1 : (0 : ℤ) ≤ (J.count 19 : ℤ) := Nat.cast_nonneg _
          have h2 : (0 : ℤ) ≤ ((J.filter (IsEntryPow 37)).card : ℤ) := Nat.cast_nonneg _
          have h3 : (0 : ℤ) ≤ (multiplicity 113 n.factorial : ℤ) := Nat.cast_nonneg _
          have h4 : (0 : ℤ) ≤ ((J.filter (IsEntryPow 113)).card : ℤ) := Nat.cast_nonneg _
          linarith
      exact_mod_cast hZ
    have hdiv37_lo : ((n / 37 : ℕ) : ℚ) ≤ (multiplicity 37 n.factorial : ℚ) := by
      exact_mod_cast hv37_lo
    by_cases hn113 : n < 113
    · have hnotdvd : ∀ k, k < 113 → ¬ 113 ∣ k.factorial := by
        intro k
        induction k with
        | zero => intro _; decide
        | succ k ih =>
          intro hk hdvd
          rw [Nat.factorial_succ] at hdvd
          rcases hp113.dvd_mul.mp hdvd with h | h
          · have := Nat.le_of_dvd (by omega) h; omega
          · exact ih (by omega) h
      have hv113_0 : multiplicity 113 n.factorial = 0 :=
        multiplicity_eq_zero_of_not_dvd (hnotdvd n hn113)
      have hge1 : (1 : ℚ) ≤ ((n / 37 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ n / 37 by omega)
      have hnQ : (n : ℚ) ≤ 112 := by exact_mod_cast (show n ≤ 112 by omega)
      rw [hv113_0, Nat.cast_zero, zero_add] at hkey
      norm_num at hI37 hJ113
      linarith
    · have hv113_lt : (multiplicity 113 n.factorial : ℚ) < (n : ℚ) / 112 := by
        have h := multiplicity_factorial_lt hp113 (by omega : 1 ≤ n)
        norm_num at h
        exact h
      have hdiv37_ge : ((n : ℚ) - 36) / 37 ≤ ((n / 37 : ℕ) : ℚ) := by
        have h1 : n ≤ 37 * (n / 37) + 36 := by omega
        have h1Q : (n : ℚ) ≤ 37 * ((n / 37 : ℕ) : ℚ) + 36 := by exact_mod_cast h1
        linarith
      have hnQ : (113 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 113 ≤ n by omega)
      norm_num at hI37 hJ113
      linarith
  · intro hn36
    induction n with
    | zero => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨u1, hu1, h1⟩ := ih (by omega)
      obtain ⟨u2, hu2, h2⟩ := nat_le_36_mem_fibSubgroup (k + 1) (by omega) hn36
      refine ⟨u2 * u1, Subgroup.mul_mem _ hu2 hu1, ?_⟩
      rw [Units.val_mul, h1, h2, Nat.factorial_succ, Nat.cast_mul]

end

end MetaMathlibExt
