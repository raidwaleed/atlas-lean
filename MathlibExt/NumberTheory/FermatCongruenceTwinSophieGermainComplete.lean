/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Coprime.Basic
public import MathlibExt.NumberTheory.CarmichaelNumber
public import MathlibExt.NumberTheory.FermatCongruenceCoprimeModuli
public import MathlibExt.NumberTheory.FermatCongruenceTwinPrimes
public import MathlibExt.NumberTheory.SophieGermainChainFermatCongruence
public import MathlibExt.NumberTheory.SophieGermainChainLength
public import MathlibExt.NumberTheory.SophieGermainPrime
public import MathlibExt.NumberTheory.SophieGermainPrimeFermatCongruence
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Fermat's congruence for twin and Sophie Germain primes

Statements from Takashi Agoh, *A Note on Fermat's Congruence*, INTEGERS 25 (2025),
Article A31. Carmichael numbers are `Nat.IsCarmichaelNumber` and Sophie Germain primes are
`Nat.IsSophieGermainPrime` (both from MathlibExt). The terms of the paper's chain
`q_1 = p`, `q_(j+1) = 2 q_j + 1` are written in closed form `q_(j+1) = 2 ^ j * (p + 1) - 1`.
Theorem 1.1 (a) is proved in `MathlibExt.NumberTheory.FermatCongruenceCoprimeModuli`: under
`gcd(n, m) = 1` the fraction `(a ^ (m - n) - 1) / (m - n)` of congruence (1.3) is read in
`ZMod (nm)`, where `m - n` is a unit. Parts (b) and (c) (`gcd(n, m) > 1`) are not stated, as the
paper does not fix the meaning of that fraction modulo `nm`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-- If `2 ^ e + 1` is prime with `e ≥ 1`, then `e` is a power of `2`. -/
private lemma exists_pow_two_of_prime_two_pow_add_one {e : ℕ} (he : 1 ≤ e)
    (hp : (2 ^ e + 1).Prime) : ∃ m : ℕ, e = 2 ^ m := by
  set m := e.factorization 2
  set d := e / 2 ^ m
  have hd_mul : 2 ^ m * d = e := Nat.mul_div_cancel' (Nat.ordProj_dvd e 2)
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, mul_zero] at hd_mul
    omega
  have hd_odd : Odd d := by
    have hndvd : ¬ 2 ∣ d := by
      intro h2
      have hdiv : 2 ^ (m + 1) ∣ e := by
        rw [pow_succ, ← hd_mul]
        exact mul_dvd_mul_left (2 ^ m) h2
      have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : e ≠ 0) |>.1 hdiv
      omega
    exact Nat.odd_iff.2 (by omega)
  by_cases hd1 : d = 1
  · exact ⟨m, by rw [← hd_mul, hd1, mul_one]⟩
  · exfalso
    have hgt1 : 1 < d := by omega
    have hdvd : 2 ^ (2 ^ m) + 1 ∣ (2 ^ (2 ^ m)) ^ d + 1 := by
      have h := hd_odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ m)) 1
      simpa using h
    rw [← pow_mul, hd_mul] at hdvd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself
    · have : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ _ (by decide)
      omega
    · have hlt : 2 ^ m < e := by
        calc 2 ^ m = 2 ^ m * 1 := (mul_one _).symm
          _ < 2 ^ m * d := Nat.mul_lt_mul_of_pos_left hgt1 (by positivity)
          _ = e := hd_mul
      have : 2 ^ (2 ^ m) < 2 ^ e := Nat.pow_lt_pow_right (by decide) hlt
      omega

/-- Every Carmichael number is odd. -/
private lemma odd_of_isCarmichaelNumber {N : ℕ} (hN : Nat.IsCarmichaelNumber N) : Odd N := by
  have hgt : 1 < N := hN.1
  rcases (Nat.isCarmichaelNumber_iff_korselt N hgt).1 hN with ⟨hsq, hkors, hnp⟩
  by_contra hnot
  have heven : 2 ∣ N := Nat.dvd_of_mod_eq_zero (by rw [Nat.odd_iff] at hnot; omega)
  have hhalf_gt : 1 < N / 2 := by
    rcases heven with ⟨k, rfl⟩
    have hk1 : k ≠ 1 := by rintro rfl; exact hnp Nat.prime_two
    have hk0 : k ≠ 0 := by rintro rfl; omega
    omega
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : N / 2 ≠ 1)
  have hqN : q ∣ N := hqdvd.trans (Nat.div_dvd_of_dvd heven)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h4 : 2 * 2 ∣ N := by
      rcases heven with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ (by decide)] at hqdvd
      exact mul_dvd_mul_left 2 hqdvd
    have := Nat.isUnit_iff.1 (hsq 2 h4)
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have h2_q1 : 2 ∣ q - 1 := by rcases hq_odd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  have h2_N1 : 2 ∣ N - 1 := h2_q1.trans (hkors q hq hqN)
  omega

/-- If `q` is a prime divisor of `N = 2 ^ n * p + 1` with `q - 1 ∣ 2 ^ n * p` and `q` odd,
then either `q = 2 ^ e + 1` (when `p ∤ q - 1`) or `q = 2 ^ a * p + 1` (when `p ∣ q - 1`). -/
private lemma prime_sub_one_form {n p q : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : q.Prime)
    (hqodd : Odd q) (hdvd : q - 1 ∣ 2 ^ n * p) :
    (¬ p ∣ q - 1 → ∃ e : ℕ, 1 ≤ e ∧ e ≤ n ∧ q = 2 ^ e + 1) ∧
    (p ∣ q - 1 → ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ q = 2 ^ a * p + 1) := by
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have h2_q1 : 2 ∣ q - 1 := by rcases hqodd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  constructor
  · intro hndvd
    have hcop : Nat.Coprime (q - 1) p := (hp.coprime_iff_not_dvd.2 hndvd).symm
    have hpow : q - 1 ∣ 2 ^ n := hcop.dvd_of_dvd_mul_right hdvd
    obtain ⟨e, he_le, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hpow
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at heq
      rw [heq] at h2_q1
      omega
    exact ⟨e, he1, he_le, by omega⟩
  · rintro ⟨k, hk⟩
    have hk_dvd : k ∣ 2 ^ n := by
      have : p * k ∣ p * 2 ^ n := by rw [← hk, mul_comm p]; exact hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).1 this
    obtain ⟨a, ha_le, haeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hk_dvd
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at haeq
      rw [haeq, mul_one] at hk
      rw [hk] at h2_q1
      rcases hodd with ⟨t, rfl⟩
      omega
    exact ⟨a, ha1, ha_le, by rw [haeq, mul_comm] at hk; omega⟩

/-- If every factor in a finset is `≡ 1 [MOD m]`, then their product is `≡ 1 [MOD m]`. -/
private lemma prod_modEq_one {S : Finset ℕ} {m : ℕ} (h : ∀ q ∈ S, q ≡ 1 [MOD m]) :
    ∏ q ∈ S, q ≡ 1 [MOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using (h a (Finset.mem_insert_self a s)).mul
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

/-- Pairwise coprime natural numbers dividing `b` have their product dividing `b`. -/
private lemma nat_prod_dvd_of_coprime {S : Finset ℕ} {b : ℕ}
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) (hdvd : ∀ q ∈ S, q ∣ b) :
    (∏ q ∈ S, q) ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_cop : Nat.Coprime a (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hq)
          (fun h => ha (h ▸ hq))
    exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx))
        (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- For a nonempty finset `S` of odd integers `q` with exact 2-adic valuation `v q ≥ 1` of `q - 1`,
if `v` is injective on `S` and achieves its minimum `c` at `q0 ∈ S`, then
`2 ^ c ∣ (∏ q ∈ S, q) - 1` and `¬ 2 ^ (c + 1) ∣ (∏ q ∈ S, q) - 1`. -/
private lemma two_adic_prod_sub_one {S : Finset ℕ} {v : ℕ → ℕ} {c : ℕ} {q0 : ℕ}
    (hq0 : q0 ∈ S) (hmin : v q0 = c)
    (hstrict : ∀ q ∈ S, q ≠ q0 → c < v q)
    (hpos : ∀ q ∈ S, 1 ≤ q)
    (hdvd : ∀ q ∈ S, 2 ^ v q ∣ q - 1)
    (hndvd : ∀ q ∈ S, ¬ 2 ^ (v q + 1) ∣ q - 1) :
    2 ^ c ∣ (∏ q ∈ S, q) - 1 ∧ ¬ 2 ^ (c + 1) ∣ (∏ q ∈ S, q) - 1 := by
  have hprod_ge : 1 ≤ ∏ q ∈ S, q := Finset.one_le_prod fun q hq => hpos q hq
  have hrest_mod : ∏ q ∈ S.erase q0, q ≡ 1 [MOD 2 ^ (c + 1)] := by
    refine prod_modEq_one fun q hq => ?_
    have hqS : q ∈ S := Finset.mem_of_mem_erase hq
    have hne : q ≠ q0 := Finset.ne_of_mem_erase hq
    have hlt : c + 1 ≤ v q := hstrict q hqS hne
    have hpow : 2 ^ (c + 1) ∣ q - 1 := (Nat.pow_dvd_pow 2 hlt).trans (hdvd q hqS)
    exact (Nat.modEq_iff_dvd' (hpos q hqS)).2 hpow |>.symm
  have hprod_eq : ∏ q ∈ S, q = q0 * ∏ q ∈ S.erase q0, q := (Finset.mul_prod_erase S id hq0).symm
  have hmod : ∏ q ∈ S, q ≡ q0 [MOD 2 ^ (c + 1)] := by
    rw [hprod_eq]
    simpa using hrest_mod.mul_left q0
  have hsub_dvd : 2 ^ (c + 1) ∣ (∏ q ∈ S, q) - 1 ↔ 2 ^ (c + 1) ∣ q0 - 1 := by
    rw [← Nat.modEq_iff_dvd' hprod_ge, ← Nat.modEq_iff_dvd' (hpos q0 hq0)]
    exact ⟨fun h => hmod.symm.trans h.symm |>.symm, fun h => hmod.trans h.symm |>.symm⟩
  have hmod_c : ∏ q ∈ S, q ≡ q0 [MOD 2 ^ c] :=
    hmod.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ c))
  have hsub_dvd_c : 2 ^ c ∣ (∏ q ∈ S, q) - 1 := by
    rw [← Nat.modEq_iff_dvd' hprod_ge]
    exact ((Nat.modEq_iff_dvd' (hpos q0 hq0)).2 (hmin ▸ hdvd q0 hq0)).trans hmod_c.symm
  exact ⟨hsub_dvd_c, fun h => hndvd q0 hq0 (hmin.symm ▸ hsub_dvd.1 h)⟩

/-- For `m ≤ m_max`, the Fermat number `2 ^ (2 ^ m) + 1` divides `2 ^ (2 ^ (m_max + 1)) - 1`. -/
private lemma fermat_dvd_two_pow_sub_one {m m_max : ℕ} (hle : m ≤ m_max) :
    2 ^ (2 ^ m) + 1 ∣ 2 ^ (2 ^ (m_max + 1)) - 1 := by
  have h1 : 2 ^ (2 ^ m) + 1 ∣ 2 ^ (2 ^ (m + 1)) - 1 := by
    refine ⟨2 ^ (2 ^ m) - 1, ?_⟩
    have hge : 1 ≤ 2 ^ (2 ^ m) := Nat.one_le_pow _ _ (by decide)
    zify [hge, show 1 ≤ 2 ^ (2 ^ (m + 1)) from Nat.one_le_pow _ _ (by decide)]
    rw [pow_succ, pow_mul]
    ring
  have h2 : 2 ^ (2 ^ (m + 1)) - 1 ∣ 2 ^ (2 ^ (m_max + 1)) - 1 := by
    have hdvd_exp : 2 ^ (m + 1) ∣ 2 ^ (m_max + 1) := Nat.pow_dvd_pow 2 (Nat.add_le_add_right hle 1)
    rcases hdvd_exp with ⟨k, hk⟩
    rw [hk, pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2 ^ (2 ^ (m + 1))) 1 k
  exact h1.trans h2

/-- A squarefree number `N > 0` equals the product of its prime factors. -/
private lemma prod_primeFactors_eq_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    ∏ q ∈ N.primeFactors, q = N :=
  Nat.prod_primeFactors_of_squarefree hsq

end Helpers

/-- **Alahmadi–Luca theorem on Carmichael numbers.** For every natural number $n$ and every odd
prime $p$, the number $2^n p + 1$ is not a Carmichael number.

Source: Takashi Agoh, *A Note on Fermat's Congruence*, INTEGERS 25 (2025), Article A31,
Theorem 3.2, quoting A. Alahmadi and F. Luca, C. R. Math. Acad. Sci. Paris 360 (2022)
(`integers-2025-A31-thm-3-2`). -/
public theorem not_isCarmichaelNumber_two_pow_mul_prime_add_one (n : ℕ) {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) : ¬Nat.IsCarmichaelNumber (2 ^ n * p + 1) := by
  intro hCarm
  set N := 2 ^ n * p + 1
  have hN_gt : 1 < N := by
    have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have := hp.two_le
    dsimp [N]
    nlinarith
  rcases (Nat.isCarmichaelNumber_iff_korselt N hN_gt).1 hCarm with ⟨hsq, hkors, hnp⟩
  have hN_odd : Odd N := odd_of_isCarmichaelNumber hCarm
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    dsimp [N] at hN_odd
    rcases hodd with ⟨t, rfl⟩
    rw [hn0, pow_zero, one_mul] at hN_odd
    rcases hN_odd with ⟨u, hu⟩
    omega
  have hq_odd : ∀ q ∈ N.primeFactors, Odd q := by
    intro q hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    exact hN_odd.of_dvd_nat hqdvd
  have hq_form : ∀ q ∈ N.primeFactors,
      (¬ p ∣ q - 1 → ∃ e : ℕ, 1 ≤ e ∧ e ≤ n ∧ q = 2 ^ e + 1) ∧
      (p ∣ q - 1 → ∃ a : ℕ, 1 ≤ a ∧ a ≤ n ∧ q = 2 ^ a * p + 1) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hdvd : q - 1 ∣ 2 ^ n * p := by
      simpa [N] using hkors q hqp (Nat.dvd_of_mem_primeFactors hq)
    exact prime_sub_one_form hp hodd hqp (hq_odd q hq) hdvd
  -- Partition prime factors of N into S1 (p ∤ q - 1) and S2 (p ∣ q - 1)
  classical
  set S1 := N.primeFactors.filter (fun q => ¬ p ∣ q - 1)
  set S2 := N.primeFactors.filter (fun q => p ∣ q - 1)
  set M := ∏ q ∈ S1, q
  set Q := ∏ q ∈ S2, q
  have hS_disj : Disjoint S1 S2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2
  have hS_union : S1 ∪ S2 = N.primeFactors := by
    ext q; simp [S1, S2]; tauto
  have hMQ : M * Q = N := by
    rw [← Finset.prod_union hS_disj, hS_union]
    exact prod_primeFactors_eq_of_squarefree hsq
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos
  have hQ_pos : 1 ≤ Q := Finset.one_le_prod fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos
  have hM_odd : Odd M := hN_odd.of_dvd_nat ⟨Q, hMQ.symm⟩
  have hQ_odd : Odd Q := hN_odd.of_dvd_nat ⟨M, by rw [mul_comm]; exact hMQ.symm⟩
  have hcop_MQ : Nat.Coprime M Q :=
    Nat.Coprime.prod_left fun q1 hq1 => Nat.Coprime.prod_right fun q2 hq2 =>
      (Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q1 hq1))
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q2 hq2))).2
        (fun h => Finset.disjoint_left.1 hS_disj hq1 (h ▸ hq2))
  -- Define 2-adic exponent v(q) = (q - 1).factorization 2
  let v : ℕ → ℕ := fun q => (q - 1).factorization 2
  have hv_S1 : ∀ q ∈ S1, 1 ≤ v q ∧ v q ≤ n ∧ q = 2 ^ v q + 1 := by
    intro q hq
    have hqN := Finset.mem_of_mem_filter q hq
    have hndvd : ¬ p ∣ q - 1 := (Finset.mem_filter.1 hq).2
    obtain ⟨e, he1, hen, hqe⟩ := (hq_form q hqN).1 hndvd
    have hve : v q = e := by
      dsimp [v]; rw [hqe, Nat.add_sub_cancel, Nat.Prime.factorization_pow Nat.prime_two]
      simp
    exact ⟨hve ▸ he1, hve ▸ hen, hve ▸ hqe⟩
  have hv_S2 : ∀ q ∈ S2, 1 ≤ v q ∧ v q ≤ n ∧ q = 2 ^ v q * p + 1 := by
    intro q hq
    have hqN := Finset.mem_of_mem_filter q hq
    have hdvd : p ∣ q - 1 := (Finset.mem_filter.1 hq).2
    obtain ⟨a, ha1, han, hqa⟩ := (hq_form q hqN).2 hdvd
    have hva : v q = a := by
      dsimp [v]
      rw [hqa, Nat.add_sub_cancel, Nat.factorization_mul (by positivity) hp.ne_zero]
      simp [Nat.Prime.factorization_pow Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ p by
          rcases hodd with ⟨t, rfl⟩; omega)]
    exact ⟨hva ▸ ha1, hva ▸ han, hva ▸ hqa⟩
  have hv_dvd : ∀ q ∈ N.primeFactors, 2 ^ v q ∣ q - 1 := fun q _ => Nat.ordProj_dvd (q - 1) 2
  have hv_ndvd : ∀ q ∈ N.primeFactors, ¬ 2 ^ (v q + 1) ∣ q - 1 := by
    intro q hq hdiv
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq1 : q - 1 ≠ 0 := by have := hqp.two_le; omega
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hq1).1 hdiv
    dsimp [v] at hle; omega
  -- Helper: N has at least 2 distinct prime factors
  have hcard_ge2 : 2 ≤ N.primeFactors.card := by
    by_contra hlt
    have hle1 : N.primeFactors.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      have := prod_primeFactors_eq_of_squarefree hsq
      rw [h0, Finset.prod_empty] at this
      omega
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
      have hprod := prod_primeFactors_eq_of_squarefree hsq
      rw [hq, Finset.prod_singleton] at hprod
      have hqmem : q ∈ N.primeFactors := by rw [hq]; simp
      have hqp := Nat.prime_of_mem_primeFactors hqmem
      exact hnp (hprod ▸ hqp)
  -- Show S2 is nonempty
  have hS2_ne : S2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS1_eq : S1 = N.primeFactors := by rw [← hS_union, hemp, Finset.union_empty]
    have hM_eq : M = N := by rw [← hMQ, show Q = 1 by simp [Q, hemp], mul_one]
    have hS1_ne : S1.Nonempty := Finset.card_pos.1 (by rw [hS1_eq]; omega)
    obtain ⟨q0, hq0, hq0_min⟩ := S1.exists_min_image v hS1_ne
    have hstrict : ∀ q ∈ S1, q ≠ q0 → v q0 < v q := by
      intro q hq hne
      have hle := hq0_min q hq
      by_contra hnot
      have heq : v q = v q0 := by omega
      have h1 := (hv_S1 q hq).2.2
      have h2 := (hv_S1 q0 hq0).2.2
      exact hne (by rw [h1, h2, heq])
    have ⟨_, hndvd_M⟩ := two_adic_prod_sub_one hq0 rfl hstrict
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos)
      (fun q hq => hv_dvd q (Finset.mem_of_mem_filter q hq))
      (fun q hq => hv_ndvd q (Finset.mem_of_mem_filter q hq))
    have hcard_S1 : 2 ≤ S1.card := by rw [hS1_eq]; exact hcard_ge2
    obtain ⟨q2, hq2, hq2_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S1.card) q0
    have hlt : v q0 < v q2 := hstrict q2 hq2 hq2_ne
    have hle_n : v q2 ≤ n := (hv_S1 q2 hq2).2.1
    have hdiv_N : 2 ^ (v q0 + 1) ∣ N - 1 := by
      rw [show N - 1 = 2 ^ n * p by omega]
      exact (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    exact hndvd_M (by change 2 ^ (v q0 + 1) ∣ M - 1; rw [hM_eq]; exact hdiv_N)
  -- Show S1 is nonempty
  have hS1_ne : S1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS2_eq : S2 = N.primeFactors := by rw [← hS_union, hemp, Finset.empty_union]
    have hQ_eq : Q = N := by rw [← hMQ, show M = 1 by simp [M, hemp], one_mul]
    obtain ⟨q0, hq0, hq0_min⟩ := S2.exists_min_image v hS2_ne
    have hstrict : ∀ q ∈ S2, q ≠ q0 → v q0 < v q := by
      intro q hq hne
      have hle := hq0_min q hq
      by_contra hnot
      have heq : v q = v q0 := by omega
      have h1 := (hv_S2 q hq).2.2
      have h2 := (hv_S2 q0 hq0).2.2
      exact hne (by rw [h1, h2, heq])
    have ⟨_, hndvd_Q⟩ := two_adic_prod_sub_one hq0 rfl hstrict
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos)
      (fun q hq => hv_dvd q (Finset.mem_of_mem_filter q hq))
      (fun q hq => hv_ndvd q (Finset.mem_of_mem_filter q hq))
    have hcard_S2 : 2 ≤ S2.card := by rw [hS2_eq]; exact hcard_ge2
    obtain ⟨q2, hq2, hq2_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S2.card) q0
    have hlt : v q0 < v q2 := hstrict q2 hq2 hq2_ne
    have hle_n : v q2 ≤ n := (hv_S2 q2 hq2).2.1
    have hdiv_N : 2 ^ (v q0 + 1) ∣ N - 1 := by
      rw [show N - 1 = 2 ^ n * p by omega]
      exact (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    exact hndvd_Q (by change 2 ^ (v q0 + 1) ∣ Q - 1; rw [hQ_eq]; exact hdiv_N)
  -- Extract minimum exponents e1 in S1 and a1 in S2
  obtain ⟨q1, hq1, hq1_min⟩ := S1.exists_min_image v hS1_ne
  obtain ⟨q1', hq1', hq1'_min⟩ := S2.exists_min_image v hS2_ne
  set e1 := v q1
  set a1 := v q1'
  have hM_2adic : 2 ^ e1 ∣ M - 1 ∧ ¬ 2 ^ (e1 + 1) ∣ M - 1 :=
    two_adic_prod_sub_one hq1 rfl (fun q hq hne => by
      have hle := hq1_min q hq
      by_contra hnot
      have heq : v q = e1 := by omega
      exact hne (by rw [(hv_S1 q hq).2.2, (hv_S1 q1 hq1).2.2, heq]))
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos)
      (fun q hq => hv_dvd q (Finset.mem_of_mem_filter q hq))
      (fun q hq => hv_ndvd q (Finset.mem_of_mem_filter q hq))
  have hQ_2adic : 2 ^ a1 ∣ Q - 1 ∧ ¬ 2 ^ (a1 + 1) ∣ Q - 1 :=
    two_adic_prod_sub_one hq1' rfl (fun q hq hne => by
      have hle := hq1'_min q hq
      by_contra hnot
      have heq : v q = a1 := by omega
      exact hne (by rw [(hv_S2 q hq).2.2, (hv_S2 q1' hq1').2.2, heq]))
      (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)).pos)
      (fun q hq => hv_dvd q (Finset.mem_of_mem_filter q hq))
      (fun q hq => hv_ndvd q (Finset.mem_of_mem_filter q hq))
  -- Show e1 + a1 < n, hence e1 = a1
  have hq1_le_M : q1 ≤ M := Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem id hq1)
  have hq1'_le_Q : q1' ≤ Q := Nat.le_of_dvd hQ_pos (Finset.dvd_prod_of_mem id hq1')
  have hn_gt_sum : e1 + a1 < n := by
    have h1 : 2 ^ e1 + 1 ≤ M := (hv_S1 q1 hq1).2.2 ▸ hq1_le_M
    have h2 : 2 ^ a1 * p + 1 ≤ Q := (hv_S2 q1' hq1').2.2 ▸ hq1'_le_Q
    have h3 : 2 ^ (e1 + a1) * p + 1 < M * Q := by
      have hmul : (2 ^ e1 + 1) * (2 ^ a1 * p + 1) ≤ M * Q := Nat.mul_le_mul h1 h2
      have hexp : (2 ^ e1 + 1) * (2 ^ a1 * p + 1) =
          2 ^ (e1 + a1) * p + 2 ^ e1 + 2 ^ a1 * p + 1 := by rw [pow_add]; ring
      have : 1 ≤ 2 ^ e1 := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hMQ] at h3
    have hpow : 2 ^ (e1 + a1) < 2 ^ n := by
      by_contra hle
      push Not at hle
      have : 2 ^ n * p ≤ 2 ^ (e1 + a1) * p := Nat.mul_le_mul_right p hle
      omega
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 hpow
  have he1_eq_a1 : e1 = a1 := by
    have hN_sub : N - 1 = (M - 1) * Q + (Q - 1) := by
      zify [hN_gt.le, hM_pos, hQ_pos]
      rw [← hMQ]; push_cast; ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv_N : 2 ^ (e1 + 1) ∣ N - 1 := by
        rw [show N - 1 = 2 ^ n * p by omega]
        exact (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
      have hdiv_Q : 2 ^ (e1 + 1) ∣ Q - 1 := (Nat.pow_dvd_pow 2 hlt).trans hQ_2adic.1
      have hdiv_MQ : 2 ^ (e1 + 1) ∣ (M - 1) * Q := by
        rw [hN_sub] at hdiv_N
        exact (Nat.dvd_add_left hdiv_Q).1 hdiv_N
      have hcop : Nat.Coprime (2 ^ (e1 + 1)) Q :=
        (Nat.prime_two.coprime_iff_not_dvd.2 (fun h2 => by
          rcases hQ_odd with ⟨t, ht⟩; omega)).pow_left _
      exact hM_2adic.2 (hcop.dvd_of_dvd_mul_right hdiv_MQ)
    · have hdiv_N : 2 ^ (a1 + 1) ∣ N - 1 := by
        rw [show N - 1 = 2 ^ n * p by omega]
        exact (Nat.pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
      have hdiv_M : 2 ^ (a1 + 1) ∣ M - 1 := (Nat.pow_dvd_pow 2 hgt).trans hM_2adic.1
      have hdiv_Q : 2 ^ (a1 + 1) ∣ Q - 1 := by
        rw [hN_sub] at hdiv_N
        exact (Nat.dvd_add_right (hdiv_M.mul_right Q)).1 hdiv_N
      exact hQ_2adic.2 hdiv_Q
  -- Show p ∣ M - 1 and write M - 1 = k * p
  have hQ_mod_p : Q ≡ 1 [MOD p] := by
    refine prod_modEq_one fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq)
    exact (Nat.modEq_iff_dvd' hqp.pos).2 (Finset.mem_filter.1 hq).2 |>.symm
  have hM_mod_p : M ≡ 1 [MOD p] := by
    have hN_mod : N ≡ 1 [MOD p] := by
      change 2 ^ n * p + 1 ≡ 1 [MOD p]
      have h0 : 2 ^ n * p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p (2 ^ n))
      have h1 := h0.add_right 1
      rwa [zero_add] at h1
    have h1 : M * Q ≡ M * 1 [MOD p] := hQ_mod_p.mul_left M
    rw [hMQ, mul_one] at h1
    exact h1.symm.trans hN_mod
  have hp_dvd_M1 : p ∣ M - 1 := (Nat.modEq_iff_dvd' hM_pos).1 hM_mod_p.symm
  obtain ⟨k, hk_eq⟩ := hp_dvd_M1
  have hM_gt1 : 1 < M := by
    have hq1_eq : q1 = 2 ^ e1 + 1 := (hv_S1 q1 hq1).2.2
    have : 1 ≤ 2 ^ e1 := Nat.one_le_pow _ _ (by decide)
    omega
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk_eq
    omega
  have h2_dvd_k : 2 ∣ k := by
    have h2_M1 : 2 ∣ M - 1 := by rcases hM_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
    rw [hk_eq] at h2_M1
    have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.2 (fun h2 => by
      rcases hodd with ⟨t, ht⟩; omega)
    exact hcop.dvd_of_dvd_mul_left h2_M1
  have h2p_lt_M : 2 * p < M := by
    have hk_ge2 : 2 ≤ k := Nat.le_of_dvd hk_pos h2_dvd_k
    have : 2 * p ≤ p * k := by nlinarith
    omega
  -- Show S1 has at least 2 elements
  have hS1_card_ge2 : 2 ≤ S1.card := by
    by_contra hlt
    have hcard1 : S1.card = 1 := by
      have := Finset.card_pos.2 hS1_ne; omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 hcard1
    have hqmem : q ∈ S1 := by rw [hq]; simp
    have hMq : M = q := by dsimp [M]; rw [hq, Finset.prod_singleton]
    have hqeq := (hv_S1 q hqmem).2.2
    have hp_pow : p ∣ 2 ^ v q := by
      have : M - 1 = 2 ^ v q := by omega
      rw [← this]; exact ⟨k, hk_eq⟩
    have hp2 := (Nat.Prime.dvd_of_dvd_pow hp hp_pow)
    have := (Nat.prime_two.eq_one_or_self_of_dvd p hp2).resolve_left hp.ne_one
    rcases hodd with ⟨t, ht⟩; omega
  -- Take maximum exponent er in S1 and prove M ∣ 2 ^ (2 * er) - 1 and 3 * 2 ^ er < M
  obtain ⟨qr, hqr, hqr_max⟩ := S1.exists_max_image v hS1_ne
  set er := v qr
  have hqr_pow : ∃ mr : ℕ, er = 2 ^ mr :=
    exists_pow_two_of_prime_two_pow_add_one (hv_S1 qr hqr).1
      ((hv_S1 qr hqr).2.2 ▸ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter qr hqr))
  obtain ⟨mr, hmr⟩ := hqr_pow
  have hM_dvd_pow : M ∣ 2 ^ (2 * er) - 1 := by
    have h2er : 2 * er = 2 ^ (mr + 1) := by rw [hmr, pow_succ']
    rw [h2er]
    have hcop_pair : (S1 : Set ℕ).Pairwise (fun x y => Nat.Coprime x y) := by
      intro x hx y hy hne
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter x hx))
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter y hy))).2 hne
    refine nat_prod_dvd_of_coprime hcop_pair fun q hq => ?_
    obtain ⟨mq, hmq⟩ := exists_pow_two_of_prime_two_pow_add_one (hv_S1 q hq).1
      ((hv_S1 q hq).2.2 ▸ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q hq))
    have hle_m : mq ≤ mr := by
      have hle_v : v q ≤ er := hqr_max q hq
      rw [hmq, hmr] at hle_v
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hle_v
    rw [(hv_S1 q hq).2.2, hmq]
    exact fermat_dvd_two_pow_sub_one hle_m
  have h3_mul_lt_M : 3 * 2 ^ er < M := by
    obtain ⟨q', hq', hq'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < S1.card) qr
    have hq'_ge3 : 3 ≤ q' := by
      have hq'p := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q' hq')
      have hq'o := hq_odd q' (Finset.mem_of_mem_filter q' hq')
      have := hq'p.two_le
      rcases hq'o with ⟨t, ht⟩; omega
    have hmul_dvd : q' * qr ∣ M := by
      have hsub : ({q', qr} : Finset ℕ) ⊆ S1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hprod := Finset.prod_dvd_prod_of_subset _ _ id hsub
      simpa [Finset.prod_pair hq'_ne] using hprod
    have hle_M : q' * qr ≤ M := Nat.le_of_dvd hM_pos hmul_dvd
    have hqreq := (hv_S1 qr hqr).2.2
    nlinarith
  -- Key congruence: k ≡ 2 ^ n [MOD M], hence k ≡ 2 ^ t [MOD M] for t = n % (2 * er)
  have hk_mod_n : k ≡ 2 ^ n [MOD M] := by
    have hp_cop_M : Nat.Coprime p M := by
      have : M = p * k + 1 := by omega
      rw [this]
      exact (Nat.coprime_mul_left_add_right p 1 k).2 (Nat.coprime_one_right p)
    have h1 : p * k + 1 ≡ 2 ^ n * p + 1 [MOD M] := by
      have hM_dvd_N : M ∣ N := ⟨Q, hMQ.symm⟩
      have hM1 : p * k + 1 = M := by omega
      rw [hM1]
      exact (Nat.modEq_zero_iff_dvd.2 dvd_rfl).trans (Nat.modEq_zero_iff_dvd.2 hM_dvd_N).symm
    have h2 : p * k ≡ p * 2 ^ n [MOD M] := by
      rw [mul_comm p (2 ^ n)]
      exact Nat.ModEq.add_right_cancel' 1 h1
    exact Nat.ModEq.cancel_left_of_coprime hp_cop_M.symm h2
  have hpow_period : 2 ^ (2 * er) ≡ 1 [MOD M] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).2 hM_dvd_pow |>.symm
  have her_pos : 0 < 2 * er := by have := (hv_S1 qr hqr).1; omega
  set t := n % (2 * er)
  have ht_lt : t < 2 * er := Nat.mod_lt n her_pos
  have h2n_mod_t : 2 ^ n ≡ 2 ^ t [MOD M] := by
    have hdiv_mod : 2 * er * (n / (2 * er)) + t = n := Nat.div_add_mod n (2 * er)
    rw [← hdiv_mod, pow_add, pow_mul]
    simpa using (hpow_period.pow (n / (2 * er))).mul_right (2 ^ t)
  have hk_mod_t : k ≡ 2 ^ t [MOD M] := hk_mod_n.trans h2n_mod_t
  -- Case split on 2 ^ t < M vs M ≤ 2 ^ t
  by_cases hcase : 2 ^ t < M
  · -- Case 1: k = 2 ^ t, so t = e1 = a1, so M = q1' ∣ Q, contradicting Coprime M Q
    have hk_lt_M : k < M := by
      have : p * k < M := by omega
      have := hp.two_le
      nlinarith
    have hk_eq_pow : k = 2 ^ t := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hk_lt_M, Nat.mod_eq_of_lt hcase] at hk_mod_t
      exact hk_mod_t
    have ht_eq_e1 : t = e1 := by
      have h1 : 2 ^ e1 ∣ 2 ^ t * p := by
        rw [← hk_eq_pow, mul_comm, ← hk_eq]; exact hM_2adic.1
      have h2 : ¬ 2 ^ (e1 + 1) ∣ 2 ^ t * p := by
        rw [← hk_eq_pow, mul_comm, ← hk_eq]; exact hM_2adic.2
      have hcop_2p : ∀ j : ℕ, Nat.Coprime (2 ^ j) p := fun j =>
        (Nat.prime_two.coprime_iff_not_dvd.2 (fun h2 => by
          rcases hodd with ⟨m, hm⟩; omega)).pow_left j
      have hle1 : e1 ≤ t :=
        (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).1
          ((hcop_2p e1).dvd_of_dvd_mul_right h1)
      have hlt2 : t < e1 + 1 := by
        by_contra hge
        push Not at hge
        exact h2 ((Nat.pow_dvd_pow 2 hge).trans (dvd_mul_right _ _))
      omega
    have hM_eq_q1' : M = q1' := by
      have hq1'eq : q1' = 2 ^ a1 * p + 1 := (hv_S2 q1' hq1').2.2
      rw [hk_eq_pow, ht_eq_e1, he1_eq_a1, mul_comm] at hk_eq
      omega
    have hM_dvd_Q : M ∣ Q := hM_eq_q1' ▸ Finset.dvd_prod_of_mem id hq1'
    have hM_dvd_1 : M ∣ 1 := by
      have := Nat.dvd_gcd dvd_rfl hM_dvd_Q
      rwa [hcop_MQ.gcd_eq_one] at this
    have := Nat.le_of_dvd (by decide) hM_dvd_1
    omega
  · -- Case 2: M ≤ 2 ^ t, let u = 2 * er - t, then M ∣ p + 2 ^ u with 0 < p + 2 ^ u < M
    push Not at hcase
    set u := 2 * er - t
    have htu : t + u = 2 * er := by omega
    have h9u_lt_M : 9 * 2 ^ u < M := by
      have h1 : 3 * 2 ^ er < 2 ^ t := lt_of_lt_of_le h3_mul_lt_M hcase
      have h2 : 3 * 2 ^ er * 2 ^ u < 2 ^ t * 2 ^ u :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      rw [← pow_add, htu, two_mul, pow_add] at h2
      have h3 : 3 * 2 ^ u < 2 ^ er := by
        have hpos_er : 0 < 2 ^ er := by positivity
        nlinarith
      nlinarith
    have hpu_lt_M : p + 2 ^ u < M := by omega
    have hpu_pos : 0 < p + 2 ^ u := by positivity
    have hM_dvd_pu : M ∣ p + 2 ^ u := by
      have h1 : k * 2 ^ u ≡ 2 ^ t * 2 ^ u [MOD M] := hk_mod_t.mul_right (2 ^ u)
      rw [← pow_add, htu] at h1
      have h2 : k * 2 ^ u ≡ 1 [MOD M] := h1.trans hpow_period
      have h3 : p * k * 2 ^ u ≡ p [MOD M] := by
        simpa [mul_assoc] using h2.mul_left p
      have h4 : (p * k + 1) * 2 ^ u ≡ p + 2 ^ u [MOD M] := by
        rw [add_mul, one_mul]
        exact h3.add_right (2 ^ u)
      have hM_eq : p * k + 1 = M := by omega
      rw [hM_eq] at h4
      exact Nat.modEq_zero_iff_dvd.1
        (h4.symm.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right M _)))
    have := Nat.le_of_dvd hpu_pos hM_dvd_pu
    omega

end

end MetaMathlibExt
