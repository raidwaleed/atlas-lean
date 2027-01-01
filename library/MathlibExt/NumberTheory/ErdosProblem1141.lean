/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1141.lean` (google-deepmind/formal-conjectures, commit
19626ad1ec9541c5cc269028d78332a370fef553):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import MathlibExt.NumberTheory.DirichletCharacter.Jacobi
import MathlibExt.NumberTheory.DivisorCountRpow
import MathlibExt.NumberTheory.FareyNumeratorFormula
import Mathlib.Data.Nat.Totient
import MathlibExt.NumberTheory.LSeries.LeastSplitPrime

/-!
# Erdős Problem 1141

`infinitelyManyGood_refuted`: only finitely many `n` have `n - k ^ 2` prime for every `k` prime
to `n` with `k ^ 2 < n`. For every large `n` such a `k` with `n - k ^ 2` not prime is found
(`eventually_not_erdos1141Prop`), in three steps.

1. A small prime modulo which `n` is a square (`eventually_exists_prime_isSquare`): the Jacobi
   symbol `(n/·)` is a quadratic Dirichlet character modulo `4n` (`jacobiChar`), so by
   `DirichletCharacter.eventually_exists_prime_le_rpow_apply_eq_one` it takes the value `1` at a
   prime `p ≤ (4n) ^ (7/16)`; then `p ∤ 4n`, so `p` is odd, and `n` is a nonzero square modulo
   `p` (`jacobiChar_odd_prime`, `legendreSym.eq_one_iff`).
2. A term prime to `n` (`exists_lt_coprime_add_mul`): if `p` is prime to `n`, then among
   `J > 2 τ(n) ^ 2` terms `r + p j` one is prime to `n`, where `τ(n)` is the number of divisors
   of `n`. Multiplication by an inverse of `p` modulo `n` makes the terms congruent modulo `n` to
   consecutive integers, and `card_coprime_Ioc_mul_lower` with `n ≤ φ(n) τ(n)` counts those
   prime to `n`.
3. Choose `0 ≤ x < p` with `n ≡ x ^ 2 (mod p)` and let `J = ⌊⌊√n⌋ / (2p)⌋`, which exceeds
   `2 τ(n) ^ 2` for large `n` because `p ≤ (4n) ^ (7/16)` and `τ(n) ≤ C n ^ (1/64)`
   (`eventually_progression_sizes`). Step 2 gives `k = x + p j` prime to `n` with
   `2k < ⌊√n⌋`. Then `p ∣ n - k ^ 2` and `p ≤ (4n) ^ (7/16) < n / 2 < n - k ^ 2`, so
   `n - k ^ 2` is not prime.
-/

@[expose] public section

open Nat

set_option maxRecDepth 100000

namespace MathlibExt.NumberTheory.ErdosProblem1141Wanted

/-! Source record `FC-ErdosProblem1141`, ported from FormalConjectures
`ErdosProblems/1141.lean` (`theorem erdos_1141` and its two `assuming`
inputs) and checked against erdosproblems.com/1141. `DirichletCharacter`,
`MulChar.IsQuadratic`, and `Nat.Prime` decidability are Mathlib's. The
historical positive infinitude claim is preserved as `infinitelyManyGood`;
the assumed inputs (Pollack [Po17] Theorem 1.3 and a weakened
Mertens third theorem) and the conditional deduction (formalised in
[Or26]) are unregistered companions. -/

/-- Pollack's upper bound exponent for the first prime nonresidues. -/
noncomputable def residuePrimeUpperBound (m : ℕ) (ε : ℝ) : ℝ := (m : ℝ) ^ ((1 / 4 : ℝ) + ε)

/-- The primes `ℓ ≤ m^{1/4+ε}` with `χ(ℓ) = 1`. -/
noncomputable def residuePrimesUpTo (m : ℕ) (χ : DirichletCharacter ℂ m) (ε : ℝ) :
    Finset ℕ := by
  classical
  exact (Finset.range (⌈residuePrimeUpperBound m ε⌉₊ + 1)).filter fun ℓ =>
    ℓ.Prime ∧ (ℓ : ℝ) ≤ residuePrimeUpperBound m ε ∧ χ (ℓ : ZMod m) = 1

/-- Pollack [Po17] Theorem 1.3, as assumed by the linked deduction. -/
@[nolint defsWithUnderscore]
def pollack_1_3 : Prop :=
  ∀ (ε A : ℝ), 0 < ε → 0 < A →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → ∀ χ : DirichletCharacter ℂ m, MulChar.IsQuadratic χ →
      Real.log m ^ A ≤ ((residuePrimesUpTo m χ ε).card : ℝ)

/-- Mertens' third theorem in the weakened assumed form. -/
@[nolint defsWithUnderscore]
def mertens_third : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    1 / (3 * Real.log n) ≤
      ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- `n` has `n - k^2` prime for all `k` coprime to `n` with `k^2 < n`. -/
def Erdos1141Prop (n : ℕ) : Prop :=
  ∀ k, k ^ 2 < n → Coprime n k → (n - k ^ 2).Prime

instance (n : ℕ) : Decidable (Erdos1141Prop n) :=
  decidable_of_iff (∀ k ≤ Nat.sqrt (n - 1), Coprime n k → (n - k ^ 2).Prime) <| by
    cases n with
    | zero =>
      exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero _), fun _ k hk hc =>
        absurd hk (by rw [(Nat.coprime_zero_left k).mp hc]; decide)⟩
    | succ n' =>
      have h : ∀ k, k ≤ Nat.sqrt (n' + 1 - 1) ↔ k ^ 2 < n' + 1 := fun k => by
        rw [Nat.add_sub_cancel, Nat.le_sqrt, pow_two, Nat.lt_add_one_iff]
      exact forall_congr' fun k => imp_congr (h k) Iff.rfl

/--
Erdős Problem 1141 asks whether there are infinitely many $n$ such that $n-k^2$ is prime for all $k$
with $(n,k)=1$ and $k^2<n$. It is posed in Erdős Problems, Problem 1141 (erdosproblems.com/1141),
which reports (as of 28 November 2026) that “[a]n internal OpenAI model … has resolved this, proving
that for any integer $a\geq 1$ there are only finitely many $n$ such that $n-ak^2$ is prime for all
$k$ with $(k,n)=1$ and $ak^2<n$” (B. Alexeev, M. Putterman, M. Sawhney, M. Sellke, and G. Valiant,
arXiv:2604.06609, unrefereed).
-/
def infinitelyManyGood : Prop :=
  Infinite { n | Erdos1141Prop n }

/-- The conditional finiteness deduction (companion). -/
def conditionalFiniteness : Prop :=
  (pollack_1_3 ∧ mertens_third) → ¬ Infinite { n | Erdos1141Prop n }

/- For all large `n` some prime `p ∤ n` with `p ≤ (4n) ^ (7/16)` has `n` as a square modulo
`p`: apply `DirichletCharacter.eventually_exists_prime_le_rpow_apply_eq_one` to the Jacobi
character `(n/·)` modulo `4n`. -/
private theorem eventually_exists_prime_isSquare : ∀ᶠ n : ℕ in Filter.atTop, ∃ p : ℕ, p.Prime ∧
    ¬ p ∣ n ∧ (p : ℝ) ≤ (4 * n : ℝ) ^ (7 / 16 : ℝ) ∧ IsSquare (n : ZMod p) := by
  have h4 : Filter.Tendsto (fun n : ℕ ↦ 4 * (n : ℤ).natAbs) Filter.atTop Filter.atTop := by
    simp only [Int.natAbs_natCast]
    exact Filter.tendsto_id.const_mul_atTop' (by norm_num)
  filter_upwards [h4.eventually DirichletCharacter.eventually_exists_prime_le_rpow_apply_eq_one,
    Filter.eventually_ge_atTop 1] with n hn hn1
  have : NeZero (4 * (n : ℤ).natAbs) := ⟨by simp; omega⟩
  obtain ⟨p, hp, hpX, hχp⟩ := hn ((jacobiChar (n : ℤ)).ringHomComp (Int.castRingHom ℂ))
    ((jacobiChar_isQuadratic _).comp _).sq_eq_one
  have hj : jacobiChar (n : ℤ) p = 1 := by
    simpa [MulChar.ringHomComp_apply] using hχp
  have hunit : IsUnit (p : ZMod (4 * (n : ℤ).natAbs)) := by
    by_contra h
    rw [MulChar.map_nonunit _ h] at hj
    exact zero_ne_one hj
  rw [ZMod.isUnit_iff_coprime, Int.natAbs_natCast] at hunit
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 4 n) hunit) (by norm_num)
  have hpn : ¬ p ∣ n := fun h ↦ hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left n 4) hunit) h)
  have := Fact.mk hp
  rw [jacobiChar_odd_prime _ hp2] at hj
  have hns : ((n : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact hpn
  refine ⟨p, hp, hpn, ?_, by simpa using (legendreSym.eq_one_iff p hns).mp hj⟩
  simpa using hpX

section CoprimeTerm

open Finset ArithmeticFunction

/- `n ≤ φ(n) τ(n)`: sum `φ(d) ≤ φ(n)` over all divisors `d` of positive `n`. -/
private theorem le_totient_mul_card_divisors (n : ℕ) : n ≤ n.totient * n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := Finset.sum_le_sum fun d hd ↦
      Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * n.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/- For `n > 0`, an interval `(c, c + J]` holds at least `J φ(n) / n - 2 τ(n)` integers
prime to `n`. -/
private theorem le_card_filter_coprime_Ioc {n : ℕ} (hn : 0 < n) (c J : ℕ) :
    (J : ℚ) * n.totient / n - 2 * n.divisors.card ≤
      (((Ioc c (c + J)).filter n.Coprime).card : ℚ) := by
  have hcount (N : ℕ) :=
    MathlibExt.NumberTheory.FareyNumeratorWanted.card_coprime_Ioc_mul_lower n N 0 hn (by simp)
  have herr (N : ℕ) :
      |∑ d ∈ n.divisors, (moebius d : ℚ) * (((N % d : ℕ) : ℚ) / d)| ≤ n.divisors.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun d hd ↦ ?_
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd0
    rw [abs_mul]
    have hμ : |(moebius d : ℚ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hfr : |((N % d : ℕ) : ℚ) / d| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), div_le_one₀ hdq]
      exact_mod_cast (Nat.mod_lt N hd0).le
    calc |(moebius d : ℚ)| * |((N % d : ℕ) : ℚ) / d| ≤ 1 * 1 :=
          mul_le_mul hμ hfr (abs_nonneg _) zero_le_one
      _ = ((1 : ℕ) : ℚ) := by norm_num
  have hsplit : ((Ioc 0 (c + J)).filter n.Coprime).card =
      ((Ioc 0 c).filter n.Coprime).card + ((Ioc c (c + J)).filter n.Coprime).card := by
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le c) (Nat.le_add_right c J), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl))]
  have h1 := hcount (c + J)
  have h2 := hcount c
  simp only [zero_mul, Nat.cast_zero, sub_zero] at h1 h2
  rw [hsplit, Nat.cast_add] at h1
  have e1 := abs_le.mp (herr (c + J))
  have e2 := abs_le.mp (herr c)
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hJ : (J : ℚ) * n.totient / n = ((c + J : ℕ) : ℚ) * n.totient / n - c * n.totient / n := by
    push_cast
    ring
  rw [hJ]
  linarith [e1.1, e1.2, e2.1, e2.2]

/- A term prime to `n` among few terms of a progression: Let `n > 0`, let `p` be prime to
`n`, and let `J > 2 τ(n) ^ 2`, where `τ(n)` is the number of divisors of `n`. Then for every
`r` some `j < J` makes `r + p j` prime to `n`. -/
private theorem exists_lt_coprime_add_mul {n p : ℕ} (hn : 0 < n) (hp : p.Coprime n) (r : ℕ)
    {J : ℕ} (hJ : 2 * n.divisors.card ^ 2 < J) : ∃ j < J, (r + p * j).Coprime n := by
  have : NeZero n := ⟨hn.ne'⟩
  -- an inverse `p'` of `p` modulo `n`
  obtain ⟨p', hpp'⟩ : ∃ p' : ℕ, (p : ZMod n) * p' = 1 :=
    ⟨ZMod.val (((ZMod.unitOfCoprime p hp)⁻¹ : (ZMod n)ˣ) : ZMod n), by
      rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime p hp, Units.mul_inv]⟩
  set c := r * p' + n - 1 with hc
  -- an integer prime to `n` in `(c, c + J]`
  have hτ : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
  have hcard : 0 < ((Ioc c (c + J)).filter n.Coprime).card := by
    have h1 := le_card_filter_coprime_Ioc hn c J
    have h2 := le_totient_mul_card_divisors n
    have hτq : (0 : ℚ) < n.divisors.card := by exact_mod_cast hτ
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have h3 : (J : ℚ) / n.divisors.card ≤ (J : ℚ) * n.totient / n := by
      rw [div_le_div_iff₀ hτq hnq]
      have : (n : ℚ) ≤ n.totient * n.divisors.card := by exact_mod_cast h2
      nlinarith [(Nat.cast_nonneg J : (0 : ℚ) ≤ J)]
    have h4 : (2 : ℚ) * n.divisors.card < J / n.divisors.card := by
      rw [lt_div_iff₀ hτq]
      have : (2 * n.divisors.card ^ 2 : ℚ) < J := by exact_mod_cast hJ
      nlinarith
    have : (0 : ℚ) < ((Ioc c (c + J)).filter n.Coprime).card := by linarith
    exact_mod_cast this
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard
  rw [mem_filter, mem_Ioc] at ht
  obtain ⟨⟨htc, htJ⟩, htn⟩ := ht
  refine ⟨t - (c + 1), by omega, ?_⟩
  -- `(r + p j) p' ≡ t` modulo `n`
  rw [← ZMod.isUnit_iff_coprime]
  have hunit : IsUnit (t : ZMod n) := (ZMod.isUnit_iff_coprime t n).mpr htn.symm
  set j := t - (c + 1) with hj_def
  have hj : t = r * p' + n + j := by omega
  have heq : ((r + p * j : ℕ) : ZMod n) * (p' : ZMod n) = (t : ZMod n) := by
    calc ((r + p * j : ℕ) : ZMod n) * (p' : ZMod n) = r * p' + ((p : ZMod n) * p') * j := by
          push_cast
          ring
      _ = r * p' + j := by rw [hpp', one_mul]
      _ = ((r * p' + n + j : ℕ) : ZMod n) := by
          push_cast
          rw [ZMod.natCast_self]
          ring
      _ = t := by rw [← hj]
  rw [← heq] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end CoprimeTerm

/- The sizes for the progression, with `u = n ^ (1/64)`: `√n / (4n) ^ (7/16)` is about
`u ^ 4`, while `τ(n) ^ 2 ≤ C ^ 2 u ^ 2`. -/
private theorem eventually_progression_sizes {C : ℝ} (hC : 0 < C) : ∀ᶠ n : ℕ in Filter.atTop,
    2 * (C * (n : ℝ) ^ (1 / 64 : ℝ)) ^ 2 + 2 <
      (Real.sqrt n - 1) / (2 * (4 * n : ℝ) ^ (7 / 16 : ℝ)) ∧
    (4 * n : ℝ) ^ (7 / 16 : ℝ) < n / 2 := by
  have hu : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 64 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hu.eventually_gt_atTop (8 * C ^ 2 + 9), hu.eventually_gt_atTop 4] with n h1 h2
  set u := (n : ℝ) ^ (1 / 64 : ℝ) with hu_def
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hu1 : 1 ≤ u := by linarith
  have hpow (k : ℕ) : (n : ℝ) ^ ((k : ℝ) / 64) = u ^ k := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    ring_nf
  have hn : (n : ℝ) = u ^ 64 := by
    rw [← hpow 64]
    norm_num
  have hsqrt : Real.sqrt n = u ^ 32 := by
    rw [hn, show u ^ 64 = (u ^ 32) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h4 : (4 * n : ℝ) ^ (7 / 16 : ℝ) ≤ 2 * u ^ 28 := by
    rw [Real.mul_rpow (by norm_num) hn0, show (7 / 16 : ℝ) = (28 : ℕ) / 64 by norm_num, hpow]
    gcongr
    calc (4 : ℝ) ^ ((28 : ℕ) / 64 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
  have hA : 0 < (4 * n : ℝ) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hu2 : 8 * C ^ 2 + 9 < u ^ 2 := by nlinarith
  have hu28 : u ^ 28 ≤ u ^ 30 := pow_le_pow_right₀ hu1 (by norm_num)
  have hu30 : 1 ≤ u ^ 30 := one_le_pow₀ hu1
  have hu36 : u ≤ u ^ 36 := by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 36 by norm_num)
  constructor
  · rw [hsqrt]
    have hnum : 0 ≤ u ^ 32 - 1 := by nlinarith [one_le_pow₀ (n := 32) hu1]
    calc 2 * (C * u) ^ 2 + 2 < (u ^ 32 - 1) / (4 * u ^ 28) := by
          rw [lt_div_iff₀ (by positivity)]
          have e : u ^ 32 = u ^ 2 * u ^ 30 := by ring
          rw [e]
          nlinarith
      _ ≤ (u ^ 32 - 1) / (2 * (4 * n : ℝ) ^ (7 / 16 : ℝ)) :=
          div_le_div_of_nonneg_left hnum (by positivity) (by linarith)
  · have e : u ^ 64 = u ^ 36 * u ^ 28 := by ring
    have : 0 < u ^ 28 := by positivity
    calc (4 * n : ℝ) ^ (7 / 16 : ℝ) ≤ 2 * u ^ 28 := h4
      _ < u ^ 64 / 2 := by nlinarith
      _ = n / 2 := by rw [hn]

/- For all large `n` some `k` prime to `n` with `k ^ 2 < n` makes `n - k ^ 2` composite: take
a prime `p ∤ n` with `p ≤ (4n) ^ (7/16)` modulo which `n = x ^ 2`, and a `k ≡ x` modulo `p`,
prime to `n`, with `2 k < √n`; then `p ∣ n - k ^ 2` and `p < n / 2 < n - k ^ 2`. -/
private theorem eventually_not_erdos1141Prop : ∀ᶠ n : ℕ in Filter.atTop, ¬ Erdos1141Prop n := by
  obtain ⟨C, hC, hdiv⟩ :=
    MetaMathlibExt.exists_card_divisors_le_mul_rpow (by norm_num : (0 : ℝ) < 1 / 64)
  filter_upwards [eventually_exists_prime_isSquare, eventually_progression_sizes hC,
    Filter.eventually_ge_atTop 1] with n hsq hbk hn1 hgood
  obtain ⟨p, hp, hpn, hpX, x, hx⟩ := hsq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  set s := Nat.sqrt n with hs
  set J := s / (2 * p) with hJ_def
  have hA : 0 < (4 * n : ℝ) ^ (7 / 16 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  -- `J` exceeds `2 τ(n) ^ 2`
  have hJ : 2 * n.divisors.card ^ 2 < J := by
    have hτ : (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / 64 : ℝ) := hdiv n
    have hs1 : Real.sqrt n - 1 ≤ s := by
      have h : (n : ℝ) < ((s : ℝ) + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt n
        rw [← hs] at this
        exact_mod_cast (by nlinarith : n < (s + 1) ^ 2)
      have := (Real.sqrt_lt' (by positivity)).mpr h
      linarith
    have hJs : (s : ℝ) / (2 * p) < J + 1 := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := s) (show 0 < 2 * p by have := hp.pos; omega)
      rw [← hJ_def] at this
      exact_mod_cast (by nlinarith : s < (J + 1) * (2 * p))
    have hchain : (Real.sqrt n - 1) / (2 * (4 * n : ℝ) ^ (7 / 16 : ℝ)) ≤ (s : ℝ) / (2 * p) :=
      calc (Real.sqrt n - 1) / (2 * (4 * n : ℝ) ^ (7 / 16 : ℝ))
          ≤ (s : ℝ) / (2 * (4 * n : ℝ) ^ (7 / 16 : ℝ)) := by gcongr
        _ ≤ (s : ℝ) / (2 * p) := by gcongr
    have hτ2 : (2 * n.divisors.card ^ 2 : ℝ) ≤ 2 * (C * (n : ℝ) ^ (1 / 64 : ℝ)) ^ 2 := by
      gcongr
    have : (2 * n.divisors.card ^ 2 : ℝ) < J := by linarith [hbk.1]
    exact_mod_cast this
  have hpc : p.Coprime n := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpn
  obtain ⟨j, hj, hcop⟩ := exists_lt_coprime_add_mul (by omega) hpc x.val hJ
  set k := x.val + p * j with hk_def
  have hxv : x.val < p := ZMod.val_lt x
  -- `2 k < √n`
  have hk : 2 * k < s := by
    have h1 : k < p * J := by
      calc k = x.val + p * j := rfl
        _ < p + p * j := by omega
        _ = p * (j + 1) := by ring
        _ ≤ p * J := Nat.mul_le_mul_left p hj
    have h2 : 2 * (p * J) ≤ s := by
      calc 2 * (p * J) = (2 * p) * (s / (2 * p)) := by rw [hJ_def]; ring
        _ ≤ s := Nat.mul_div_le s (2 * p)
    omega
  have hk4 : 4 * k ^ 2 < n := by
    have h1 : (2 * k) ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hk (by norm_num)
    have h2 : s ^ 2 ≤ n := by
      rw [sq, hs]
      exact Nat.sqrt_le n
    nlinarith
  have hk2 : k ^ 2 < n := by nlinarith
  have hprime := hgood k hk2 hcop.symm
  -- `p ∣ n - k ^ 2`
  have hk_mod : (k : ZMod p) = x := by simp [hk_def]
  have hdvd : p ∣ n - k ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk2.le, Nat.cast_pow, hk_mod, hx]
    ring
  -- `p < n - k ^ 2`
  have hlt : p < n - k ^ 2 := by
    have h1 : (p : ℝ) < n / 2 := lt_of_le_of_lt hpX hbk.2
    have h2 : (n : ℝ) / 2 < ((n - k ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk2.le]
      push_cast
      have : (4 * k ^ 2 : ℝ) < n := by exact_mod_cast hk4
      linarith
    exact_mod_cast h1.trans h2
  exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd)

-- Formal proof linked from formal-conjectures `erdos_1141`, at a fixed commit:
-- https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/1141.lean#L111-L114
/--
**Negation of Erdős Problem 1141, as a statement.** This is the negation of `infinitelyManyGood`:
only finitely many $n$ are such that $n-k^2$ is prime for every natural number $k$, $k = 0$
included, with $k^2<n$ and $(n,k)=1$.

As of 7 December 2026, the question that this negation answers is posed in Erdős Problems, Problem
1141 (erdosproblems.com/1141), which reports (as of 28 November 2026) that “[a]n internal OpenAI
model … has resolved this, proving that for any integer $a\geq 1$ there are only finitely many $n$
such that $n-ak^2$ is prime for all $k$ with $(k,n)=1$ and $ak^2<n$” (B. Alexeev, M. Putterman, M.
Sawhney, M. Sellke, and G. Valiant, arXiv:2604.06609v1, unrefereed). This Lean statement is the
case $a = 1$ of their result; erdosproblems.com records the argument as found by an internal
OpenAI model. This file makes no claim to be first.

Source: Alexeev, Putterman, Sawhney, Sellke, Valiant, arXiv:2604.06609v1 (2026, unrefereed), Section
6, Theorem 6.1 (via Pollack, Theorem 6.3 = [Po17, Thm 1.3]), https://arxiv.org/abs/2604.06609v1; T.
F. Bloom, Erdős Problem #1141 (last edited 9 Apr 2026), https://www.erdosproblems.com/1141.
-/
public theorem infinitelyManyGood_refuted : ¬ infinitelyManyGood := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventually_not_erdos1141Prop
  have hfin : {n | Erdos1141Prop n}.Finite :=
    (Set.finite_Iio N).subset fun n hn ↦ by
      by_contra h
      exact hN n (not_lt.mp h) hn
  exact fun h ↦ (Set.infinite_coe_iff.mp h) hfin

end MathlibExt.NumberTheory.ErdosProblem1141Wanted
