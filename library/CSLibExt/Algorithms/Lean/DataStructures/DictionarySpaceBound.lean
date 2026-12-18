/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DictionarySpace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Information-theoretic space bound of a dictionary

Proves `infoBound_le` and `isBigO_infoBound_sub_of_card_eq_rpow`:
* any `s`-bit dictionary storing `n`-element subsets of a finite universe `U` and answering
  membership queries satisfies `infoBound U n ≤ s`;
* for `c > 1` and `|U_n| = n^c`, `infoBound (U n) n = (c - 1) * n * log₂ n + O(n)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DictionarySpace

open Filter

/-- **Information-theoretic lower bound for dictionaries.** Let $U$ be a finite universe and
$n, s \in \mathbb{N}$. Consider a dictionary with a memory of $s$ bits: it stores each subset
$S \subseteq U$ with $|S| = n$ as the memory content $\mathrm{store}(S) \in \{0, 1\}^s$ and
answers membership queries from the memory alone, $\mathrm{query}(\mathrm{store}(S), x)$ being
true exactly when $x \in S$, for every such $S$ and every $x \in U$. Then it uses at least
$\mathcal{B}(U, n)$ bits: $\mathcal{B}(U, n) \le s$, where
$\mathcal{B}(U, n) = \lceil \log_2 \binom{|U|}{n} \rceil$ for $n \le |U|$ and
$\mathcal{B}(U, n) = 0$ for $n > |U|$. The memory has $s$ bits whichever set is stored, so $s$ is
also the dictionary's space in the worst case. The sources state the bound as at least
$\log_2 \binom{|U|}{n}$ bits, without rounding up.

Sources:
- Erik D. Demaine, Friedhelm Meyer auf der Heide, Rasmus Pagh, Mihai Pătraşcu,
  *De Dictionariis Dynamicis Pauco Spatio Utentibus*, LATIN (2006), arXiv:cs/0512081v1 (the
  version read), §1 (p. 2), for every dictionary that answers membership queries.
- Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
  *Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6)
  (2023), arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30), for every
  encoding of the stored set. -/
public theorem infoBound_le {U : Type*} [Fintype U] {n s : ℕ}
    (store : Finset U → Fin s → Bool) (query : (Fin s → Bool) → U → Bool)
    (hquery : ∀ S : Finset U, S.card = n → ∀ x : U, query (store S) x = true ↔ x ∈ S) :
    infoBound U n ≤ s := by
  classical
  unfold infoBound
  rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
  have hinj : Set.InjOn store (Finset.powersetCard n (Finset.univ : Finset U)) := by
    intro S hS T hT hEq
    have hSc : S.card = n := (Finset.mem_powersetCard.mp hS).2
    have hTc : T.card = n := (Finset.mem_powersetCard.mp hT).2
    ext x
    rw [← hquery S hSc x, hEq, hquery T hTc x]
  have hcard : (Finset.powersetCard n (Finset.univ : Finset U)).card ≤
      (Finset.univ : Finset (Fin s → Bool)).card :=
    Finset.card_le_card_of_injOn store (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [Finset.card_powersetCard, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard

/-- Elementary lower bound `(u / n) ^ n ≤ u.choose n` for `1 ≤ n ≤ u`. -/
private lemma div_pow_le_choose {u n : ℕ} (hn : 1 ≤ n) (hnu : n ≤ u) :
    ((u : ℝ) / (n : ℝ)) ^ n ≤ (u.choose n : ℝ) := by
  have hnat : n.factorial * u ^ n ≤ n ^ n * u.descFactorial n := by
    have hfac : n.factorial = ∏ i ∈ Finset.range n, (n - i) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    have hdesc : u.descFactorial n = ∏ i ∈ Finset.range n, (u - i) :=
      Nat.descFactorial_eq_prod_range u n
    have hu_pow : u ^ n = ∏ _i ∈ Finset.range n, u := by
      rw [Finset.prod_const, Finset.card_range]
    have hn_pow : n ^ n = ∏ _i ∈ Finset.range n, n := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hfac, hdesc, hu_pow, hn_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hiu : i ≤ u := le_trans hin.le hnu
    zify [hin.le, hiu]
    nlinarith
  have hreal : (n.factorial : ℝ) * (u : ℝ) ^ n ≤ (n : ℝ) ^ n * (u.descFactorial n : ℝ) := by
    exact_mod_cast hnat
  have hdesc_r : (u.descFactorial n : ℝ) = (n.factorial : ℝ) * (u.choose n : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose u n
  rw [hdesc_r] at hreal
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  rw [div_pow, div_le_iff₀ hpow_pos]
  nlinarith

/-- Elementary upper bound `u.choose n ≤ (exp 1 * u / n) ^ n` for `1 ≤ n`. -/
private lemma choose_le_exp_div_pow {u n : ℕ} (hn : 1 ≤ n) :
    (u.choose n : ℝ) ≤ (Real.exp 1 * (u : ℝ) / (n : ℝ)) ^ n := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_le : (u.choose n : ℝ) ≤ (u : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    have hdesc : (n.factorial : ℝ) * (u.choose n : ℝ) = (u.descFactorial n : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose u n).symm
    rw [hdesc]
    exact_mod_cast Nat.descFactorial_le_pow u n
  have hexp_term : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hexp_pow : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp_term
  calc (u.choose n : ℝ)
      ≤ (u : ℝ) ^ n / (n.factorial : ℝ) := hchoose_le
    _ = ((u : ℝ) / (n : ℝ)) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hn_pos.ne']
    _ ≤ ((u : ℝ) / (n : ℝ)) ^ n * Real.exp 1 ^ n :=
        mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * (u : ℝ) / (n : ℝ)) ^ n := by
        rw [← mul_pow]; congr 1; ring

/-- Upper bound `Nat.clog 2 m ≤ Real.logb 2 m + 1` for `1 ≤ m`. -/
private lemma clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases hc0 : Nat.clog 2 m = 0
  · rw [hc0, Nat.cast_zero]
    have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hlog : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) h1
    linarith
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      have hpos : 0 < Nat.clog 2 m := Nat.pos_of_ne_zero hc0
      have hnot : ¬(Nat.clog 2 m ≤ Nat.clog 2 m - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)] at hnot
      omega
    have hlt_r : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hlt
    have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.logb 2 (m : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (Nat.cast_pos.mpr hm)]
      simpa [Real.rpow_natCast] using hlt_r
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc0), Nat.cast_one]
    linarith

/-- **Information-theoretic space bound for a polynomial universe.** Let $c > 1$ be a real
constant and, for each $n \in \mathbb{N}$, let $U_n$ be a finite universe. When $|U_n| = n^c$, the
information-theoretic space bound
$\mathcal{B}(U_n, n) = \lceil \log_2 \binom{|U_n|}{n} \rceil$ is
$(c - 1)\, n \log_2 n + O(n)$ as $n \to \infty$: there are $K$ and $n_0$ such that
$|\mathcal{B}(U_n, n) - (c - 1)\, n \log_2 n| \le K n$ for every $n \ge n_0$ with
$|U_n| = n^c$. Here $n^c$ is the real power, so $|U_n| = n^c$ holds only for the $n$ with $n^c$ an
integer. The source estimates $\log_2 \binom{|U|}{n}$ as $n \log_2 (|U| / n) - O(n)$ for a set of
$n$ keys from any universe $U$; this statement is the case $|U_n| = n^c$ of that estimate, where
$n \log_2 (|U_n| / n) = (c - 1)\, n \log_2 n$, for the bound rounded up to a whole number of bits.

Source: Michael A. Bender, Alex Conway, Martín Farach-Colton, William Kuszmaul, Guido Tagliavini,
*Iceberg Hashing: Optimizing Many Hash-Table Criteria at Once*, Journal of the ACM 70(6) (2023),
arXiv:2109.04548v3 (the version read), §7, opening paragraph (p. 30). -/
public theorem isBigO_infoBound_sub_of_card_eq_rpow {c : ℝ} (hc : 1 < c)
    (U : ℕ → Type*) [∀ n, Fintype (U n)] :
    (fun n : ℕ ↦ (infoBound (U n) n : ℝ) - (c - 1) * n * Real.logb 2 n)
      =O[atTop ⊓ 𝓟 {n | (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c}] fun n ↦ (n : ℝ) := by
  let K : ℝ := Real.logb 2 (Real.exp 1) + 1
  refine Asymptotics.IsBigO.of_bound K ?_
  have hev1 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c}, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  have hev2 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n | (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c},
      (Fintype.card (U n) : ℝ) = (n : ℝ) ^ c :=
    Filter.Eventually.filter_mono inf_le_right (mem_principal_self _)
  filter_upwards [hev1, hev2] with n hn hcard
  set u : ℕ := Fintype.card (U n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnu_r : (n : ℝ) ≤ (u : ℝ) := by
    rw [hcard]
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hc.le
  have hnu : n ≤ u := Nat.cast_le.mp hnu_r
  have hch_pos : 1 ≤ u.choose n := Nat.choose_pos hnu
  have hch_pos_r : (0 : ℝ) < (u.choose n : ℝ) := Nat.cast_pos.mpr hch_pos
  have hdiv_eq : (u : ℝ) / (n : ℝ) = (n : ℝ) ^ (c - 1) := by
    rw [hcard, Real.rpow_sub hn_pos, Real.rpow_one]
  have hlog_div : Real.logb 2 ((u : ℝ) / (n : ℝ)) = (c - 1) * Real.logb 2 (n : ℝ) := by
    rw [hdiv_eq, Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
  -- Lower bound: `(c - 1) * n * logb 2 n ≤ infoBound (U n) n`
  have hlo : (c - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (infoBound (U n) n : ℝ) := by
    have hpow : ((u : ℝ) / (n : ℝ)) ^ n ≤ (2 : ℝ) ^ (infoBound (U n) n) := by
      calc ((u : ℝ) / (n : ℝ)) ^ n
          ≤ (u.choose n : ℝ) := div_pow_le_choose hn hnu
        _ ≤ ((2 ^ (Nat.clog 2 (u.choose n)) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.le_pow_clog (by omega : 1 < 2) (u.choose n))
        _ = (2 : ℝ) ^ (infoBound (U n) n) := by simp [infoBound, u]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (pow_pos (div_pos (lt_of_lt_of_le hn_pos hnu_r) hn_pos) n) hpow
    rw [Real.logb_pow, hlog_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      at hlog
    linarith
  -- Upper bound: `infoBound (U n) n ≤ (c - 1) * n * logb 2 n + K * n`
  have hhi : (infoBound (U n) n : ℝ) ≤ (c - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) + K * (n : ℝ) := by
    have h1 : (infoBound (U n) n : ℝ) ≤ Real.logb 2 (u.choose n : ℝ) + 1 :=
      clog_two_le_logb_add_one hch_pos
    have h2 : Real.logb 2 (u.choose n : ℝ) ≤
        Real.logb 2 ((Real.exp 1 * (u : ℝ) / (n : ℝ)) ^ n) :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hch_pos_r (choose_le_exp_div_pow hn)
    have h3 : Real.logb 2 ((Real.exp 1 * (u : ℝ) / (n : ℝ)) ^ n) =
        (n : ℝ) * (Real.logb 2 (Real.exp 1) + (c - 1) * Real.logb 2 (n : ℝ)) := by
      rw [Real.logb_pow, mul_div_assoc,
        Real.logb_mul (Real.exp_pos 1).ne' (div_pos (lt_of_lt_of_le hn_pos hnu_r) hn_pos).ne',
        hlog_div]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    dsimp only [K]
    linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hn_pos.le, abs_le]
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
      Real.logb_nonneg (by norm_num) (Real.one_le_exp (by norm_num))
    linarith
  constructor <;> nlinarith

end Cslib.Algorithms.Lean.DictionarySpace
