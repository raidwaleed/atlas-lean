/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Function.Iterate
public import MathlibExt.NumberTheory.Digits.NegativeBaseDigitSquareCongruence
public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbers
public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseHappyNegTwoIff
public import MathlibExt.NumberTheory.Digits.NegativeBaseHappyNumbersIsNegBaseGoodOfEven
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negative base happy numbers

We prove the remaining theorems from Helen G. Grundman, *Closing an Open Problem on Negative Base
Happy Numbers*, The Fibonacci Quarterly 62 (2024), no. 2, 125–129:

* `isNegBaseHappy_neg_three_iff`: characterization of `(-3)`-happy integers (Theorem 1.1(2)).
* `isNegBaseHappy_consecutive_runs_even`: arbitrarily long runs of consecutive `b`-happy integers
  for even `b ≤ -4` (Theorem 1.2).
* `isNegBaseHappy_consecutive_runs_small`: arbitrarily long runs of consecutive `b`-happy integers
  for `b ∈ {-4, -6, -8, -10}` (Theorem 1.1(3)).
* `isNegBaseHappy_two_consecutive_runs_odd`: arbitrarily long arithmetic progressions with common
  difference `2` of `b`-happy integers for odd `b ≤ -3` (Theorem 1.1(4)).

We also carry over the auxiliary results `negBaseSqDigitSum_of_digit`, `negBaseSqDigitSum_samples`,
`isNegBaseHappy_one`, and `one_mem_negBaseSqDigitCycles`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The digit-square sum of a single digit.** Let $b$ and $d$ be integers with $0 < d < -b$, so
that $b \le -2$ and $d$ is a nonzero base-$b$ digit. Then the base-$b$ digit-square sum $S_{2,b}$
satisfies $S_{2,b}(d) = d^2$.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Section 2. -/
theorem negBaseSqDigitSum_of_digit {b d : ℤ} (hd0 : 0 < d) (hd : d < -b) :
    negBaseSqDigitSum b d = d ^ 2 := by
  have hmod : d % b = d := by
    rw [← Int.emod_neg]
    exact Int.emod_eq_of_lt hd0.le hd
  unfold negBaseSqDigitSum
  rw [show 2 * d.natAbs + 2 = (2 * d.natAbs + 1) + 1 from rfl, negBaseSqDigitSumAux]
  simp only [hd0.ne', ↓reduceIte, hmod, sub_self, Int.zero_ediv]
  cases 2 * d.natAbs + 1 <;> simp [negBaseSqDigitSumAux]

/-- **Sample values of the negative-base digit-square sum.** Write $S_{2,b}$ for the base-$b$
digit-square sum, which sends an integer to the sum of the squares of its base-$b$ digits. Then
$S_{2,-10}(-1) = 82$, $S_{2,-10}(10) = 82$ and $S_{2,-4}(5) = 11$. Indeed $-1 = 1 \cdot (-10) + 9$
and $10 = 1 \cdot (-10)^2 + 9 \cdot (-10) + 0$ have base-$(-10)$ digits $1, 9$ and $1, 9, 0$, and
$5 = 1 \cdot (-4)^2 + 3 \cdot (-4) + 1$ has base-$(-4)$ digits $1, 3, 1$ (most significant first).

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Section 2. -/
theorem negBaseSqDigitSum_samples :
    negBaseSqDigitSum (-10) (-1) = 82 ∧ negBaseSqDigitSum (-10) 10 = 82 ∧
      negBaseSqDigitSum (-4) 5 = 11 := by
  decide

/-- **$1$ is happy in every negative base.** For every integer $b \le -2$, the integer $1$ is
$b$-happy.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Section 2. -/
theorem isNegBaseHappy_one {b : ℤ} (hb : b ≤ -2) : IsNegBaseHappy b 1 :=
  ⟨1, one_pos, by
    simpa using negBaseSqDigitSum_of_digit (b := b) (d := 1) one_pos (by omega)⟩

/-- **One lies on a cycle of the negative-base digit-square map.** For every integer $b \le -2$,
$1 \in U_{2,b}$, where $U_{2,b}$ is the set of positive integers lying on a cycle of the base-$b$
digit-square sum $S_{2,b}$.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Section 2. -/
theorem one_mem_negBaseSqDigitCycles {b : ℤ} (hb : b ≤ -2) : (1 : ℤ) ∈ negBaseSqDigitCycles b :=
  ⟨one_pos, isNegBaseHappy_one hb⟩

end

section Helpers

private theorem quot_spec {B : ℤ} (hB : 2 ≤ B) (a : ℤ) :
    -B * (a / -B) + a % -B = a ∧ 0 ≤ a % -B ∧ a % -B < B := by
  refine ⟨Int.mul_ediv_add_emod a (-B), Int.emod_nonneg _ (by omega), ?_⟩
  rw [Int.emod_neg]
  exact Int.emod_lt_of_pos _ (by omega)

private theorem digitSum_decomp {B : ℤ} (hB : 2 ≤ B) (a : ℤ) :
    negBaseSqDigitSum (-B) a = (a % -B) ^ 2 + negBaseSqDigitSum (-B) (a / -B) := by
  obtain ⟨he, h0, h1⟩ := quot_spec hB a
  conv_lhs => rw [← he]
  exact digitSum_cons hB h0 h1

private theorem digitSum_digit {B : ℤ} (hB : 2 ≤ B) {d : ℤ} (h0 : 0 ≤ d) (h1 : d < B) :
    negBaseSqDigitSum (-B) d = d ^ 2 := by
  simpa [negBaseSqDigitSum_zero] using digitSum_cons hB (q := 0) h0 h1

private theorem digitSum_nonneg_and_pos {B : ℤ} (hB : 2 ≤ B) (a : ℤ) :
    0 ≤ negBaseSqDigitSum (-B) a ∧ (a ≠ 0 → 0 < negBaseSqDigitSum (-B) a) := by
  induction h : digitRank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases ha : a = 0
    · simp [ha, negBaseSqDigitSum_zero]
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hlt := digitRank_lt hB h0 h1 (by rwa [he])
    rw [he, h] at hlt
    obtain ⟨hq0, hqpos⟩ := ih _ hlt (a / -B) rfl
    rw [digitSum_decomp hB a]
    refine ⟨add_nonneg (sq_nonneg _) hq0, fun _ => ?_⟩
    rcases eq_or_ne (a / -B) 0 with hq | hq
    · have hr : 0 < a % -B := by
        rw [hq, mul_zero, zero_add] at he
        omega
      positivity
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (hqpos hq)

private theorem digitSum_nonneg {B : ℤ} (hB : 2 ≤ B) (a : ℤ) : 0 ≤ negBaseSqDigitSum (-B) a :=
  (digitSum_nonneg_and_pos hB a).1

private theorem digitSum_pos {B : ℤ} (hB : 2 ≤ B) {a : ℤ} (ha : a ≠ 0) :
    0 < negBaseSqDigitSum (-B) a :=
  (digitSum_nonneg_and_pos hB a).2 ha

-- For an odd negative base, `S_{2,-B}(a) ≡ a (mod 2)` for every integer `a`.
private theorem digitSum_modEq_two_of_odd {B : ℤ} (hB : 2 ≤ B) (hodd : Odd B) (a : ℤ) :
    negBaseSqDigitSum (-B) a ≡ a [ZMOD 2] := by
  induction h : digitRank a using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases ha : a = 0
    · simp [ha, negBaseSqDigitSum_zero]
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hlt := digitRank_lt hB h0 h1 (by rwa [he])
    rw [he, h] at hlt
    have ihq := ih _ hlt (a / -B) rfl
    rw [digitSum_decomp hB a]
    obtain ⟨m, hm⟩ := hodd
    have hsq : (a % -B) ^ 2 ≡ a % -B [ZMOD 2] := by
      refine Int.modEq_iff_dvd.mpr ?_
      have hfac : a % -B - (a % -B) ^ 2 = -(a % -B * (a % -B - 1)) := by ring
      rw [hfac]
      exact Int.dvd_neg.mpr (Int.even_mul_pred_self (a % -B)).two_dvd
    have hmul : -B * (a / -B) ≡ a / -B [ZMOD 2] := by
      refine Int.modEq_iff_dvd.mpr ⟨(m + 1) * (a / -B), ?_⟩
      rw [hm]
      ring
    calc
      (a % -B) ^ 2 + negBaseSqDigitSum (-B) (a / -B)
          ≡ a % -B + a / -B [ZMOD 2] := hsq.add ihq
      _ = a / -B + a % -B := add_comm _ _
      _ ≡ -B * (a / -B) + a % -B [ZMOD 2] := hmul.symm.add_right _
      _ = a := he

private theorem iterate_modEq_two_of_odd {B : ℤ} (hB : 2 ≤ B) (hodd : Odd B) (k : ℕ) (a : ℤ) :
    (negBaseSqDigitSum (-B))^[k] a ≡ a [ZMOD 2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (digitSum_modEq_two_of_odd hB hodd _).trans ih

end Helpers

section BaseNegThree

private theorem negThree_small_bound (q : ℤ) (hq1 : 1 ≤ q) (hq13 : q ≤ 13) :
    negBaseSqDigitSum (-3) q ≤ 3 * q - 1 := by
  interval_cases q <;> decide

private theorem negThree_decrease_aux (n : ℕ) (a : ℤ) (hrank : digitRank a ≤ n) :
    (14 ≤ a → negBaseSqDigitSum (-3) a < a) ∧
      (a ≤ -1 → negBaseSqDigitSum (-3) a ≤ -a + 5) := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      have := Int.natAbs_eq_zero (a := a)
      unfold digitRank at hrank
      omega
    subst ha0
    constructor <;> omega
  | succ n ih =>
    obtain ⟨he, hd0, hd3⟩ := quot_spec (B := 3) (by omega) a
    set q := a / (-3)
    set d := a % (-3)
    have hS : negBaseSqDigitSum (-3) a = d ^ 2 + negBaseSqDigitSum (-3) q :=
      digitSum_decomp (B := 3) (by omega) a
    have hrankq : digitRank q ≤ n := by
      by_cases ha0 : a = 0
      · have hq0 : q = 0 := by simp [q, ha0]
        simp [hq0, digitRank]
      · have hlt := digitRank_lt (B := 3) (q := q) (d := d) (by omega) hd0 hd3 (by rwa [he])
        rw [he] at hlt
        omega
    have ihq := ih q hrankq
    constructor
    · intro ha
      have hq : q ≤ -4 := by omega
      have hSq := ihq.2 (by omega)
      have hd2 : d ^ 2 ≤ d + 2 := by nlinarith
      omega
    · intro ha
      have hq : 1 ≤ q := by omega
      have hd2 : d ^ 2 ≤ 4 := by nlinarith
      by_cases hq14 : 14 ≤ q
      · have hSq := ihq.1 hq14
        omega
      · have hSq := negThree_small_bound q hq (by omega)
        omega

private theorem negThree_happy_of_nonneg_odd :
    ∀ a : ℕ, (a : ℤ) ≡ 1 [ZMOD 2] → IsNegBaseHappy (-3) a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro hmod
    by_cases ha14 : a < 14
    · have ha_cases : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 := by
        have hrem : (a : ℤ) % 2 = 1 := by simpa [Int.ModEq] using hmod
        omega
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by decide⟩
      · exact ⟨3, by omega, by decide⟩
      · exact ⟨2, by omega, by decide⟩
      · exact ⟨4, by omega, by decide⟩
      · exact ⟨1, by omega, by decide⟩
      · exact ⟨3, by omega, by decide⟩
      · exact ⟨2, by omega, by decide⟩
    · have hlt : negBaseSqDigitSum (-3) a < a :=
        (negThree_decrease_aux _ _ le_rfl).1 (by omega)
      have hnn : 0 ≤ negBaseSqDigitSum (-3) a := digitSum_nonneg (B := 3) (by omega) _
      set s := (negBaseSqDigitSum (-3) a).toNat
      have hs_eq : (s : ℤ) = negBaseSqDigitSum (-3) a := Int.toNat_of_nonneg hnn
      have hs_lt : s < a := by omega
      have hs_mod : (s : ℤ) ≡ 1 [ZMOD 2] := by
        rw [hs_eq]
        exact (digitSum_modEq_two_of_odd (B := 3) (by omega) (by decide) _).trans hmod
      obtain ⟨k, hk0, hk⟩ := ih s hs_lt hs_mod
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, ← hs_eq]
      exact hk

private theorem negThree_happy_iff (a : ℤ) : IsNegBaseHappy (-3) a ↔ a ≡ 1 [ZMOD 2] := by
  constructor
  · rintro ⟨k, _, hk⟩
    have hmod := iterate_modEq_two_of_odd (B := 3) (by omega) (by decide) k a
    rw [hk] at hmod
    exact hmod.symm
  · intro hmod
    have hnn : 0 ≤ negBaseSqDigitSum (-3) a := digitSum_nonneg (B := 3) (by omega) a
    set s := (negBaseSqDigitSum (-3) a).toNat
    have hs_eq : (s : ℤ) = negBaseSqDigitSum (-3) a := Int.toNat_of_nonneg hnn
    have hs_mod : (s : ℤ) ≡ 1 [ZMOD 2] := by
      rw [hs_eq]
      exact (digitSum_modEq_two_of_odd (B := 3) (by omega) (by decide) a).trans hmod
    obtain ⟨k, _, hk⟩ := negThree_happy_of_nonneg_odd s hs_mod
    refine ⟨k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, ← hs_eq]
    exact hk

/-- **Happy numbers in base $-3$.** There is an integer $n$ such that $n + 2i$ is $(-3)$-happy for
every natural number $i$, and an integer $a$ is $(-3)$-happy if and only if $a \equiv 1 \pmod 2$.

This is part (2) of the Grundman–Harris theorem.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.1. -/
public theorem isNegBaseHappy_neg_three_iff :
    (∃ n : ℤ, ∀ i : ℕ, IsNegBaseHappy (-3) (n + 2 * i)) ∧
      ∀ a : ℤ, IsNegBaseHappy (-3) a ↔ a ≡ 1 [ZMOD 2] := by
  refine ⟨⟨1, fun i => (negThree_happy_iff _).mpr ?_⟩, negThree_happy_iff⟩
  refine Int.modEq_iff_dvd.mpr ⟨-(i : ℤ), by ring⟩

end BaseNegThree

section EvenRuns

/-- **Arbitrarily long runs of consecutive happy numbers in even bases at most $-4$.** Let
$b \le -4$ be an even integer. For every natural number $N$ there is an integer $n$ such that
$n + i$ is $b$-happy for every $0 \le i < N$.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.2. -/
public theorem isNegBaseHappy_consecutive_runs_even (b : ℤ) (hb : b ≤ -4) (heven : Even b)
    (N : ℕ) :
    ∃ n : ℤ, ∀ i < N, IsNegBaseHappy b (n + i) := by
  let T : Finset ℤ := (Finset.range N).image fun i : ℕ => (i : ℤ) + 1
  have hT : ∀ t ∈ T, 0 < t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    omega
  obtain ⟨n, _, k, hk, h⟩ :=
    isNegBaseGood_of_even b hb heven T hT 1 (one_mem_negBaseSqDigitCycles (by omega))
  refine ⟨n + 1, fun i hi => ⟨k, hk, ?_⟩⟩
  have hmem : (i : ℤ) + 1 ∈ T := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hi' := h ((i : ℤ) + 1) hmem
  rwa [show (i : ℤ) + 1 + n = n + 1 + i by ring] at hi'

/-- **Arbitrarily long runs of consecutive happy numbers in bases $-4$, $-6$, $-8$, $-10$.** Let
$b \in \{-4, -6, -8, -10\}$. For every natural number $N$ there is an integer $n$ such that
$n + i$ is $b$-happy for every $0 \le i < N$.

This is part (3) of the Grundman–Harris theorem.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.1. -/
public theorem isNegBaseHappy_consecutive_runs_small (b : ℤ)
    (hb : b = -4 ∨ b = -6 ∨ b = -8 ∨ b = -10) (N : ℕ) :
    ∃ n : ℤ, ∀ i < N, IsNegBaseHappy b (n + i) := by
  rcases hb with rfl | rfl | rfl | rfl <;>
    exact isNegBaseHappy_consecutive_runs_even _ (by omega) (by decide) N

end EvenRuns

section OddRuns

private theorem iterate_div_eq_zero {B : ℤ} (hB : 2 ≤ B) :
    ∀ (M : ℕ) (a : ℤ), digitRank a ≤ M → (fun a => a / -B)^[M] a = 0 := by
  intro M
  induction M with
  | zero =>
    intro a ha
    have := Int.natAbs_eq_zero (a := a)
    unfold digitRank at ha
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ M ih =>
    intro a ha
    rw [Function.iterate_succ_apply]
    by_cases ha0 : a = 0
    · subst ha0
      rw [Int.zero_ediv]
      exact Function.iterate_fixed (f := fun a => a / -B) (Int.zero_ediv _) M
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hlt := digitRank_lt hB h0 h1 (by rwa [he])
    rw [he] at hlt
    exact ih _ (by omega)

private theorem digitSum_pow_mul_add {B : ℤ} (hB : 2 ≤ B) :
    ∀ (M : ℕ) (x a : ℤ), (fun a => a / -B)^[M] a = 0 →
      negBaseSqDigitSum (-B) ((-B) ^ M * x + a) =
        negBaseSqDigitSum (-B) x + negBaseSqDigitSum (-B) a := by
  intro M
  induction M with
  | zero =>
    intro x a ha
    simp only [Function.iterate_zero, id_eq] at ha
    simp [ha, negBaseSqDigitSum_zero]
  | succ M ih =>
    intro x a ha
    rw [Function.iterate_succ_apply] at ha
    obtain ⟨he, h0, h1⟩ := quot_spec hB a
    have hrw : (-B) ^ (M + 1) * x + a = -B * ((-B) ^ M * x + a / -B) + a % -B := by
      rw [pow_succ]
      linear_combination -he
    rw [hrw, digitSum_cons hB h0 h1, ih x _ ha, digitSum_decomp hB a]
    ring

-- Largest integer with at most `2 * k` base-`(-B)` digits: `(B ^ (2 * k) - 1) / (B + 1)`.
private def maxEvenDigits (B : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => B ^ 2 * maxEvenDigits B k + (B - 1)

private theorem maxEvenDigits_nonneg {B : ℤ} (hB : 2 ≤ B) (k : ℕ) : 0 ≤ maxEvenDigits B k := by
  induction k with
  | zero => simp [maxEvenDigits]
  | succ k ih =>
    simp only [maxEvenDigits]
    nlinarith [sq_nonneg B]

private theorem maxEvenDigits_spec (B : ℤ) (k : ℕ) :
    (B + 1) * maxEvenDigits B k = B ^ (2 * k) - 1 := by
  induction k with
  | zero => simp [maxEvenDigits]
  | succ k ih =>
    simp only [maxEvenDigits]
    have hpow : B ^ (2 * (k + 1)) = B ^ 2 * B ^ (2 * k) := by ring
    rw [hpow]
    linear_combination B ^ 2 * ih

private theorem iterate_div_eq_zero_of_bounds {B : ℤ} (hB : 2 ≤ B) :
    ∀ (k : ℕ) (a : ℤ), -B * maxEvenDigits B k ≤ a → a ≤ maxEvenDigits B k →
      (fun x => x / -B)^[2 * k] a = 0 := by
  intro k
  induction k with
  | zero =>
    intro a hlo hhi
    simp only [maxEvenDigits, mul_zero, Function.iterate_zero, id_eq] at hlo hhi ⊢
    omega
  | succ k ih =>
    intro a hlo hhi
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply, Function.iterate_one]
    obtain ⟨he1, hr10, hr1B⟩ := quot_spec hB a
    set q1 := a / -B
    obtain ⟨he2, hr20, hr2B⟩ := quot_spec hB q1
    set q2 := q1 / -B
    simp only [maxEvenDigits] at hlo hhi
    have hq1_lo : -B * maxEvenDigits B k ≤ q1 := by
      by_contra! h
      nlinarith
    have hq1_hi : q1 ≤ B ^ 2 * maxEvenDigits B k + (B - 1) := by
      by_contra! h
      nlinarith
    have hq2_lo : -B * maxEvenDigits B k ≤ q2 := by
      by_contra! h
      nlinarith
    have hq2_hi : q2 ≤ maxEvenDigits B k := by
      by_contra! h
      nlinarith
    exact ih q2 hq2_lo hq2_hi

private def comp (b : ℤ) (l : List Bool) : ℤ → ℤ :=
  (l.map fun op => if op then negBaseSqDigitSum b else fun t => t + 1).foldr (· ∘ ·) id

private theorem comp_append (b : ℤ) (l₁ l₂ : List Bool) :
    comp b (l₁ ++ l₂) = comp b l₁ ∘ comp b l₂ := by
  induction l₁ with
  | nil => rfl
  | cons op l ih =>
    simp only [comp, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

private theorem comp_replicate (b : ℤ) (n : ℕ) (t : ℤ) :
    comp b (List.replicate n false) t = t + n := by
  induction n with
  | zero => simp [comp]
  | succ n ih =>
    simp only [comp, List.replicate_succ, List.map_cons, List.foldr_cons, Bool.false_eq_true,
      ite_false, Function.comp_apply] at ih ⊢
    rw [ih]
    push_cast
    ring

private theorem comp_step (b : ℤ) (n : ℕ) (t : ℤ) :
    comp b (true :: List.replicate n false) t = negBaseSqDigitSum b (t + n) := by
  rw [← comp_replicate b n t]
  rfl

private theorem comp_pos {B : ℤ} (hB : 2 ≤ B) (l : List Bool) {t : ℤ} (ht : 0 < t) :
    0 < comp (-B) l t := by
  induction l with
  | nil => exact ht
  | cons op l ih =>
    change 0 < (if op then negBaseSqDigitSum (-B) else fun t => t + 1) (comp (-B) l t)
    cases op
    · change 0 < comp (-B) l t + 1
      omega
    · exact digitSum_pos hB ih.ne'

private theorem comp_sub_even {B : ℤ} (hB : 2 ≤ B) (hodd : Odd B) (l : List Bool) {x y : ℤ}
    (hxy : Even (x - y)) : Even (comp (-B) l x - comp (-B) l y) := by
  induction l with
  | nil => exact hxy
  | cons op l ih =>
    change Even ((if op then negBaseSqDigitSum (-B) else fun t => t + 1) (comp (-B) l x) -
      (if op then negBaseSqDigitSum (-B) else fun t => t + 1) (comp (-B) l y))
    cases op
    · simpa only [Bool.false_eq_true, ite_false, add_sub_add_right_eq_sub] using ih
    · simp only [ite_true]
      have hx := digitSum_modEq_two_of_odd hB hodd (comp (-B) l x)
      have hy := digitSum_modEq_two_of_odd hB hodd (comp (-B) l y)
      have hdiff : comp (-B) l x ≡ comp (-B) l y [ZMOD 2] := by
        obtain ⟨m, hm⟩ := ih
        exact (Int.modEq_iff_dvd.mpr ⟨m, by omega⟩).symm
      obtain ⟨k, hk⟩ := ((hx.trans hdiff).trans hy.symm).symm.dvd
      exact ⟨k, by omega⟩

private def Joinable (b d : ℤ) : Prop :=
  ∀ x y : ℤ, x - y = d → ∃ l : List Bool, comp b l x = comp b l y

private theorem joinable_zero (b : ℤ) : Joinable b 0 :=
  fun x y h => ⟨[], by rw [show x = y by omega]⟩

private theorem Joinable.neg {b d : ℤ} (h : Joinable b d) : Joinable b (-d) := by
  intro x y hxy
  obtain ⟨l, hl⟩ := h y x (by omega)
  exact ⟨l, hl.symm⟩

private theorem exists_shift {B : ℤ} (hB : 2 ≤ B) (x y z : ℤ) :
    ∃ n : ℕ, negBaseSqDigitSum (-B) (x + n) - negBaseSqDigitSum (-B) (y + n) =
      negBaseSqDigitSum (-B) (z + (x - y)) - negBaseSqDigitSum (-B) z := by
  set K := digitRank z + digitRank (z + (x - y)) + (y - z).toNat
  have hpow : (-B) ^ (2 * K) = (B ^ 2) ^ K := by rw [pow_mul, neg_sq]
  have h1 : (K : ℤ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℤ) ^ K ≤ (B ^ 2) ^ K := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  have h3 : y - z ≤ ((y - z).toNat : ℤ) := Int.self_le_toNat _
  have h4 : ((y - z).toNat : ℤ) ≤ K := by simp only [K]; push_cast; omega
  have hn : 0 ≤ (-B) ^ (2 * K) + z - y := by rw [hpow]; omega
  refine ⟨((-B) ^ (2 * K) + z - y).toNat, ?_⟩
  rw [Int.toNat_of_nonneg hn]
  have e₁ : x + ((-B) ^ (2 * K) + z - y) = (-B) ^ (2 * K) * 1 + (z + (x - y)) := by ring
  have e₂ : y + ((-B) ^ (2 * K) + z - y) = (-B) ^ (2 * K) * 1 + z := by ring
  rw [e₁, e₂, digitSum_pow_mul_add hB _ _ _ (iterate_div_eq_zero hB _ _ (by omega)),
    digitSum_pow_mul_add hB _ _ _ (iterate_div_eq_zero hB _ _ (by omega))]
  ring

private theorem Joinable.of_step {B : ℤ} (hB : 2 ≤ B) {d : ℤ} (z : ℤ)
    (h : Joinable (-B) (negBaseSqDigitSum (-B) (z + d) - negBaseSqDigitSum (-B) z)) :
    Joinable (-B) d := by
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_shift hB x y z
  rw [hxy] at hn
  obtain ⟨l, hl⟩ := h _ _ hn
  refine ⟨l ++ (true :: List.replicate n false), ?_⟩
  simp only [comp_append, Function.comp_apply, comp_step]
  exact hl

private theorem joinable_mul {B : ℤ} (hB : 2 ≤ B) (k : ℤ) : Joinable (-B) ((B + 1) * k) := by
  refine Joinable.of_step hB (-k) ?_
  rw [show -k + (B + 1) * k = -B * (-k) + 0 by ring, digitSum_cons hB le_rfl (by omega)]
  simpa using joinable_zero (-B)

private theorem Joinable.of_modEq {B : ℤ} (hB : 2 ≤ B) {d z : ℤ}
    (h : negBaseSqDigitSum (-B) (z + d) ≡ negBaseSqDigitSum (-B) z [ZMOD B + 1]) :
    Joinable (-B) d := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  refine Joinable.of_step hB z ?_
  rw [hk]
  exact joinable_mul hB k

-- For odd `B ≥ 3`, every positive even difference `d` admits `z` with
-- `S_{2,-B}(z + d) ≡ S_{2,-B}(z) (mod B + 1)`.
private theorem exists_modEq_of_odd {B : ℤ} (hB : 3 ≤ B) (hodd : Odd B) {d : ℤ} (hd0 : 0 < d)
    (hdeven : Even d) : ∃ z : ℤ,
      negBaseSqDigitSum (-B) (z + d) ≡ negBaseSqDigitSum (-B) z [ZMOD B + 1] := by
  have hB2 : 2 ≤ B := by omega
  set k := d.toNat
  have h1 : (k : ℤ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℤ) ^ k ≤ B ^ k := pow_le_pow_left₀ (by norm_num) (by omega) k
  have h3 : B ^ k ≤ B ^ (2 * k) := pow_le_pow_right₀ (by omega) (by omega)
  have hd_lt : d < B ^ (2 * k) := by
    have hkeq : (k : ℤ) = d := Int.toNat_of_nonneg hd0.le
    omega
  set z₀ := maxEvenDigits B k
  set r := z₀ + d - B ^ (2 * k)
  have hz₀_spec : (B + 1) * z₀ = B ^ (2 * k) - 1 := maxEvenDigits_spec B k
  have hz₀_nn : 0 ≤ z₀ := maxEvenDigits_nonneg hB2 k
  have hz₀_zero : (fun x => x / -B)^[2 * k] z₀ = 0 :=
    iterate_div_eq_zero_of_bounds hB2 k z₀ (by nlinarith) le_rfl
  have hr_zero : (fun x => x / -B)^[2 * k] r = 0 :=
    iterate_div_eq_zero_of_bounds hB2 k r (by nlinarith) (by omega)
  -- `1 + S(r) - S(z₀)` is even because `S(r) - S(z₀) ≡ r - z₀ = d - B^(2k) ≡ 1 (mod 2)`.
  have hE_even : Even (1 + negBaseSqDigitSum (-B) r - negBaseSqDigitSum (-B) z₀) := by
    have hr_mod := digitSum_modEq_two_of_odd hB2 hodd r
    have hz_mod := digitSum_modEq_two_of_odd hB2 hodd z₀
    have hpow_odd : Odd (B ^ (2 * k)) := hodd.pow
    obtain ⟨m, hm⟩ := hpow_odd
    obtain ⟨q, hq⟩ := hdeven
    have hr_sub : r - z₀ = d - B ^ (2 * k) := by dsimp [r]; ring
    have hdiff : negBaseSqDigitSum (-B) r - negBaseSqDigitSum (-B) z₀ ≡ 1 [ZMOD 2] := by
      have h1' : negBaseSqDigitSum (-B) r - negBaseSqDigitSum (-B) z₀ ≡ r - z₀ [ZMOD 2] :=
        hr_mod.sub hz_mod
      refine h1'.trans (Int.modEq_iff_dvd.mpr ⟨m + 1 - q, ?_⟩)
      rw [hr_sub, hm, hq]
      ring
    obtain ⟨j, hj⟩ := (hdiff.add_left 1).dvd
    exact ⟨1 - j, by omega⟩
  obtain ⟨e, he⟩ := hE_even
  obtain ⟨t', ht'⟩ := hodd
  set t := t' + 1
  have ht_pos : 0 < t := by omega
  have hB1 : B + 1 = 2 * t := by omega
  set c := (-e) % t
  have hc0 : 0 ≤ c := Int.emod_nonneg _ (by omega)
  have hct : c < t := Int.emod_lt_of_pos _ ht_pos
  have hcB : c < B := by omega
  have hc1B : c + 1 < B := by omega
  refine ⟨(-B) ^ (2 * k) * c + z₀, ?_⟩
  have hpow_eq : (-B) ^ (2 * k) = B ^ (2 * k) := by rw [pow_mul, neg_sq, ← pow_mul]
  have heq : (-B) ^ (2 * k) * c + z₀ + d = (-B) ^ (2 * k) * (c + 1) + r := by
    dsimp [r]
    rw [hpow_eq]
    ring
  rw [heq, digitSum_pow_mul_add hB2 _ _ _ hr_zero, digitSum_pow_mul_add hB2 _ _ _ hz₀_zero,
    digitSum_digit hB2 (by omega) hc1B, digitSum_digit hB2 hc0 hcB]
  have hce : c + e ≡ 0 [ZMOD t] := by
    have h1' : c ≡ -e [ZMOD t] := Int.mod_modEq (-e) t
    simpa using h1'.add_right e
  obtain ⟨m, hm⟩ := hce.symm.dvd
  apply Int.ModEq.symm
  refine Int.modEq_iff_dvd.mpr ⟨m, ?_⟩
  rw [hB1]
  have hce' : c + e = t * m := by linarith
  have he' : 1 + negBaseSqDigitSum (-B) r - negBaseSqDigitSum (-B) z₀ = 2 * e := by omega
  linear_combination 2 * hce' + he'

private theorem joinable_of_even_of_odd {B : ℤ} (hB : 3 ≤ B) (hodd : Odd B) {d : ℤ}
    (hdeven : Even d) : Joinable (-B) d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · obtain ⟨z, hz⟩ := exists_modEq_of_odd hB hodd (d := -d) (by omega) hdeven.neg
    simpa using (Joinable.of_modEq (by omega) hz).neg
  · exact joinable_zero _
  · obtain ⟨z, hz⟩ := exists_modEq_of_odd hB hodd hd hdeven
    exact Joinable.of_modEq (by omega) hz

private theorem exists_digitSum_eq_nat {B : ℤ} (hB : 2 ≤ B) (n : ℕ) :
    ∃ x : ℤ, 0 ≤ x ∧ negBaseSqDigitSum (-B) x = n := by
  induction n with
  | zero => exact ⟨0, le_rfl, negBaseSqDigitSum_zero (-B)⟩
  | succ n ih =>
    obtain ⟨x, hx, hs⟩ := ih
    refine ⟨(-B) ^ 2 * x + 1, add_nonneg (mul_nonneg (sq_nonneg _) hx) zero_le_one, ?_⟩
    rw [show (-B) ^ 2 * x + 1 = -B * (-B * x + 0) + 1 by ring,
      digitSum_cons hB zero_le_one (by omega : 1 < B),
      digitSum_cons hB le_rfl (by omega : 0 < B), hs]
    simp [add_comm]

private theorem isNegBaseGood_singleton {B : ℤ} (hB : 2 ≤ B) {t : ℤ} (ht : 0 < t) :
    IsNegBaseGood (-B) {t} := by
  intro u hu
  obtain ⟨hu0, _⟩ := hu
  obtain ⟨x, hx, hs⟩ := exists_digitSum_eq_nat hB u.toNat
  rw [Int.toNat_of_nonneg hu0.le] at hs
  have hxpos : 0 < x := by
    by_contra! hx'
    rw [show x = 0 by omega, negBaseSqDigitSum_zero] at hs
    omega
  set m := t.toNat
  have hpow : (-B) ^ (2 * m) = (B ^ 2) ^ m := by rw [pow_mul, neg_sq]
  have h1 : (m : ℤ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℤ) ^ m ≤ (B ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  have hmt : t < (-B) ^ (2 * m) * x := by
    have hteq : (m : ℤ) = t := Int.toNat_of_nonneg ht.le
    rw [hpow]
    nlinarith
  refine ⟨(-B) ^ (2 * m) * x - t, by omega, 1, one_pos, ?_⟩
  intro s hs'
  rw [Finset.mem_singleton.mp hs', Function.iterate_one,
    show t + ((-B) ^ (2 * m) * x - t) = (-B) ^ (2 * m) * x + 0 by ring,
    digitSum_pow_mul_add hB _ _ _ (iterate_div_eq_zero hB _ _ (by simp [digitRank])),
    negBaseSqDigitSum_zero, add_zero, hs]

private theorem isNegBaseGood_of_odd_same_parity {B : ℤ} (hB : 3 ≤ B) (hodd : Odd B) :
    ∀ (n : ℕ) (T : Finset ℤ), T.card = n → (∀ t ∈ T, 0 < t) →
      (∀ x ∈ T, ∀ y ∈ T, Even (x - y)) → IsNegBaseGood (-B) T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hcard hT hpar
    rcases Nat.lt_trichotomy T.card 1 with h0 | h1 | h2
    · rw [Finset.card_eq_zero.mp (show T.card = 0 by omega)]
      intro u _
      exact ⟨1, one_pos, 1, one_pos, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
      exact isNegBaseGood_singleton (by omega) (hT t (Finset.mem_singleton_self t))
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      obtain ⟨l, hl⟩ := joinable_of_even_of_odd hB hodd (hpar x hx y hy) x y rfl
      let T' := T.image (comp (-B) l)
      have hcard' : T'.card < n := by
        have hsub : T' ⊆ (T.erase x).image (comp (-B) l) := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          by_cases hwx : w = x
          · subst hwx
            rw [hl]
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hwx, hw⟩)
        have hle : T'.card ≤ (T.erase x).card :=
          (Finset.card_le_card hsub).trans Finset.card_image_le
        have hlt : (T.erase x).card < T.card := Finset.card_erase_lt_of_mem hx
        omega
      have hT' : ∀ t ∈ T', 0 < t := by
        intro t ht
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
        exact comp_pos (by omega) l (hT w hw)
      have hpar' : ∀ a ∈ T', ∀ b ∈ T', Even (a - b) := by
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        exact comp_sub_even (by omega) hodd l (hpar u hu v hv)
      exact isNegBaseGood_of_image_comp (-B) (by omega) T hT l (ih T'.card hcard' T' rfl hT' hpar')

/-- **Arithmetic progressions of happy numbers in odd negative bases.** Let $b \le -3$ be an odd
integer. For every natural number $N$ there is an integer $n$ such that $n + 2i$ is $b$-happy for
every natural number $i < N$. Thus there are arbitrarily long finite arithmetic progressions with
common difference $2$ of $b$-happy integers.

This is part (4) of the theorem of Grundman and Harris.

Source: Helen G. Grundman, *Closing an Open Problem on Negative Base Happy Numbers*, The Fibonacci
Quarterly 62 (2024), Article 62-2/grundman11162023, Theorem 1.1. -/
public theorem isNegBaseHappy_two_consecutive_runs_odd (b : ℤ) (hb : b ≤ -3)
    (hodd : Odd b) (N : ℕ) :
    ∃ n : ℤ, ∀ i < N, IsNegBaseHappy b (n + 2 * i) := by
  set B := -b
  have hB : 3 ≤ B := by omega
  have hBodd : Odd B := by simpa [B] using hodd.neg
  have hb_eq : -B = b := neg_neg b
  let T : Finset ℤ := (Finset.range N).image fun i : ℕ => 1 + 2 * (i : ℤ)
  have hT : ∀ t ∈ T, 0 < t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    omega
  have hpar : ∀ x ∈ T, ∀ y ∈ T, Even (x - y) := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(i : ℤ) - j, by ring⟩
  have hgood : IsNegBaseGood b T := by
    rw [← hb_eq]
    exact isNegBaseGood_of_odd_same_parity hB hBodd T.card T rfl hT hpar
  obtain ⟨n, _, k, hk, h⟩ := hgood 1 (one_mem_negBaseSqDigitCycles (by omega))
  refine ⟨n + 1, fun i hi => ⟨k, hk, ?_⟩⟩
  have hmem : 1 + 2 * (i : ℤ) ∈ T := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hi' := h (1 + 2 * (i : ℤ)) hmem
  rwa [show 1 + 2 * (i : ℤ) + n = n + 1 + 2 * i by ring] at hi'

end OddRuns

end MetaMathlibExt
