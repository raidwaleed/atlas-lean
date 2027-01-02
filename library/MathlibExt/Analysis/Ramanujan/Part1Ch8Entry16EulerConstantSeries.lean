/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section

section
/-!
# Ramanujan's Notebooks, Part I, Chapter 8

Statements of entries from B. C. Berndt, *Ramanujan's Notebooks, Part I*
(Springer, 1985), with proofs.

This file proves Ramanujan's series for Euler's constant `γ` (Entry 16). Put
`A k = (3 ^ k - 1) / 2`. The series over `k ≥ 0` of `k + 1` times the sum of
`1 / ((3 * j) ^ 3 - 3 * j)` over `A k < j ≤ A (k + 1)` converges, and `γ` is `log 2` minus twice
its sum.

For the proof, let `H` be `harmonic`. The first `n` terms of the series add up to
`(n * (H (A (n + 1)) - H (A n)) - H (A n)) / 2`. For `n ≥ 1`, `H (A n)` differs from
`n * log 3 - log 2 + γ` by at most `3 * (1 / 3) ^ n`, so these sums tend to `(log 2 - γ) / 2`. The
terms are nonnegative, so the series converges to this limit.
-/

namespace MathlibExt.Analysis.Ramanujan.Part1Ch8

namespace Entry16Eulerconstantseries

open scoped BigOperators Real
open Topology

noncomputable section

/-- For every natural number `M`, the sum of `1 / ((3 * j) ^ 3 - 3 * j)` over the natural numbers
`j ≤ M` is `(H (3 * M + 1) - H M - 1) / 2`, where `H` is `harmonic`. The term for `j = 0` is
`1 / 0 = 0`. -/
private lemma sum_range_eq_harmonic (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), (1 : ℝ) / ((3 * (j : ℝ)) ^ 3 - 3 * (j : ℝ)) =
      ((harmonic (3 * M + 1) : ℝ) - harmonic M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, show 3 * (M + 1) + 1 = 3 * M + 1 + 1 + 1 + 1 by ring]
    simp only [harmonic_succ]
    push_cast
    rw [show (3 * ((M : ℝ) + 1)) ^ 3 - 3 * (M + 1) =
      (3 * M + 1 + 1 + 1) * (3 * M + 1 + 1) * (3 * M + 1 + 1 + 1 + 1) by ring]
    field_simp
    ring

/-- Let `a` and `n` be natural numbers with `n ≥ 1` and `2 * a + 1 = 3 ^ n`. Then `harmonic a`
differs from `n * log 3 - log 2 + γ` by at most `3 * (1 / 3) ^ n`, where `γ` is Euler's
constant. -/
private lemma abs_harmonic_sub_le {a n : ℕ} (hn : 1 ≤ n) (ha : 2 * a + 1 = 3 ^ n) :
    |(harmonic a : ℝ) - (n * Real.log 3 - Real.log 2 + Real.eulerMascheroniConstant)| ≤
      3 * (1 / 3) ^ n := by
  have ha0 : 0 < a := by
    have := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hn) 3
    omega
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha2 : 2 * (a : ℝ) + 1 = 3 ^ n := by exact_mod_cast ha
  -- both `harmonic a - γ` and `log (3 ^ n / 2)` lie between `log a` and `log (a + 1)`
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant a
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' a
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq', ite_eq_right ha0.ne'] at h2
  have h3 : Real.log a ≤ Real.log (3 ^ n / 2) := Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log (3 ^ n / 2) ≤ Real.log (a + 1) := Real.log_le_log (by positivity) (by linarith)
  have h5 : Real.log (a + 1) - Real.log a ≤ 3 * (1 / 3) ^ n := by
    rw [← Real.log_div (by positivity) (by positivity), one_div_pow]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- **Ramanujan's series for Euler's constant.** For $k \ge 0$ let $A_k = (3^k - 1)/2$. Then the
series
$$S = \sum_{k=0}^{\infty} (k+1) \sum_{j=A_k+1}^{A_{k+1}} \frac{1}{(3j)^3 - 3j}$$
converges, and $\gamma = \log 2 - 2S$, where $\gamma$ is Euler's constant.

Proves `Wanted` entry `ramanujan_part1_ch8_entry16_eulerconstantseries`.

Source: Bruce C. Berndt, Ramanujan's Notebooks, Part I, Chapter 8, Entry 16.
-/
theorem ramanujan_part1_ch8_entry16_eulerconstantseries :
    let A : ℕ → ℕ := fun k => (3 ^ k - 1) / 2
    let term : ℕ → ℝ := fun k =>
      ((k + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (A k + 1) (A (k + 1)),
          (1 : ℝ) / ((3 * (j : ℝ)) ^ 3 - 3 * (j : ℝ))
    Summable term ∧
      Real.eulerMascheroniConstant = Real.log 2 - 2 * ∑' k : ℕ, term k := by
  intro A term
  have hA (k : ℕ) : 2 * A k + 1 = 3 ^ k := by
    obtain ⟨m, hm⟩ : Odd (3 ^ k) := Odd.pow (by decide)
    simp only [A]
    omega
  have hA' (k : ℕ) : 3 * A k + 1 = A (k + 1) := by
    have := hA k
    have := hA (k + 1)
    omega
  have hs (n : ℕ) : ∑ k ∈ Finset.range n, term k =
      (n * ((harmonic (A (n + 1)) : ℝ) - harmonic (A n)) - harmonic (A n)) / 2 := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [term]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by have := hA' n; omega),
        sum_range_eq_harmonic, sum_range_eq_harmonic, hA', hA']
      push_cast
      ring
  have hterm (k : ℕ) : 0 ≤ term k :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => one_div_nonneg.2
      (sub_nonneg.2 (by exact_mod_cast Nat.le_self_pow three_ne_zero (3 * j))))
  have hsum : HasSum term ((Real.log 2 - Real.eulerMascheroniConstant) / 2) := by
    -- for `n ≥ 1` the first `n` terms sum to within `4 * (n * (1 / 3) ^ n)` of the limit
    have h0 := (tendsto_self_mul_const_pow_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 4
    rw [mul_zero] at h0
    rw [hasSum_iff_tendsto_nat_of_nonneg hterm, ← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_) h0
    have h1 := abs_le.1 (abs_harmonic_sub_le hn (hA n))
    have h2 := abs_le.1 (abs_harmonic_sub_le (Nat.le_add_left 1 n) (hA (n + 1)))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast [pow_succ] at h2
    rw [hs, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  exact ⟨hsum.summable, by rw [hsum.tsum_eq]; ring⟩

end
end Entry16Eulerconstantseries
end MathlibExt.Analysis.Ramanujan.Part1Ch8
end
