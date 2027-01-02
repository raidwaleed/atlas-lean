/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMoment.Truncation

/-!
# Smooth dyadic blocks of the alternating polynomial

For `T ≥ 1` and `2 ^ (K + 1) ≤ 32 T`, the smooth alternating polynomial `polynomialAt σ T t`
splits into the term `n = 1`, the smooth dyadic blocks `block σ (2 ^ i) t` for `i < K`, and the
tail `tail σ T (2 ^ K) t`. The weights of the blocks telescope to `cutoff (n / 2 ^ K) - cutoff n`;
the term `n = 1` supplies the missing weight `cutoff n`, which vanishes at the integers `n ≥ 2`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open MetaMathlibExt.ZetaTwelfthMoment (cutoff polynomialAt)

/- For `M > 0`, the smooth dyadic block at scale `M`: the signed terms `(-1)^n n^(-σ) e^(i t log n)`
weighted by `cutoff (n / (2 M)) - cutoff (n / M)`, which vanishes unless `M < n < 4 M`. -/
@[expose, nolint docBlame] public def block (σ M t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊4 * M⌋₊, (-1 : ℂ) ^ n *
    ↑((cutoff (n / (2 * M)) - cutoff (n / M)) * (n : ℝ) ^ (-σ)) * cexp (↑(t * Real.log n) * I)

/- The tail of `polynomialAt σ T t` beyond `M`: its terms weighted by `1 - cutoff (n / M)`. -/
@[expose, nolint docBlame] public def tail (σ T M t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊64 * T⌋₊, (-1 : ℂ) ^ n *
    ↑(cutoff (n / (32 * T)) * (1 - cutoff (n / M)) * (n : ℝ) ^ (-σ)) *
      cexp (↑(t * Real.log n) * I)

/- The signed term with a real weight `w`. -/
private def wterm (σ t w : ℝ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * ↑(w * (n : ℝ) ^ (-σ)) * cexp (↑(t * Real.log n) * I)

private lemma wterm_sub (σ t a b : ℝ) (n : ℕ) :
    wterm σ t (a - b) n = wterm σ t a n - wterm σ t b n := by
  simp only [wterm]; push_cast; ring

private lemma wterm_zero (σ t : ℝ) (n : ℕ) : wterm σ t 0 n = 0 := by
  simp [wterm]

/- The sum of the terms weighted by `cutoff (n / 2 ^ k)` over `1 ≤ n ≤ L`. -/
private def head (σ t : ℝ) (L k : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 L, wterm σ t (cutoff (n / 2 ^ k)) n

private lemma head_zero (σ t : ℝ) {L : ℕ} (hL : 1 ≤ L) : head σ t L 0 = -1 := by
  rw [head, ← Finset.add_sum_Ioc_eq_sum_Icc hL]
  have h1 : wterm σ t (cutoff ((1 : ℕ) / 2 ^ 0 : ℝ)) 1 = -1 := by
    rw [ZetaTwelfthMoment.cutoff_one (by norm_num)]
    simp [wterm]
  rw [h1, Finset.sum_eq_zero, add_zero]
  intro n hn
  rw [Finset.mem_Ioc] at hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
  rw [ZetaTwelfthMoment.cutoff_zero
      (by rw [pow_zero, div_one, abs_of_nonneg (by positivity)]; exact h2),
    wterm_zero]

private lemma head_succ_sub (σ t : ℝ) {L : ℕ} (k : ℕ) (hk : (4 : ℝ) * 2 ^ k ≤ L) :
    head σ t L (k + 1) - head σ t L k = block σ (2 ^ k) t := by
  rw [head, head, ← Finset.sum_sub_distrib, block]
  have hsub : Icc 1 ⌊4 * (2 : ℝ) ^ k⌋₊ ⊆ Icc 1 L := by
    apply Finset.Icc_subset_Icc le_rfl
    exact Nat.floor_le_of_le hk
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← wterm_sub, wterm, pow_succ, mul_comm ((2 : ℝ) ^ k) 2]
  · intro n hn hn'
    have hlt : 4 * (2 : ℝ) ^ k < n := by
      rw [Finset.mem_Icc, not_and, not_le] at hn'
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn' (Finset.mem_Icc.mp hn).1)
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    rw [← wterm_sub, ZetaTwelfthMoment.cutoff_zero, ZetaTwelfthMoment.cutoff_zero, sub_zero,
      wterm_zero]
    · rw [abs_of_nonneg (by positivity), le_div_iff₀ hp]; linarith
    · rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity), pow_succ]; linarith

/- Decomposition of the smooth alternating polynomial into the term `n = 1`, the dyadic blocks
below `2 ^ K` and the tail, when `T ≥ 1` and `2 ^ (K + 1) ≤ 32 T`. -/
public theorem polynomialAt_eq_blocks (σ T t : ℝ) (hT : 1 ≤ T) (K : ℕ)
    (hK : (2 : ℝ) ^ (K + 1) ≤ 32 * T) :
    polynomialAt σ T t = -1 + ∑ i ∈ range K, block σ (2 ^ i) t + tail σ T (2 ^ K) t := by
  set L := ⌊64 * T⌋₊ with hL
  have hL1 : 1 ≤ L := Nat.le_floor (by push_cast; linarith)
  have hLT : 64 * T - 1 < L := by
    have := Nat.lt_floor_add_one (64 * T); push_cast at this ⊢; linarith
  have hpow : ∀ i < K, (4 : ℝ) * 2 ^ i ≤ L := by
    intro i hi
    have h1 : (2 : ℝ) ^ (i + 2) ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (4 : ℝ) * 2 ^ i = 2 ^ (i + 2) := by ring
    linarith
  have htel : head σ t L K = -1 + ∑ i ∈ range K, block σ (2 ^ i) t := by
    have hs := Finset.sum_range_sub (fun k ↦ head σ t L k) K
    have hb : ∑ i ∈ range K, (head σ t L (i + 1) - head σ t L i) =
        ∑ i ∈ range K, block σ (2 ^ i) t :=
      Finset.sum_congr rfl fun i hi ↦ head_succ_sub σ t i (hpow i (Finset.mem_range.mp hi))
    rw [hb, head_zero σ t hL1] at hs
    rw [hs]; ring
  rw [← htel, head, tail, polynomialAt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hc : cutoff (n / (32 * T)) * cutoff (n / 2 ^ K) = cutoff (n / 2 ^ K) := by
    by_cases hn2 : (n : ℝ) < 2 ^ (K + 1)
    · rw [ZetaTwelfthMoment.cutoff_one, one_mul]
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
    · rw [ZetaTwelfthMoment.cutoff_zero (u := (n : ℝ) / 2 ^ K), mul_zero]
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      rw [not_lt, pow_succ] at hn2; linarith
  have hw : cutoff (n / (32 * T)) * (1 - cutoff (n / 2 ^ K)) =
      cutoff (n / (32 * T)) - cutoff (n / 2 ^ K) := by rw [mul_sub, mul_one, hc]
  simp only [wterm]
  rw [hw]; push_cast; ring

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
