/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SampleMeanSquaredDeviation

/-!
# The drop of the sample variance when one entry is deleted

How much does the sum of squared deviations of $n$ numbers drop when one of them is deleted and
the mean is recomputed? Let $n \ge 2$ and $x_1, \dots, x_n$ real, with mean $\bar x$. Let
$F = \sum_j (x_j - \bar x)^2$, which is $n$ times the divide-by-$n$ sample variance, and let $F_i$
be the same sum for the $n - 1$ entries other than $x_i$, about their own mean. Then
(`mul_sampleVar_sub_sampleVar_deleted`)

$$
F - F_i = \frac{n}{n - 1} (x_i - \bar x)^2.
$$

In particular the drop is nonnegative, and it is zero exactly when $x_i$ is the mean.
-/

public section

open Finset

namespace MathlibExt.Probability.FiniteProbability

-- `n` times the divide-by-`n` variance is the sum of squares minus the squared sum over `n`.
private theorem card_mul_sampleVar_eq {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (h : (Fintype.card ι : ℝ) ≠ 0) :
    Fintype.card ι * sampleVar x = ∑ j, x j ^ 2 - (∑ j, x j) ^ 2 / Fintype.card ι := by
  have hd := sum_sq_sub_eq_sum_sq_sub_sampleMean_add x 0
  simp only [sub_zero] at hd
  have hm : (Fintype.card ι : ℝ) * sampleMean x ^ 2 = (∑ j, x j) ^ 2 / Fintype.card ι := by
    rw [sampleMean_eq_sum_div]
    field_simp
  rw [sampleVar, mul_div_cancel₀ _ h]
  linarith

/-- **For $n \ge 2$ real numbers $x_1, \dots, x_n$ with mean $\bar x$ and an index $i$,
$n$ times the divide-by-$n$ sample variance of $x$, minus $n - 1$ times that of the $n - 1$ entries
other than $x_i$, is $\frac{n}{n - 1}(x_i - \bar x)^2$.** Each variance is about the mean of its own
entries.

Source: derived here. -/
theorem mul_sampleVar_sub_sampleVar_deleted {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (i : Fin n) :
    n * sampleVar x - (n - 1) * sampleVar (fun j : {j : Fin n // j ≠ i} ↦ x j) =
      n / (n - 1) * (x i - sampleMean x) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcard : (Fintype.card {j : Fin n // j ≠ i} : ℝ) = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq,
      Nat.cast_sub (by omega)]
    norm_num
  have hsum : ∀ f : Fin n → ℝ, ∑ j : {j : Fin n // j ≠ i}, f j = ∑ j, f j - f i := fun f ↦ by
    rw [← Finset.sum_subtype (univ.erase i) (fun j ↦ by simp) f, Finset.sum_erase_eq_sub
      (mem_univ i)]
  have hF := card_mul_sampleVar_eq x (by rw [Fintype.card_fin]; exact hn0)
  have hFi := card_mul_sampleVar_eq (fun j : {j : Fin n // j ≠ i} ↦ x j) (by rw [hcard]; exact hn1)
  rw [Fintype.card_fin] at hF
  rw [hcard, hsum (fun j ↦ x j ^ 2), hsum x] at hFi
  rw [hF, hFi, sampleMean_eq_sum_div, Fintype.card_fin]
  field_simp
  ring

end MathlibExt.Probability.FiniteProbability
