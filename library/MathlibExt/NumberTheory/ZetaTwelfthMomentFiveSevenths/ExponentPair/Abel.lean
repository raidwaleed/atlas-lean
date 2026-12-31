/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summation by parts

If real weights have absolute value at most `R` and variation at most `V`, the norm of the
weighted sum of complex numbers is at most `(R + V)` times the largest norm of a partial sum of
the complex numbers.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset

/- Summation by parts with a real weight of bounded size and variation. -/
public lemma norm_sum_mul_le {N : ℕ} (φ : ℕ → ℝ) (f : ℕ → ℂ) {R V K : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ j < N, |φ j| ≤ R) (hV : ∑ j ∈ range (N - 1), |φ (j + 1) - φ j| ≤ V)
    (hK : ∀ n ≤ N, ‖∑ j ∈ range n, f j‖ ≤ K) :
    ‖∑ j ∈ range N, (φ j : ℂ) * f j‖ ≤ (R + V) * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  have hV0 : 0 ≤ V := (sum_nonneg fun j _ => abs_nonneg _).trans hV
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp only [range_zero, sum_empty, norm_zero]; positivity
  have he : ∑ j ∈ range N, (φ j : ℂ) * f j = ∑ j ∈ range N, φ j • f j := by
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.real_smul]
  rw [he, Finset.sum_range_by_parts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |φ (N - 1)| * ‖∑ i ∈ range N, f i‖ ≤ R * K :=
    mul_le_mul (hR _ (by omega)) (hK N le_rfl) (norm_nonneg _) hR0
  have h2 : ‖∑ i ∈ range (N - 1), (φ (i + 1) - φ i) • ∑ j ∈ range (i + 1), f j‖ ≤ V * K := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (N - 1), ‖(φ (i + 1) - φ i) • ∑ j ∈ range (i + 1), f j‖
        ≤ ∑ i ∈ range (N - 1), |φ (i + 1) - φ i| * K := by
          refine sum_le_sum fun i hi => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hK _ (by rw [mem_range] at hi; omega)) (abs_nonneg _)
      _ = (∑ i ∈ range (N - 1), |φ (i + 1) - φ i|) * K := by rw [sum_mul]
      _ ≤ V * K := mul_le_mul_of_nonneg_right hV hK0
  linarith

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
