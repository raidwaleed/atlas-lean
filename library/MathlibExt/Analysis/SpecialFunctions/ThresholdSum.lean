/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The threshold sum for second quotients of polynomials

The finite sum in the threshold equation is attributed to K. Bielenova, H. Nazarenko,
and A. Vishnyakova (not read; unverified). The estimates below are derived here.
-/

open Finset

namespace MathlibExt

/-- **Continuity and strict decrease of the threshold sum.** For an integer $r\ge 1$,
$S_r(x)=\sum_{j=1}^r x^{-j^2/2}$ is continuous and strictly decreasing on $(0,\infty)$. -/
public theorem threshold_continuous_strictAnti (r : ℕ) (hr : 1 ≤ r) :
    let S := fun x : ℝ ↦ ∑ j ∈ Icc 1 r, x ^ (-(j : ℝ) ^ 2 / 2)
    ContinuousOn S (Set.Ioi 0) ∧ StrictAntiOn S (Set.Ioi 0) := by
  intro S
  constructor
  · refine continuousOn_finsetSum _ fun j _ ↦ ?_
    exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
  · intro x hx y _ hxy
    refine sum_lt_sum_of_nonempty (nonempty_Icc.mpr hr) fun j hj ↦ ?_
    have hj' : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
    apply Real.rpow_lt_rpow_of_neg hx hxy
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hj')) (by norm_num)

-- At a square, the exponent of the reciprocal is a natural number.
private lemma threshold_term_sq {b : ℝ} (hb : 0 ≤ b) (j : ℕ) :
    (b ^ 2) ^ (-(j : ℝ) ^ 2 / 2) = b⁻¹ ^ (j ^ 2) := by
  rw [← Real.rpow_natCast_mul hb, inv_pow, ← Real.rpow_natCast b, ← Real.rpow_neg hb]
  congr 1
  push_cast
  ring

/-- **Values of the threshold sum at 1, 4 and 9.** For $r\ge 1$ and
$S_r(x)=\sum_{j=1}^r x^{-j^2/2}$, we have $S_r(1)=r>1/2$ and
$S_r(9)\le (1-3^{-r})/2<1/2$. Also $S_r(4)\ge 1/2$, with equality exactly when $r=1$. -/
public theorem threshold_values_one_four_nine (r : ℕ) (hr : 1 ≤ r) :
    let S := fun x : ℝ ↦ ∑ j ∈ Icc 1 r, x ^ (-(j : ℝ) ^ 2 / 2)
    S 1 = r ∧ 1 / 2 < S 1 ∧ S 9 ≤ (1 - ((3 : ℝ) ^ r)⁻¹) / 2 ∧
      (1 - ((3 : ℝ) ^ r)⁻¹) / 2 < 1 / 2 ∧ 1 / 2 ≤ S 4 ∧ (S 4 = 1 / 2 ↔ r = 1) := by
  intro S
  have h1 : S 1 = r := by simp [S, Nat.card_Icc]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1) (by exact_mod_cast hr)
  · calc
      S 9 ≤ ∑ j ∈ Icc 1 r, (3 : ℝ)⁻¹ ^ j := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, threshold_term_sq (by norm_num)]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_self_pow (by decide) j)
      _ = (1 - ((3 : ℝ) ^ r)⁻¹) / 2 := by
        rw [← Ico_add_one_right_eq_Icc, geom_sum_Ico' (by norm_num : (3 : ℝ)⁻¹ ≠ 1)
          (by omega), pow_one, pow_succ, inv_pow]
        ring
  · exact div_lt_div_of_pos_right (sub_lt_self _ (by positivity)) (by norm_num)
  · have hfirst : (∑ j ∈ Icc (1 : ℕ) 1, (4 : ℝ) ^ (-(j : ℝ) ^ 2 / 2)) = 1 / 2 := by
      rw [Icc_self, sum_singleton, show (4 : ℝ) = 2 ^ 2 by norm_num,
        threshold_term_sq (by norm_num)]
      norm_num
    rcases hr.eq_or_lt with h | h
    · subst r
      exact ⟨hfirst.ge, iff_of_true hfirst rfl⟩
    -- The second summand makes the inequality strict as soon as it occurs.
    have hlt : 1 / 2 < S 4 := by
      rw [← hfirst]
      refine sum_lt_sum_of_subset (Icc_subset_Icc le_rfl hr) (i := 2)
        (mem_Icc.mpr ⟨by decide, h⟩) (by simp) (by positivity) ?_
      exact fun _ _ _ ↦ by positivity
    exact ⟨hlt.le, iff_of_false hlt.ne' h.ne'⟩

end MathlibExt
