/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TwoComplexityMax

/-!
# Logarithmic bounds for the `l`-complexity

Proves `MathlibExt.NumberTheory.TwoComplexityWanted.logb_le_complexityL_le`: for any `l > 1`
and any positive multiple `n` of `l`, `Real.logb l n ≤ complexityL l n ≤ l * Real.logb l n - 1`.
The lower bound follows from `canBuild_max` (`n ≤ l ^ k`), and the upper bound follows by strong
induction on `n` via base-`l` division `n = l * (l * q') + l * r`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.TwoComplexityWanted

/-- Every positive multiple `l * q` can be built from `q` copies of `l` by repeated addition. -/
private theorem canBuild_mul_self (l q : ℕ) (hq : 1 ≤ q) : CanBuild l q (l * q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hq0 : q = 0
    · subst hq0
      simpa using (CanBuild.base (l := l))
    · have hih := ih (by omega)
      have heq : l * (q + 1) = l * q + l := by ring
      rw [heq]
      exact hih.add CanBuild.base

private theorem exists_canBuild_le_logb (l n : ℕ) (hl : 1 < l) (hln : l ∣ n) (hn : 1 ≤ n) :
    ∃ k : ℕ, CanBuild l k n ∧ (k : ℝ) ≤ l * Real.logb l n - 1 := by
  have hl_real : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl_ne : (l : ℝ) ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨q, rfl⟩ := hln
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    by_cases hq_lt : q < l
    · refine ⟨q, canBuild_mul_self l q hq_pos, ?_⟩
      have hlog_mul :
          Real.logb (l : ℝ) ((l * q : ℕ) : ℝ) = 1 + Real.logb (l : ℝ) (q : ℝ) := by
        rw [Nat.cast_mul,
          Real.logb_mul hl_ne (by exact_mod_cast (show q ≠ 0 by omega)),
          Real.logb_self_eq_one hl_real]
      have hlog_nonneg : 0 ≤ Real.logb (l : ℝ) (q : ℝ) :=
        Real.logb_nonneg hl_real (by exact_mod_cast hq_pos)
      have hql : (q : ℝ) ≤ (l : ℝ) - 1 := by
        have : q + 1 ≤ l := hq_lt
        have hcast : (q : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast this
        linarith
      rw [hlog_mul]
      nlinarith
    · let q' := q / l
      let r := q % l
      have hq'_pos : 1 ≤ q' := Nat.div_pos (by omega) (by omega)
      have hr_lt : r < l := Nat.mod_lt q (by omega)
      have hdiv : q = l * q' + r := (Nat.div_add_mod q l).symm
      let m := l * q'
      have hm_lt : m < l * q := by
        have : q' < q := Nat.div_lt_self (by omega) hl
        exact Nat.mul_lt_mul_of_pos_left this (by omega)
      have hm_pos : 1 ≤ m := by
        have : 1 * 1 ≤ l * q' := Nat.mul_le_mul (by omega) hq'_pos
        simpa [m] using this
      have hlm_le : l * m ≤ l * q := by
        have : l * q' ≤ q := by omega
        exact Nat.mul_le_mul_left l this
      have hlog_step :
          1 + Real.logb (l : ℝ) (m : ℝ) ≤ Real.logb (l : ℝ) ((l * q : ℕ) : ℝ) := by
        calc
          1 + Real.logb (l : ℝ) (m : ℝ) = Real.logb (l : ℝ) ((l : ℝ) * (m : ℝ)) := by
            rw [Real.logb_mul hl_ne (by exact_mod_cast (show m ≠ 0 by omega)),
              Real.logb_self_eq_one hl_real]
          _ ≤ Real.logb (l : ℝ) ((l * q : ℕ) : ℝ) := by
            apply Real.logb_le_logb_of_le hl_real
            · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
              positivity
            · exact_mod_cast hlm_le
      obtain ⟨k, hk, hbound⟩ := ih m hm_lt ⟨q', rfl⟩ hm_pos
      by_cases hr0 : r = 0
      · have heq : l * q = l * m := by
          dsimp only [m]
          rw [hdiv, hr0, add_zero]
        refine ⟨1 + k, ?_, ?_⟩
        · rw [heq]
          exact CanBuild.base.mul hk
        · push_cast at hlog_step ⊢
          nlinarith
      · have hr_pos : 1 ≤ r := by omega
        have heq : l * q = l * m + l * r := by
          dsimp only [m]
          rw [hdiv, Nat.mul_add]
        have hr_le : (r : ℝ) ≤ (l : ℝ) - 1 := by
          have : r + 1 ≤ l := hr_lt
          have hcast : (r : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast this
          linarith
        refine ⟨1 + k + r, ?_, ?_⟩
        · rw [heq]
          exact (CanBuild.base.mul hk).add (canBuild_mul_self l r hr_pos)
        · push_cast at hlog_step ⊢
          nlinarith

/-- **Logarithmic bounds for the $l$-complexity.** Write $\|n\|_l$ for the $l$-complexity of
$n$. Let $l > 1$ be a natural number and let $n$ be a positive multiple of $l$. Then
$\log_l n \le \|n\|_l \le l \log_l n - 1$, where $\log_l$ is the real logarithm to base $l$.

Source: Pengcheng Zhang, "The 2-Complexity of Even Positive
Integers", Proposition 1. -/
public theorem logb_le_complexityL_le (l n : ℕ) (hl : 1 < l)
    (hln : l ∣ n) (hn : 1 ≤ n) :
    Real.logb l n ≤ (complexityL l n : ℝ) ∧
      (complexityL l n : ℝ) ≤ l * Real.logb l n - 1 := by
  obtain ⟨k, hk, hbound⟩ := exists_canBuild_le_logb l n hl hln hn
  refine ⟨?_, ?_⟩
  swap
  · exact (show (complexityL l n : ℝ) ≤ k by exact_mod_cast complexityL_min_le hk).trans hbound
  have hmin := complexityL_spec ⟨k, hk⟩
  have hmax := (canBuild_max l (complexityL l n) hl hmin.one_le).2 n hmin
  have hl_real : (1 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  calc
    Real.logb l n ≤ Real.logb l ((l : ℝ) ^ complexityL l n) :=
      Real.logb_le_logb_of_le hl_real (by exact_mod_cast hn) (by exact_mod_cast hmax)
    _ = (complexityL l n : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one hl_real, mul_one]

end MathlibExt.NumberTheory.TwoComplexityWanted
