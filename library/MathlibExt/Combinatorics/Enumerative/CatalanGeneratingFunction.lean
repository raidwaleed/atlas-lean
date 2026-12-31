/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Catalan.Bounds

@[expose] public section

open scoped Topology

namespace MetaMathlibExt.CatalanGeneratingFunction

section

/-- For every real `t` and `n : ℕ`, `‖catalan n * t ^ n‖ ≤ (4 * |t|) ^ n`. -/
private theorem catalan_norm_mul_pow_le (t : ℝ) (n : ℕ) :
    ‖(catalan n : ℝ) * t ^ n‖ ≤ (4 * |t|) ^ n := by
  have hc : (0 : ℝ) ≤ (catalan n : ℝ) := by positivity
  have hcat : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast catalan_le_four_pow n
  calc ‖(catalan n : ℝ) * t ^ n‖ = (catalan n : ℝ) * |t| ^ n := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_nonneg hc]
    _ ≤ 4 ^ n * |t| ^ n :=
        mul_le_mul_of_nonneg_right hcat (pow_nonneg (abs_nonneg _) _)
    _ = (4 * |t|) ^ n := (mul_pow _ _ _).symm

/-- For a real `x` with `|x| < 1/4`, the geometric series `∑ (4 * |x|) ^ n` is summable. -/
private theorem summable_four_mul_abs_pow (x : ℝ) (hx : |x| < 1 / 4) :
    Summable (fun n : ℕ => (4 * |x|) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by linarith)

private theorem catalan_summable_norm (t : ℝ) (ht : |t| < 1 / 4) :
    Summable (fun n : ℕ => ‖(catalan n : ℝ) * t ^ n‖) :=
  Summable.of_norm_bounded (summable_four_mul_abs_pow t ht)
    (fun n => (norm_norm _).trans_le (catalan_norm_mul_pow_le t n))

private theorem catalan_summable (t : ℝ) (ht : |t| < 1 / 4) :
    Summable (fun n : ℕ => (catalan n : ℝ) * t ^ n) :=
  (catalan_summable_norm t ht).of_norm

private theorem catalan_fiber_eq (t : ℝ) (n : ℕ) :
    (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((catalan kl.1 : ℝ) * t ^ kl.1) * ((catalan kl.2 : ℝ) * t ^ kl.2))
      = (catalan (n + 1) : ℝ) * t ^ n := by
  rw [catalan_succ', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun kl hkl => ?_)
  have hkl2 : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  have htp : t ^ n = t ^ kl.1 * t ^ kl.2 := by rw [← pow_add, hkl2]
  rw [Nat.cast_mul, htp, mul_mul_mul_comm]

private theorem catalan_fun_eq (t : ℝ) (ht : |t| < 1 / 4) :
    (∑' n : ℕ, (catalan n : ℝ) * t ^ n) =
      1 + t * ((∑' n : ℕ, (catalan n : ℝ) * t ^ n)
        * (∑' n : ℕ, (catalan n : ℝ) * t ^ n)) := by
  have hn := catalan_summable_norm t ht
  -- Match the Cauchy product with the tail after the constant term.
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn, ← tsum_mul_left]
  rw [(catalan_summable t ht).tsum_eq_zero_add, catalan_zero, Nat.cast_one, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun n => ?_
  rw [catalan_fiber_eq, pow_succ', mul_left_comm]

private theorem catalan_continuousOn (x : ℝ) (hx : |x| < 1 / 4) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, (catalan n : ℝ) * t ^ n) (Set.uIcc 0 x) := by
  refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn)
    (summable_four_mul_abs_pow x hx) (fun n t ht => ?_)
  have habs : |t| ≤ |x| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc ht
  calc ‖(catalan n : ℝ) * t ^ n‖ ≤ (4 * |t|) ^ n := catalan_norm_mul_pow_le t n
    _ ≤ (4 * |x|) ^ n := by gcongr

/-- **Closed form of the Catalan generating function.** Let $C_n$ be the $n$th Catalan number.
For every real number $x$ with $|x| < 1/4$ and $x \neq 0$,
$$
\sum_{n=0}^{\infty} C_n x^n = \frac{1 - \sqrt{1 - 4x}}{2x}.
$$

The hypothesis $x \neq 0$ excludes the removable singularity of the right-hand side at $x = 0$.

Proves `Wanted` entry `catalan_generating_function_sqrt`.

Source: Paul Barry, "A Note on a Family of Generalized Pascal Matrices Defined by
Riordan Arrays", Journal of Integer Sequences 16 (2013), Article 13.5.4, proposition
lines 380–388, <https://cs.uwaterloo.ca/journals/JIS/VOL16/Barry2/barry231.tex>.
Complete-source SHA-256 `2d55112a4e158236133ce50b992c0a6eb75ceb48446695581e4dbe8e35879161`;
normalized proposition-span SHA-256
`d350c0634eccfd92e38924751b09c94be26086fca3c50da195c8a353910dc759`.
Mathlib has `PowerSeries.catalanSeries` and its quadratic functional equation, but its
source file explicitly lists the square-root closed form as a TODO; this theorem records
the analytic closed form rather than duplicating the formal series definition.
-/
theorem catalan_generating_function_sqrt (x : ℝ) (hx : |x| < 1 / 4)
    (hx0 : x ≠ 0) :
    ∑' n : ℕ, (catalan n : ℝ) * x ^ n =
      (1 - Real.sqrt (1 - 4 * x)) / (2 * x) := by
  let S (t : ℝ) := ∑' n : ℕ, (catalan n : ℝ) * t ^ n
  let y (t : ℝ) := 1 - 2 * t * S t
  have hsq (t : ℝ) (ht : |t| < 1 / 4) : y t ^ 2 = 1 - 4 * t := by
    have h : S t = 1 + t * (S t * S t) := catalan_fun_eq t ht
    dsimp only [y]
    linear_combination -4 * t * h
  -- Since y starts at 1 and its square stays positive, it cannot change sign.
  have hcont : ContinuousOn y (Set.uIcc 0 x) :=
    continuousOn_const.sub
      ((continuousOn_const.mul continuousOn_id).mul (catalan_continuousOn x hx))
  have hpos : 0 < y x := by
    refine lt_of_not_ge fun hle => ?_
    have hmem : 0 ∈ Set.uIcc (y 0) (y x) := Set.mem_uIcc.mpr (.inr ⟨hle, by simp [y]⟩)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc hcont hmem
    have habs : |t| ≤ |x| := by simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc ht
    have h := hsq t (habs.trans_lt hx)
    rw [ht0, zero_pow two_ne_zero] at h
    linarith [le_abs_self t]
  rw [← hsq x hx, Real.sqrt_sq hpos.le, eq_div_iff (mul_ne_zero two_ne_zero hx0)]
  change S x * (2 * x) = 1 - (1 - 2 * x * S x)
  ring

end

end MetaMathlibExt.CatalanGeneratingFunction
