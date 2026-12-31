/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Field

/-!
# Real two-row matrices from half-circle directions

For `j∈Fin n`, the two real frame entries are `F_n(0,j)=cos(πj/n)/√n` and
`F_n(1,j)=sin(πj/n)/√n`. For `n≥2`, the row Gram matrix is `(1/2)I₂`. For `n>0`, each column has
squared Euclidean norm `1/n`.

The formula defines a total two-row matrix for every n. The case `n=0` has no columns,
and `n=1` has only the column `(1,0)`; neither is a frame for ℝ². For `n≥2`, the columns
form an equal-norm tight frame for ℝ². The half-circle tight-frame formulas in this range
are stated in arXiv 2608.08836, equations (21)–(23).
-/

@[expose] public section

namespace Real

open Finset

/-- **Real two-row matrix of equally spaced half-circle directions.** For every `n∈ℕ`,
`regularTwoFrame n` has entries `cos(πj/n)/√n` in row zero and `sin(πj/n)/√n` in row one,
for `j∈Fin n`. Its columns form a tight frame for ℝ² when `n≥2`. The total definition also
includes the empty matrix at `n=0` and the single column `(1,0)` at `n=1`, which are not
frames for ℝ². -/
public noncomputable def regularTwoFrame (n : ℕ) : Fin 2 → Fin n → ℝ :=
  fun r j =>
    if r.val = 0 then
      Real.cos (Real.pi * (j.val : ℝ) / (n : ℝ)) / Real.sqrt (n : ℝ)
    else
      Real.sin (Real.pi * (j.val : ℝ) / (n : ℝ)) / Real.sqrt (n : ℝ)

/-- For `n≥2`, the cosines and the sines of the doubled angles `2(πj/n)`, `j∈Fin n`, both sum to
zero. -/
private lemma sum_cos_sin_two_mul_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin n, Real.cos (2 * (Real.pi * (j.val : ℝ) / (n : ℝ))) = 0 ∧
      ∑ j : Fin n, Real.sin (2 * (Real.pi * (j.val : ℝ) / (n : ℝ))) = 0 := by
  have hne : Real.sin (2 * Real.pi / n / 2) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero]
    exact div_lt_self Real.pi_pos (by exact_mod_cast hn)
  have hz : Real.sin (n * (2 * Real.pi / n) / 2) = 0 := by
    rw [show n * (2 * Real.pi / n) / 2 = Real.pi by field_simp, Real.sin_pi]
  have e (i : ℕ) : 2 * (Real.pi * i / n) = 2 * Real.pi / n * i + 0 := by ring
  have hc := Real.sin_mul_sum_cos n (2 * Real.pi / n) 0
  have hs := Real.sin_mul_sum_sin n (2 * Real.pi / n) 0
  rw [hz, zero_mul] at hc hs
  simp only [e, Fin.sum_univ_eq_sum_range (fun i => Real.cos (2 * Real.pi / n * i + 0)),
    Fin.sum_univ_eq_sum_range (fun i => Real.sin (2 * Real.pi / n * i + 0))]
  exact ⟨(mul_eq_zero.mp hc).resolve_left hne, (mul_eq_zero.mp hs).resolve_left hne⟩

/-- **Half-identity Gram matrix of the regular real two-frame.** For `n≥2` and rows `r,s∈Fin
2`, `Σ_j< n F_n(r,j)F_n(s,j)=1/2` when `r=s` and zero otherwise, where
`F_n=regularTwoFrame n`. -/
public theorem regularTwoFrame_gram (n : ℕ) (hn : 2 ≤ n) (r s : Fin 2) :
    (∑ j : Fin n, regularTwoFrame n r j * regularTwoFrame n s j) =
      if r = s then 1 / 2 else 0 := by
  obtain ⟨hc, hs⟩ := sum_cos_sin_two_mul_eq_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsc (x : ℝ) : Real.sin x * Real.cos x = Real.sin (2 * x) / 2 := by
    rw [Real.sin_two_mul]; ring
  fin_cases r <;> fin_cases s <;>
    simp [regularTwoFrame, div_mul_div_comm, div_pow, ← Finset.sum_div, ← sq, Real.cos_sq,
      Real.sin_sq_eq_half_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_comm (Real.cos _) (Real.sin _), hsc, hc, hs, hn0]

/-- **Reciprocal column squared norm of the regular real two-row matrix.** For `n>0`, each
column `j∈Fin n` satisfies `Σ_r∈Fin 2 (regularTwoFrame n r j)²=1/n`. This includes `n=1`;
the columns form a tight frame for ℝ² only when `n≥2`. -/
public theorem regularTwoFrame_row_norm (n : ℕ) (hn : 0 < n) (j : Fin n) :
    (∑ r : Fin 2, (regularTwoFrame n r j) ^ 2) = 1 / (n : ℝ) := by
  simp only [Fin.sum_univ_two, regularTwoFrame, Fin.val_zero, Fin.val_one, one_ne_zero, ite_true,
    ite_false, div_pow, Real.sq_sqrt n.cast_nonneg]
  field_simp
  exact Real.cos_sq_add_sin_sq _

end Real
