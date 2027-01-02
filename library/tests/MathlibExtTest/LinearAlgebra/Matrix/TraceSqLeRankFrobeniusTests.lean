/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.TraceSqLeRankFrobenius
import Mathlib.Tactic

/-!
# Tests for the square of the trace against the rank and the Frobenius norm

* The identity matrix of size two attains the bound: $2^2 = 2 \cdot 2$. This example assumes
  nothing.
* Columns in a line: the square of the diagonal sum is at most the sum of the squared entries.
  This example assumes a finite index set and two real vectors $v$ and $s$, the columns being
  $s_j v$.
-/

namespace MathlibExtTest.TraceSqLeRankFrobenius

open MathlibExt.LinearAlgebra.TraceSqLeRankFrobenius Module

/-- For the real identity matrix $M$ of size two,
$(\operatorname{tr} M)^2 = \operatorname{rank}(M) \sum_{k,j} M_{kj}^2$, both sides being $4$: the
bound is attained. -/
example : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 =
    (1 : Matrix (Fin 2) (Fin 2) ℝ).rank * ∑ k, ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) k j ^ 2 := by
  rw [Matrix.rank_one, Matrix.trace_one]
  simp [Matrix.one_apply]
  norm_num

/-- For a finite index set and real vectors $v$ and $s$, the matrix whose column $j$ is
$s_jv$ has the square of its diagonal sum at most the sum of the squares of its entries. -/
example {ι : Type*} [Fintype ι] (v : ι → ℝ) (s : ι → ℝ) :
    (∑ j, s j * v j) ^ 2 ≤ ∑ j, ∑ k, (s j * v k) ^ 2 := by
  have h := sq_sum_diag_le_finrank_mul (ℝ ∙ v) (fun j k => s j * v k)
    fun j => Submodule.mem_span_singleton.2 ⟨s j, by funext k; simp [smul_eq_mul]⟩
  have hr : (finrank ℝ (ℝ ∙ v) : ℝ) ≤ 1 := by
    have := finrank_span_le_card (R := ℝ) ({v} : Set (ι → ℝ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    exact_mod_cast this
  have hS : 0 ≤ ∑ j, ∑ k, (s j * v k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

end MathlibExtTest.TraceSqLeRankFrobenius
