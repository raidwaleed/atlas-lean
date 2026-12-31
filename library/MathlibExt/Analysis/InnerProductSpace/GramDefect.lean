/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # A Gram estimate for finite combinations of unit vectors -/

namespace MathlibExt

open Finset
open scoped InnerProductSpace

/-- For a finite family of unit vectors in a real or complex inner product space, the absolute
error in replacing the squared norm of a linear combination by the sum of squared coefficient
norms is at most the squared maximum coefficient norm times the sum of the absolute inner
products over all ordered pairs of distinct indices. The sup norm `‖a‖` is zero for the empty
family. The vectors need not be orthogonal. -/
public theorem gram_defect_off_diagonal {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (n : ℕ) (v : Fin n → H) (a : Fin n → 𝕜) (hv : ∀ j, ‖v j‖ = 1) :
    |‖∑ j, a j • v j‖ ^ 2 - ∑ j, ‖a j‖ ^ 2| ≤
      ‖a‖ ^ 2 * ∑ i, ∑ j ∈ univ.erase i, ‖⟪v i, v j⟫_𝕜‖ := by
  have hoff : ((‖∑ j, a j • v j‖ ^ 2 - ∑ j, ‖a j‖ ^ 2 : ℝ) : 𝕜) =
      ∑ i, ∑ j ∈ univ.erase i, ⟪a i • v i, a j • v j⟫_𝕜 := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
      sum_inner, RCLike.ofReal_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_erase_eq_sub (mem_univ i), inner_self_eq_norm_sq_to_K, norm_smul,
      hv i, mul_one, RCLike.ofReal_pow]
  rw [← RCLike.norm_ofReal (K := 𝕜), hoff, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, norm_mul, norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm a j)
    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

end MathlibExt
