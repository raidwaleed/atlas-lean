/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.SmaleHorseshoe

/-! # Tests for the affine Smale horseshoe map -/

namespace MathlibExtTest.SmaleHorseshoe

open Set WantedExt.Dynamics.SmaleHorseshoeMapWanted

-- The maximal invariant set of an affine horseshoe is compact.
example (lam mu : ℝ) (I J : Fin 2 → Set ℝ) (F : Equiv.Perm Plane)
    (h : IsAffineSmaleHorseshoe lam mu I J F) : IsCompact (maximalInvariantSet F) :=
  (maximal_invariant_compact_invariant lam mu I J F h).1

-- It is `F`-invariant, hence also invariant under `F⁻¹`.
example (lam mu : ℝ) (I J : Fin 2 → Set ℝ) (F : Equiv.Perm Plane)
    (h : IsAffineSmaleHorseshoe lam mu I J F) :
    ⇑F.symm '' maximalInvariantSet F = maximalInvariantSet F := by
  conv_lhs => rw [← (maximal_invariant_compact_invariant lam mu I J F h).2]
  rw [image_image]
  simp

-- It lies in the unit square (the `n = 0` term).
example (F : Equiv.Perm Plane) : maximalInvariantSet F ⊆ unitSquare :=
  (iInter_subset _ (0 : ℤ)).trans (by simp)

/-- The centre `(1/2, 1/2)` of the unit square. -/
private noncomputable abbrev p : Plane := WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- The point `(2, 2)`, outside the unit square. -/
private noncomputable abbrev q : Plane := WithLp.toLp 2 ![2, 2]

-- The hypothesis cannot be dropped: for the (discontinuous) permutation swapping the centre of
-- the square with a point outside it, the centre is not in the maximal invariant set but is a
-- limit of points of it, so that set is not closed, hence not compact.
example : ¬ IsCompact (maximalInvariantSet (Equiv.swap p q)) := by
  intro hc
  have hpq : p ≠ q := by
    intro h
    have := congrArg (fun x : Plane => x 0) h
    norm_num at this
  -- `p ∉ Λ`, since `p` in the image of `S` under the swap would put its preimage `q` in `S`.
  have hp : p ∉ maximalInvariantSet (Equiv.swap p q) := by
    intro hmem
    obtain ⟨y, hy, hyp⟩ := mem_iInter.1 hmem 1
    rw [zpow_one, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hyp
    subst hyp
    norm_num [unitSquare] at hy
  -- The points `(1/2 + t, 1/2)`, `0 < t ≤ 1/4`, are fixed by the swap and lie in `S`, so in `Λ`.
  have hx : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      (WithLp.toLp 2 ![1 / 2 + t, 1 / 2] : Plane) ∈ maximalInvariantSet (Equiv.swap p q) := by
    intro t ht0 ht1
    set x : Plane := WithLp.toLp 2 ![1 / 2 + t, 1 / 2]
    have hxp : x ≠ p := by
      intro h
      have := congrArg (fun x : Plane => x 0) h
      simp [x] at this
      linarith
    have hxq : x ≠ q := by
      intro h
      have := congrArg (fun x : Plane => x 0) h
      simp [x] at this
      linarith
    have hfix : Equiv.swap p q x = x := Equiv.swap_apply_of_ne_of_ne hxp hxq
    refine mem_iInter.2 fun n => ⟨x, ?_, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix n⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [x] <;> linarith
  apply hp
  refine hc.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨_, hx (min (ε / 2) (1 / 4)) (by positivity) (min_le_right _ _), ?_⟩
  rw [EuclideanSpace.dist_eq]
  simp only [one_div, Real.dist_eq, sq_abs, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    sub_add_cancel_left, even_two, Even.neg_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]
  exact (min_le_left _ _).trans_lt (by linarith)

end MathlibExtTest.SmaleHorseshoe
