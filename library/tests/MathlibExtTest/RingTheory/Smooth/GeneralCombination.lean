/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Smooth.GeneralCombination
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Tests for smooth quotients by a general linear combination

Over a field of characteristic zero, some translate `f - a` of a function `f` on a smooth affine
scheme by a constant has a smooth zero locus. This is the case of the elements `1` and `f`.
-/

@[expose] public section

open MvPolynomial

namespace MathlibExt.RingTheory

universe u

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

-- The coefficient of `f` can be chosen different from zero.
private theorem exists_smooth_quotient (f : A) : ∃ c : Fin 2 → k, c 1 ≠ 0 ∧
    Algebra.Smooth k (A ⧸ Ideal.span {∑ i, c i • (![1, f] : Fin 2 → A) i}) := by
  obtain ⟨P, hP₀, hP⟩ := exists_forall_smooth_quotient_sum_smul (k := k) (![1, f] : Fin 2 → A)
    ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, rfl⟩))
  obtain ⟨c, hc⟩ : ∃ c, eval c (X 1 * P) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (X_ne_zero 1) hP₀
      (MvPolynomial.funext fun c ↦ (h c).trans (map_zero _).symm)
  rw [map_mul, eval_X] at hc
  exact ⟨c, left_ne_zero_of_mul hc, (hP c (right_ne_zero_of_mul hc)).1⟩

example (f : A) : ∃ a : k, Algebra.Smooth k (A ⧸ Ideal.span {f - algebraMap k A a}) := by
  obtain ⟨c, hc₁, hc⟩ := exists_smooth_quotient (k := k) f
  refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
  have h : ∑ i, c i • (![1, f] : Fin 2 → A) i =
      algebraMap k A (c 1) * (f - algebraMap k A (-(c 1)⁻¹ * c 0)) := by
    rw [Fin.sum_univ_two, mul_sub, ← map_mul, neg_mul, mul_neg, mul_inv_cancel_left₀ hc₁, map_neg,
      sub_neg_eq_add, Algebra.smul_def, Algebra.smul_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    exact add_comm _ _
  rwa [h, Ideal.span_singleton_mul_left_unit ((IsUnit.mk0 _ hc₁).map _)] at hc

end MathlibExt.RingTheory
