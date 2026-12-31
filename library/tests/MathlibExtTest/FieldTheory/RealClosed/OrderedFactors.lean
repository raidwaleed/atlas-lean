/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.RealClosed.OrderedFactors
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum

open MathlibExt Polynomial Set

-- With no roots the linear family is empty. The degree forces zero quadratics for 1
-- and exactly one for X² + 1.
example (f : ℝ[X]) (hf : f = 1 ∨ f = X ^ 2 + 1) :
    ∃ (c : ℝ) (s : ℕ) (p q : Fin s → ℝ), f.natDegree = s * 2 ∧
      f = C c * ∏ j, ((X - C (p j)) ^ 2 + C (q j ^ 2)) := by
  have hn (t : ℝ) : f.eval t ≠ 0 := by
    rcases hf with rfl | rfl
    · simp
    · simpa using (add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one).ne'
  have hf0 : f ≠ 0 := by rintro rfl; exact hn 0 (by simp)
  obtain ⟨c, r, s, a, p, q, hc, _, he, hp, hr⟩ := real_closed_positive_quadratic_factors f hf0
  have : IsEmpty (Fin r) := ⟨fun i => hn (a i) ((hr _).mpr ⟨i, rfl⟩)⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at he
  refine ⟨c, s, p, q, ?_, he⟩
  rw [he, natDegree_C_mul hc, natDegree_prod _ _]
  · simp only [natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro j _ h
    have h0 := congrArg (eval (0 : ℝ)) h
    exact (hp 0 j).ne' (by simpa using h0)

-- The open interval may exclude a root at each endpoint.
example : ∀ t ∈ Ioo (0 : ℝ) 1, (X * (X - 1) : ℝ[X]).eval t < 0 := by
  have h := (real_closed_sign_interval (X * (X - 1) : ℝ[X])).1 (Ioo 0 1) ordConnected_Ioo
    (fun t ht => by simpa using mul_ne_zero ht.1.ne' (sub_ne_zero.mpr ht.2.ne))
  refine h.resolve_left fun hpos => ?_
  have := hpos (1 / 2) (by norm_num)
  norm_num at this

example : ∃ t ∈ Ioo (0 : ℝ) 2, (X ^ 2 - 2 : ℝ[X]).eval t = 0 := by
  exact (real_closed_sign_interval _).2 0 2 (by norm_num) (by norm_num)
