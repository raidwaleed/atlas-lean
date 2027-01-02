/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.StraightSide
import Mathlib.Tactic.NormNum

open MathlibExt Complex
open scoped ComplexConjugate

-- A ray arriving from the lower half-plane returns there after reflection in the real axis.
example (t : ℝ) (ht : 0 < t) (ht' : t < 2) : (t • (-I)).im < 0 := by
  let U := {z : ℂ | z.im < 0}
  have h := reflection_inward_straight_side U 0 1 I 2 (-1) one_ne_zero (by norm_num)
    (.inl rfl) (by intro w _; simp [U]) I_ne_zero
    ⟨1, one_pos, by norm_num, by simp [U]⟩
  have hmem := h.2.2.2 t ht (by simpa using ht')
  rw [h.2.1] at hmem
  simpa [U] using hmem

-- The opposite side, with nonunit wall direction and speed.
example (t : ℝ) (ht : 0 < t) (htr : t < 3) : 0 < (t • ((2 : ℂ) * I)).im := by
  let U := {z : ℂ | 0 < z.im}
  let d : ℂ := -(2 * I)
  have hd : ‖d‖ = 2 := by simp [d]
  have hside (w : ℂ) (_ : ‖w - 0‖ < 6) : w ∈ U ↔ 0 < (1 : ℝ) * ((w - 0) / 2).im := by
    simp [U]
  have h := reflection_inward_straight_side U 0 2 d 6 1 (by norm_num) (by norm_num)
    (.inr rfl) hside (norm_ne_zero_iff.mp (by rw [hd]; norm_num))
    ⟨1, one_pos, by rw [hd]; norm_num, by norm_num [U, d]⟩
  have hmem := h.2.2.2 t ht (by rw [hd]; norm_num; exact htr)
  have hconj : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  have hd' : conj d = 2 * I := by
    unfold d
    rw [map_neg, map_mul, hconj, Complex.conj_I, mul_neg, neg_neg]
  rw [h.2.1, hconj, div_self (by norm_num : (2 : ℂ) ≠ 0), one_mul, zero_add, hd'] at hmem
  exact hmem

-- Reflection across the diagonal sends 1 to i, not to its conjugate or its negative.
example :
    let e := (1 : ℂ) + I
    let v := (2 * inner ℝ (1 : ℂ) e / inner ℝ e e) • e - 1
    v = I ∧ ∀ t : ℝ, 0 < t → t < 2 → t • I ∈ {z : ℂ | z.re < z.im} := by
  intro e v
  let U := {z : ℂ | z.re < z.im}
  have he : e ≠ 0 := by
    intro hz
    simpa [e] using congrArg Complex.re hz
  have hside (w : ℂ) (_ : ‖w - 0‖ < 2) : w ∈ U ↔ 0 < (1 : ℝ) * ((w - 0) / e).im := by
    rw [one_mul, sub_zero, Complex.div_im, show e.re = 1 by simp [e],
      show e.im = 1 by simp [e], mul_one, mul_one, ← sub_div,
      div_pos_iff_of_pos_right (Complex.normSq_pos.mpr he), sub_pos]
    rfl
  have h := reflection_inward_straight_side U 0 e 1 2 1 he (by norm_num) (.inr rfl)
    hside one_ne_zero ⟨1, one_pos, by norm_num, by simp [U]⟩
  have hv : v = I := by
    refine h.2.1.trans ?_
    rw [map_one, mul_one, div_eq_iff (by simp [he] : conj e ≠ 0)]
    unfold e
    rw [map_add, map_one, Complex.conj_I, mul_add, mul_one, mul_neg, I_mul_I, neg_neg, add_comm]
  refine ⟨hv, fun t ht htr ↦ ?_⟩
  have hmem := h.2.2.2 t ht (by simpa using htr)
  change 0 + t • v ∈ U at hmem
  rw [zero_add, hv] at hmem
  exact hmem
