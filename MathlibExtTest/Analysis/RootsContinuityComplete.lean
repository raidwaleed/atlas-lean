/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RootsContinuityComplete

/-! # Tests for `MathlibExt.Analysis.RootsContinuityComplete` -/

open Polynomial
open MathlibExt.Analysis.RootsContinuityWanted

namespace MathlibExtTest.Analysis.RootsContinuityComplete

/-- Positive nonzero test: for `f = X^2 - 1` (degree `2`, simple roots `1` and `-1`,
separation `‖1 - (-1)‖ / 2 = 1 ≥ 1 / 2`), `exists_pos_delta_roots_disc_card` produces `δ > 0`
such that the perturbed quadratic `g = X^2 - (1 + δ / 2)` has exact multiplicity `1` in
`B(1, 1 / 2)`. -/
theorem test_roots_continuity_positive :
    let f : Polynomial ℂ := X ^ 2 - 1
    ∃ δ : ℝ, 0 < δ ∧
      let g : Polynomial ℂ := X ^ 2 - C (1 + ((δ / 2 : ℝ) : ℂ))
      (g.roots.filter fun w => ‖w - 1‖ < (1 / 2 : ℝ)).card = Polynomial.rootMultiplicity 1 f := by
  let f : Polynomial ℂ := X ^ 2 - 1
  have hfac : f = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
    simp only [f, map_one, map_neg]; ring
  have hdeg : f.natDegree = 2 := by
    rw [hfac, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hroots : f.roots = {(1 : ℂ), (-1 : ℂ)} := by
    rw [hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → (1 / 2 : ℝ) ≤ ‖z - w‖ / 2 := by
    intro z hz w hw hne
    rw [hroots] at hz hw
    simp only [Multiset.mem_cons, Multiset.mem_singleton, Multiset.insert_eq_cons] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (hne rfl).elim
    · norm_num
    · norm_num
    · exact (hne rfl).elim
  rcases exists_pos_delta_roots_disc_card f 2 hdeg (by norm_num) (1 / 2) (by norm_num) hsep with
    ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, ?_⟩
  let g : Polynomial ℂ := X ^ 2 - C (1 + ((δ / 2 : ℝ) : ℂ))
  have hg_deg : g.natDegree = 2 := by
    have h1 : (X ^ 2 : Polynomial ℂ).natDegree = 2 := natDegree_X_pow 2
    have h2 : (C (1 + ((δ / 2 : ℝ) : ℂ))).natDegree < (X ^ 2 : Polynomial ℂ).natDegree := by
      rw [natDegree_C, h1]; norm_num
    rw [show g = X ^ 2 - C (1 + ((δ / 2 : ℝ) : ℂ)) from rfl,
      natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  have hcoeff : ∀ i : ℕ, i ≤ 2 → ‖g.coeff i - f.coeff i‖ < δ := by
    intro i hi
    have hsub : g - f = -C ((δ / 2 : ℝ) : ℂ) := by
      simp only [g, f, map_add, map_one]; ring
    rw [← coeff_sub, hsub, coeff_neg, coeff_C]
    split_ifs
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [norm_neg, norm_zero]; exact hδ
  have h1mem : (1 : ℂ) ∈ f.roots := by rw [hroots]; simp
  exact hprop g hg_deg hcoeff 1 h1mem

/-- Genuine negative boundary test: dropping ONLY the separation hypothesis `hsep` (taking
`f = X^2 - 1` with roots `1` and `-1`, and radius `ε = 3 > ‖1 - (-1)‖ / 2 = 1`), even the
unperturbed polynomial `g = f` has BOTH roots inside `B(1, 3)`, giving count `2 ≠ 1`. -/
theorem test_roots_continuity_negative_no_sep :
    let f : Polynomial ℂ := X ^ 2 - 1
    f.natDegree = 2 ∧
    (1 : ℂ) ∈ f.roots ∧
    (f.roots.filter fun w => ‖w - 1‖ < (3 : ℝ)).card ≠ Polynomial.rootMultiplicity 1 f := by
  let f : Polynomial ℂ := X ^ 2 - 1
  have hfac : f = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
    simp only [f, map_one, map_neg]; ring
  have hdeg : f.natDegree = 2 := by
    rw [hfac, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C]
  have hroots : f.roots = {(1 : ℂ), (-1 : ℂ)} := by
    rw [hfac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  refine ⟨hdeg, by rw [hroots]; simp, ?_⟩
  rw [← Polynomial.count_roots, hroots]
  have h1 : ‖(1 : ℂ) - 1‖ < (3 : ℝ) := by norm_num
  have h2 : ‖(-1 : ℂ) - 1‖ < (3 : ℝ) := by norm_num
  have hne : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  have hfilt : (Multiset.filter (fun w : ℂ => ‖w - 1‖ < (3 : ℝ)) {(1 : ℂ), (-1 : ℂ)}).card = 2 := by
    rw [Multiset.insert_eq_cons,
      Multiset.filter_cons_of_pos (p := fun w : ℂ => ‖w - 1‖ < (3 : ℝ)) {-1} h1,
      Multiset.filter_singleton, ite_eq_left h2]
    rfl
  have hcnt : Multiset.count (1 : ℂ) {(1 : ℂ), (-1 : ℂ)} = 1 := by
    rw [Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton,
      ite_eq_right hne, zero_add]
  rw [hfilt, hcnt]
  norm_num

end MathlibExtTest.Analysis.RootsContinuityComplete
