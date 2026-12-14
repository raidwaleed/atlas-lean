/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.SymmedianPointMinimizer
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Geometry.Euclidean.SymmedianPointMinimizer`

1. Positive nonzero test (`test_symmedianPointMinimizer_right_triangle`):
   applies `symmedianPointMinimizer_wanted` to the 3-4-5 right triangle
   $A = 0, B = 3, C = 4i$ in $\mathbb{C}$, obtaining the unique minimizer $K$ on all three
   symmedians and verifying strictly smaller squared-distance sum than at vertex $A$
   ($f(K) < f(A)$ with $A \ne K$).
2. Genuine negative boundary test (`test_boundary_collinear_points_no_unique_minimizer`):
   drops only `hABC : AffineIndependent ℝ ![A, B, C]` by taking collinear points
   $A = 0, B = 1, C = 2 \in \mathbb{C}$, where every point on the real axis achieves $f(X) = 0$,
   so no unique global minimizer exists.
-/

namespace MathlibExtTest.Geometry.Euclidean.SymmedianPointMinimizer

open MathlibExt.Geometry.SymmedianPointMinimizerWanted

/-- Positive nonzero test: `symmedianPointMinimizer_wanted` on the 3-4-5 right triangle
$A = 0, B = 3, C = 4i$ in $\mathbb{C}$. -/
theorem test_symmedianPointMinimizer_right_triangle :
    let A : ℂ := 0
    let B : ℂ := 3
    let C : ℂ := 4 * Complex.I
    let f : ℂ → ℝ := fun X ↦
      (Metric.infDist X (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ)) ^ 2
    ∃ K : ℂ, K ≠ A ∧ f K < f A ∧ (∀ X, X ≠ K → f K < f X) := by
  intro A B C f
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum :
        g ⟨1, by decide⟩ • (B - A) + g ⟨2, by decide⟩ • (C - A) = 0 := by
      have hfin : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [hfin, Finset.sum_pair (by decide)] at hg
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub] using hg
    have hre := congrArg Complex.re hsum
    have him := congrArg Complex.im hsum
    simp only [A, B, C, sub_zero, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im,
      smul_eq_mul, mul_zero, mul_one, sub_zero, add_zero] at hre him
    have h1 : g ⟨1, by decide⟩ = 0 := by linarith
    have h2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact h1
    · exact h2
  have hdim : Module.finrank ℝ ℂ = 2 := by
    simpa using Module.finrank_eq_card_basis Complex.basisOneI
  obtain ⟨K, hmin, _, _, _⟩ :=
    symmedianPointMinimizer_wanted hdim A B C hABC
  have hKA : K ≠ A := by
    intro hEq
    have hA_ge : (12 / 5 : ℝ) ^ 2 ≤ f A := by
      have hBC : (12 / 5 : ℝ) ≤ Metric.infDist A (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) := by
        refine (Metric.le_infDist ⟨B, left_mem_affineSpan_pair ℝ B C⟩).2 ?_
        intro y hy
        obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
        rw [dist_eq_norm, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        have hsq : (12 / 5 : ℝ) ^ 2 ≤ ‖A - (r • (C - B) + B)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [A, B, C, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re,
            Complex.zero_im, smul_eq_mul]
          nlinarith [sq_nonneg (5 * r - 9 / 5)]
        nlinarith [norm_nonneg (A - (r • (C - B) + B))]
      have h1 : (12 / 5 : ℝ) ^ 2 ≤
          (Metric.infDist A (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ)) ^ 2 := by
        nlinarith [Metric.infDist_nonneg (x := A) (s := (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ))]
      dsimp only [f]
      nlinarith [sq_nonneg (Metric.infDist A (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ)),
        sq_nonneg (Metric.infDist A (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ))]
    let M : ℂ := (1 : ℂ) + Complex.I
    have hMA : M ≠ A := by
      intro h; have := congrArg Complex.re h; simp [M, A] at this
    have hM_le : f M ≤ 5 := by
      have d1 : Metric.infDist M (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) ≤
          dist M (3 / 2 + 2 * Complex.I) := by
        apply Metric.infDist_le_dist_of_mem
        have hmid : (3 / 2 : ℂ) + 2 * Complex.I = AffineMap.lineMap B C (1 / 2 : ℝ) := by
          rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
          apply Complex.ext <;> simp [B, C] <;> norm_num
        rw [hmid]
        exact AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) B C
      have d2 : Metric.infDist M (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) ≤ dist M Complex.I := by
        apply Metric.infDist_le_dist_of_mem
        have hpt : Complex.I = AffineMap.lineMap C A (3 / 4 : ℝ) := by
          rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
          apply Complex.ext
          · simp [A, C]
          · simp [A, C]; norm_num
        rw [hpt]
        exact AffineMap.lineMap_mem_affineSpan_pair (3 / 4 : ℝ) C A
      have d3 : Metric.infDist M (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ) ≤ dist M 1 := by
        apply Metric.infDist_le_dist_of_mem
        have hpt : (1 : ℂ) = AffineMap.lineMap A B (1 / 3 : ℝ) := by
          rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
          apply Complex.ext <;> simp [A, B]
        rw [hpt]
        exact AffineMap.lineMap_mem_affineSpan_pair (1 / 3 : ℝ) A B
      have h1 : (dist M (3 / 2 + 2 * Complex.I)) ^ 2 = 5 / 4 := by
        rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
        simp only [M, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re,
          Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
          Complex.im_ofNat]
        norm_num
      have h2 : (dist M Complex.I) ^ 2 = 1 := by
        rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
        simp [M]
      have h3 : (dist M 1) ^ 2 = 1 := by
        rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
        simp [M]
      have hsq1 : (Metric.infDist M (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ)) ^ 2 ≤ 5 / 4 := by
        nlinarith [Metric.infDist_nonneg (x := M) (s := (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ)),
          dist_nonneg (x := M) (y := (3 / 2 : ℂ) + 2 * Complex.I)]
      have hsq2 : (Metric.infDist M (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ)) ^ 2 ≤ 1 := by
        nlinarith [Metric.infDist_nonneg (x := M) (s := (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ)),
          dist_nonneg (x := M) (y := Complex.I)]
      have hsq3 : (Metric.infDist M (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ)) ^ 2 ≤ 1 := by
        nlinarith [Metric.infDist_nonneg (x := M) (s := (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ)),
          dist_nonneg (x := M) (y := (1 : ℂ))]
      dsimp only [f]
      linarith
    have hltM := hmin M (by rw [hEq]; exact hMA)
    rw [hEq] at hltM
    linarith
  exact ⟨K, hKA, hmin A hKA.symm, hmin⟩

/-- Negative boundary test: dropping only `AffineIndependent` (collinear points
$0, 1, 2 \in \mathbb{C}$) destroys existence of a unique minimizer: both $0$ and $1$ lie on all
three side lines, so $f(0) = f(1) = 0$. -/
theorem test_boundary_collinear_points_no_unique_minimizer :
    let A : ℂ := 0
    let B : ℂ := 1
    let C : ℂ := 2
    let f : ℂ → ℝ := fun X ↦
      (Metric.infDist X (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ)) ^ 2 +
      (Metric.infDist X (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ)) ^ 2
    ¬ ∃ K : ℂ, ∀ X : ℂ, X ≠ K → f K < f X := by
  intro A B C f ⟨K, hK⟩
  have hf0 : f 0 = 0 := by
    have h0BC : (0 : ℂ) ∈ (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) := by
      have : (0 : ℂ) = AffineMap.lineMap B C (-1 : ℝ) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        apply Complex.ext
        · simp [B, C]; norm_num
        · simp [B, C]
      rw [this]
      exact AffineMap.lineMap_mem_affineSpan_pair (-1 : ℝ) B C
    have h0CA : (0 : ℂ) ∈ (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) :=
      right_mem_affineSpan_pair ℝ C A
    have h0AB : (0 : ℂ) ∈ (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ) :=
      left_mem_affineSpan_pair ℝ A B
    simp [f, Metric.infDist_zero_of_mem h0BC, Metric.infDist_zero_of_mem h0CA,
      Metric.infDist_zero_of_mem h0AB]
  have hf1 : f 1 = 0 := by
    have h1BC : (1 : ℂ) ∈ (affineSpan ℝ ({B, C} : Set ℂ) : Set ℂ) :=
      left_mem_affineSpan_pair ℝ B C
    have h1CA : (1 : ℂ) ∈ (affineSpan ℝ ({C, A} : Set ℂ) : Set ℂ) := by
      have : (1 : ℂ) = AffineMap.lineMap C A (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
        apply Complex.ext
        · simp [A, C]; norm_num
        · simp [A, C]
      rw [this]
      exact AffineMap.lineMap_mem_affineSpan_pair (1 / 2 : ℝ) C A
    have h1AB : (1 : ℂ) ∈ (affineSpan ℝ ({A, B} : Set ℂ) : Set ℂ) :=
      right_mem_affineSpan_pair ℝ A B
    simp [f, Metric.infDist_zero_of_mem h1BC, Metric.infDist_zero_of_mem h1CA,
      Metric.infDist_zero_of_mem h1AB]
  have hfK_nonneg : 0 ≤ f K := by dsimp only [f]; positivity
  by_cases hK0 : K = 0
  · have hlt := hK 1 (by rw [hK0]; norm_num)
    rw [hK0, hf0, hf1] at hlt
    linarith
  · have hlt := hK 0 (Ne.symm hK0)
    rw [hf0] at hlt
    linarith

end MathlibExtTest.Geometry.Euclidean.SymmedianPointMinimizer
