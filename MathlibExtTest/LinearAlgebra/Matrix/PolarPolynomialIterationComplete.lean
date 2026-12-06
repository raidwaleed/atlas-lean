/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for singular-value calculus and convergence of odd polar iterations

Covers all five theorems promoted from `PolarPolynomialIterationWanted`:
1. `polarNewtonSchulz_normalized`
2. `oddPolarPolynomialEval_iterate_error`
3. `oddPolarPolynomialEval_worst_case`
4. `tendsto_polarClassicalQuintic_iterate`
5. `polarNewtonSchulzScalar_outside_basin`

Also includes genuine negative boundary tests verifying that dropping the upper bound `s i ≤ 1`
in `tendsto_polarClassicalQuintic_iterate` or the positive-rank hypothesis `0 < r` in
`oddPolarPolynomialEval_iterate_error` makes the respective conclusions fail.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.PolarPolynomialIterationComplete

open _root_.Matrix Filter Function Polynomial Set
open scoped Topology

open scoped Matrix.Norms.Frobenius in
theorem polarNewtonSchulz_normalized_diagonal :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 4]
    let X : Matrix (Fin 2) (Fin 2) ℝ := ‖G‖⁻¹ • G
    (∀ i : Fin 2, (![3, 4] : Fin 2 → ℝ) i / ‖G‖ ∈ Ioc 0 1) ∧
      X.polarFactor = G.polarFactor ∧
      Tendsto (fun k : ℕ => (polarNewtonSchulz^[k]) X) atTop (𝓝 G.polarFactor) := by
  intro G
  have hG₀ : G ≠ 0 := by
    intro h
    have h00 := congr(($h) 0 0)
    norm_num [G] at h00
  apply polarNewtonSchulz_normalized G hG₀ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 4]
  · simp
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.diagonal_apply]
  · intro i
    fin_cases i <;> norm_num

open scoped Matrix.Norms.L2Operator in
theorem oddPolarPolynomialEval_iterate_error_newtonSchulz :
    let q : Polynomial ℝ := C (3 / 2) + monomial 1 (-1 / 2)
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 2]
    let Y := (oddPolarPolynomialEval q)^[1] X
    let s₁ := fun i : Fin 2 => (oddPolarScalarEval q)^[1] ((![1 / 2, 2] : Fin 2 → ℝ) i)
    IsGreatest (range fun i => |1 - s₁ i|) ‖X.polarFactor - Y‖ := by
  intro q X
  apply oddPolarPolynomialEval_iterate_error q 1 X (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1 / 2, 2]
  · simp
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.diagonal_apply]
  · intro i
    fin_cases i <;> norm_num
  · decide

open scoped Matrix.Norms.L2Operator in
theorem oddPolarPolynomialEval_worst_case_newtonSchulz :
    let q : Polynomial ℝ := C (3 / 2) + monomial 1 (-1 / 2)
    let admissible : Set (Matrix (Fin 2) (Fin 3) ℝ) := {X |
      ∃ (U : Matrix (Fin 2) (Fin (min 2 3)) ℝ) (V : Matrix (Fin 3) (Fin (min 2 3)) ℝ)
        (s : Fin (min 2 3) → ℝ),
        Uᵀ * U = (1 : Matrix (Fin (min 2 3)) (Fin (min 2 3)) ℝ) ∧
        Vᵀ * V = (1 : Matrix (Fin (min 2 3)) (Fin (min 2 3)) ℝ) ∧
        X = U * diagonal s * Vᵀ ∧ ∀ i, s i ∈ Icc (1 / 2 : ℝ) 1}
    ∃ e : ℝ,
      IsGreatest ((fun X => ‖X.polarFactor - oddPolarPolynomialEval q X‖) '' admissible) e ∧
      IsGreatest ((fun x => |1 - oddPolarScalarEval q x|) '' Icc (1 / 2 : ℝ) 1) e := by
  intro q
  exact oddPolarPolynomialEval_worst_case q (by decide) (by decide) (by norm_num) (by norm_num)

theorem tendsto_polarClassicalQuintic_iterate_tall :
    Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k]
      (!![3 / 10; 2 / 5] : Matrix (Fin 2) (Fin 1) ℝ)) atTop
      (𝓝 (!![3 / 10; 2 / 5] : Matrix (Fin 2) (Fin 1) ℝ).polarFactor) := by
  apply tendsto_polarClassicalQuintic_iterate _
    (!![3 / 5; 4 / 5] : Matrix (Fin 2) (Fin 1) ℝ)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1 / 2)
  · ext i j
    fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp
  · ext i j
    fin_cases j; fin_cases i <;>
      norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
  · intro _
    constructor <;> norm_num

theorem polarNewtonSchulzScalar_outside_basin_check :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ)) :=
  polarNewtonSchulzScalar_outside_basin

open scoped Matrix.Norms.L2Operator in
/-- Negative boundary test: when `r = 0` (violating `hr : 0 < r` while all other hypotheses of
`oddPolarPolynomialEval_iterate_error` hold), the range is empty so `IsGreatest` fails. -/
theorem oddPolarPolynomialEval_iterate_error_fails_at_rank_zero :
    let q : Polynomial ℝ := C (3 / 2) + monomial 1 (-1 / 2)
    let X : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Y := (oddPolarPolynomialEval q)^[1] X
    let s₁ := fun i : Fin 0 => (oddPolarScalarEval q)^[1] (Fin.elim0 i)
    ¬ IsGreatest (range fun i => |1 - s₁ i|) ‖X.polarFactor - Y‖ := by
  intro q X Y s₁ h
  obtain ⟨i, _⟩ := h.1
  exact Fin.elim0 i

/-- Negative boundary test: when a singular value exceeds `1` (here `s 0 = 2`, violating only
`s i ≤ 1` in `tendsto_polarClassicalQuintic_iterate`), the classical quintic iterates stay `≥ 2`
and fail to converge to the canonical polar factor `!![1]`. -/
theorem tendsto_polarClassicalQuintic_iterate_fails_above_one :
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    ¬ Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop
      (𝓝 X.polarFactor) := by
  intro X ht
  have hX : X = (1 : Matrix (Fin 1) (Fin 1) ℝ) * diagonal (fun _ => (2 : ℝ)) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
    ext i j
    fin_cases i; fin_cases j
    simp [X]
  have hpolar : X.polarFactor = 1 := by
    have hnorm : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) * diagonal (fun _ => (1 : ℝ)) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
      ext i j; fin_cases i; fin_cases j; simp
    have hq := tendsto_polarClassicalQuintic_iterate (!![1] : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 (fun _ => 1) (by simp) (by simp) hnorm (fun _ => ⟨by norm_num, by norm_num⟩)
    have hq_const : ∀ k : ℕ,
        ((oddPolarPolynomialEval polarClassicalQuintic)^[k])
          (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      intro k
      rw [hnorm, oddPolarPolynomialEval_iterate_factorization polarClassicalQuintic
        1 1 (fun _ => 1) (by simp) (by simp) k]
      have h1 : ∀ j : ℕ, ((oddPolarScalarEval polarClassicalQuintic)^[j]) 1 = 1 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [iterate_succ_apply', ih, oddPolarScalarEval, polarClassicalQuintic]
          norm_num
      simp [h1]
    have hpolar1 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).polarFactor = 1 := by
      have ht1 : Tendsto (fun _ : ℕ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) atTop
          (𝓝 (!![1] : Matrix (Fin 1) (Fin 1) ℝ).polarFactor) := by
        simpa only [hq_const] using hq
      exact tendsto_nhds_unique ht1 tendsto_const_nhds
    open scoped Matrix.Norms.Frobenius in
    have hnormX : ‖X‖ = 2 := by
      rw [frobenius_norm_def]
      simp only [Fin.sum_univ_one, X, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    open scoped Matrix.Norms.Frobenius in
    have hX₀ : X ≠ 0 := by
      intro h
      have h00 := congr(($h) 0 0)
      norm_num [X] at h00
    open scoped Matrix.Norms.Frobenius in
    have hres := polarNewtonSchulz_normalized X hX₀ 1 1 (fun _ => 2) (by simp) (by simp) hX
      (fun _ => by norm_num)
    have hscaled : ‖X‖⁻¹ • X = (!![1] : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hnormX]
      ext i j
      fin_cases i; fin_cases j
      norm_num [X]
    rw [← hres.2.1, hscaled, hpolar1]
  have hge2 : ∀ k : ℕ, (2 : ℝ) ≤ (oddPolarScalarEval polarClassicalQuintic)^[k] 2 := by
    intro k
    induction k with
    | zero => exact le_refl 2
    | succ k ih =>
      rw [iterate_succ_apply']
      set y := (oddPolarScalarEval polarClassicalQuintic)^[k] 2
      have hstep : oddPolarScalarEval polarClassicalQuintic y - y =
          y * (y ^ 2 - 1) * (3 * y ^ 2 - 7) / 8 := by
        simp only [oddPolarScalarEval, polarClassicalQuintic, eval_add, eval_C, eval_monomial,
          pow_one]
        ring
      have hnonneg : 0 ≤ oddPolarScalarEval polarClassicalQuintic y - y := by
        rw [hstep]
        have h1 : 0 ≤ y ^ 2 - 1 := by nlinarith
        have h2 : 0 ≤ 3 * y ^ 2 - 7 := by nlinarith
        have h3 : 0 ≤ y := by linarith
        nlinarith [mul_nonneg (mul_nonneg h3 h1) h2]
      linarith
  have hentry : Tendsto (fun k : ℕ =>
      ((oddPolarPolynomialEval polarClassicalQuintic)^[k] X) 0 0) atTop (𝓝 (1 : ℝ)) := by
    have hcont : Continuous (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) :=
      (continuous_apply 0).comp (continuous_apply 0)
    have hlim := (hcont.tendsto X.polarFactor).comp ht
    simpa only [Function.comp_def, hpolar, Matrix.one_apply_eq] using hlim
  have hle : (2 : ℝ) ≤ 1 := by
    refine ge_of_tendsto hentry (Eventually.of_forall fun k => ?_)
    rw [hX, oddPolarPolynomialEval_iterate_factorization polarClassicalQuintic 1 1
      (fun _ => 2) (by simp) (by simp) k]
    simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Matrix.diagonal_apply_eq] using hge2 k
  norm_num at hle

end MathlibExtTest.LinearAlgebra.Matrix.PolarPolynomialIterationComplete
