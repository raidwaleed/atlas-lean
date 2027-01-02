/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.Counting
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tests for `MathlibExt.NumberTheory.Height.Counting`

* The number of the pairs of integers `(a, b)` with `a ^ 2 + b ^ 2 ≤ B` is asymptotic to `π * B`.
* The number of the pairs of integers `(a, b)` with `a ^ 2 + a * b + b ^ 2 ≤ B` is asymptotic to
  `2 * π / √3 * B`. The matrix of this form has the determinant `3 / 4`.
* The case of rank zero: for every real function `h` on a finite commutative group `G`, the number
  of the elements `x` with `h x ≤ B` tends to the number of the elements of `G`.
-/

public section

open Filter Module TensorProduct
open scoped Real Topology Matrix
open MathlibExt.NumberTheory.Height

example : Tendsto (fun B : ℝ ↦
    (Nat.card {n : Fin 2 → ℤ // (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 ≤ B} : ℝ) / B) atTop (𝓝 π) := by
  have h := tendsto_card_int_le_div_rpow (M := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one
  have h₁ (n : Fin 2 → ℤ) : (fun i ↦ (n i : ℝ)) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      fun i ↦ (n i : ℝ)) = (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 := by
    rw [Matrix.one_mulVec, Matrix.vec2_dotProduct, sq, sq]
  have h₂ : √π ^ 2 / Real.Gamma ((2 : ℕ) / 2 + 1) / √(1 : Matrix (Fin 2) (Fin 2) ℝ).det = π := by
    rw [Matrix.det_one, Real.sqrt_one, div_one, Real.sq_sqrt Real.pi_nonneg]
    norm_num
  rw [h₂] at h
  refine h.congr fun B ↦ ?_
  simp only [h₁]
  norm_num

/-- The quadratic form on `ℝ ⊗ (ℤ × ℤ)` with the values `a ^ 2 + a * b + b ^ 2` at `1 ⊗ (a, b)`. -/
private noncomputable def testForm : QuadraticForm ℝ (ℝ ⊗[ℤ] (Fin 2 → ℤ)) :=
  (Matrix.toQuadraticForm' !![1, 1 / 2; 1 / 2, 1]).comp
    (TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 2)).toLinearMap

private theorem testForm_apply (v : ℝ ⊗[ℤ] (Fin 2 → ℤ)) :
    testForm v = TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 2) v 0 ^ 2 +
      TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 2) v 0 *
        TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 2) v 1 +
      TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 2) v 1 ^ 2 := by
  rw [testForm, QuadraticMap.comp_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
    LinearEquiv.coe_toLinearMap, Matrix.vec2_dotProduct, Matrix.mulVec, Matrix.mulVec,
    Matrix.vec2_dotProduct, Matrix.vec2_dotProduct]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem testForm_tmul (n : Fin 2 → ℤ) :
    testForm (1 ⊗ₜ n) = (n 0 : ℝ) ^ 2 + n 0 * n 1 + (n 1 : ℝ) ^ 2 := by
  rw [testForm_apply]
  simp

private theorem posDef_testForm : testForm.PosDef := fun v hv ↦ by
  have h₁ := testForm_apply v
  set x := TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 2) v with hx
  have hx₀ : x ≠ 0 := fun h ↦ hv ((LinearEquiv.map_eq_zero_iff _).1 (hx.symm.trans h))
  rw [h₁]
  by_contra! h
  have h₂ : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have h₃ : x 1 = 0 := by nlinarith [sq_nonneg (x 1 + 2 * x 0), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx₀ (funext fun i ↦ by fin_cases i <;> assumption)

example : Tendsto (fun B : ℝ ↦ (Nat.card {n : Fin 2 → ℤ //
    (n 0 : ℝ) ^ 2 + n 0 * n 1 + (n 1 : ℝ) ^ 2 ≤ B} : ℝ) / B) atTop (𝓝 (2 * π / √3)) := by
  have hbot : Submodule.torsion ℤ (Fin 2 → ℤ) = ⊥ :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance
  let b : Basis (Fin 2) ℤ ((Fin 2 → ℤ) ⧸ Submodule.torsion ℤ (Fin 2 → ℤ)) :=
    (Pi.basisFun ℤ (Fin 2)).map (Submodule.quotEquivOfEqBot _ hbot).symm
  let g (i : Fin 2) : Fin 2 → ℤ := Pi.single i 1
  have h := tendsto_card_le_div_rpow posDef_testForm b (g := g) (fun i ↦ by simp [b, g])
    (h := fun n ↦ (n 0 : ℝ) ^ 2 + n 0 * n 1 + (n 1 : ℝ) ^ 2) (C := 0)
    fun n ↦ by rw [testForm_tmul, sub_self, abs_zero]
  have hdet : (Matrix.of fun i j ↦
      QuadraticMap.polar testForm (1 ⊗ₜ g i) (1 ⊗ₜ g j) / 2).det = 3 / 4 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, QuadraticMap.polar, ← TensorProduct.tmul_add, testForm_tmul]
    norm_num [g]
  have hcard : Nat.card (Submodule.torsion ℤ (Fin 2 → ℤ)) = 1 := by
    rw [hbot]
    simp
  have h₂ : (Nat.card (Submodule.torsion ℤ (Fin 2 → ℤ)) : ℝ) *
      (√π ^ 2 / Real.Gamma ((2 : ℕ) / 2 + 1)) / √(3 / 4) = 2 * π / √3 := by
    rw [hcard, Real.sq_sqrt Real.pi_nonneg, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
    field_simp
  rw [hdet, h₂] at h
  refine h.congr fun B ↦ ?_
  norm_num

example {G : Type*} [AddCommGroup G] [Finite G] (h : G → ℝ) :
    Tendsto (fun B : ℝ ↦ (Nat.card {x // h x ≤ B} : ℝ)) atTop (𝓝 (Nat.card G)) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x ↦ |h x|).bddAbove
  have htop : Submodule.torsion ℤ G = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun x ↦ (Submodule.mem_torsion_iff x).2 ?_
    exact ⟨⟨Nat.card G, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast Nat.card_pos.ne')⟩,
      (natCast_zsmul x _).trans card_nsmul_eq_zero'⟩
  have h₀ : Subsingleton (G ⧸ Submodule.torsion ℤ G) := by
    rw [htop]
    infer_instance
  have h₁ (v : ℝ ⊗[ℤ] G) : v = 0 := by
    induction v with
    | add v w hv hw => rw [hv, hw, add_zero]
    | tmul a x =>
      have h₂ : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      rw [← div_mul_cancel₀ a h₂, ← nsmul_eq_mul', TensorProduct.smul_tmul, card_nsmul_eq_zero',
        TensorProduct.tmul_zero]
  have h₃ := tendsto_card_le_div_rpow (Q := 0) (fun v hv ↦ (hv (h₁ v)).elim)
    (Basis.empty (G ⧸ Submodule.torsion ℤ G) : Basis (Fin 0) ℤ _) (g := isEmptyElim)
    (fun i ↦ i.elim0) (h := h) (C := C) fun x ↦ by
      simpa using hC (Set.mem_range_self x)
  have h₄ : Nat.card (Submodule.torsion ℤ G) = Nat.card G := by
    rw [htop]
    exact Nat.card_congr Submodule.topEquiv.toEquiv
  have h₅ : (Nat.card (Submodule.torsion ℤ G) : ℝ) *
      (√π ^ 0 / Real.Gamma ((0 : ℕ) / 2 + 1)) / √(Matrix.of fun i j : Fin 0 ↦
        QuadraticMap.polar (0 : QuadraticForm ℝ (ℝ ⊗[ℤ] G)) (1 ⊗ₜ (isEmptyElim i : G))
          (1 ⊗ₜ (isEmptyElim j : G)) / 2).det = Nat.card G := by
    rw [h₄, Matrix.det_isEmpty]
    norm_num
  rw [h₅] at h₃
  exact h₃.congr fun B ↦ by norm_num
