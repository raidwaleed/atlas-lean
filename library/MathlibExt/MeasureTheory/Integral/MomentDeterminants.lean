/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fintype.Perm

/-!
# Andréief's identity for determinants of moments

Integrating the two Leibniz expansions one permutation at a time produces a column
permutation of the moment matrix. Its sign cancels the remaining sign.
-/

open Equiv Matrix Finset

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

private theorem integral_det_mul_det (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (f g : Fin n → X → ℝ) (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let F := fun s : Fin n → X =>
      (Matrix.of fun i j => f i (s j)).det * (Matrix.of fun i j => g i (s j)).det
    Integrable F ν ∧ (∫ s, F s ∂ν) =
      (n.factorial : ℝ) * (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det := by
  intro ν F
  let M := Matrix.of fun i j => ∫ x, f i x * g j x ∂μ
  let h (σ τ : Perm (Fin n)) (j : Fin n) (x : X) := f (τ j) x * g (σ j) x
  let term (σ τ : Perm (Fin n)) (s : Fin n → X) :=
    ((Perm.sign σ : ℤ) : ℝ) * (((Perm.sign τ : ℤ) : ℝ) * ∏ j, h σ τ j (s j))
  have expand : F = fun s => ∑ σ, ∑ τ, term σ τ s := by
    funext s
    dsimp only [F]
    rw [mul_comm, det_apply', det_apply', sum_mul_sum]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    simp only [term, h, of_apply, prod_mul_distrib]
    ac_rfl
  have hint (σ τ : Perm (Fin n)) : Integrable (term σ τ) ν :=
    ((Integrable.fintype_prod (μ := fun _ => μ) (f := h σ τ) fun j =>
      hfg (τ j) (σ j)).const_mul _).const_mul _
  have hsum (σ : Perm (Fin n)) : Integrable (fun s => ∑ τ, term σ τ s) ν :=
    integrable_finsetSum univ fun τ _ => hint σ τ
  -- For fixed σ the integrated inner sum is the signed determinant with columns permuted by σ.
  have inner (σ : Perm (Fin n)) : (∫ s, ∑ τ, term σ τ s ∂ν) = M.det := by
    rw [integral_finsetSum univ fun τ _ => hint σ τ]
    calc
      _ = ((Perm.sign σ : ℤ) : ℝ) * (M.submatrix id σ).det := by
        rw [det_apply', mul_sum]
        refine sum_congr rfl fun τ _ => ?_
        dsimp only [term, ν]
        rw [integral_const_mul, integral_const_mul,
          integral_fintype_prod_eq_prod (E := fun _ => X) (h σ τ)]
        rfl
      _ = M.det := by
        rw [det_permute', ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
  rw [expand]
  refine ⟨integrable_finsetSum univ fun σ _ => hsum σ, ?_⟩
  rw [integral_finsetSum univ fun σ _ => hsum σ]
  simp only [inner, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, M]

/-- **Andréief identity for determinants of moments.** Let $\mu$ be a sigma-finite measure
on $X$ and $n \ge 1$. Let $f_1,\ldots,f_n$ and $g_1,\ldots,g_n$ be measurable real functions
on $X$ such that every mixed product $f_i g_j$ is integrable. Then
$F(s)=\det[f_i(s_j)]\det[g_i(s_j)]$ is integrable for the product measure $\mu^n$, and
$$\det\left[\int_X f_i g_j\,d\mu\right] = \frac{1}{n!}\int_{X^n} F\,d\mu^n.$$

The identity is derived here. The expansion also works for empty matrices, and integrability
of the mixed products alone suffices without separate measurability of the factors. -/
public theorem integral_of_two_determinants (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (_hn : 1 ≤ n) (f g : Fin n → X → ℝ)
    (_hf : ∀ i, Measurable (f i)) (_hg : ∀ j, Measurable (g j))
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let F := fun s : Fin n → X =>
      (Matrix.of fun i j => f i (s j)).det * (Matrix.of fun i j => g i (s j)).det
    Integrable F ν ∧ (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det =
      (n.factorial : ℝ)⁻¹ * ∫ s, F s ∂ν := by
  obtain ⟨hF, heq⟩ := integral_det_mul_det μ n f g hfg
  refine ⟨hF, ?_⟩
  rw [heq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end MeasureTheory
