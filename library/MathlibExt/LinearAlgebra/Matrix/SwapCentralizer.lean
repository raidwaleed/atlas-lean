/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine centralizer of the coordinate swap

Represent a formal affine polynomial triple by its linear coefficients `M` and constant
column `t`. Substituting the swap `P` into this triple gives coefficients `(M * P, t)`;
substituting the triple into the swap gives `(P * M, P *ᵥ t)`. Comparing these arrays
uses equality of formal coefficients, not interpolation on field points.
-/

open Matrix

namespace MathlibExt

/-- Over any field, an affine polynomial triple with linear part `M` and translation `t`
is invertible and commutes with the swap `(y,x,z)` if and only if its coordinates are
`(ax+by+cz+d, bx+ay+cz+d, e(x+y)+uz+v)` with `(a-b)((a+b)u-2ce) ≠ 0`. The coefficient
criterion includes characteristic two. -/
public theorem affine_commute_swap_iff {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (t : Fin 3 → K) :
    let P : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
    (M.det ≠ 0 ∧ M * P = P * M ∧ P *ᵥ t = t) ↔
      ∃ a b c d e u v : K, M = !![a, b, c; b, a, c; e, e, u] ∧ t = ![d, d, v] ∧
        (a - b) * ((a + b) * u - 2 * c * e) ≠ 0 := by
  intro P
  have det_eq (a b c e u : K) :
      (!![a, b, c; b, a, c; e, e, u]).det = (a - b) * ((a + b) * u - 2 * c * e) := by
    simp [det_fin_three]
    ring
  constructor
  · rintro ⟨hdet, hM, ht⟩
    have h (i j : Fin 3) := congrArg (fun A : Matrix (Fin 3) (Fin 3) K ↦ A i j) hM
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
    have h₁ : M 0 1 = M 1 0 := by simpa [P] using h 0 0
    have h₂ : M 0 0 = M 1 1 := by simpa [P] using h 0 1
    have h₃ : M 0 2 = M 1 2 := by simpa [P] using h 0 2
    have h₄ : M 2 1 = M 2 0 := by simpa [P] using h 2 0
    have h₅ : t 1 = t 0 := by simpa [P, mulVec, dotProduct, Fin.sum_univ_three] using congrFun ht 0
    have hm : M = !![M 0 0, M 0 1, M 0 2; M 0 1, M 0 0, M 0 2; M 2 0, M 2 0, M 2 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h₃, h₄]
    refine ⟨M 0 0, M 0 1, M 0 2, t 0, M 2 0, M 2 2, t 2, hm, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [h₅]
    rwa [hm, det_eq] at hdet
  rintro ⟨a, b, c, d, e, u, v, rfl, rfl, hdet⟩
  refine ⟨by rwa [det_eq], ?_, ?_⟩
  · simp [P]
  funext i
  fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_three]

open MvPolynomial

/-- Over any field, let `F` be the formal affine triple with matrix `M` and translation `t`.
Then `M` is invertible and `F` commutes under polynomial substitution with `(y,x,z)` exactly
when `F = (ax+by+cz+d, bx+ay+cz+d, e(x+y)+uz+v)` for some coefficients satisfying
`(a-b)((a+b)u-2ce) ≠ 0`. -/
public theorem affine_substitution_commute_swap_iff {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (t : Fin 3 → K) :
    let x : MvPolynomial (Fin 3) K := X 0
    let y : MvPolynomial (Fin 3) K := X 1
    let z : MvPolynomial (Fin 3) K := X 2
    let F := fun i ↦ C (M i 0) * x + C (M i 1) * y + C (M i 2) * z + C (t i)
    let π := ![y, x, z]
    (M.det ≠ 0 ∧ ∀ i, aeval π (F i) = aeval F (π i)) ↔
      ∃ a b c d e u v : K, F = ![C a * x + C b * y + C c * z + C d,
        C b * x + C a * y + C c * z + C d, C e * (x + y) + C u * z + C v] ∧
        (a - b) * ((a + b) * u - 2 * c * e) ≠ 0 := by
  intro x y z F π
  let P : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  let T := fun (N : Matrix (Fin 3) (Fin 3) K) (s : Fin 3 → K) i ↦
    C (N i 0) * x + C (N i 1) * y + C (N i 2) * z + C (s i)
  have hinj (N B : Matrix (Fin 3) (Fin 3) K) (s r : Fin 3 → K) :
      T N s = T B r ↔ N = B ∧ s = r := by
    constructor
    · intro h
      have hv (w : Fin 3 → K) : N *ᵥ w + s = B *ᵥ w + r := by
        funext i
        simpa [T, x, y, z, mulVec, dotProduct, Fin.sum_univ_three] using
          congrArg (eval w) (congrFun h i)
      have hs : s = r := by simpa using hv 0
      subst r
      exact ⟨mulVec_injective (funext fun w ↦ add_right_cancel (hv w)), rfl⟩
    rintro ⟨rfl, rfl⟩
    rfl
  have hl : (fun i ↦ aeval π (F i)) = T (M * P) t := by
    funext i
    simp only [F, T, Matrix.mul_apply, Fin.sum_univ_three, map_add, map_mul, x, y, z,
      aeval_X, aeval_C, MvPolynomial.algebraMap_eq]
    simp [π, P, x, y, z]
    ring
  have hr : (fun i ↦ aeval F (π i)) = T (P * M) (P *ᵥ t) := by
    funext i
    simp only [T, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [P, π, F, x, y, z]
  have he : (∀ i, aeval π (F i) = aeval F (π i)) ↔ M * P = P * M ∧ P *ᵥ t = t := by
    rw [← funext_iff, hl, hr, hinj, eq_comm (a := t)]
  have hform (a b c d e u v : K) :
      ![C a * x + C b * y + C c * z + C d, C b * x + C a * y + C c * z + C d,
        C e * (x + y) + C u * z + C v] = T !![a, b, c; b, a, c; e, e, u] ![d, d, v] := by
    funext i
    fin_cases i <;> simp [T, mul_add]
  simp_rw [he, hform, show F = T M t from rfl, hinj, and_assoc]
  exact affine_commute_swap_iff M t

end MathlibExt
