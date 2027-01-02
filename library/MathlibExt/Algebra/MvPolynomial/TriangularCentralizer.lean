/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Affine centralizer of the triangular map -/

open scoped Matrix

namespace MathlibExt

open Polynomial in
-- Restriction to the formal z-axis. The coefficients of X² and X⁶ suffice even in characteristic 2.
private lemma triangular_axis_coefficients {K : Type*} [Field K] {a b u : K} (hu : u ≠ 0)
    (h : C a * X ^ 2 = (C b * X) ^ 2 * (C b * X + (C u * X) ^ 2) ^ 2) :
    a = 0 ∧ b = 0 := by
  have hexp : C a * X ^ 2 = C (b ^ 4) * X ^ 4 + C (2 * b ^ 3 * u ^ 2) * X ^ 5 +
      C (b ^ 2 * u ^ 4) * X ^ 6 := by
    rw [h]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have h₂ := congrArg (fun p : K[X] => p.coeff 2) hexp
  have h₆ := congrArg (fun p : K[X] => p.coeff 6) hexp.symm
  simp only [coeff_add, coeff_C_mul_X_pow] at h₂ h₆
  exact ⟨by simpa using h₂, by simpa [hu] using h₆⟩

open MvPolynomial

/-- **Affine centralizer of the triangular map.** Over any field `K`, let `M` be a three by three
matrix with nonzero determinant and `t` a translation vector. The affine map `p ↦ M p + t`
commutes with `(x + y²(y + z²)², y + z², z)` under formal polynomial substitution if and only if
it is `(u⁸x + cz + d, u²y, uz)` for some nonzero `u` and arbitrary `c, d` in `K`. This includes
finite fields and characteristic two. -/
public theorem affine_centralizer_quadratic_shear {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (t : Fin 3 → K) (hM : M.det ≠ 0) :
    let V := MvPolynomial (Fin 3) K
    let Xs : Fin 3 → V := X
    let A := fun (p : Fin 3 → V) (i : Fin 3) => (∑ j, C (M i j) * p j) + C (t i)
    let B := fun p : Fin 3 → V => ![p 0 + (p 1) ^ 2 * (p 1 + (p 2) ^ 2) ^ 2,
      p 1 + (p 2) ^ 2, p 2]
    A (B Xs) = B (A Xs) ↔
      ∃ u c d : K, u ≠ 0 ∧ M = !![u ^ 8, 0, c; 0, u ^ 2, 0; 0, 0, u] ∧ t = ![d, 0, 0] := by
  intro V Xs A B
  constructor
  · intro h
    let Δ (i : Fin 3) := C (M i 0) * (Xs 1 ^ 2 * (Xs 1 + Xs 2 ^ 2) ^ 2) + C (M i 1) * Xs 2 ^ 2
    have shift (i : Fin 3) : A Xs i + Δ i = B (A Xs) i := by
      rw [← h]
      simp [A, B, Δ, Fin.sum_univ_three]
      ring
    -- The last row has only its diagonal entry, which must be nonzero.
    have hz : Δ 2 = 0 := add_left_cancel ((shift 2).trans (add_zero (A Xs 2)).symm)
    have h20 : M 2 0 = 0 := by simpa [Δ, Xs] using congrArg (eval ![0, 1, 0]) hz
    have h21 : M 2 1 = 0 := by simpa [Δ, Xs] using congrArg (eval ![0, 0, 1]) hz
    have hu : M 2 2 ≠ 0 := by
      intro he
      exact hM (by simp [Matrix.det_fin_three, h20, h21, he])
    -- The middle coordinate fixes the translation of z and the coefficient of y.
    have hy : Δ 1 = A Xs 2 ^ 2 := add_left_cancel (shift 1)
    have ht2 : t 2 = 0 := by
      simpa [Δ, Xs, A, Fin.sum_univ_three] using (congrArg (eval ![0, 0, 0]) hy).symm
    have h10 : M 1 0 = 0 := by
      simpa [Δ, Xs, A, Fin.sum_univ_three, h21, ht2] using congrArg (eval ![0, 1, 0]) hy
    have h11 : M 1 1 = M 2 2 ^ 2 := by
      simpa [Δ, Xs, A, Fin.sum_univ_three, ht2] using congrArg (eval ![0, 0, 1]) hy
    have hx : Δ 0 = A Xs 1 ^ 2 * (A Xs 1 + A Xs 2 ^ 2) ^ 2 := add_left_cancel (shift 0)
    have ht1 : t 1 = 0 := by
      simpa [Δ, Xs, A, Fin.sum_univ_three, ht2] using (congrArg (eval ![0, 0, 0]) hx).symm
    have h00 : M 0 0 = M 2 2 ^ 8 := by
      calc
        M 0 0 = (M 2 2 ^ 2) ^ 2 * (M 2 2 ^ 2) ^ 2 := by
          simpa [Δ, Xs, A, Fin.sum_univ_three, ht1, ht2, h21, h11] using
            congrArg (eval ![0, 1, 0]) hx
        _ = M 2 2 ^ 8 := by ring
    -- Keep z indeterminate: evaluation on field elements would not suffice over finite fields.
    have haxis := congrArg (eval₂Hom Polynomial.C ![0, 0, Polynomial.X]) hx
    simp only [Δ, Xs, A, Fin.sum_univ_three, map_add, map_mul, map_pow, eval₂Hom_X',
      eval₂Hom_C] at haxis
    obtain ⟨h01, h12⟩ : M 0 1 = 0 ∧ M 1 2 = 0 :=
      triangular_axis_coefficients hu (by simpa [ht1, ht2] using haxis)
    refine ⟨M 2 2, M 0 2, t 0, hu, ?_, ?_⟩
    · simpa only [h00, h01, h10, h11, h12, h20, h21] using Matrix.eta_fin_three M
    · funext i
      fin_cases i <;> simp [ht1, ht2]
  · rintro ⟨u, c, d, _, rfl, rfl⟩
    funext i
    fin_cases i <;> simp [A, B, Fin.sum_univ_three] <;> ring

end MathlibExt
