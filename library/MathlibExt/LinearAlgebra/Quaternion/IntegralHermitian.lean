/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-!
# Hermitian forms on pairs of integer quaternions

The scalars act on the right. The Gram matrix uses the real coordinate of the form,
not the reduced trace. Its off-diagonal blocks represent left multiplication.
-/

open Matrix Module Quaternion

namespace IntegralHermitian

/-- A Hermitian form on two copies of the Hamilton quaternions over `ℤ` is additive in
both arguments. Right multiplication of the inputs by `r` and `s` acts on the value by
`star r` on the left and `s` on the right. Interchanging the inputs conjugates the value.

Source: [L. Moret-Bailly, *Pinceaux de variétés abéliennes* (IX, 1.6,
p. 207)][moretbailly1985pinceaux] (not read; unverified) for the application. -/
public structure IsHermitianForm (H : ℍ[ℤ] × ℍ[ℤ] → ℍ[ℤ] × ℍ[ℤ] → ℍ[ℤ]) : Prop where
  add_left : ∀ x y z, H (x + y) z = H x z + H y z
  add_right : ∀ x y z, H x (y + z) = H x y + H x z
  right_mul : ∀ x y r s, H (x.1 * r, x.2 * r) (y.1 * s, y.2 * s) = star r * H x y * s
  symmetry : ∀ x y, H y x = star (H x y)

/-- The form with integer diagonal entries `a, c` and upper-right quaternion `b`.
Its real part is the coefficient of `1`, given by `(form a b c x y).re`. -/
@[expose] public def form (a : ℤ) (b : ℍ[ℤ]) (c : ℤ) (x y : ℍ[ℤ] × ℍ[ℤ]) : ℍ[ℤ] :=
  star x.1 * (a * y.1 + b * y.2) + star x.2 * (star b * y.1 + c * y.2)

/-- The displayed form is Hermitian for all integer diagonal entries and every integer
quaternion `b`, without any positivity hypothesis. -/
public theorem form_isHermitian (a : ℤ) (b : ℍ[ℤ]) (c : ℤ) : IsHermitianForm (form a b c) where
  add_left x y z := by
    simp only [form, Prod.fst_add, Prod.snd_add, star_add, add_mul]
    exact add_add_add_comm ..
  add_right x y z := by
    simp only [form, Prod.fst_add, Prod.snd_add, mul_add]
    ac_rfl
  right_mul x y r s := by
    simp only [form, star_mul, mul_add, add_mul, mul_assoc]
  symmetry x y := by
    simp only [form, star_add, star_mul, star_star, star_intCast, mul_add, mul_assoc]
    ac_rfl

private lemma det_scalar_blocks (a c n : ℤ) (B C : Matrix (Fin 4) (Fin 4) ℤ)
    (ha : 0 < a) (h : C * B = n • 1) :
    (fromBlocks (a • 1) B C (c • 1)).det = (a * c - n) ^ 4 := by
  let f := Int.castRingHom ℚ
  have scalar (r : ℤ) : (r • (1 : Matrix (Fin 4) (Fin 4) ℤ)).map f =
      (r : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [← RingHom.mapMatrix_apply, map_zsmul, map_one, Int.cast_smul_eq_zsmul]
  have hcb : C.map f * B.map f = (n : ℚ) • 1 := by
    rw [← Matrix.map_mul, h, scalar]
  have hq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  let inv : Invertible ((a : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ)) :=
    ⟨(a : ℚ)⁻¹ • 1, by rw [smul_one_mul, ← mul_smul, inv_mul_cancel₀ hq, one_smul],
      by rw [smul_one_mul, ← mul_smul, mul_inv_cancel₀ hq, one_smul]⟩
  have hinv : ⅟((a : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ)) = (a : ℚ)⁻¹ • 1 := rfl
  apply Int.cast_injective (α := ℚ)
  change f (fromBlocks (a • 1) B C (c • 1)).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, fromBlocks_map, scalar, scalar,
    det_fromBlocks₁₁, hinv, mul_smul_one, Matrix.smul_mul, hcb, ← mul_smul, ← sub_smul,
    det_smul, det_smul, det_one, mul_one, mul_one, Fintype.card_fin, ← mul_pow,
    mul_sub, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul]

/-- For positive integers `a, c` and an integer quaternion `b`, the real part of `form a b c`
has Gram determinant `(a * c - normSq b) ^ 4` in the basis `1, i, j, k` of the first copy
followed by that of the second. No sign condition on `a * c - normSq b` is needed.

Source: [L. Moret-Bailly, *Pinceaux de variétés abéliennes* (IX, 1.6,
p. 207)][moretbailly1985pinceaux] (not read; unverified). -/
public theorem real_gram_determinant (a : ℤ) (b : ℍ[ℤ]) (c : ℤ) (ha : 0 < a) (_hc : 0 < c) :
    let e : Basis (Fin 4) ℤ ℍ[ℤ] := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)
    let w := e.prod e
    (Matrix.of fun i j => (form a b c (w i) (w j)).re).det =
      (a * c - (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2)) ^ 4 := by
  intro e w
  have coord (i : Fin 4) (x : ℍ[ℤ]) : (star (e i) * x).re = e.repr x i := by
    have hr : (e i).re = if i = 0 then 1 else 0 := e.repr_self_apply i 0
    have hi : (e i).imI = if i = 1 then 1 else 0 := e.repr_self_apply i 1
    have hj : (e i).imJ = if i = 2 then 1 else 0 := e.repr_self_apply i 2
    have hk : (e i).imK = if i = 3 then 1 else 0 := e.repr_self_apply i 3
    rw [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, hr, hi, hj, hk]
    change _ = ![x.re, x.imI, x.imJ, x.imK] i
    fin_cases i <;> simp
  let L := Algebra.leftMulMatrix e
  have blocks : (Matrix.of fun i j => (form a b c (w i) (w j)).re) =
      fromBlocks (L a) (L b) (L (star b)) (L c) := by
    ext i j
    cases i <;> cases j <;>
      simp only [of_apply, w, form, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd,
        Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, star_zero, mul_zero, zero_mul,
        add_zero, zero_add, coord, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, L, Algebra.leftMulMatrix_eq_repr_mul]
  have scalar (r : ℤ) : L r = r • 1 := by
    change L (algebraMap ℤ ℍ[ℤ] r) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [blocks, scalar a, scalar c, ← Quaternion.normSq_def']
  apply det_scalar_blocks _ _ _ _ _ ha
  rw [← map_mul, Quaternion.star_mul_self]
  exact scalar _

end IntegralHermitian
