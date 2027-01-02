/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Quaternion.IntegralHermitian
import Mathlib.Tactic.NormNum

/-! # Right multiplication and singular or indefinite integer quaternion forms -/

open IntegralHermitian Module Quaternion

-- The order of the three factors matters, even with zero diagonal.
example (b r s : ℍ[ℤ]) : form 0 b 0 (r, 0) (0, s) = star r * b * s := by
  simpa [form] using (form_isHermitian 0 b 0).right_mul (1, 0) (0, 1) r s

example (b : ℍ[ℤ]) (x y : ℍ[ℤ] × ℍ[ℤ]) : form (-2) b 3 y x = star (form (-2) b 3 x y) :=
  (form_isHermitian (-2) b 3).symmetry x y

-- The Schur complement can vanish.
example :
    let e : Basis (Fin 4) ℤ ℍ[ℤ] := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)
    let w := e.prod e
    (Matrix.of fun i j => (form 1 1 1 (w i) (w j)).re).det = 0 := by
  simpa using real_gram_determinant 1 1 1 one_pos one_pos

-- Four unit coordinates give squared norm 4 and a negative Schur complement.
example :
    let e : Basis (Fin 4) ℤ ℍ[ℤ] := QuaternionAlgebra.basisOneIJK (-1) 0 (-1)
    let w := e.prod e
    (Matrix.of fun i j => (form 1 ⟨1, 1, 1, 1⟩ 1 (w i) (w j)).re).det = 81 := by
  exact (real_gram_determinant 1 ⟨1, 1, 1, 1⟩ 1 one_pos one_pos).trans (by norm_num)
