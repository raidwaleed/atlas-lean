/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.Analysis.CStarAlgebra.Projection.Near
import Mathlib.Tactic.NormNum

noncomputable section

open CStarAlgebra
open scoped CStarAlgebra

universe u v

example : correctedProjectionValue ((1 : ℂ), (0 : ℂ)) = (1, 0) := by
  apply correctedProjectionValue_eq_of_isStarProjection
  constructor
  · change ((1 : ℂ) * 1, (0 : ℂ) * 0) = (1, 0)
    simp
  · change (star (1 : ℂ), star (0 : ℂ)) = (1, 0)
    simp

example {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (a : A) (ha : IsSelfAdjoint a) (hdef : ‖a * a - a‖ < 1 / 4)
    (p : StarProjection B) (hImage : f a = (p : B)) :
    f (correctedProjection a ha hdef : A) = (p : B) := by
  rw [correctedProjection_coe, map_correctedProjectionValue f a ha hdef, hImage]
  exact correctedProjectionValue_eq_of_isStarProjection p.isStarProjection

example :
    let a : ℂ × ℂ := (1, ((1 / 8 : ℝ) : ℂ))
    NonUnitalStarAlgHom.fst ℂ ℂ ℂ (correctedProjectionValue a) = 1 ∧
      NonUnitalStarAlgHom.snd ℂ ℂ ℂ (correctedProjectionValue a) =
        correctedProjectionValue ((1 / 8 : ℝ) : ℂ) := by
  intro a
  have ha : IsSelfAdjoint a := by
    change (star (1 : ℂ), star ((1 / 8 : ℝ) : ℂ)) = (1, ((1 / 8 : ℝ) : ℂ))
    rw [star_one, Complex.star_def, Complex.conj_ofReal]
  have hdef : ‖a * a - a‖ < 1 / 4 := by
    rw [Prod.norm_def]
    change max ‖(1 : ℂ) * 1 - 1‖
      ‖((1 / 8 : ℝ) : ℂ) * ((1 / 8 : ℝ) : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ < 1 / 4
    rw [mul_one, sub_self, norm_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  constructor
  · rw [map_correctedProjectionValue _ a ha hdef]
    apply correctedProjectionValue_eq_of_isStarProjection
    exact IsStarProjection.one ℂ
  · exact map_correctedProjectionValue (NonUnitalStarAlgHom.snd ℂ ℂ ℂ) a ha hdef
