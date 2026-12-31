/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Rotor projections

`MathlibExt.rotor_projection_deficit_sq` expresses the squared projection deficit of one rotor
in terms of its torque axis.
-/

open Matrix

namespace MathlibExt

/-- **Squared projection deficit of a rotor.** Let $g,h$ be perpendicular unit gimbal and spin
axes in $\mathbb{R}^3$, let $t = g \times h$, and let $u$ be a unit vector. For
$p = \sqrt{1-(u\cdot g)^2}$, the deficit $p^2-(u\cdot h)^2$ equals $(u\cdot t)^2$.
It vanishes exactly when $u\perp t$, equivalently when $u\cdot h = p$ or $u\cdot h = -p$.
For $u = \pm g$, both $p$ and $u\cdot h$ are zero. This single-frame identity requires no
assumption on the number of rotors or their momentum magnitudes. -/
public theorem rotor_projection_deficit_sq (g h u : Fin 3 → ℝ)
    (hg : g ⬝ᵥ g = 1) (hh : h ⬝ᵥ h = 1) (hgh : g ⬝ᵥ h = 0) (hu : u ⬝ᵥ u = 1) :
    let p := Real.sqrt (1 - (u ⬝ᵥ g) ^ 2)
    let t := crossProduct g h
    let D := p ^ 2 - (u ⬝ᵥ h) ^ 2
    D = (u ⬝ᵥ t) ^ 2 ∧ (D = 0 ↔ u ⬝ᵥ t = 0) ∧
      (D = 0 ↔ u ⬝ᵥ h = p ∨ u ⬝ᵥ h = -p) ∧
      (u = g ∨ u = -g → p = 0 ∧ u ⬝ᵥ h = 0) := by
  intro p t D
  -- The gimbal, spin and torque axes form the rows of an orthogonal matrix.
  let Q : Matrix (Fin 3) (Fin 3) ℝ := of ![g, h, t]
  have hQ : Q * Qᵀ = 1 := by
    have hgt : g ⬝ᵥ t = 0 := dot_self_cross g h
    have hht : h ⬝ᵥ t = 0 := dot_cross_self g h
    have ht : t ⬝ᵥ t = 1 := by simp [t, cross_dot_cross, hg, hh, hgh]
    ext i j
    change ![g, h, t] i ⬝ᵥ ![g, h, t] j = if i = j then 1 else 0
    fin_cases i <;> fin_cases j <;>
      simp [hg, hh, ht, hgh, hgt, hht, dotProduct_comm h g, dotProduct_comm t g,
        dotProduct_comm t h]
  have hsum : (u ⬝ᵥ g) ^ 2 + (u ⬝ᵥ h) ^ 2 + (u ⬝ᵥ t) ^ 2 = 1 := by
    have hnorm : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ u) = 1 := by
      rw [← dotProduct_transpose_mulVec, mulVec_mulVec, mul_eq_one_comm.mp hQ, one_mulVec, hu]
    rw [vec3_dotProduct] at hnorm
    rw [dotProduct_comm u g, dotProduct_comm u h, dotProduct_comm u t, sq, sq, sq]
    exact hnorm
  have hrad : 1 - (u ⬝ᵥ g) ^ 2 = (u ⬝ᵥ h) ^ 2 + (u ⬝ᵥ t) ^ 2 :=
    sub_eq_iff_eq_add'.mpr (hsum.symm.trans (add_assoc _ _ _))
  have hD : D = (u ⬝ᵥ t) ^ 2 := by
    unfold D p
    rw [hrad, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_sub_cancel_left]
  refine ⟨hD, by rw [hD, sq_eq_zero_iff], ?_, ?_⟩
  · unfold D
    rw [sub_eq_zero, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]
  · rintro (rfl | rfl) <;> simp [p, hg, hgh, neg_dotProduct]

end MathlibExt
