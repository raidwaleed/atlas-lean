/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.TriangularCentralizer
import Mathlib.Algebra.Field.ZMod

open MvPolynomial
open scoped Matrix

private def commutesWithShear {K : Type*} [Field K]
    (M : Matrix (Fin 3) (Fin 3) K) (t : Fin 3 → K) : Prop :=
  let A := fun (p : Fin 3 → MvPolynomial (Fin 3) K) (i : Fin 3) =>
    (∑ j, C (M i j) * p j) + C (t i)
  let B := fun p : Fin 3 → MvPolynomial (Fin 3) K =>
    ![p 0 + p 1 ^ 2 * (p 1 + p 2 ^ 2) ^ 2, p 1 + p 2 ^ 2, p 2]
  A (B X) = B (A X)

-- Both the free multiple of z and the translation in the first coordinate are allowed.
example {K : Type*} [Field K] (u c d : K) (hu : u ≠ 0) :
    commutesWithShear !![u ^ 8, 0, c; 0, u ^ 2, 0; 0, 0, u] ![d, 0, 0] := by
  apply (MathlibExt.affine_centralizer_quadratic_shear _ _ _).2
  · exact ⟨u, c, d, hu, rfl, rfl⟩
  · simp [Matrix.det_fin_three, hu]

-- Adding z to y commutes on the points of the two-element field, but not as formal maps.
example : ¬commutesWithShear (K := ZMod 2) !![1, 0, 0; 0, 1, 1; 0, 0, 1] ![0, 0, 0] := by
  intro h
  obtain ⟨u, c, d, _, he, _⟩ :=
    (MathlibExt.affine_centralizer_quadratic_shear _ _ (by simp [Matrix.det_fin_three])).1 h
  exact one_ne_zero (congrArg (fun M => M 1 2) he)
