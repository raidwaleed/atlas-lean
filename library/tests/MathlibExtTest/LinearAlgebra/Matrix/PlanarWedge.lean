/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PlanarWedge
import Mathlib.Tactic.NormNum

/-! # Tests for the two slots of the planar determinant -/

open MathlibExt Matrix

private noncomputable def total (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) : ℝ :=
  let D := fun x y : Fin 2 → ℝ ↦ x 0 * y 1 - x 1 * y 0
  D (M *ᵥ u) v + D u (M *ᵥ v)

example (u v : Fin 2 → ℝ) : total 0 u v = 0 := by
  exact (trace_wedge_derivation 0 u v).trans (by simp)

example : total 1 ![1, 0] ![0, 1] = 2 := by
  apply (trace_wedge_derivation 1 _ _).trans
  norm_num [trace_fin_two]

-- Both off-diagonal entries are nonzero and the original signed area is negative.
example : total !![2, 3; 5, 7] ![2, 1] ![1, -3] = -63 := by
  apply (trace_wedge_derivation !![2, 3; 5, 7] _ _).trans
  norm_num [trace_fin_two]
