/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # Trace identity for the planar determinant -/

open Matrix

namespace MathlibExt

/-- For a real two-by-two matrix `M` and two real vectors `u` and `v` in the plane,
the sum of the determinants of `(Mu, v)` and `(u, Mv)` is the trace of `M` times the
signed determinant of `(u, v)`. -/
public theorem trace_wedge_derivation (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    let D := fun x y : Fin 2 → ℝ ↦ x 0 * y 1 - x 1 * y 0
    D (M *ᵥ u) v + D u (M *ᵥ v) = M.trace * D u v := by
  simp only [mulVec_apply_eq_sum, Fin.sum_univ_two, trace_fin_two]
  ring

end MathlibExt
