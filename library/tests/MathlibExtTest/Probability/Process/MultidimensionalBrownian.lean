/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.MultidimensionalBrownian

/-! # Reflections and degenerate diffusion of vector Brownian motion -/

open MeasureTheory ProbabilityTheory Matrix
open ProbabilityTheory.MultidimensionalBrownian.Internal
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ} [NeZero d]
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

-- Reflection preserves the Borel law of the entire path, not just its one-time marginals.
example (hb : IsBrownianVector B 0 P) :
    IdentDistrib (path (fun t ω ↦ -B t ω)) (path B) P P := by
  obtain ⟨-, -, -, -, -, -, -, -, hid, hA⟩ := IsBrownianVector.multidimensional.{_, 0} hb 1 .one
  have h := hA (-1) (by simp)
  rw [hid rfl] at h
  have heq : (fun t ω ↦ toEuclideanLin (-1 : Matrix (Fin d) (Fin d) ℝ) (B t ω)) =
      fun t ω ↦ -B t ω := by
    funext t ω
    change toEuclideanCLM (𝕜 := ℝ) (-1) (B t ω) = _
    rw [map_neg, map_one, neg_apply, one_apply_eq_self]
  rw [heq] at h
  exact h

-- A random shift can depend on the Brownian motion, even for zero diffusion.
example (hb : IsBrownianVector B 0 P) :
    IsBrownianWithDrift (fun _ ↦ B 1) 0 0 P := by
  obtain ⟨-, hw, hz, -⟩ := IsBrownianVector.multidimensional.{_, 0} hb 0 .zero
  simpa using (hw.affine hz (hw.2.1 1) 0 0).1
