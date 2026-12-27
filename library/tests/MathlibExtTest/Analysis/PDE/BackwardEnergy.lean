/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.BackwardEnergy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Backward testing on restricted Euclidean space -/

open Filter MeasureTheory Topology
open MathlibExt.Analysis.PDE.BackwardEnergy

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

-- The last slab may be the entire interval.
example (hf : MemLp (Function.uncurry f) 2 (volume.prod (volume.restrict Ω)))
    (hz : ∀ t ≤ 0, ∀ x, f t x = 0) {T : ℝ} (hT : 0 < T) :
    (∫ t in (0:ℝ)..T, ∫ x in Ω, f t x ^ 2) ≤
      2 * ∫ t in (0:ℝ)..T, ∫ x in Ω, (f t x - f (t - T) x) * f t x := by
  simpa only [sub_self] using terminal_slab hf hz hT le_rfl

-- The correlation at zero is the full squared norm, without a time continuity hypothesis.
example (hf : MemLp (Function.uncurry f) 2 (volume.prod (volume.restrict Ω))) :
    Tendsto (fun h : ℝ => (∫ t, ∫ s in t-h..t, ∫ x in Ω, f s x * f t x) / h)
      (𝓝[>] 0) (𝓝 (∫ t, ∫ x in Ω, f t x ^ 2)) := by
  simpa only [sq] using tendsto_window_pairing hf hf
