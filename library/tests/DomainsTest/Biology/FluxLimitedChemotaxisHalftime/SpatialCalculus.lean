/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.FluxLimitedChemotaxisHalftime.SpatialCalculus

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

-- Test both terms in the chain rule and transfer a constant against a cutoff.
example (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    Δ (fun y ↦ f y ^ 2) x = 2 * f x * Δ f x + 2 * ‖gradient f x‖ ^ 2 := by
  apply plane_laplacian_comp (H := fun s ↦ s ^ 2) (H' := fun s ↦ 2 * s)
    (H'' := fun _ ↦ 2) hf
  · exact hf.pow 2
  · intro s
    simpa [Pi.pow_def] using (hasDerivAt_id' (f s)).pow 2
  · intro s
    simpa using (hasDerivAt_id' (f s)).const_mul 2

example {D : Set E} (hD : IsCompact D) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hs : ∀ x ∉ D, g x = 0) : (∫ x in D, Δ g x) = 0 := by
  have h := integral_transfer (f := fun _ ↦ 1) (V := fun _ ↦ 0)
    hD contDiff_const hg contDiff_const hs
  simpa using h.symm

end FluxLimitedChemotaxis
