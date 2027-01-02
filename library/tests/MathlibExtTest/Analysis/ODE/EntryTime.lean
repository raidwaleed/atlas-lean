/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.EntryTime

open MathlibExt Set

variable {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ) (hf : DifferentiableOn ℝ f (Ici 0))
  (hdec : ∀ t ∈ Ici (0 : ℝ), c ≤ f t → derivWithin f (Ici 0) t ≤ -δ)

include hδ hf hdec

-- Starting below the level includes time zero in the conclusion.
example (h₀ : f 0 < c) : ∀ t ≥ 0, f t < c :=
  (barrier_trapping_and_entry f c δ hδ hf hdec).1 0 (by simp) h₀

-- Starting on the level gives strict entry at every positive time, but not at zero.
example (h₀ : f 0 = c) : ∀ t > 0, f t < c := by
  simpa [h₀] using (barrier_trapping_and_entry f c δ hδ hf hdec).2
