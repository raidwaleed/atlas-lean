/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.KornZero

/-! # Zero trace and an infinitesimal rigid motion -/

open Set MeasureTheory
open MathlibExt.Analysis.PDE.KornZero
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- A skew gradient incurs no symmetric energy, so the full gradient energy vanishes.
example {d : ℕ} {Ω : Set (E d)} {u : Fin d → E d → ℝ} {G : Fin d → Fin d → E d → ℝ}
    (hg : ∀ i j, MemLp (G i j) 2 (volume.restrict Ω))
    (hw : ∀ i j, IsWeakPartialDerivOn Ω j (u i) (G i j))
    (ha : ∀ i, ZeroTrace Ω (u i) (G i)) (he : ∀ i j x, G i j x + G j i x = 0) :
    (∫ x in Ω, ∑ i, ∑ j, G i j x ^ 2) = 0 := by
  refine le_antisymm ?_ (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simpa [he] using korn hg hw ha
