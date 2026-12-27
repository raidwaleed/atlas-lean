/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannLevelBound

/-! # The weak Neumann bound for a zero Laplacian -/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.InwardPatches
open MathlibExt.Analysis.PDE.NeumannLevelBound
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

-- No mean-zero normalization is necessary, even for a homogeneous equation.
example {Ω : Set (E 3)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : HasInwardCover Ω)
    {u : E 3 → ℝ} {D : Fin 3 → E 3 → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i))
    (he : ∀ φ, IsTestFunctionOn univ φ → (∑ i, ∫ x in Ω, D i x * partialDeriv i φ x) = 0) :
    ∃ C > (0 : ℝ), ∀ᵐ x ∂volume.restrict Ω, u x ^ 2 ≤ C * ∫ y in Ω, u y ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_sq_bound le_rfl ho hb hc
  refine ⟨C, hC, ?_⟩
  simpa using h u 0 D hu MemLp.zero hD (by simpa using he)
