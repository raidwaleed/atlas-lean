/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.InwardPatches
import MathlibExt.Analysis.PDE.RobinTrace

/-! # Testing a volume identity at an arbitrary truncation level -/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.InwardPatches
open MathlibExt.Analysis.PDE.RobinTrace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

-- The field need not vanish on the boundary; the level set itself is excluded.
example {d : ℕ} {Ω : Set (E d)} (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    (hc : HasInwardCover Ω) {u f : E d → ℝ} {D : Fin d → E d → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hf : MemLp f 2 (volume.restrict Ω))
    (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (D i))
    (ht : ∀ φ, IsTestFunctionOn univ φ →
      (∫ x in Ω, f x * φ x) + (∑ i, ∫ x in Ω, D i x * partialDeriv i φ x) = 0) (k : ℝ) :
    (∫ x in Ω, f x * max (u x - k) 0) +
      (∑ i, ∫ x in Ω, D i x * {y | k < u y}.indicator (D i) x) = 0 := by
  obtain ⟨hv, hg, φ, hφ, ha, hd⟩ := positive_part ho hΩ hc hu hD k
  exact test_limit hf (fun i => (hD i).1) ht hv hg hφ ha hd
