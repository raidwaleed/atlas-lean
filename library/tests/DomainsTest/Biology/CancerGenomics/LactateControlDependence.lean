/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LactateControlDependence

/-! # A common control gives zero nutrient and velocity-gradient errors -/

open MeasureTheory
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

example {d : ℕ} (P : Model d) (hP : P.Hypotheses) (R : ℝ)
    (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d) (hc : P.ControlBound R χ)
    (hn : ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ χ.2 y.1 y.2)
    (hs : P.IsWeakSolution χ s) (hs' : P.IsWeakSolution χ s') (i j : Fin d) :
    P.dom.linftyL2 P.T (s.σ - s'.σ) = 0 ∧ P.dom.l2Q P.T (s.Dw i j - s'.Dw i j) = 0 := by
  obtain ⟨C, hC⟩ := weakSolution_lipschitz_dependence P hP R
  have h := hC χ χ s s' hc hc hn hn hs hs'
  have hz : P.controlDist χ χ = 0 := by
    simp [Model.controlDist, C2Domain.l2Q]
    exact eLpNorm_zero
  exact ⟨le_antisymm (by simpa only [hz, mul_zero] using h.2.1.1) bot_le,
    le_antisymm (by simpa only [hz, mul_zero] using ((h.2.2.1 i).2.2 j).2) bot_le⟩
