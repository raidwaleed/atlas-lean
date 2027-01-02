/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.WeakEnergy

/-! # Weak primitives with no spatial flux -/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.InwardPatches
open MathlibExt.Analysis.PDE.TimePrimitive
open MathlibExt.Analysis.PDE.WeakEnergy

-- The variational formulation does not require a prescribed time derivative.
example {d : ℕ} {Ω : Set (E d)} {T : ℝ} {u f : ℝ → E d → ℝ} {D : Fin d → ℝ → E d → ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : HasInwardCover Ω)
    (hu : OnCylinder (volume.restrict Ω) T u) (hf : OnCylinder (volume.restrict Ω) T f)
    (hs : ∀ s ∈ Ioc 0 T, MemLp (u s) 2 (volume.restrict Ω))
    (he : ∀ s ∈ Ioc 0 T, ∀ φ, IsTestFunctionOn univ φ →
      (∫ x in Ω, u s x * φ x) = ∫ t in Ioc 0 s, ∫ x in Ω, f t x * φ x)
    (hd : ∀ i, OnCylinder (volume.restrict Ω) T (D i))
    (hw : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), IsWeakPartialDerivOn Ω i (u t) (D i t)) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 T), (∫ x in Ω, u s x ^ 2) ≤
      2 * ∫ t in Ioc 0 s, ∫ x in Ω, f t x * u t x := by
  have he' : WeakPrimitive Ω T u f 0 := by simpa [WeakPrimitive] using he
  simpa using primitive_energy ho hb hc hu hf (fun _ => MemLp.zero') hs he' hd hw
