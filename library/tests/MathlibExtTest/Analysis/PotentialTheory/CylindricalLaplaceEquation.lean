/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PotentialTheory.CylindricalLaplaceEquation

/-!
# Test for the Laplace equation in cylindrical coordinates

The coordinate function `u(x, y, z) = x` is harmonic, so `v(r, θ, z) = r cos θ` satisfies the
equation in cylindrical coordinates where `r > 0`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.PotentialTheory.CylindricalLaplaceEquation

open MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimateWanted (R3)
open MetaMathlibExt (partialDeriv)
open WantedExt.Analysis.PotentialTheory

example (q : Fin 3 → ℝ) (hq : 0 < q 0) :
    let v : (Fin 3 → ℝ) → ℝ := fun q => q 0 * Real.cos (q 1)
    partialDeriv (partialDeriv v 0) 0 q + (q 0)⁻¹ * partialDeriv v 0 q +
      (q 0 ^ 2)⁻¹ * partialDeriv (partialDeriv v 1) 1 q + partialDeriv (partialDeriv v 2) 2 q =
        0 := by
  let u : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hU : IsOpen {q : Fin 3 → ℝ | 0 < q 0} := isOpen_lt continuous_const (continuous_apply 0)
  refine (isHarmonicOn_image_iff_cylindrical Set.univ isOpen_univ u u.contDiff.contDiffOn
    {q | 0 < q 0} hU (fun q hq => hq) (Set.mapsTo_univ _ _)).1
    ⟨u.contDiff.contDiffOn, fun x _ => Finset.sum_eq_zero fun i _ => ?_⟩ q hq
  rw [iteratedFDeriv_two_apply]
  have h : fderiv ℝ (fun x => u x) = fun _ => u := funext fun x => u.fderiv
  simp [h]

end MathlibExtTest.Analysis.PotentialTheory.CylindricalLaplaceEquation
