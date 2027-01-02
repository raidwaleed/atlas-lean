/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CriticalKernelEquivalences

/-!
# Uses of the critical kernel comparisons

Every element of the kernel of the derivative `P/I² → Ω/IΩ` is the image of a
critical-function class, and the class of a function in the critical-function subquotient
vanishes exactly when the function lies in `I²`, for functions vanishing on the reduction.
-/

open MathlibExt.AlgebraicGeometry.AffineCriticalFunctions
open MathlibExt.AlgebraicGeometry.AffineCriticalKernelModels
open WantedExt.AlgebraicGeometry.CriticalFunctionSheafModelsWanted

variable {k P : Type} [CommRing k] [CommRing P] [Algebra k P] (I : Ideal P)

/-- Every element of the kernel of the derivative `P/I² → Ω/IΩ` is the image in `P/I²` of
a critical-function class. -/
example (x : CriticalKernel (k := k) I) : ∃ a, criticalInclusion I a = x.val := by
  obtain ⟨e, he⟩ := criticalKernelEquivalence k P I
  exact ⟨e.symm x, by rw [← he, e.apply_symm_apply]⟩

/-- For a function `f` in the radical of `I` with `df ∈ I Ω`, its class in the
critical-function subquotient is zero exactly when `f ∈ I²`. -/
example (f : P) (hd : KaehlerDifferential.D k P f ∈ idealDifferentials k P I)
    (hr : f ∈ I.radical) :
    (squareDenominator k P I).mkQ ⟨f, hd⟩ = 0 ↔ f ∈ I ^ 2 := by
  obtain ⟨e, he⟩ := zeroCriticalKernelEquivalence k P I
  rw [← he f hd hr, Submodule.coe_eq_zero, e.map_eq_zero_iff, criticalClass_eq_zero_iff]
