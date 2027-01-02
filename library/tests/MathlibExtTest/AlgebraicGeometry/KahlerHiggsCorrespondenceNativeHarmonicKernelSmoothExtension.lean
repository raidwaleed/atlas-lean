/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.KahlerHiggsCorrespondenceNativeHarmonicKernelSmoothExtension

/-! # Tests for the smooth scalar extension of the harmonic kernel -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
open MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels
open scoped Manifold ContDiff

-- No Hausdorff, countability or compactness hypothesis is needed.
variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  {r : ℕ} (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [KernelSheafCondition B h A] [SectionCalculus B 0] [SmoothSectionMultiplication B]
  [SmoothBundleSheafCondition B] (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
  (hh : IsPluriharmonic B h A)

-- The inverse sends a kernel section, seen as a smooth section, to its scalar-extension unit.
example (U : Opens M) (s : holomorphicKernel B h A U) :
    ((native_harmonic_kernel_smooth_extension B h A S hh).iso.inv.val.app (op U)).hom
      (⟨s.val, s.property.1⟩ : smoothSectionModule B U) =
        smoothExtensionSection S (holomorphicModule B h A) U s := by
  let I := native_harmonic_kernel_smooth_extension B h A S hh
  have hs : (I.iso.hom.val.app (op U)).hom
      (smoothExtensionSection S (holomorphicModule B h A) U s) =
        (⟨s.val, s.property.1⟩ : smoothSectionModule B U) := Subtype.ext (I.normalized U s)
  rw [← hs]
  exact congrArg (fun f : (smoothScalarExtension S).obj (holomorphicModule B h A) ⟶
    (smoothScalarExtension S).obj (holomorphicModule B h A) ↦
      (f.val.app (op U)).hom (smoothExtensionSection S (holomorphicModule B h A) U s))
    I.iso.hom_inv_id

-- The identity of the kernel acts as the identity on the smooth sections.
example : kernelSmoothMap B h A S (native_harmonic_kernel_smooth_extension B h A S hh)
    (native_harmonic_kernel_smooth_extension B h A S hh) (𝟙 _) = 𝟙 _ := by
  simp [kernelSmoothMap]
