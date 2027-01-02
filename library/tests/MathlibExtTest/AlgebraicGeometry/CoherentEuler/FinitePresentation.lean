/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.FinitePresentation

/-!
# Tests for the comparison of coherent and finitely presented sheaves

On a locally Noetherian scheme the structure sheaf is finitely presented, and so is the kernel of a
morphism of finitely presented sheaves, because this is known for coherent sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (structureModule)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

example : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (structureModule X) :=
  isCoh_iff_isFinitePresentation.1 isCoh_structureModule

example {F G : X.Modules} (φ : F ⟶ G)
    (hF : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) F)
    (hG : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) G) :
    SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) (kernel φ) :=
  isCoh_iff_isFinitePresentation.1 ((isCoh_iff_isFinitePresentation.2 hF).kernel φ
    (isCoh_iff_isFinitePresentation.2 hG).isQC)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
