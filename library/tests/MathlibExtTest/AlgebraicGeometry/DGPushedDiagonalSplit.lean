/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGPushedDiagonalSplit

/-! Restricting the comparison to either summand recovers its prescribed unit mate. -/

open CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open MathlibExt.CategoryTheory.DGInductionCoherenceModels
open MathlibExt.CategoryTheory.DGInductionSplittingModels
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

example {k : Type u} [Field k] {A B X : DGCat k}
    (P : DGCoproductModel A B) (f : P.category ⟶ X)
    (Ta : EnvelopingMap P.inl) (Tb : EnvelopingMap P.inr) (Tf : EnvelopingMap f)
    (Tea : EnvelopingMap (P.inl ≫ f)) (Teb : EnvelopingMap (P.inr ≫ f))
    (Ra : RestrictionModel Ta.functor) (Rb : RestrictionModel Tb.functor)
    (Rf : RestrictionModel Tf.functor)
    (Rea : RestrictionModel Tea.functor) (Reb : RestrictionModel Teb.functor)
    (Lf : ExtensionModel Tf.functor Rf)
    (Lea : ExtensionModel Tea.functor Rea) (Leb : ExtensionModel Teb.functor Reb)
    (CA : RestrictionCompositionModel P.inl f Ta Tf Tea Ra Rf Rea)
    (CB : RestrictionCompositionModel P.inr f Tb Tf Teb Rb Rf Reb)
    {DA : EnvelopingModuleModel (diagonal A)} {DB : EnvelopingModuleModel (diagonal B)}
    {DD : EnvelopingModuleModel (diagonal P.category)}
    {FA : FreeDiagonalSystem A} {FB : FreeDiagonalSystem B} {FD : FreeDiagonalSystem P.category}
    (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB) (PD : BarDiagonalModel DD FD)
    (ba : BarRestrictionMapModel P.inl Ta Ra PA PD)
    (bb : BarRestrictionMapModel P.inr Tb Rb PB PD) :
    let S := dg_pushed_diagonal_split k A B X P f Ta Tb Tf Tea Teb Ra Rb Rf Rea Reb
      Lf Lea Leb CA CB DA DB DD FA FB FD PA PB PD ba bb
    (Lea.homIso ⟨PA.module, PA.cofibrant⟩ (pushedDiagonal Lf PD).obj).hom.f 0
        (moduleCycle (S.sum.inl ≫ S.comparison)) = barInclusionUnit Lf CA ba ∧
      (Leb.homIso ⟨PB.module, PB.cofibrant⟩ (pushedDiagonal Lf PD).obj).hom.f 0
        (moduleCycle (S.sum.inr ≫ S.comparison)) = barInclusionUnit Lf CB bb := by
  intro S
  erw [S.comparison_inl, S.comparison_inr]
  exact ⟨S.inl_mate, S.inr_mate⟩
