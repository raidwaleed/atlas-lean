/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFamilyCharts
public import MathlibExt.AlgebraicGeometry.ClassicalEtalePushforwardCoherence

/-!
# Reading the affine presentations on a chart

For a chart with underlying scheme `Spec R`, pullback along its identification is isomorphic
to the identity. Consequently perfection and quasi-coherence give presentations of the actual
termwise restrictions of any cochain representative.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence (etaleDerivedId)
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

universe u
attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (C : ChartRestrictionSystem O) {X : SourceSpace.{u}}
    (K : CochainComplex (Modules X) ℤ)

/- The affine chart given by an étale map from a spectrum. -/
def spectrum (A : CommRingCat.{u}) (f : represented.obj (Spec A) ⟶ X.sheaf)
    (hf : IsRepresentablyEtale f) : AffineSourceChart X := ⟨⟨Spec A, f, hf⟩, A, rfl⟩

/- The complex `K`, restricted to the affine chart `U`. -/
abbrev sectionsOn (U : AffineSourceChart X) :=
  ((restrictChart C U).mapHomologicalComplex (.up ℤ)).obj K

private def spectrumComparison (A : CommRingCat.{u}) (f : represented.obj (Spec A) ⟶ X.sheaf)
    (hf : IsRepresentablyEtale f) :
    (affineChartRestriction O L C (spectrum A f hf)).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (sectionsOn C K (spectrum A f hf)) :=
  (etaleDerivedId (classical_etale_pushforward_coherence O L) (Spec A)).app
    ((chartDerivedRestriction (C.chart X (spectrum A f hf).chart)).obj (DerivedCategory.Q.obj K)) ≪≫
    (restrictChart C (spectrum A f hf)).mapDerivedCategoryFactors.app K

variable (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)

/- A perfect complex restricts to an affine perfect one on each étale spectrum. -/
theorem perfect_on_spectrum (h : IsSourcePerfect O L J C (DerivedCategory.Q.obj K))
    (A : CommRingCat.{u}) (f : represented.obj (Spec A) ⟶ X.sheaf)
    (hf : IsRepresentablyEtale f) :
    IsAffinePerfect (J A) (DerivedCategory.Q.obj (sectionsOn C K (spectrum A f hf))) := by
  obtain ⟨P, ⟨e⟩⟩ := h (spectrum A f hf)
  exact ⟨P, ⟨(spectrumComparison L C K A f hf).symm ≪≫ e⟩⟩

/- A quasi-coherent complex is associated to a complex of modules on each étale spectrum. -/
theorem qcoh_on_spectrum (h : IsSourceQuasiCoherent O L J C (DerivedCategory.Q.obj K))
    (A : CommRingCat.{u}) (f : represented.obj (Spec A) ⟶ X.sheaf)
    (hf : IsRepresentablyEtale f) :
    ∃ P : CochainComplex (ModuleCat.{u} A) ℤ, Nonempty
      (DerivedCategory.Q.obj (sectionsOn C K (spectrum A f hf)) ≅ associatedEtaleDerived
        (J A) P) := by
  obtain ⟨P, ⟨e⟩⟩ := h (spectrum A f hf)
  exact ⟨P, ⟨(spectrumComparison L C K A f hf).symm ≪≫ e⟩⟩

/- A map is a quasi-isomorphism if it is one on every étale spectrum. -/
theorem quasiIso_of_spectra {K K' : CochainComplex (Modules X) ℤ} (g : K ⟶ K')
    (h : ∀ (A : CommRingCat.{u}) (f : represented.obj (Spec A) ⟶ X.sheaf)
      (hf : IsRepresentablyEtale f),
      QuasiIso (((restrictChart C (spectrum A f hf)).mapHomologicalComplex (.up ℤ)).map g)) :
    QuasiIso g := by
  apply affine_quasiIso C
  rintro ⟨⟨S, f, hf⟩, A, e⟩
  change S = Spec A at e
  subst S
  exact h _ f hf

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
