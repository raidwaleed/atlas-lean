/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedOrdinarySourceComparison

/-!
# Tests for the comparison of the ordinary source locus with the nerve of its groupoid

We derive consequences of `classical_native_identity_ordinary_space_comparison` for path components
and homotopy classes of loops of the realizations, and consequences of the main steps of its proof:
full faithfulness on perfect complexes, vanishing of negative self-extensions, derived inverse
images along identities, and invariance of nerves under equivalences.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.NativeIdentityComplexesStack
open MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullback
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExtTest.AlgebraicGeometry.DerivedOrdinarySourceComparison

section Comparison

variable (k : Type u) [CommRing k] (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
  (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
  (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)
  (F : ScalarFrameEdgeMaps I P A) (C : OrdinaryCoefficientSource N A) (V : OrdinaryModuleSource C)
  (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
  (J : AffineEtaleModuleSource O (ordinaryRing A)) (G : ClassicalComplexComparison F V L J)
  (H : IdentityComplexesTransportSource L A J)

/-- Two points of the realization of the glueable locus are in the same path component if and only
if their images in the realization of the nerve are. -/
private theorem joined_map_iff
    (x x' : SSet.toTop.obj (universallyGlueableSpace r P A V L J)) :
    Joined (SSet.toTop.map (nativeOrdinaryComplexComparison G H) x)
      (SSet.toTop.map (nativeOrdinaryComplexComparison G H) x') ↔ Joined x x' :=
  ⟨(classical_native_identity_ordinary_space_comparison k N S R r I P A F C V O L J G H).2.1 x x',
    fun h ↦ h.map (SSet.toTop.map (nativeOrdinaryComplexComparison G H)).hom.continuous⟩

/-- Every path component of the realization of the nerve of the groupoid of complexes contains the
image of a point of the glueable locus. -/
private theorem exists_joined_map (y : SSet.toTop.obj (nerve (NativeComplexesFibre L A J))) :
    ∃ x : SSet.toTop.obj (universallyGlueableSpace r P A V L J),
      Joined (SSet.toTop.map (nativeOrdinaryComplexComparison G H) x) y :=
  (classical_native_identity_ordinary_space_comparison k N S R r I P A F C V O L J G H).1 y

/-- Loops of positive dimension of the glueable locus are homotopic if their images are. -/
private theorem loopClass_eq_of_map {n : ℕ} (hn : 0 < n)
    (x : SSet.toTop.obj (universallyGlueableSpace r P A V L J)) (a b : GenLoop (Fin n) _ x)
    (h : loopClass n _ (mapLoop (SSet.toTop.map (nativeOrdinaryComplexComparison G H)) n x a) =
      loopClass n _ (mapLoop (SSet.toTop.map (nativeOrdinaryComplexComparison G H)) n x b)) :
    loopClass n x a = loopClass n x b :=
  ((classical_native_identity_ordinary_space_comparison k N S R r I P A F C V O L J G H).2.2
    n hn x).2 a b h

end Comparison

section Perfect

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O A)

/-- The étale sheaf associated with a ring has no higher self-extensions. -/
private theorem subsingleton_ext_structureSheaf [HasExt.{u + 1} (EtaleModules O (Spec A))] (n : ℕ) :
    Subsingleton (Abelian.Ext.{u + 1} (J.functor.obj (ModuleCat.of A A))
      (J.functor.obj (ModuleCat.of A A)) (n + 1)) :=
  subsingleton_of_forall_eq 0 (J.ext_eq_zero n)

/-- The étale sheaves associated with strict perfect complexes are isomorphic in the derived
category only if the complexes are. -/
private theorem nonempty_iso_of_associated (K K' : StrictPerfectComplex A)
    (e : J.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj K.complex) ≅
      J.functor.mapDerivedCategory.obj (DerivedCategory.Q.obj K'.complex)) :
    Nonempty (DerivedCategory.Q.obj K.complex ≅ DerivedCategory.Q.obj K'.complex) := by
  obtain ⟨a, ha⟩ := (J.isHomBijective_strictPerfect K K').bijective_map.surjective e.hom
  obtain ⟨b, hb⟩ := (J.isHomBijective_strictPerfect K' K).bijective_map.surjective e.inv
  refine ⟨⟨a, b, ?_, ?_⟩⟩
  · apply (J.isHomBijective_strictPerfect K K).bijective_map.injective
    rw [CategoryTheory.Functor.map_comp, ha, hb, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · apply (J.isHomBijective_strictPerfect K' K').bijective_map.injective
    rw [CategoryTheory.Functor.map_comp, ha, hb, e.inv_hom_id, CategoryTheory.Functor.map_id]

/-- A strict perfect complex without negative self-extensions on its derived fibres has no negative
self-extensions. -/
private theorem subsingleton_shift_of_fibres (L : EtalePullbackSystem O)
    (K : StrictPerfectComplex A)
    (h : HasNoNegativeFibreExt L A (associatedEtaleDerived J K.complex)) (n : ℤ) (hn : n < 0) :
    Subsingleton (DerivedCategory.Q.obj K.complex ⟶ (DerivedCategory.Q.obj K.complex)⟦n⟧) :=
  let e := J.functor.mapDerivedCategoryFactors.app K.complex
  ((J.isHomBijective_strictPerfect K K).subsingleton_shift_iff n).2
    ((Iso.homCongr e ((shiftFunctor _ n).mapIso e)).subsingleton_congr.2
      (subsingleton_shift_of_complexesProperty ⟨⟨K, ⟨Iso.refl _⟩⟩, h⟩ hn))

/-- An object of the small étale derived category is zero as soon as its derived inverse image along
the identity is. -/
private theorem isZero_of_derivedPullback_id {X : Scheme.{u}} {D : EtaleRingedMapSource O (𝟙 X)}
    (L : EtaleDerivedPullbackSource D) (E : EtaleDerived O X)
    (h : IsZero ((etaleDerivedPullback L).obj E)) : IsZero E :=
  h.of_iso (nonempty_derivedPullback_id_iso L E).some.symm

end Perfect

/-- Equivalent categories have weakly equivalent nerves. -/
private theorem weakEquivalence_nerveMap {C D : Type u} [Category.{u} C] [Category.{u} D]
    (e : C ≌ D) : WeakEquivalence (nerveMap e.functor) :=
  (SSet.isHomotopyEquiv_nerveMap e.functor).isRealizationEquiv.weakEquivalence

end MathlibExtTest.AlgebraicGeometry.DerivedOrdinarySourceComparison
