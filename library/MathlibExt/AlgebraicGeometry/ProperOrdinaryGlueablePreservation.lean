/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
import MathlibExt.AlgebraicGeometry.DGLargeModuleLift
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ProjectiveReplacement
import MathlibExt.AlgebraicGeometry.SpaceFamilyComplexTransport
import MathlibExt.CategoryTheory.DGFrameMappingKan

/-!
# Coefficient change preserves the ordinary glueable locus

Let `A ⟶ A'` be a map of commutative algebras over the base ring of a proper flat family. A vertex
of the underived moduli space over `A` is glueable if its realization on the coefficient family of
`A` is relatively perfect and has no negative self-extensions on the fibres over fields.
`native_glueable_coefficient_preservation`: given a coefficient transport between ordinary module
realizations over `A` and `A'`, the image over `A'` of a glueable vertex is glueable.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGEnvelopingSlice
open MathlibExt.CategoryTheory.DGEnvelopingSlice.Internal
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DGFrameAllSimplexUnits
open MathlibExt.AlgebraicGeometry.DGLargeModuleLift
open MathlibExt.AlgebraicGeometry.DGLargeModuleLift.Internal
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryGlueableRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
open MathlibExt.AlgebraicGeometry.SpaceCoefficientPullbackCoherence
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

universe u
attribute [local instance] HasDerivedCategory.standard

section Modules

variable {k : Type u} [CommRing k]

/-- The augmentation of a cofibrant replacement of a DG category is surjective on objects. -/
private theorem exists_augmentation_obj {R : Type*} [CommRing R] {C : DGCat R}
    (r : CofibrantReplacement C) (y : C) : ∃ x : r.category, r.augmentation.obj x = y := by
  obtain ⟨x, ⟨e⟩⟩ := r.trivialFibration.2.essentiallySurjective y
  obtain ⟨⟨x'⟩, -, h, -⟩ := r.trivialFibration.1.2 (DGHomotopyCategory.of R x)
    (DGHomotopyCategory.of R y) e
  exact ⟨x', congrArg (DGHomotopyCategory.underlying R) h⟩

/-- The coefficient units of a strict perfect system give a closed map from the module of a moduli
vertex to that of its coefficient change, whose slices are extensions of scalars. -/
private theorem exists_vertex_extension {T : DGCat k} (F : DGFrame k (oppositeCategory T))
    {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N} (P : StrictPerfectSystem N S)
    {A A' : MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.SAlg k} (f : A ⟶ A')
    (e : EnrichedFunctor (Cochains k) (F.diagram.obj ⦋0⦌) (P.functor.obj A)) :
    ∃ v : DGHom k 0 (uncurry (vertexBimodule F P A e))
      (restrictModule (mapRight (coefficientMap N f) (F.diagram.obj ⦋0⦌))
        (uncurry (vertexBimodule F P A' (e.comp (Cochains k) (P.functor.map f))))),
      dgDifferential k 0 v = 0 ∧ ∀ x, IsExtension (coefficientMap N f)
        (sliceHom (coefficientMap N f) x v) := by
  refine exists_uncurry_extension (S.restriction A A' f) (fun x => P.unit A A' f (e.obj x))
    (fun x => P.unit_closed A A' f (e.obj x)) ?_ ?_
  · intro x x' p a
    have h := P.source_naturality A A' f (e.obj x) (e.obj x')
      ((P.realization A').obj ((P.functor.map f).obj (e.obj x'))).obj p 0 p (e.dgMap p a)
      (dgId k _) (add_zero p)
    rw [P.hom_formula, P.hom_formula, EnrichedFunctor.dgMap_dgId] at h
    have e₁ : (vertexBimodule F P A e).toEnrichedFunctor.dgMap p a =
        ((P.realization A).comp (Cochains k) (perfectToRaw (coefficientCategory N A))).dgMap p
          (e.dgMap p a) :=
      (EnrichedFunctor.comp_dgMap (e.comp (Cochains k) (P.realization A))
        (perfectToRaw (coefficientCategory N A)) a).trans
          ((congrArg _ (EnrichedFunctor.comp_dgMap e (P.realization A) a)).trans
            (EnrichedFunctor.comp_dgMap (P.realization A)
              (perfectToRaw (coefficientCategory N A)) (e.dgMap p a)).symm)
    have e₂ : (vertexBimodule F P A' (e.comp (Cochains k)
        (P.functor.map f))).toEnrichedFunctor.dgMap p a =
        ((P.realization A').comp (Cochains k) (perfectToRaw (coefficientCategory N A'))).dgMap p
          (EnrichedFunctor.dgMap (P.functor.map f) p (e.dgMap p a)) :=
      (EnrichedFunctor.comp_dgMap ((e.comp (Cochains k) (P.functor.map f)).comp (Cochains k)
        (P.realization A')) (perfectToRaw (coefficientCategory N A')) a).trans
          ((congrArg _ ((EnrichedFunctor.comp_dgMap (e.comp (Cochains k) (P.functor.map f))
            (P.realization A') a).trans
              (congrArg _ (EnrichedFunctor.comp_dgMap e (P.functor.map f) a)))).trans
            (EnrichedFunctor.comp_dgMap (P.realization A')
              (perfectToRaw (coefficientCategory N A')) _).symm)
    exact (congrArg₂ (fun z w => dgComp k z w (add_zero p)) e₁ (dgComp_dgId k _).symm).trans
      (h.symm.trans (congrArg (fun z => dgComp k (P.unit A A' f (e.obj x))
        ((S.restriction A A' f).functor.dgMap p z) (zero_add p))
          ((dgComp_dgId k _).trans e₂.symm)))
  · intro x N' n
    have h : (fun a : DGHom k n ((P.realization A').obj ((P.functor.map f).obj (e.obj x))).obj N' =>
        dgComp k (P.unit A A' f (e.obj x)) ((S.restriction A A' f).functor.dgMap n a)
          (zero_add n)) = fun a => (P.homIso A A' f (e.obj x) N').hom.f n a :=
      funext fun a => (P.hom_formula A A' f (e.obj x) N' n a).symm
    exact (congrArg Function.Bijective h).mpr
      (ConcreteCategory.bijective_of_isIso ((P.homIso A A' f (e.obj x) N').hom.f n))

/-- Let `P` be a cofibrant module quasi-isomorphic to the module of a moduli vertex. If the
extension of scalars of the lift of `P` is quasi-isomorphic to a cofibrant lift of `P'`, then `P'`
is quasi-isomorphic to the module of the coefficient change of the vertex. -/
private theorem exists_quasiIso_vertex (UL : CochainLiftModel k) {T : DGCat k}
    (F : DGFrame k (oppositeCategory T)) {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
    (PP : StrictPerfectSystem N S)
    {A A' : MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.SAlg k} (f : A ⟶ A')
    (e : EnrichedFunctor (Cochains k) (F.diagram.obj ⦋0⦌) (PP.functor.obj A))
    (U : EnvelopingModuleModel (vertexBimodule F PP A e))
    (U' : EnvelopingModuleModel (vertexBimodule F PP A' (e.comp (Cochains k) (PP.functor.map f))))
    (φ : enveloping (F.diagram.obj ⦋0⦌) (coefficientCategory N A) ⟶
      enveloping (F.diagram.obj ⦋0⦌) (coefficientCategory N A'))
    (hφ : φ = mapRight (coefficientMap N f) (F.diagram.obj ⦋0⦌))
    (R : RestrictionModel (liftSmallDGMap UL φ)) (E : ExtensionModel (liftSmallDGMap UL φ) R)
    {P : RightModule k (enveloping (F.diagram.obj ⦋0⦌) (coefficientCategory N A))}
    {P' : RightModule k (enveloping (F.diagram.obj ⦋0⦌) (coefficientCategory N A'))}
    (hP : IsCofibrantModule P) (q : P ⟶ U.module) (hq : ∀ X, QuasiIso (moduleComponent q X))
    (PL : DGDerivedModules (LargeScalar k) (liftedDGCategory UL
      (enveloping (F.diagram.obj ⦋0⦌) (coefficientCategory N A))))
    (PL' : DGDerivedModules (LargeScalar k) (liftedDGCategory UL
      (enveloping (F.diagram.obj ⦋0⦌) (coefficientCategory N A'))))
    (hL : PL.obj = liftModule UL P) (hL' : PL'.obj = liftModule UL P')
    (c : (E.functor.obj PL).obj ⟶ PL'.obj) (hc : ∀ X, QuasiIso (moduleComponent c X)) :
    ∃ θ : P' ⟶ U'.module, ∀ X, QuasiIso (moduleComponent θ X) := by
  subst hφ
  obtain ⟨d, hd, hd'⟩ := exists_isUniversal_of_liftModule _ R E PL PL' hL hL' c hc
  obtain ⟨v, hv, hv'⟩ := exists_vertex_extension F PP f e
  rw [module_eq_uncurry U']
  have hU := module_eq_uncurry U
  generalize U.module = V at q hq hU
  subst hU
  have hV (x : F.diagram.obj ⦋0⦌) :
      IsCofibrantModule (slice (uncurry (vertexBimodule F PP A e)) x) := by
    rw [slice_uncurry]
    exact ((PP.realization A).obj (e.obj x)).property.1
  exact exists_quasiIso_of_slicewise_extension
    (MathlibExt.CategoryTheory.DGFibrations.isCofibrant_diagram_obj F ⦋0⦌)
    (coefficientMap N f) hP q hq hV v hv hv' d hd hd'

end Modules

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N} (P : StrictPerfectSystem N S)
    (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)

/-- Relative perfection and the absence of negative self-extensions on the fibres over fields are
invariant under isomorphism in the derived category. -/
private theorem complexesProperty_of_iso {T₀ : FamilyTest D} {E E' : Derived (familySpace D T₀)}
    (i : E ≅ E') (h : ComplexesProperty Q L J C D T₀ E) : ComplexesProperty Q L J C D T₀ E' := by
  refine ⟨fun U x => ?_, fun K _ y n hn => ?_⟩
  · obtain ⟨V, a, hx, K, ⟨e⟩⟩ := h.1 U x
    exact ⟨V, a, hx, K, ⟨((affineRestriction L C V).mapIso i).symm ≪≫ e⟩⟩
  · have := h.2 K y n hn
    let a := (pull Q (familyMap (fieldFamilyMap T₀ K y))).mapIso i
    exact (a.symm.homCongr ((shiftFunctor _ n).mapIso a.symm)).injective.subsingleton

/-- The realization of a module `V` is the geometric complex of every object of the roof whose
module is quasi-isomorphic to `V`. -/
private theorem nonempty_realization_iso {A : CommAlgCat.{u} B.ring}
    {G : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A}
    (R : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A G) (x : R.roof.source.category)
    {V : RightModule B.ring (ordinaryEnvelope F N A)}
    (q : (R.roof.source.augmentation.obj x).down.obj ⟶ V)
    (hq : ∀ X, QuasiIso (moduleComponent q X)) :
    Nonempty (R.functor.obj ((moduleQ (fun X : (ordinaryEnvelope F N A)ᵒᵖ =>
      canonicalEvaluation (k := B.ring) X)).obj V) ≅
        DerivedCategory.Q.obj (R.roof.geometric.obj x).obj) := by
  have := moduleMap_isIso (ordinaryEnvelope F N A) q hq
  exact ⟨(R.functor.mapIso (asIso ((moduleQ (fun X : (ordinaryEnvelope F N A)ᵒᵖ =>
    canonicalEvaluation (k := B.ring) X)).map q))).symm ≪≫
      eqToIso (congrArg R.functor.obj (R.moduleObject x)).symm ≪≫
        R.normalized.app (ForgetEnrichment.of _ x) ≪≫ eqToIso (R.geometricObject x)⟩

/-- The complete native coefficient diagram transports the actual locus of the SAME realized source objects. -/
public theorem native_glueable_coefficient_preservation {A A' : CommAlgCat.{u} B.ring} (f : A ⟶ A')
    (G : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A)
    (G' : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A')
    (R : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A G)
    (R' : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A' G')
    (H : OrdinaryCoefficientTransport O L J C D B SB UL T F Q FB f G G' R R')
    (M : ModuliSimplexModuleSources F P A) (M' : ModuliSimplexModuleSources F P A') :
    ∀ e : ((underivedModuliFunctor F P).obj A) _⦋0⦌,
      IsGlueableVertex O L J C D B SB UL T F P Q FB A G R M e →
      IsGlueableVertex O L J C D B SB UL T F P Q FB A' G' R' M'
        (((underivedModuliFunctor F P).map f).app (op ⦋0⦌) e) := by
  intro e he
  -- An object of the roof over a cofibrant replacement of the module of the vertex.
  let r := MathlibExt.CategoryTheory.DGModuleCells.projectiveReplacement (M.vertex e).module
  obtain ⟨x, hx⟩ := exists_augmentation_obj R.roof.source
    (ULift.up (⟨r.module, r.cofibrant⟩ : DGDerivedModules B.ring (ordinaryEnvelope F N A)))
  obtain ⟨q, hq⟩ : ∃ q : (R.roof.source.augmentation.obj x).down.obj ⟶ (M.vertex e).module,
      ∀ X, QuasiIso (moduleComponent q X) := by
    rw [hx]
    exact ⟨r.augmentation, fun X => (r.trivialFibration X).1⟩
  -- The module of its target is quasi-isomorphic to the module of the coefficient change.
  let x' := H.target.obj x
  obtain ⟨θ, hθ⟩ := exists_quasiIso_vertex UL F P (ordinaryAlgebras.map f) e (M.vertex e)
    (M'.vertex (((underivedModuliFunctor F P).map f).app (op ⦋0⦌) e)) H.coefficient.functor
    (functor_eq_mapRight _ H.coefficient) H.restriction H.extension
    (P' := (R'.roof.source.augmentation.obj x').down.obj)
    (R.roof.source.augmentation.obj x).down.property q hq (R.roof.modules.obj x)
    (R'.roof.modules.obj x') (eq_liftModule UL _ _ (R.roof.value x) (R.roof.action x))
    (eq_liftModule UL _ _ (R'.roof.value x') (R'.roof.action x'))
    ((DGFunctor.homEquivDGCycles (LargeScalar B.ring) _ _).symm
      ⟨H.moduleComparison.dgApp x, H.moduleComparison.dgApp_mem_dgCycles x⟩) (H.moduleWeak x)
  obtain ⟨i⟩ := nonempty_realization_iso O L J C D B SB UL T F Q FB R x q hq
  obtain ⟨i'⟩ := nonempty_realization_iso O L J C D B SB UL T F Q FB R' x' θ hθ
  -- The geometric comparison identifies the second realization with a pullback of the first.
  exact complexesProperty_of_iso O L J C D Q
    ((pull Q (coefficientGeometricArrow D B f)).mapIso i ≪≫
      coefficientGeometricComparison O L J C D B SB UL T F Q FB f G G' R R' H x ≪≫ i'.symm)
    ((native_space_complexes_pullback_preserves O Q L J C D _ _ (coefficientArrow D B f)).preserves
      _ he)

end WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted
