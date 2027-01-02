/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
import MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
import MathlibExt.AlgebraicTopology.ModuleMooreComplex

/-!
# Ordinary coefficient units at vertices

Evaluation of a restricted DG module at the unique coefficient object intertwines
the two ordinary scalar actions. Transport the closed unit through this identification
and transpose it degreewise along extension and restriction of scalars.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open scoped Simplicial

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits

universe u v w

set_option backward.isDefEq.respectTransparency false

/-- Transpose an integer-indexed cochain map into the image of a right adjoint by
`Adjunction.homEquiv` and its two naturality laws. Both adjoints preserve zero morphisms
between categories with a common morphism universe. -/
def transpose {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (adj : F ⊣ G) {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (a : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L) :
    (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L where
  f n := (adj.homEquiv (K.X n) (L.X n)).symm (a.f n)
  comm' i j _ := by
    apply (adj.homEquiv (K.X i) (L.X j)).injective
    rw [adj.homEquiv_naturality_right]
    change _ = adj.homEquiv _ _ (F.map (K.d i j) ≫ _)
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact a.comm i j

/-- For adjoints preserving zero morphisms in the same morphism universe and a cochain
map into the right adjoint, `Adjunction.unit_comp_map_eq_iff` recovers its component
from `transpose` in every integer degree. -/
theorem transpose_apply {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] {F : C ⥤ D} {G : D ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (adj : F ⊣ G) {K : CochainComplex C ℤ} {L : CochainComplex D ℤ}
    (a : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj L) (n : ℤ) :
    adj.unit.app (K.X n) ≫ G.map ((transpose adj a).f n) = a.f n := by
  exact (adj.unit_comp_map_eq_iff ((transpose adj a).f n) (a.f n)).mpr rfl

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
  {A B : CommAlgCat.{u} k} (f : A ⟶ B)
  {C : OrdinaryCoefficientSource N A} {C' : OrdinaryCoefficientSource N B}

/-- Naturality at zero of the normalized coefficient inclusion, from
`HomologicalComplex.extendMap_f` and `ModuleMooreComplex.termEquiv_map_value`. -/
private theorem coefficient_zero (x : (normalizedComplex (ordinaryAlgebras.obj A)).X 0) :
    coefficient (ordinaryAlgebras.obj B) 0
      (((normalizedMap (ordinaryAlgebras.map f)).f 0).hom x) =
      f.hom (coefficient (ordinaryAlgebras.obj A) 0 x) := by
  let φ := Functor.whiskerRight (ordinaryAlgebras.map f) (toModules k)
  let t := (normalizedMooreComplex (ModuleCat.{u} k)).map φ
  let e := ComplexShape.embeddingUpIntLE 0
  have g := HomologicalComplex.extendMap_f t e (i := 0) (i' := 0) (by simp [e])
  unfold coefficient
  rw [show (normalizedMap (ordinaryAlgebras.map f)).f 0 = _ from g]
  let y := (normalizedDegreeIso (ordinaryAlgebras.obj A) 0).hom x
  refine Eq.trans ?_ (ModuleMooreComplex.termEquiv_map_value _ φ 0 y)
  exact congrArg (ModuleCat.Hom.hom ((inclusionOfMooreComplexMap
    (ordinaryAlgebras.obj B ⋙ toModules k)).f 0))
      (Iso.inv_hom_id_apply (normalizedDegreeIso (ordinaryAlgebras.obj B) 0) ((t.f 0) y))

/-- The degree-zero normalization sends the coefficient functor's map to the given
algebra morphism, by `ShuffleAlgebraFunctor.map_eq` and `coefficient_zero`. -/
private theorem degree_zero (C : OrdinaryCoefficientSource N A) (C' : OrdinaryCoefficientSource N B)
    (a : A) :
    ((N.functor.map (ordinaryAlgebras.map f)).hom.f 0).hom (C.degreeZero.symm a) =
      C'.degreeZero.symm (f.hom a) := by
  rw [LinearEquiv.eq_symm_apply, C'.degreeZero_eq]
  have h := congrArg (fun m => m.f 0) (N.map_eq (ordinaryAlgebras.map f))
  simp only [HomologicalComplex.comp_f] at h
  have t := ConcreteCategory.congr_hom h (C.degreeZero.symm a)
  refine (congrArg (coefficient (ordinaryAlgebras.obj B) 0) t).trans ?_
  refine (coefficient_zero f _).trans ?_
  exact congrArg f.hom ((C.degreeZero_eq (C.degreeZero.symm a)).symm.trans
    (C.degreeZero.apply_symm_apply a))

variable (V : OrdinaryModuleSource C) (V' : OrdinaryModuleSource C')
  (M : RightModule k (coefficientCategory N (ordinaryAlgebras.obj B)))

private theorem restricted_action
    (T : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A)))
    (e : T = restrictModule (coefficientMap N (ordinaryAlgebras.map f)) M)
    (n : ℤ) (a : A) (x : (V.functor.obj T).X n) :
    let i : T.toEnrichedFunctor.obj (op PUnit.unit) ≅ M.toEnrichedFunctor.obj (op PUnit.unit) :=
      eqToIso (by rw [e]; rfl)
    let y := ((V.underlyingIso.hom.app T).f n).hom x
    (i.hom.f n).hom (((V.underlyingIso.hom.app T).f n).hom (a • x)) =
      cochainEval k ((i.hom.f n).hom y) 0 n (add_zero n)
        (M.toEnrichedFunctor.dgMap 0 (C'.degreeZero.symm (f.hom a))) := by
  subst T
  dsimp only
  rw [V.action]
  change cochainEval k _ 0 n _
    ((EnrichedFunctor.comp (Cochains k)
      (EnrichedFunctor.op (coefficientMap N (ordinaryAlgebras.map f)))
      M.toEnrichedFunctor).dgMap 0 (C.degreeZero.symm a)) = _
  rw [EnrichedFunctor.comp_dgMap]
  refine congrArg (fun t => cochainEval k _ 0 n (add_zero n) (M.toEnrichedFunctor.dgMap 0 t))
    ?_
  rw [EnrichedFunctor.dgMap_apply]
  exact degree_zero f C C' a

variable (S)

/-- The underlying comparison between ordinary realizations after restriction. -/
private def underlying :
    ((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex (.up ℤ)).obj
        (V.functor.obj ((S.restriction _ _ (ordinaryAlgebras.map f)).functor.obj M)) ⟶
      ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex (.up ℤ)).obj
        (V'.functor.obj M) :=
  V.underlyingIso.hom.app _ ≫ (restrictedCoefficientValueIso S f M).hom ≫
    V'.underlyingIso.inv.app M

private theorem underlying_apply (n : ℤ)
    (x : (V.functor.obj ((S.restriction _ _ (ordinaryAlgebras.map f)).functor.obj M)).X n) :
    ((V'.underlyingIso.hom.app M).f n).hom (((underlying S f V V' M).f n).hom x) =
      ((restrictedCoefficientValueIso S f M).hom.f n).hom
        (((V.underlyingIso.hom.app _).f n).hom x) := by
  have h : underlying S f V V' M ≫ V'.underlyingIso.hom.app M =
      V.underlyingIso.hom.app _ ≫ (restrictedCoefficientValueIso S f M).hom := by
    simp [underlying, moduleEvaluationFunctor]
  have t := congrArg (fun a => a.f n) h
  exact ConcreteCategory.congr_hom t x

private theorem underlying_smul (n : ℤ) (a : A)
    (x : (V.functor.obj ((S.restriction _ _ (ordinaryAlgebras.map f)).functor.obj M)).X n) :
    ((underlying S f V V' M).f n).hom (a • x) =
      f.hom a • (show (V'.functor.obj M).X n from ((underlying S f V V' M).f n).hom x) := by
  let e := (V'.underlyingIso.app M)
  have h := ConcreteCategory.bijective_of_isIso
    (((HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) n).mapIso e).hom)
  apply h.injective
  change ((V'.underlyingIso.hom.app M).f n).hom _ =
    ((V'.underlyingIso.hom.app M).f n).hom _
  rw [underlying_apply, V'.action, underlying_apply]
  exact restricted_action f (C' := C') V M _
    ((S.restriction _ _ (ordinaryAlgebras.map f)).object_eq M) n a x

private def restrictionMap :
    V.functor.obj ((S.restriction _ _ (ordinaryAlgebras.map f)).functor.obj M) ⟶
      ((ModuleCat.restrictScalars f.hom.toRingHom).mapHomologicalComplex (.up ℤ)).obj
        (V'.functor.obj M) where
  f n := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars f.hom.toRingHom).obj ((V'.functor.obj M).X n))
    { toFun := fun x => ((underlying S f V V' M).f n).hom x
      map_add' := fun x y => map_add ((underlying S f V V' M).f n).hom x y
      map_smul' := fun a x => underlying_smul S f V V' M n a x }
  comm' i j _ := by
    ext x
    exact ConcreteCategory.congr_hom ((underlying S f V V' M).comm i j) x

/-- The scalar extension of the restricted closed map agrees on generators with evaluation
at the unique coefficient object, by `transpose_apply` and
`DGFunctor.dgApp_homEquivDGCycles_apply`. -/
private theorem restriction_unit
    {T : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
    (a : DGHom k 0 T ((S.restriction _ _ (ordinaryAlgebras.map f)).functor.obj M))
    (h : dgDifferential k 0 a = 0) (n : ℤ) (x : (V.functor.obj T).X n) :
    let b := V.functor.map (closedModuleMap a h) ≫ restrictionMap S f V V' M
    let g := transpose (ModuleCat.extendRestrictScalarsAdj f.hom.toRingHom) b
    ((V'.underlyingIso.hom.app M).f n).hom
      ((g.f n).hom ((ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom.toRingHom).hom x)) =
      ((restrictedCoefficientValueIso S f M).hom.f n).hom
        (cochainEval k (((V.underlyingIso.hom.app T).f n).hom x) 0 n (add_zero n)
          (DGFunctor.dgApp k (C := (coefficientCategory N (ordinaryAlgebras.obj A))ᵒᵖ)
            0 (op PUnit.unit) a)) := by
  intro b g
  have e := transpose_apply (ModuleCat.extendRestrictScalarsAdj f.hom.toRingHom) b n
  have t := ConcreteCategory.congr_hom e x
  refine (congrArg ((V'.underlyingIso.hom.app M).f n).hom t).trans ?_
  refine (underlying_apply S f V V' M n
    (((V.functor.map (closedModuleMap a h)).f n).hom x)).trans ?_
  apply congrArg ((restrictedCoefficientValueIso S f M).hom.f n).hom
  have i := congrArg (fun p => p.f n) (V.underlyingIso.hom.naturality (closedModuleMap a h))
  refine (ConcreteCategory.congr_hom i x).trans ?_
  have d := DGFunctor.dgApp_homEquivDGCycles_apply k (closedModuleMap a h) (op PUnit.unit)
  rw [← DGNatTrans.dgApp_eq_dgClosedHom] at d
  unfold closedModuleMap at d
  rw [Equiv.apply_symm_apply] at d
  rw [cochainEval_apply]
  exact congrArg (fun t => (t.v n n (add_zero n)).hom
    (((V.underlyingIso.hom.app T).f n).hom x)) d.symm

/-- For a chosen scalar frame point, strict perfect system, and ordinary realizations over
the two coefficient algebras, extend the complex at any vertex to its image along the given
algebra map. The closed module unit determines the map on every generator by `transpose_apply`. -/
def ordinary {R : DGFrame k (oppositeCategory (scalarCategory k))}
    (r : ScalarFramePoint R) (P : StrictPerfectSystem N S)
    (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
    OrdinaryCoefficientMap r P f V V' E where
  map := transpose (ModuleCat.extendRestrictScalarsAdj f.hom.toRingHom)
    (V.functor.map (closedModuleMap (P.unit _ _ (ordinaryAlgebras.map f) (E.obj r.point))
      (P.unit_closed _ _ _ _)) ≫ restrictionMap S f V V' _)
  unit_eq := restriction_unit S f V V' _ (P.unit _ _ (ordinaryAlgebras.map f) (E.obj r.point))
    (P.unit_closed _ _ _ _)

end MathlibExt.AlgebraicGeometry.OrdinaryVertexCoefficientUnits
