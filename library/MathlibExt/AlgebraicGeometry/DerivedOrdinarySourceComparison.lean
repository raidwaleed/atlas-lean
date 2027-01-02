/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineEtalePerfectComplexes
public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalIdentitySourceTransportEquivalence
public import MathlibExt.AlgebraicGeometry.DerivedGroupoidTruncationEdges
public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryStrictPerfect
public import MathlibExt.AlgebraicGeometry.SmallEtaleDerivedPullbackIdentity
public import MathlibExt.CategoryTheory.DGMappingNerveLifting
public import MathlibExt.CategoryTheory.Functor.HeterogeneousMaps

/-!
# The ordinary source locus has no higher automorphism homotopy

We prove that the comparison map from the universally glueable locus of the underived moduli space
to the nerve of the groupoid of complexes on the source fibre is a weak equivalence
(`classical_native_identity_ordinary_space_comparison`).

The mapping space of DG functors maps to the nerve of the groupoid of homotopy equivalences between
objects of the enhanced category by a trivial Kan fibration
(`MathlibExt.DGSource.DGMappingNerve.toNerve_hasLiftingProperty`), because universally glueable
objects have no negative self-extensions (`exactAt_of_isGlueable`). The groupoid of homotopy
equivalences is compared with the groupoid of complexes on the small étale site by the functor
`etaleFunctor`, which is fully faithful on perfect objects (`etaleMap_eq_iff`, `exists_etaleMap_eq`)
and essentially surjective (`exists_iso_etaleOf`).

References: Toën--Vaquié math/0503269v5 §3.1 pp36--37 and p8;
Stacks 03G8, 06YY, 0D6D, 0DLD/0DLE. The native ordinary-stack source
is ComplexesStack.lean at AxiomMath/Stacks
c496df0d9beea9deaeabcea8492605f9a0a2313b; its general algebraic-space
algebraicity theorem is not re-requested here.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MonoidalCategory
open MathlibExt.DGSource MathlibExt.DGSource.DGMappingNerve
open DGHomotopyCategory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonModels
open MathlibExt.AlgebraicGeometry.NativeIdentityComplexesStack
open MathlibExt.AlgebraicGeometry.DerivedNativeComplexTruncation
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinarySourceComparison

/-! ### The scalar category -/

section Scalar

variable (k : Type u) [CommRing k]

/-- The opposite of the scalar category has at most one object. -/
instance subsingleton_scalarCategory : Subsingleton (oppositeCategory (scalarCategory k)) :=
  inferInstanceAs (Subsingleton (PUnit.{u + 1}ᵒᵖ))

/-- The opposite of the scalar category has an object. -/
instance nonempty_scalarCategory : Nonempty (oppositeCategory (scalarCategory k)) :=
  inferInstanceAs (Nonempty (PUnit.{u + 1}ᵒᵖ))

/-- The degree-zero morphisms of the scalar category are the elements of the base ring. -/
def scalarHomEquiv (s t : oppositeCategory (scalarCategory k)) : DGHom k 0 s t ≃ₗ[k] k :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).toLinearEquiv

/-- The identity of an object of the opposite scalar category has scalar coordinate one. -/
theorem scalarHomEquiv_dgId (t : oppositeCategory (scalarCategory k)) :
    scalarHomEquiv k t t (dgId k t) = 1 := by
  rw [dgId_def]
  let i := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))
  change i.hom.hom ((HomologicalComplex.Hom.f (𝟙 (𝟙_ (Cochains k)) :
    𝟙_ (Cochains k) ⟶ 𝟙_ (Cochains k)) 0).hom (i.inv.hom (1 : k))) = 1
  rw [HomologicalComplex.id_f]
  exact ConcreteCategory.congr_hom i.inv_hom_id (1 : k)

/-- The scalar category is a unit DG category. -/
def scalarUnitStructure : DGUnitStructure k (oppositeCategory (scalarCategory k)) where
  coord {s t} := scalarHomEquiv k s t
  coord_dgId t := scalarHomEquiv_dgId k t
  coord_dgComp {s t r} f g := by
    obtain rfl := Subsingleton.elim s t
    obtain rfl := Subsingleton.elim s r
    have hc (c : k) : scalarHomEquiv k s s (c • dgId k s) = c := by
      rw [map_smul, scalarHomEquiv_dgId]
      exact mul_one c
    have h (a : DGHom k 0 s s) : ∃ c : k, a = c • dgId k s :=
      ⟨scalarHomEquiv k s s a, (scalarHomEquiv k s s).injective (hc _).symm⟩
    obtain ⟨a, rfl⟩ := h f
    obtain ⟨b, rfl⟩ := h g
    rw [smul_dgComp, dgComp_smul, dgId_dgComp, smul_smul, hc, hc, hc]
  eq_zero {s t n} hn f := by
    have h : IsZero ((𝟙_ (Cochains k)).X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k)) n hn
    have := ModuleCat.subsingleton_of_isZero h
    exact Subsingleton.elim (α := (𝟙_ (Cochains k)).X n) f 0

end Scalar

/-! ### The comparison functor -/

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {S : AffineScalarSystem N}
  (P : StrictPerfectSystem N S) {A : CommAlgCat.{u} k} {C : OrdinaryCoefficientSource N A}
  (V : OrdinaryModuleSource C) {O : ∀ X : Scheme.{u}, EtaleStructureSource X}
  (L : EtalePullbackSystem O) (J : AffineEtaleModuleSource O (ordinaryRing A))

section Comparison

variable (A) in
/-- The realization of the enhanced category in DG modules. -/
def rawRealization : EnrichedFunctor (Cochains k) (P.functor.obj (ordinaryAlgebras.obj A))
    (RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))) :=
  (P.realization (ordinaryAlgebras.obj A)).comp (Cochains k)
    (perfectToRaw (coefficientCategory N (ordinaryAlgebras.obj A)))

/-- The complex of sheaves given by an object of the enhanced category, in the derived category. -/
def etaleOf (d : P.functor.obj (ordinaryAlgebras.obj A)) : EtaleDerived O (Spec (ordinaryRing A)) :=
  associatedEtaleDerived J (V.functor.obj ((rawRealization P A).obj d))

/-- The morphism in the derived category given by a closed morphism of the enhanced category. -/
def etaleMap {d d' : P.functor.obj (ordinaryAlgebras.obj A)} (b : DGHom k 0 d d')
    (hb : b ∈ dgCycles k d d') : etaleOf P V J d ⟶ etaleOf P V J d' :=
  DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map (V.functor.map
    (closedModuleMap ((rawRealization P A).dgMap 0 b)
      ((rawRealization P A).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1 hb)))))

/-- The module map of an identity is the identity. -/
theorem closedModuleMap_dgId {C₀ : DGCat k} (M : RightModule k C₀) :
    closedModuleMap (dgId k M) (dgDifferential_dgId k M) = 𝟙 M := by
  unfold closedModuleMap
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (DGFunctor.homEquivDGCycles_id k (F := M)).symm

/-- The module map of a composite is the composite of the module maps. -/
theorem closedModuleMap_dgCompZero {C₀ : DGCat k} {M M' M'' : RightModule k C₀}
    (f : DGHom k 0 M M') (g : DGHom k 0 M' M'') (hf : dgDifferential k 0 f = 0)
    (hg : dgDifferential k 0 g = 0) (hfg : dgDifferential k 0 (dgCompZero k f g) = 0) :
    closedModuleMap (dgCompZero k f g) hfg = closedModuleMap f hf ≫ closedModuleMap g hg := by
  unfold closedModuleMap
  rw [Equiv.symm_apply_eq]
  refine Subtype.ext ((DGFunctor.homEquivDGCycles_comp k _ _).trans ?_).symm
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem closedModuleMap_congr {C₀ : DGCat k} {M M' : RightModule k C₀}
    {f g : DGHom k 0 M M'}
    (h : f = g) (hf : dgDifferential k 0 f = 0) (hg : dgDifferential k 0 g = 0) :
    closedModuleMap f hf = closedModuleMap g hg := by
  subst h
  rfl

/-- An isomorphism in the homotopy category of DG modules gives a homotopy equivalence of
complexes. -/
theorem nonempty_homotopyEquiv {M M' : RightModule k
      (coefficientCategory N (ordinaryAlgebras.obj A))} (i : of k M ≅ of k M') :
    Nonempty (HomotopyEquiv (V.functor.obj M) (V.functor.obj M')) := by
  obtain ⟨a, ha, h₁⟩ := exists_homOf_eq k i.hom
  obtain ⟨b, hb, h₂⟩ := exists_homOf_eq k i.inv
  have key {M₁ M₂ : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
      {a : DGHom k 0 M₁ M₂} {b : DGHom k 0 M₂ M₁} (ha : a ∈ dgCycles k M₁ M₂)
      (hb : b ∈ dgCycles k M₂ M₁) (h : homOf k a ha ≫ homOf k b hb = 𝟙 _) :
      Nonempty (Homotopy (V.functor.map (closedModuleMap a ((mem_dgCycles k).1 ha)) ≫
        V.functor.map (closedModuleMap b ((mem_dgCycles k).1 hb))) (𝟙 _)) := by
    rw [homOf_comp, ← homOf_dgId] at h
    obtain ⟨h⟩ := (V.homOf_eq_iff_nonempty_homotopy _ _).1 h
    refine ⟨((Homotopy.ofEq ?_).trans h).trans (Homotopy.ofEq ?_)⟩
    · rw [← CategoryTheory.Functor.map_comp, ← closedModuleMap_dgCompZero]
    · rw [closedModuleMap_dgId, CategoryTheory.Functor.map_id]
  obtain ⟨h₃⟩ := key ha hb (by rw [h₁, h₂, i.hom_inv_id])
  obtain ⟨h₄⟩ := key hb ha (by rw [h₁, h₂, i.inv_hom_id])
  exact ⟨⟨_, _, h₃, h₄⟩⟩

/-- Étale realization sends the identity cycle to the identity morphism. -/
theorem etaleMap_id (d : P.functor.obj (ordinaryAlgebras.obj A)) :
    etaleMap P V J (dgId k d) ((mem_dgCycles k).2 (dgDifferential_dgId k d)) = 𝟙 _ := by
  have h := (closedModuleMap_congr ((rawRealization P A).dgMap_dgId d)
    ((rawRealization P A).dgDifferential_dgMap_eq_zero (dgDifferential_dgId k d))
    (dgDifferential_dgId k _)).trans (closedModuleMap_dgId ((rawRealization P A).obj d))
  unfold etaleMap
  rw [h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact DerivedCategory.Q.map_id _

/-- Étale realization preserves composition of degree-zero cycles. -/
theorem etaleMap_comp {d d' d'' : P.functor.obj (ordinaryAlgebras.obj A)} (b : DGHom k 0 d d')
    (hb : b ∈ dgCycles k d d') (b' : DGHom k 0 d' d'') (hb' : b' ∈ dgCycles k d' d'') :
    etaleMap P V J (dgCompZero k b b') (dgCompZero_mem_dgCycles k hb hb') =
      etaleMap P V J b hb ≫ etaleMap P V J b' hb' := by
  have h₀ : (rawRealization P A).dgMap 0 (dgCompZero k b b') =
      dgCompZero k ((rawRealization P A).dgMap 0 b) ((rawRealization P A).dgMap 0 b') := by
    rw [dgCompZero_def, dgCompZero_def]
    exact (rawRealization P A).dgMap_dgComp b b' _
  have hf := (rawRealization P A).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1 hb)
  have hg := (rawRealization P A).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1 hb')
  have hfg := (mem_dgCycles k).1 (dgCompZero_mem_dgCycles k ((mem_dgCycles k).2 hf)
    ((mem_dgCycles k).2 hg))
  have h := (closedModuleMap_congr h₀ ((rawRealization P A).dgDifferential_dgMap_eq_zero
    ((mem_dgCycles k).1 (dgCompZero_mem_dgCycles k hb hb'))) hfg).trans
      (closedModuleMap_dgCompZero _ _ hf hg hfg)
  unfold etaleMap
  rw [h, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact DerivedCategory.Q.map_comp _ _

/-- The DG module of an object of the enhanced category is cofibrant. -/
theorem isCofibrantModule_rawRealization (d : P.functor.obj (ordinaryAlgebras.obj A)) :
    IsCofibrantModule ((rawRealization P A).obj d) :=
  ((P.realization (ordinaryAlgebras.obj A)).obj d).property.1

/-- The DG module of an object of the enhanced category is perfect. -/
theorem isPerfectModule_rawRealization (d : P.functor.obj (ordinaryAlgebras.obj A)) :
    IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A))
      ((rawRealization P A).obj d) :=
  ((P.realization (ordinaryAlgebras.obj A)).obj d).property.2

/-- The realization of the enhanced category in DG modules is quasi-fully faithful. -/
theorem isQuasiFullyFaithful_rawRealization : (rawRealization P A).IsQuasiFullyFaithful :=
  (P.quasiEquivalence (ordinaryAlgebras.obj A)).isQuasiFullyFaithful.comp
    (EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦
      inferInstanceAs (IsIso (𝟙 _)))

/-- The realization of the enhanced category in DG modules is fully faithful on homotopy
classes. -/
theorem homOf_rawRealization_eq_iff {d d' : P.functor.obj (ordinaryAlgebras.obj A)}
    (b b' : DGHom k 0 d d') (hb : b ∈ dgCycles k d d') (hb' : b' ∈ dgCycles k d d') :
    homOf k ((rawRealization P A).dgMap 0 b) ((mem_dgCycles k).2
      ((rawRealization P A).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1 hb))) =
        homOf k ((rawRealization P A).dgMap 0 b') ((mem_dgCycles k).2
          ((rawRealization P A).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1 hb'))) ↔
      homOf k b hb = homOf k b' hb' := by
  have h := (isQuasiFullyFaithful_rawRealization P (A := A)).mapDGHomotopyCategory_map_bijective
    (of k d) (of k d')
  rw [← h.injective.eq_iff]
  exact Eq.congr ((rawRealization P A).mapDGHomotopyCategory_map_homOf b hb).symm
    ((rawRealization P A).mapDGHomotopyCategory_map_homOf b' hb').symm

/-- Every closed morphism between the DG modules of two objects comes, up to homotopy, from a closed
morphism of the enhanced category. -/
theorem exists_homOf_rawRealization_eq {d d' : P.functor.obj (ordinaryAlgebras.obj A)}
    (a : DGHom k 0 ((rawRealization P A).obj d) ((rawRealization P A).obj d'))
    (ha : a ∈ dgCycles k ((rawRealization P A).obj d) ((rawRealization P A).obj d')) :
    ∃ (b : DGHom k 0 d d') (hb : b ∈ dgCycles k d d'),
      homOf k ((rawRealization P A).dgMap 0 b) ((mem_dgCycles k).2
        ((rawRealization P A).dgDifferential_dgMap_eq_zero ((mem_dgCycles k).1 hb))) =
          homOf k a ha := by
  obtain ⟨g, hg⟩ := ((isQuasiFullyFaithful_rawRealization P
    (A := A)).mapDGHomotopyCategory_map_bijective (of k d) (of k d')).surjective (homOf k a ha)
  obtain ⟨b, hb, rfl⟩ := exists_homOf_eq k g
  exact ⟨b, hb, ((rawRealization P A).mapDGHomotopyCategory_map_homOf b hb).symm.trans hg⟩

/-- The morphism in the derived category only depends on the homotopy class, and determines it. -/
theorem etaleMap_eq_iff {d d' : P.functor.obj (ordinaryAlgebras.obj A)} (b b' : DGHom k 0 d d')
    (hb : b ∈ dgCycles k d d') (hb' : b' ∈ dgCycles k d d') :
    etaleMap P V J b hb = etaleMap P V J b' hb' ↔ homOf k b hb = homOf k b' hb' :=
  (V.Q_map_eq_iff J (isCofibrantModule_rawRealization P d) (isPerfectModule_rawRealization P d)
    (isPerfectModule_rawRealization P d') _ _).trans
      ((V.homOf_eq_iff_nonempty_homotopy _ _).symm.trans
        (homOf_rawRealization_eq_iff P b b' hb hb'))

/-- Every morphism in the derived category comes from a closed morphism of the enhanced
category. -/
theorem exists_etaleMap_eq {d d' : P.functor.obj (ordinaryAlgebras.obj A)}
    (f : etaleOf P V J d ⟶ etaleOf P V J d') :
    ∃ (b : DGHom k 0 d d') (hb : b ∈ dgCycles k d d'), etaleMap P V J b hb = f := by
  obtain ⟨φ, hφ⟩ := V.exists_Q_map_eq J (isCofibrantModule_rawRealization P d)
    (isPerfectModule_rawRealization P d) (isPerfectModule_rawRealization P d') f
  obtain ⟨a, ha, rfl⟩ := V.exists_map_closedModuleMap_eq φ
  obtain ⟨b, hb, h⟩ := exists_homOf_rawRealization_eq P a ((mem_dgCycles k).2 ha)
  refine ⟨b, hb, Eq.trans ?_ hφ⟩
  exact (V.Q_map_eq_iff J (isCofibrantModule_rawRealization P d)
    (isPerfectModule_rawRealization P d) (isPerfectModule_rawRealization P d') _ _).2
      ((V.homOf_eq_iff_nonempty_homotopy _ _).1 h)

/-- The universally glueable objects of the enhanced category. -/
def IsGlueable (d : P.functor.obj (ordinaryAlgebras.obj A)) : Prop :=
  ComplexesProperty L J (etaleOf P V J d)

/-- The complex of a universally glueable object has no negative self-extensions. -/
theorem subsingleton_shift_of_isGlueable (d : P.functor.obj (ordinaryAlgebras.obj A))
    (hd : IsGlueable P V L J d) (m : ℤ) (hm : m < 0) :
    Subsingleton (DerivedCategory.Q.obj (V.functor.obj ((rawRealization P A).obj d)) ⟶
      (DerivedCategory.Q.obj (V.functor.obj ((rawRealization P A).obj d)))⟦m⟧) := by
  let e := J.functor.mapDerivedCategoryFactors.app (V.functor.obj ((rawRealization P A).obj d))
  have hM := isPerfectModule_rawRealization P d
  exact ((V.isHomBijective_of_isPerfect J hM hM).subsingleton_shift_iff m).2
    ((Iso.homCongr e ((shiftFunctor _ m).mapIso e)).subsingleton_congr.2
      (SmallEtaleDerivedPullback.subsingleton_shift_of_complexesProperty hd hm))

/-- Universally glueable objects have no negative self-extensions. -/
theorem exactAt_of_isGlueable (d : P.functor.obj (ordinaryAlgebras.obj A))
    (hd : IsGlueable P V L J d) (m : ℤ) (hm : m < 0) : (dgHomComplex k d d).ExactAt m := by
  let M := (rawRealization P A).obj d
  have := V.isKProjective_of_isCofibrantModule (isCofibrantModule_rawRealization P d)
  have h₁ := subsingleton_shift_of_isGlueable P V L J d hd m hm
  have h₂ : (dgHomComplex k M M).ExactAt m := by
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by lia⟩
    exact V.exactAt_dgHomComplex
      ((DerivedCategory.subsingleton_shift_iff_of_isKProjective (p + 1)).1 h₁)
  have h₃ := (isQuasiFullyFaithful_rawRealization P (A := A)).isIso_homologyMap d d m
  rw [HomologicalComplex.exactAt_iff_isZero_homology] at h₂ ⊢
  exact h₂.of_iso (asIso (HomologicalComplex.homologyMap ((rawRealization P A).map d d) m))

/-- Every perfect complex comes from an object of the enhanced category. -/
theorem exists_iso_etaleOf (E : EtaleDerived O (Spec (ordinaryRing A))) (hE : IsAffinePerfect J E) :
    ∃ d : P.functor.obj (ordinaryAlgebras.obj A), Nonempty (etaleOf P V J d ≅ E) := by
  obtain ⟨Q, ⟨e⟩⟩ := hE
  let M : PerfectDGCategory (coefficientCategory N (ordinaryAlgebras.obj A)) :=
    ⟨complexModule V Q.complex, V.isCofibrantModule_complexModule Q,
      V.isPerfectModule_complexModule Q⟩
  obtain ⟨d, ⟨i⟩⟩ := (P.quasiEquivalence (ordinaryAlgebras.obj A)).essentiallySurjective M
  let i' : of k ((rawRealization P A).obj d) ≅ of k M.obj :=
    (perfectToRaw (coefficientCategory N (ordinaryAlgebras.obj A))).mapDGHomotopyCategory.mapIso i
  obtain ⟨h⟩ := nonempty_homotopyEquiv V i'
  have h₁ : QuasiIso ((J.functor.mapHomologicalComplex (.up ℤ)).map h.hom) :=
    (J.functor.mapHomotopyEquiv h).quasiIso_hom
  have h₂ : IsIso (DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map h.hom)) :=
    inferInstance
  exact ⟨d, ⟨asIso (DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map h.hom)) ≪≫
    DerivedCategory.Q.mapIso ((J.functor.mapHomologicalComplex (.up ℤ)).mapIso
      (complexModuleIso V Q.complex)) ≪≫ e.symm⟩⟩

end Comparison

/-! ### The comparison functor on homotopy categories -/

section Functor

/-- The comparison functor from the homotopy category of the enhanced category to the derived
category of the small étale site. -/
def etaleFunctor : DGHomotopyCategory k (P.functor.obj (ordinaryAlgebras.obj A)) ⥤
    EtaleDerived O (Spec (ordinaryRing A)) where
  obj X := etaleOf P V J (underlying k X)
  map {X Y} f := etaleMap P V J
    (exists_homOf_eq k (X := underlying k X) (Y := underlying k Y) f).choose
    (exists_homOf_eq k (X := underlying k X) (Y := underlying k Y) f).choose_spec.choose
  map_id X := by
    refine Eq.trans ?_ (etaleMap_id P V J (underlying k X))
    exact (etaleMap_eq_iff P V J _ _ _ _).2 ((exists_homOf_eq k (X := underlying k X)
      (Y := underlying k X) (𝟙 X)).choose_spec.choose_spec.trans (homOf_dgId k _).symm)
  map_comp {X Y Z} f g := by
    refine Eq.trans ?_ (etaleMap_comp P V J _ _ _ _)
    refine (etaleMap_eq_iff P V J _ _ _ _).2
      ((exists_homOf_eq k _).choose_spec.choose_spec.trans ?_)
    rw [← homOf_comp]
    exact (congrArg₂ (· ≫ ·) (exists_homOf_eq k (X := underlying k X)
      (Y := underlying k Y) f).choose_spec.choose_spec (exists_homOf_eq k (X := underlying k Y)
      (Y := underlying k Z) g).choose_spec.choose_spec).symm

private theorem etaleFunctor_map_homOf {d d' : P.functor.obj (ordinaryAlgebras.obj A)}
    (b : DGHom k 0 d d')
    (hb : b ∈ dgCycles k d d') :
    (etaleFunctor P V J).map (homOf k b hb) = etaleMap P V J b hb :=
  (etaleMap_eq_iff P V J _ _ _ _).2 (exists_homOf_eq k (homOf k b hb)).choose_spec.choose_spec

/-- Étale realization is faithful on the homotopy category of the enhancement. -/
instance faithful_etaleFunctor : (etaleFunctor P V J).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨b, hb, rfl⟩ := exists_homOf_eq k (X := underlying k X) (Y := underlying k Y) f
    obtain ⟨b', hb', rfl⟩ := exists_homOf_eq k (X := underlying k X) (Y := underlying k Y) g
    refine (etaleMap_eq_iff P V J b b' hb hb').1 ?_
    exact (etaleFunctor_map_homOf P V J b hb).symm.trans
      (h.trans (etaleFunctor_map_homOf P V J b' hb'))

/-- Étale realization is full on the homotopy category of the enhancement. -/
instance full_etaleFunctor : (etaleFunctor P V J).Full where
  map_surjective {X Y} f := by
    obtain ⟨b, hb, h⟩ := exists_etaleMap_eq P V J (d := underlying k X) (d' := underlying k Y) f
    exact ⟨homOf k b hb, (etaleFunctor_map_homOf P V J b hb).trans h⟩

/-- The comparison functor from the groupoid of homotopy equivalences between universally glueable
objects to the groupoid of complexes. -/
def glueableFunctor : EquivGroupoid k (P.functor.obj (ordinaryAlgebras.obj A))
    (IsGlueable P V L J) ⥤ ComplexesFibre L J where
  obj x := ⟨⟨etaleOf P V J x.obj, x.property⟩⟩
  map f := ⟨(ComplexesProperty L J).isoMk ((etaleFunctor P V J).mapIso f.down)⟩
  map_id x := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact (etaleFunctor P V J).map_id _
  map_comp f g := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact (etaleFunctor P V J).map_comp _ _

/-- Isomorphic objects are universally glueable at the same time. -/
theorem complexesProperty_of_iso {E E' : EtaleDerived O (Spec (ordinaryRing A))} (e : E ≅ E')
    (h : ComplexesProperty L J E) : ComplexesProperty L J E' := by
  obtain ⟨⟨Q, ⟨e'⟩⟩, h'⟩ := h
  refine ⟨⟨Q, ⟨e.symm ≪≫ e'⟩⟩, fun K _ f i hi ↦ ?_⟩
  let i' := (etaleDerivedPullback (L.derived (Spec.map (CommRingCat.ofHom f)))).mapIso e
  exact (Iso.homCongr i' ((shiftFunctor _ i).mapIso i')).subsingleton_congr.1 (h' K f i hi)

/-- Étale realization induces an equivalence from the groupoid of glueable objects to the
fibre of complexes. -/
instance isEquivalence_glueableFunctor : (glueableFunctor P V L J).IsEquivalence where
  faithful := ⟨fun {x y} f g h ↦ by
    refine EquivGroupoid.hom_ext ((etaleFunctor P V J).map_injective ?_)
    exact congrArg (fun a ↦ a.iso.hom.hom) h⟩
  full := ⟨fun {x y} f ↦ by
    let e : (etaleFunctor P V J).obj (of k x.obj) ≅ (etaleFunctor P V J).obj (of k y.obj) :=
      (ComplexesProperty L J).ι.mapIso f.iso
    refine ⟨⟨(etaleFunctor P V J).preimageIso e⟩, ?_⟩
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact (etaleFunctor P V J).map_preimage e.hom⟩
  essSurj := ⟨fun E ↦ by
    obtain ⟨d, ⟨e⟩⟩ := exists_iso_etaleOf P V J E.of.obj E.of.property.1
    exact ⟨⟨d, complexesProperty_of_iso L J e.symm E.of.property⟩,
      ⟨Core.isoMk ((ComplexesProperty L J).isoMk e)⟩⟩⟩

end Functor

/-! ### The comparison map on vertices and edges -/

section Edges

variable {P V L J}

private theorem etaleModuleMap_heq {M M' M₁ M₁' : RightModule k
      (coefficientCategory N (ordinaryAlgebras.obj A))} (hM : M = M₁) (hM' : M' = M₁')
    {f : DGHom k 0 M M'} {f₁ : DGHom k 0 M₁ M₁'} (h : f ≍ f₁) (hf : dgDifferential k 0 f = 0)
    (hf₁ : dgDifferential k 0 f₁ = 0) :
    (DerivedCategory.Q (C := EtaleModules O (Spec (ordinaryRing A)))).map
        ((J.functor.mapHomologicalComplex (.up ℤ)).map (V.functor.map (closedModuleMap f hf))) ≍
      (DerivedCategory.Q (C := EtaleModules O (Spec (ordinaryRing A)))).map
        ((J.functor.mapHomologicalComplex (.up ℤ)).map
          (V.functor.map (closedModuleMap f₁ hf₁))) := by
  subst hM hM'
  obtain rfl := eq_of_heq h
  rfl

variable {R : DGFrame k (oppositeCategory (scalarCategory k))} {r : ScalarFramePoint R}
  {I : ScalarFrameInterval r} {F : ScalarFrameEdgeMaps I P A}

private theorem complexesFibre_ext {E E' : ComplexesFibre L J}
    (h : E.of.obj = E'.of.obj) : E = E' := by
  obtain ⟨⟨E, hE⟩⟩ := E
  obtain ⟨⟨E', hE'⟩⟩ := E'
  obtain rfl : E = E' := h
  rfl

private theorem complexesFibre_hom_eq {E E' E₁ E₁' : ComplexesFibre L J}
    (h : E = E₁) (h' : E' = E₁')
    (f : E ⟶ E') (g : E₁ ⟶ E₁') (hfg : f.iso.hom.hom ≍ g.iso.hom.hom) :
    f = eqToHom h ≫ g ≫ eqToHom h'.symm := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Core.hom_ext (ObjectProperty.hom_ext _ (eq_of_heq hfg))

variable (r P V L J) in
/-- The classifying map of the universally glueable locus. -/
def classify : universallyGlueableSpace r P A V L J ⟶
    nerve (EquivGroupoid k (P.functor.obj (ordinaryAlgebras.obj A)) (IsGlueable P V L J)) :=
  toNerve (scalarUnitStructure k) R r.point (P.functor.obj (ordinaryAlgebras.obj A))
    (IsGlueable P V L J)

private theorem glueableFunctor_obj_classify (G : ClassicalComplexComparison F V L J)
    (x : (universallyGlueableSpace r P A V L J) _⦋0⦌) :
    G.functor.obj (SSet.FundamentalGroupoid.mk x) =
      (glueableFunctor P V L J).obj (nerveEquiv ((classify P V L J r).app _ x)) := by
  refine complexesFibre_ext ((G.vertex_eq x).trans ?_)
  have h : r.point = vertex R r.point ⦋0⦌ 0 := by
    have h₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [vertex, h₀, CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (fun z ↦ etaleOf P V J (EnrichedFunctor.obj x.val z)) h

private theorem coord_augmentation_arrow (I : ScalarFrameInterval r) :
    (scalarUnitStructure k).coord ((R.augmentation.app ⦋1⦌).dgMap 0 I.arrow) = 1 := by
  have key : ∀ (s t t₀ : oppositeCategory (scalarCategory k)) (f : DGHom k 0 s t),
      f ≍ dgId k t₀ → (scalarUnitStructure k).coord f = 1 := by
    intro s t t₀ f h
    obtain rfl := Subsingleton.elim s t₀
    obtain rfl := Subsingleton.elim t s
    rw [eq_of_heq h]
    exact (scalarUnitStructure k).coord_dgId _
  exact key _ _ _ _ I.augmentation

/-- The value of the classifying map on an edge. -/
theorem classify_edge_hom (I : ScalarFrameInterval r)
    (e : (universallyGlueableSpace r P A V L J) _⦋1⦌) :
    (ComposableArrows.hom ((classify P V L J r).app _ e)).down.hom =
      homOf k (EnrichedFunctor.dgMap e.val 0 I.arrow)
        ((mem_dgCycles k).2 (EnrichedFunctor.dgDifferential_dgMap_eq_zero e.val I.closed)) :=
  (scalarUnitStructure k).valueIso_hom_eq (R.augmentation.app ⦋1⦌) (R.augmentation_weak ⦋1⦌)
    e.val I.arrow I.closed (coord_augmentation_arrow I)

private theorem homEquiv_down_hom_heq {x y : (universallyGlueableSpace r P A V L J) _⦋0⦌}
    (e : SSet.Edge x y) :
    (nerve.homEquiv (e.map (classify P V L J r))).down.hom ≍
      (ComposableArrows.hom ((classify P V L J r).app _ e.edge)).down.hom := by
  rw [nerve.homEquiv_apply, EquivGroupoid.comp_down_hom, EquivGroupoid.comp_down_hom,
    EquivGroupoid.eqToHom_down_hom, EquivGroupoid.eqToHom_down_hom]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

private theorem source_obj_eq {x y : (universallyGlueableSpace r P A V L J) _⦋0⦌}
    (e : SSet.Edge x y) :
    EnrichedFunctor.obj x.val r.point = EnrichedFunctor.obj e.edge.val (frameEndpoint r 0) := by
  have h := congrArg (fun z : (universallyGlueableSpace r P A V L J) _⦋0⦌ ↦
    EnrichedFunctor.obj z.val r.point) e.src_eq.symm
  refine h.trans ?_
  exact congrArg (fun a ↦ EnrichedFunctor.obj e.edge.val ((R.diagram.map a).obj r.point))
    SimplexCategory.δ_one_eq_const

private theorem target_obj_eq {x y : (universallyGlueableSpace r P A V L J) _⦋0⦌}
    (e : SSet.Edge x y) :
    EnrichedFunctor.obj y.val r.point = EnrichedFunctor.obj e.edge.val (frameEndpoint r 1) := by
  have h := congrArg (fun z : (universallyGlueableSpace r P A V L J) _⦋0⦌ ↦
    EnrichedFunctor.obj z.val r.point) e.tgt_eq.symm
  refine h.trans ?_
  exact congrArg (fun a ↦ EnrichedFunctor.obj e.edge.val ((R.diagram.map a).obj r.point))
    SimplexCategory.δ_zero_eq_const

private theorem glueableFunctor_map_classify (G : ClassicalComplexComparison F V L J)
    {x y : (universallyGlueableSpace r P A V L J) _⦋0⦌} (e : SSet.Edge x y) :
    G.functor.map (SSet.FundamentalGroupoid.homMk e) =
      eqToHom (glueableFunctor_obj_classify G x) ≫
        (glueableFunctor P V L J).map (nerve.homEquiv (e.map (classify P V L J r))) ≫
          eqToHom (glueableFunctor_obj_classify G y).symm := by
  refine complexesFibre_hom_eq (glueableFunctor_obj_classify G x)
    (glueableFunctor_obj_classify G y) _ _ ((G.edge_eq e).trans ?_)
  have h₁ : (etaleFunctor P V J).map
      (nerve.homEquiv (e.map (classify P V L J r))).down.hom ≍
      (etaleFunctor P V J).map (homOf k (EnrichedFunctor.dgMap e.edge.val 0 I.arrow)
        ((mem_dgCycles k).2
          (EnrichedFunctor.dgDifferential_dgMap_eq_zero e.edge.val I.closed))) := by
    refine CategoryTheory.Functor.map_heq_of_endpoints _ ?_ ?_
      ((homEquiv_down_hom_heq e).trans (heq_of_eq (classify_edge_hom I e.edge)))
    · exact congrArg (fun z ↦ of k (nerveEquiv z).obj) (e.map (classify P V L J r)).src_eq.symm
    · exact congrArg (fun z ↦ of k (nerveEquiv z).obj) (e.map (classify P V L J r)).tgt_eq.symm
  refine HEq.trans ?_ h₁.symm
  rw [etaleFunctor_map_homOf]
  exact etaleModuleMap_heq (congrArg (rawRealization P A).obj (source_obj_eq e))
    (congrArg (rawRealization P A).obj (target_obj_eq e)) (F.normalized _) _ _

end Edges

end MathlibExt.AlgebraicGeometry.DerivedOrdinarySourceComparison

open MathlibExt.AlgebraicGeometry.DerivedOrdinarySourceComparison in
/-- The ordinary source locus has no higher automorphism homotopy, for this literal nerve comparison. -/
theorem classical_native_identity_ordinary_space_comparison (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (I : ScalarFrameInterval r) (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)
    (F : ScalarFrameEdgeMaps I P A) (C : OrdinaryCoefficientSource N A) (V : OrdinaryModuleSource C)
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
    (J : AffineEtaleModuleSource O (ordinaryRing A)) (G : ClassicalComplexComparison F V L J)
    (H : IdentityComplexesTransportSource L A J) :
  WeakEquivalence (nativeOrdinaryComplexComparison G H) := by
  have := classical_identity_source_transport_equivalence k O L A J H
  have hl : SSet.IsHomotopyEquiv (classify P V L J r) :=
    SSet.isHomotopyEquiv_of_rlp _ (toNerve_hasLiftingProperty (scalarUnitStructure k)
      (exactAt_of_isGlueable P V L J))
  refine (isRealizationEquiv_groupoidTruncation (classify P V L J r) hl
    (glueableFunctor P V L J ⋙ identityComplexesTransport H) (nativeIdentityModuliComparison G H)
    (fun x ↦ congrArg (identityComplexesTransport H).obj (glueableFunctor_obj_classify G x))
    fun e ↦ ?_).weakEquivalence
  refine (congrArg (identityComplexesTransport H).map (glueableFunctor_map_classify G e)).trans ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl
