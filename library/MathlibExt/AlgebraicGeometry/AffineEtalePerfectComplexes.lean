/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedComplexDevissage
public import MathlibExt.AlgebraicGeometry.AffineEtaleModules
public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryStrictPerfect
public import MathlibExt.AlgebraicGeometry.EtaleExtVanishing
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Perfect complexes and complexes of étale sheaves of modules

Let `J` be the functor which sends a module over a ring `A` to the associated sheaf of modules on
the small étale site of `Spec A`. We show that the derived functor of `J` is bijective on graded
morphisms between strict perfect complexes
(`AffineEtaleModuleSource.isHomBijective_strictPerfect`), and between the complexes of perfect DG
modules over the ordinary coefficient algebra (`OrdinaryModuleSource.isHomBijective_of_isPerfect`).

By dévissage, it is enough to treat the module `A`, for which the statement is the vanishing of the
higher étale cohomology of the structure sheaf on affine schemes.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry

universe w v u

attribute [local instance] HasDerivedCategory.standard

/-! ### Vanishing of Ext groups -/

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The vanishing of an Ext group only depends on the isomorphism classes of the objects. -/
theorem eq_zero_of_iso {X X' Y Y' : C} {n : ℕ} (a : X' ≅ X) (b : Y ≅ Y')
    (h : ∀ e : Ext X' Y' n, e = 0) (e : Ext X Y n) : e = 0 := by
  have h₁ : (mk₀ a.hom).comp e (zero_add n) = 0 := by
    have h₂ := h (((mk₀ a.hom).comp e (zero_add n)).comp (mk₀ b.hom) (add_zero n))
    have h₃ := congrArg (fun f ↦ f.comp (mk₀ b.inv) (add_zero n)) h₂
    simpa using h₃
  have h₂ := congrArg (fun f ↦ (mk₀ a.inv).comp f (zero_add n)) h₁
  simpa using h₂

end CategoryTheory.Abelian.Ext

namespace MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

namespace AffineEtaleModuleSource

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O A)

open SheafOfModules.CechResolution in
/-- The sheaf associated with `A` is the sheaf of modules represented by the base. -/
noncomputable def freeYonedaIso :
    (freeYoneda (etaleStructureRing O (Spec A))).obj
      (Scheme.Etale.mk (𝟙 (Spec A))) ≅ J.functor.obj (ModuleCat.of A A) :=
  have := isIso_freeYonedaToUnit (R := etaleStructureRing O (Spec A))
    (MorphismProperty.Over.mkIdTerminal @Etale (Spec A))
  asIso (freeYonedaToUnit (etaleStructureRing O (Spec A))
    (Scheme.Etale.mk (𝟙 (Spec A)))) ≪≫ (AffineEtaleModuleUnit.unitIso J).symm

/-- The sheaf associated with `A` has no higher self-extensions. -/
theorem ext_eq_zero [HasExt.{u + 1} (EtaleModules O (Spec A))] (n : ℕ)
    (e : Abelian.Ext.{u + 1} (J.functor.obj (ModuleCat.of A A)) (J.functor.obj (ModuleCat.of A A))
      (n + 1)) : e = 0 := by
  have : IsAffine (Scheme.Etale.mk (𝟙 (Spec A))).left := inferInstanceAs (IsAffine (Spec A))
  exact Abelian.Ext.eq_zero_of_iso J.freeYonedaIso (AffineEtaleModuleUnit.unitIso J)
    (_root_.AlgebraicGeometry.EtaleExtVanishing.ext_unit_eq_zero O n _) e

/-- The derived functor of `J` is bijective on graded endomorphisms of `A`. -/
theorem isHomBijective_self : J.functor.mapDerivedCategory.IsHomBijective
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A))
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A A)) := by
  have := HasExt.standard (ModuleCat.{u} A)
  have := HasExt.standard (EtaleModules O (Spec A))
  refine J.functor.isHomBijective_singleFunctor (J.bijective_map _) (fun n e ↦ ?_)
    fun n e ↦ J.ext_eq_zero n e
  have : Projective (ModuleCat.of A A) := ModuleCat.projective_of_categoryTheory_projective _
  exact e.eq_zero_of_projective

/-- The identity of a finite projective `A`-module is a finite sum of maps factoring through `A`. -/
private theorem exists_sum_comp_eq_id (M : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M] : ∃ (n : ℕ) (p : Fin n → (M ⟶ ModuleCat.of A A))
      (i : Fin n → (ModuleCat.of A A ⟶ M)), ∑ j, p j ≫ i j = 𝟙 M := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  refine ⟨n, fun j ↦ ModuleCat.ofHom (LinearMap.proj j ∘ₗ g),
    fun j ↦ ModuleCat.ofHom (f ∘ₗ LinearMap.single A (fun _ ↦ A) j), ModuleCat.hom_ext ?_⟩
  rw [ModuleCat.hom_sum]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.sum_apply]
  refine ((map_sum f _ _).symm.trans (congrArg f (Finset.univ_sum_single (g x)))).trans ?_
  exact LinearMap.congr_fun hfg x

/-- The derived functor of `J` is bijective on graded morphisms between finite projective
modules. -/
theorem isHomBijective_projective (M N : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M] [Module.Finite A N] [Module.Projective A N] :
    J.functor.mapDerivedCategory.IsHomBijective ((DerivedCategory.singleFunctor _ 0).obj M)
      ((DerivedCategory.singleFunctor _ 0).obj N) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  obtain ⟨m, p, i, h⟩ := exists_sum_comp_eq_id M
  obtain ⟨m', p', i', h'⟩ := exists_sum_comp_eq_id N
  have key {M : ModuleCat.{u} A} {m : ℕ} {p : Fin m → (M ⟶ ModuleCat.of A A)}
      {i : Fin m → (ModuleCat.of A A ⟶ M)} (h : ∑ j, p j ≫ i j = 𝟙 M) :
      ∑ j, S.map (p j) ≫ S.map (i j) = 𝟙 (S.obj M) := by
    rw [← S.map_id, ← h, S.map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (S.map_comp _ _).symm
  exact (J.isHomBijective_self.of_sum_left _ _ (key h)).of_sum_right _ _ (key h')

/-- **The derived functor of `J` is bijective on graded morphisms between strict perfect
complexes.** -/
theorem isHomBijective_strictPerfect (K L : StrictPerfectComplex A) :
    J.functor.mapDerivedCategory.IsHomBijective (DerivedCategory.Q.obj K.complex)
      (DerivedCategory.Q.obj L.complex) := by
  refine J.functor.isHomBijective_mapDerivedCategory K.complex L.complex K.lower L.lower
    (K.upper + 1 - K.lower).toNat (L.upper + 1 - L.lower).toNat (fun i hi ↦ K.outside i (by omega))
      (fun i hi ↦ L.outside i (by omega)) fun i j ↦ ?_
  have := K.finite i
  have := K.projective i
  have := L.finite j
  have := L.projective j
  exact J.isHomBijective_projective _ _

end AffineEtaleModuleSource

end MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels.OrdinaryModuleSource

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)

/-- A retraction may be transported along isomorphisms. -/
private theorem retract_of_iso {D : Type*} [Category* D] {X X' Z Z' : D} (a : X ≅ X') (b : Z ≅ Z')
    (i : X ⟶ Z) (r : Z ⟶ X) (h : i ≫ r = 𝟙 X) :
    (a.inv ≫ i ≫ b.hom) ≫ (b.inv ≫ r ≫ a.hom) = 𝟙 X' := by
  simp [reassoc_of% h]

private theorem inv_comp_comp_hom {D : Type*} [Category* D] {X X' Z Z' : D} (a : X ≅ X')
    (b : Z ≅ Z') (f : X' ⟶ Z') : a.inv ≫ (a.hom ≫ f ≫ b.inv) ≫ b.hom = f := by
  simp

/-- Weak equivalences of DG modules are sent to isomorphisms in the derived category. -/
theorem isInvertedBy_functor_Q :
    (moduleWeakEquivalences (k := k) (C := coefficientCategory N (ordinaryAlgebras.obj A))
      fun y ↦ canonicalEvaluation y).IsInvertedBy (V.functor ⋙ DerivedCategory.Q) := by
  intro M M' f hf
  have : QuasiIso (V.functor.map f) := (V.quasiIso_map_iff f).2 (hf (op (unitObject N A)))
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (V.functor.map f)))

/-- The complex of a perfect DG module is a retract of a strict perfect complex in the derived
category. -/
theorem exists_retract_strictPerfect
    {M : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
    (hM : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M) :
    ∃ (P : StrictPerfectComplex (ordinaryRing A))
      (i : DerivedCategory.Q.obj (V.functor.obj M) ⟶ DerivedCategory.Q.obj P.complex)
      (r : DerivedCategory.Q.obj P.complex ⟶ DerivedCategory.Q.obj (V.functor.obj M)),
      i ≫ r = 𝟙 _ := by
  obtain ⟨P, i, r, h⟩ := hM
  let W := moduleWeakEquivalences (k := k) (C := coefficientCategory N (ordinaryAlgebras.obj A))
    fun y ↦ canonicalEvaluation y
  let Φ := Localization.lift (V.functor ⋙ DerivedCategory.Q) V.isInvertedBy_functor_Q W.Q
  let e : W.Q ⋙ Φ ≅ V.functor ⋙ DerivedCategory.Q :=
    Localization.fac (V.functor ⋙ DerivedCategory.Q) V.isInvertedBy_functor_Q W.Q
  exact ⟨V.cellStrictPerfect P, _, _, retract_of_iso (e.app M) (e.app (cellModule P)) (Φ.map i)
    (Φ.map r) (by rw [← Φ.map_comp, h, Φ.map_id]; rfl)⟩

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X}
  (J : AffineEtaleModuleSource O (ordinaryRing A))

/-- **The derived functor of `J` is bijective on graded morphisms between the complexes of perfect
DG modules.** -/
theorem isHomBijective_of_isPerfect
    {M M' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
    (hM : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M)
    (hM' : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M') :
    J.functor.mapDerivedCategory.IsHomBijective (DerivedCategory.Q.obj (V.functor.obj M))
      (DerivedCategory.Q.obj (V.functor.obj M')) := by
  obtain ⟨P, i, r, h⟩ := V.exists_retract_strictPerfect hM
  obtain ⟨P', i', r', h'⟩ := V.exists_retract_strictPerfect hM'
  exact (J.isHomBijective_strictPerfect P P').of_retract i r h i' r' h'

/-- Morphisms of complexes from the complex of a cofibrant perfect DG module to the complex of a
perfect DG module are determined, up to homotopy, by the associated morphisms of complexes of
sheaves in the derived category. -/
theorem Q_map_eq_iff {M M' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
    (hM₀ : IsCofibrantModule M)
    (hM : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M)
    (hM' : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M')
    (φ ψ : V.functor.obj M ⟶ V.functor.obj M') :
    DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map φ) =
      DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map ψ) ↔
        Nonempty (Homotopy φ ψ) := by
  have := V.isKProjective_of_isCofibrantModule hM₀
  rw [← DerivedCategory.Q_map_eq_iff_of_isKProjective,
    ← (V.isHomBijective_of_isPerfect J hM hM').bijective_map.injective.eq_iff]
  let η := J.functor.mapDerivedCategoryFactors
  have h (φ : V.functor.obj M ⟶ V.functor.obj M') :
      DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map φ) = η.inv.app _ ≫
        J.functor.mapDerivedCategory.map (DerivedCategory.Q.map φ) ≫ η.hom.app _ :=
    (NatIso.naturality_1 η φ).symm
  rw [h, h, cancel_epi, cancel_mono]

/-- Let `M` and `M'` be perfect DG modules with `M` cofibrant. Every morphism in the derived
category from the complex of sheaves associated with `M` to that associated with `M'` is the image
of a morphism of the underlying complexes of modules. -/
theorem exists_Q_map_eq {M M' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
    (hM₀ : IsCofibrantModule M)
    (hM : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M)
    (hM' : IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A)) M')
    (f : associatedEtaleDerived J (V.functor.obj M) ⟶ associatedEtaleDerived J (V.functor.obj M')) :
    ∃ φ : V.functor.obj M ⟶ V.functor.obj M',
      DerivedCategory.Q.map ((J.functor.mapHomologicalComplex (.up ℤ)).map φ) = f := by
  have := V.isKProjective_of_isCofibrantModule hM₀
  let η := J.functor.mapDerivedCategoryFactors
  obtain ⟨g, hg⟩ := (V.isHomBijective_of_isPerfect J hM hM').bijective_map.surjective
    (η.hom.app _ ≫ f ≫ η.inv.app _)
  obtain ⟨φ, rfl⟩ := DerivedCategory.exists_Q_map_eq_of_isKProjective g
  refine ⟨φ, (NatIso.naturality_1 η φ).symm.trans ?_⟩
  refine (congrArg (fun z ↦ η.inv.app _ ≫ z ≫ η.hom.app _) hg).trans ?_
  exact inv_comp_comp_hom (η.app (V.functor.obj M)) (η.app (V.functor.obj M')) f

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels.OrdinaryModuleSource
