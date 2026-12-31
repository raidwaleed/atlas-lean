/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CellularResolution
public import MathlibExt.RingTheory.DerivedModuleScalarOperations
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Linear.Yoneda
import MathlibExt.Algebra.Category.ModuleCat.ChangeOfRings
import MathlibExt.Algebra.Homology.CellularFlat
import MathlibExt.Algebra.Homology.DerivedCategory.RelativeKProjective
import MathlibExt.CategoryTheory.LeftDerivedByReplacement

/-!
# Derived scalar extension and derived tensor products exist

Let `A` be a commutative ring. The scalar extension of cochain complexes of `A`-modules along a ring
map and the total tensor product of two such complexes have total left derived functors on unbounded
complexes (`hasExtension`, `hasTensor`).

For the tensor product, every complex has a functorial resolution by a complex that is cellular for
the free module of rank one (`MathlibExt.CellularResolution`), and the total tensor product with a
cellular complex, on either side, preserves quasi-isomorphisms (`MathlibExt.CellularFlat`). So the
total tensor product of the resolutions of two complexes is a left derived functor. It also follows
that the total tensor product of `K` and `L` computes their derived tensor product as soon as `K` is
cellular (`isIso_tensorCounit_of_cell`).

For scalar extension, an acyclic complex that is K-projective relative to the free module of rank
one is contractible, so its scalar extension is acyclic. By
`CochainComplex.hasLeftDerivedFunctor_of_isRelativelyKProjective` this is enough.

The classical argument is that every complex of modules has a K-flat (indeed K-projective)
resolution (Spaltenstein; Stacks Project, Tag 06Y4) and that tensoring with a K-flat complex
preserves quasi-isomorphisms (Tag 06Y0).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace MathlibExt.RingTheory.DerivedModuleScalarOperations.Internal

open CellularResolution CellularFlat BifunctorColimits

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

instance isGrothendieckAbelian_modules : IsGrothendieckAbelian.{u + 1} (Modules A) :=
  .of_equivalence (ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv.{u, u + 1}.symm)

/-! ### Exactness of the tensor product -/

-- Tensoring with a module is left adjoint to the linear maps out of it.
private def tensorAdj (M : Modules A) :
    tensorLeft A M ⊣ (linearCoyoneda A (Modules A)).obj (.op M) :=
  .mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := ModuleCat.ofHom₂ (TensorProduct.curry f.hom).flip
          invFun f := ModuleCat.ofHom (TensorProduct.lift f.hom₂.flip)
          left_inv _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      homEquiv_naturality_right _ _ := rfl }

-- The symmetry of the tensor product.
private def flipIso (M : Modules A) : tensorLeft A M ≅ (tensorBifunctor A).flip.obj M :=
  NatIso.ofComponents (fun N => (TensorProduct.comm A M N).toModuleIso) fun _ =>
    ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

-- The free module of rank one, as a family with one member.
def gen (_ : PUnit.{u + 2}) : Modules A := ModuleCat.of A (ULift.{u + 1} A)

-- Tensoring with the free module of rank one is the identity.
private def unitIso (i : PUnit.{u + 2}) : 𝟭 (Modules A) ≅ tensorLeft A (gen A i) :=
  NatIso.ofComponents (fun N => ((TensorProduct.lid A N).symm.trans
    (TensorProduct.congr ULift.moduleEquiv.symm (LinearEquiv.refl A N))).toModuleIso) fun _ => rfl

instance preservesColimits_obj (M : Modules A) :
    PreservesColimitsOfSize.{u + 1, u + 1} ((tensorBifunctor A).obj M) :=
  (tensorAdj A M).leftAdjoint_preservesColimits

instance preservesColimits_flip (M : Modules A) :
    PreservesColimitsOfSize.{u + 1, u + 1} ((tensorBifunctor A).flip.obj M) :=
  have : PreservesColimitsOfSize.{u + 1, u + 1} (tensorLeft A M) := preservesColimits_obj A M
  preservesColimits_of_natIso (flipIso A M)

instance preservesColimits_flip_flip (M : Modules A) :
    PreservesColimitsOfSize.{u + 1, u + 1} ((tensorBifunctor A).flip.flip.obj M) :=
  preservesColimits_obj A M

instance preservesFiniteLimits_gen (i : PUnit.{u + 2}) :
    PreservesFiniteLimits ((tensorBifunctor A).obj (gen A i)) :=
  preservesFiniteLimits_of_natIso (unitIso A i)

instance preservesFiniteLimits_flip_gen (i : PUnit.{u + 2}) :
    PreservesFiniteLimits ((tensorBifunctor A).flip.obj (gen A i)) :=
  preservesFiniteLimits_of_natIso (unitIso A i ≪≫ flipIso A (gen A i))

variable {A} in
lemma epi_of_lift {M N : Modules A} (q : M ⟶ N)
    (h : ∀ i (x : gen A i ⟶ N), ∃ y, y ≫ q = x) : Epi q := by
  rw [ModuleCat.epi_iff_surjective]
  intro n
  obtain ⟨y, hy⟩ := h ⟨⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton A N n ∘ₗ
    ULift.moduleEquiv.toLinearMap))
  exact ⟨y (ULift.up 1), (ConcreteCategory.congr_hom hy (ULift.up 1)).trans (one_smul A n)⟩

/-! ### The derived tensor product -/

-- The class of pairs of quasi-isomorphisms.
private abbrev pairs : MorphismProperty (Cochains A × Cochains A) := (quasiIso A).prod (quasiIso A)

-- Localization of both factors.
private abbrev pairQ : Cochains A × Cochains A ⥤ D A × D A :=
  DerivedCategory.Q.prod DerivedCategory.Q

variable {A} in
private lemma isIso_map_tensorSource {X Y : Cochains A × Cochains A} {f : X ⟶ Y} (hf : pairs A f)
    (hX : Cell (gen A) X.2) (hY : Cell (gen A) Y.1) : IsIso ((tensorSource A).map f) := by
  have : QuasiIso f.1 := hf.1
  have : QuasiIso f.2 := hf.2
  have := quasiIso_of_cell_right (tensorBifunctor A) hX f.1
  have := quasiIso_of_cell (tensorBifunctor A) hY f.2
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (Tmap (tensorBifunctor A) f.1 (𝟙 X.2) ≫
    Tmap (tensorBifunctor A) (𝟙 Y.1) f.2)))

-- The cellular resolutions of both factors.
private abbrev pairRes : Cochains A × Cochains A ⥤ Cochains A × Cochains A :=
  (res (gen A)).prod (res (gen A))

private def pairρ : pairRes A ⟶ 𝟭 (Cochains A × Cochains A) where
  app X := ((ρ (gen A)).app X.1, (ρ (gen A)).app X.2)
  naturality _ _ f := Prod.ext ((ρ (gen A)).naturality f.1) ((ρ (gen A)).naturality f.2)

private lemma pairs_pairρ (X : Cochains A × Cochains A) : pairs A ((pairρ A).app X) :=
  ⟨quasiIso_ρ (gen A) epi_of_lift X.1, quasiIso_ρ (gen A) epi_of_lift X.2⟩

variable {A} in
private lemma quasiIso_res {K L : Cochains A} {f : K ⟶ L} (hf : QuasiIso f) :
    QuasiIso ((res (gen A)).map f) := by
  have : QuasiIso ((ρ (gen A)).app K) := quasiIso_ρ (gen A) epi_of_lift K
  have : QuasiIso ((ρ (gen A)).app L) := quasiIso_ρ (gen A) epi_of_lift L
  have : QuasiIso ((res (gen A)).map f ≫ (ρ (gen A)).app L) := by
    rw [(ρ (gen A)).naturality f]
    exact quasiIso_comp _ f
  exact quasiIso_of_comp_right _ ((ρ (gen A)).app L)

private lemma isInvertedBy_pairRes : (pairs A).IsInvertedBy (pairRes A ⋙ tensorSource A) :=
  fun X Y _ hf => isIso_map_tensorSource ⟨quasiIso_res hf.1, quasiIso_res hf.2⟩
    (cell_res (gen A) X.2) (cell_res (gen A) Y.1)

-- The derived functor computed with cellular resolutions, and its counit.
private def cellTensor : D A × D A ⥤ D A :=
  Localization.lift (pairRes A ⋙ tensorSource A) (isInvertedBy_pairRes A) (pairQ A)

private def cellCounit : pairQ A ⋙ cellTensor A ⟶ tensorSource A :=
  (Localization.fac _ (isInvertedBy_pairRes A) (pairQ A)).hom ≫
    Functor.whiskerRight (pairρ A) (tensorSource A)

private instance isLeftDerivedFunctor_cellTensor :
    (cellTensor A).IsLeftDerivedFunctor (cellCounit A) (pairs A) :=
  Functor.isLeftDerivedFunctor_of_replacement (pairs A) (pairρ A) _ (pairs_pairρ A) fun X =>
    isIso_map_tensorSource (pairs_pairρ A _) (cell_res (gen A) _) (cell_res (gen A) X.1)

variable {A} in
-- The total tensor product with a cellular complex computes the derived tensor product.
theorem isIso_tensorCounit_of_cell [HasTensor A] {K : Cochains A} (hK : Cell (gen A) K)
    (L : Cochains A) : IsIso ((tensorCounit A).app (K, L)) := by
  have : IsIso ((tensorSource A).map ((pairρ A).app (K, L))) :=
    isIso_map_tensorSource (pairs_pairρ A (K, L)) (cell_res (gen A) L) hK
  have : IsIso ((cellCounit A).app (K, L)) :=
    IsIso.comp_isIso' (inferInstanceAs (IsIso ((Localization.fac _ _ _).app (K, L)).hom)) this
  let e := Functor.leftDerivedUnique (cellTensor A) (tensor A) (tensorCounit A) (cellCounit A)
    (pairs A)
  have h : e.hom.app _ ≫ (cellCounit A).app (K, L) = (tensorCounit A).app (K, L) ≫ 𝟙 _ :=
    Functor.leftDerivedNatTrans_app _ _ _ _ (pairs A) (𝟙 _) (K, L)
  rw [← Category.comp_id ((tensorCounit A).app (K, L)), ← h]
  infer_instance

/-! ### Derived scalar extension -/

private lemma isSeparating_gen : (ObjectProperty.ofObj (gen A)).IsSeparating := fun X _ f g h => by
  ext x
  have h1 : f ((1 : A) • x) = g ((1 : A) • x) := ConcreteCategory.congr_hom
    (h _ ⟨⟨⟩⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton A X x ∘ₗ ULift.moduleEquiv.toLinearMap)))
    (ULift.up 1)
  rwa [one_smul] at h1

variable {A}

private lemma isHomAcyclic_gen {K : Cochains A} (hK : K.Acyclic) : K.IsHomAcyclic (gen A) :=
  (CochainComplex.isHomAcyclic_iff _ _).2 fun i n z hz => by
    have h := (K.exactAt_iff' n (n + 1) (n + 1 + 1) (by simp) (by simp)).1 (hK (n + 1))
    have : Projective (gen A i) := (IsProjective.iff_projective _).1
      (Module.Projective.of_equiv (ULift.moduleEquiv (R := A) (M := A)).symm)
    exact ⟨h.liftFromProjective z hz, h.liftFromProjective_comp z hz⟩

private lemma hasLeftDerivedFunctor_extensionSource {B : Type u} [CommRing B] (f : A →+* B) :
    (extensionSource f).HasLeftDerivedFunctor (quasiIso A) := by
  have : (ModuleCat.extendScalars.{u, u, u + 1} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u} f).isLeftAdjoint
  refine CochainComplex.hasLeftDerivedFunctor_of_isRelativelyKProjective (isSeparating_gen A)
    (ModuleCat.extendScalars.{u, u, u + 1} f) fun P hP hP' n => ?_
  obtain ⟨h⟩ := hP (𝟙 P) (isHomAcyclic_gen hP')
  have h1 := ((ModuleCat.extendScalars.{u, u, u + 1} f).mapHomotopy h).homologyMap_eq n
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  simpa using h1

end MathlibExt.RingTheory.DerivedModuleScalarOperations.Internal

namespace WantedExt.RingTheory.DerivedModuleScalarOperations

open MathlibExt.RingTheory.DerivedModuleScalarOperations

/-- Derived scalar extension along every ring map exists. -/
instance hasExtension {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : HasExtension f where
  exists_derived := Internal.hasLeftDerivedFunctor_extensionSource f

/-- The derived tensor product of module complexes exists. -/
instance hasTensor (A : Type u) [CommRing A] : HasTensor A where
  exists_derived := .mk' (Internal.cellTensor A) (Internal.cellCounit A)

end WantedExt.RingTheory.DerivedModuleScalarOperations
