/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.Normalized
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import MathlibExt.CategoryTheory.DGSource.CochainBifunctor

/-!
# The normalized shuffle retraction for simplicial sets

Free modules identify a cartesian product of simplices with a degreewise tensor product.
The split maps of the two normalizations then transport the Moore retraction to the
normalized chain complexes of simplicial sets.

For the normalized simplicial-set contraction, see R. González-Díaz and P. Real,
*A combinatorial method for computing Steenrod squares*, J. Pure Appl. Algebra 139 (1999),
author version §2, pp. 6–7, doi:10.1016/S0022-4049(99)00006-7.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan AlgebraicTopology.EilenbergZilber
open scoped Simplicial

universe u

namespace SSet

section Coefficients

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C]
variable {X Y : SSet.{u}} {A B D : C}

/-- The map on normalized chains induced by a morphism of coefficient objects. -/
noncomputable def normalizedChainComplexCoefficientMap (f : A ⟶ B) (X : SSet.{u}) :
    X.normalizedChainComplex A ⟶ X.normalizedChainComplex B :=
  X.fromNormalizedChainComplex A ≫ ((chainComplexFunctor C).map f).app X ≫
    X.toNormalizedChainComplex B

private lemma coefficientChainMap_comp_projector (f : A ⟶ B) (X : SSet.{u}) :
    ((chainComplexFunctor C).map f).app X ≫ PInfty =
      PInfty ≫ ((chainComplexFunctor C).map f).app X := by
  let t := ((SimplicialObject.whiskering (Type u) C).map
    ((sigmaConst : C ⥤ Type u ⥤ C).map f)).app X
  change (alternatingFaceMapComplex C).map t ≫ PInfty =
    PInfty ≫ (alternatingFaceMapComplex C).map t
  exact (natTransPInfty C).naturality t

/-- The coefficient map on normalized chains commutes with ordinary projection. -/
@[reassoc]
lemma toNormalizedChainComplex_comp_coefficientMap (f : A ⟶ B) (X : SSet.{u}) :
    X.toNormalizedChainComplex A ≫ normalizedChainComplexCoefficientMap f X =
      ((chainComplexFunctor C).map f).app X ≫ X.toNormalizedChainComplex B := by
  unfold normalizedChainComplexCoefficientMap
  rw [← Category.assoc, toNormalizedChainComplex_fromNormalizedChainComplex]
  rw [← reassoc_of% coefficientChainMap_comp_projector f X, PInfty_toNormalizedChainComplex]

/-- The ordinary inclusion of normalized chains is natural in the coefficient object. -/
@[reassoc]
lemma normalizedChainComplexCoefficientMap_comp_inclusion (f : A ⟶ B) (X : SSet.{u}) :
    normalizedChainComplexCoefficientMap f X ≫ X.fromNormalizedChainComplex B =
      X.fromNormalizedChainComplex A ≫ ((chainComplexFunctor C).map f).app X := by
  have hA : X.fromNormalizedChainComplex A ≫ PInfty = X.fromNormalizedChainComplex A := by
    rw [← X.toNormalizedChainComplex_fromNormalizedChainComplex A, ← Category.assoc,
      fromNormalizedChainComplex_toNormalizedChainComplex, Category.id_comp]
  let a := ((chainComplexFunctor C).map f).app X
  let j := X.fromNormalizedChainComplex A
  let p := X.toNormalizedChainComplex B
  let k := X.fromNormalizedChainComplex B
  have hSplit : p ≫ k = (PInfty : X.chainComplex B ⟶ X.chainComplex B) :=
    X.toNormalizedChainComplex_fromNormalizedChainComplex B
  have hComm : a ≫ PInfty = PInfty ≫ a := coefficientChainMap_comp_projector f X
  have hRight : (a ≫ p) ≫ k = a ≫ PInfty :=
    (Category.assoc a p k).trans (congrArg (a ≫ ·) hSplit)
  change (j ≫ a ≫ p) ≫ k = j ≫ a
  exact (Category.assoc j (a ≫ p) k).trans
    ((congrArg (j ≫ ·) (hRight.trans hComm)).trans
      ((Category.assoc j PInfty a).symm.trans (congrArg (· ≫ a) hA)))

/-- Identity coefficient changes induce the identity of normalized chains. -/
@[simp]
lemma normalizedChainComplexCoefficientMap_id (X : SSet.{u}) :
    normalizedChainComplexCoefficientMap (𝟙 A) X = 𝟙 _ := by
  simp [normalizedChainComplexCoefficientMap]

/-- Changing coefficients twice gives the map of their composite. -/
lemma normalizedChainComplexCoefficientMap_comp (f : A ⟶ B) (g : B ⟶ D) (X : SSet.{u}) :
    normalizedChainComplexCoefficientMap (f ≫ g) X =
      normalizedChainComplexCoefficientMap f X ≫ normalizedChainComplexCoefficientMap g X := by
  simp only [normalizedChainComplexCoefficientMap, Functor.map_comp, NatTrans.comp_app,
    Category.assoc, toNormalizedChainComplex_fromNormalizedChainComplex_assoc,
    ← reassoc_of% coefficientChainMap_comp_projector g X, PInfty_toNormalizedChainComplex]

/-- Changing coefficients commutes with the normalized chain map of simplicial sets. -/
@[reassoc]
lemma normalizedChainComplexCoefficientMap_naturality (f : A ⟶ B) (t : X ⟶ Y) :
    normalizedChainComplexMap t A ≫ normalizedChainComplexCoefficientMap f Y =
      normalizedChainComplexCoefficientMap f X ≫ normalizedChainComplexMap t B := by
  let a := ((chainComplexFunctor C).map f).app X
  let b := ((chainComplexFunctor C).map f).app Y
  let p := Y.toNormalizedChainComplex B
  have hLeft :
      X.toNormalizedChainComplex A ≫ normalizedChainComplexMap t A ≫
          normalizedChainComplexCoefficientMap f Y = chainComplexMap t A ≫ b ≫ p :=
    (toNormalizedChainComplex_normalizedChainComplexMap_assoc t A _).trans
      (congrArg (chainComplexMap t A ≫ ·) (toNormalizedChainComplex_comp_coefficientMap f Y))
  have hRight :
      X.toNormalizedChainComplex A ≫ normalizedChainComplexCoefficientMap f X ≫
          normalizedChainComplexMap t B = a ≫ chainComplexMap t B ≫ p :=
    (toNormalizedChainComplex_comp_coefficientMap_assoc f X _).trans
      (congrArg (a ≫ ·) (toNormalizedChainComplex_normalizedChainComplexMap t B))
  have hNatural : chainComplexMap t A ≫ b = a ≫ chainComplexMap t B :=
    ((chainComplexFunctor C).map f).naturality t
  have hMiddle : chainComplexMap t A ≫ b ≫ p = a ≫ chainComplexMap t B ≫ p :=
    (Category.assoc (chainComplexMap t A) b p).symm.trans
      ((congrArg (· ≫ p) hNatural).trans (Category.assoc a (chainComplexMap t B) p))
  exact (cancel_epi (X.toNormalizedChainComplex A)).mp
    (hLeft.trans (hMiddle.trans hRight.symm))

/-- The inclusion from normalized to ordinary chains is natural in the simplicial set. -/
noncomputable def normalizedChainComplexInclusion (A : C) :
    normalizedChainComplexFunctorObj A ⟶ (chainComplexFunctor C).obj A where
  app X := X.fromNormalizedChainComplex A
  naturality X Y t := by
    change normalizedChainComplexMap t A ≫ Y.fromNormalizedChainComplex A =
      X.fromNormalizedChainComplex A ≫ chainComplexMap t A
    have hX : X.fromNormalizedChainComplex A ≫ PInfty = X.fromNormalizedChainComplex A := by
      rw [← X.toNormalizedChainComplex_fromNormalizedChainComplex A, ← Category.assoc,
        fromNormalizedChainComplex_toNormalizedChainComplex, Category.id_comp]
    simp only [normalizedChainComplexMap, Category.assoc,
      toNormalizedChainComplex_fromNormalizedChainComplex, chainComplexMap_PInfty]
    rw [← Category.assoc, hX]

/-- Normalized chains are functorial in both the coefficient object and the simplicial set. -/
noncomputable def normalizedChainComplexCoefficients : C ⥤ SSet.{u} ⥤ ChainComplex C ℕ where
  obj := normalizedChainComplexFunctorObj
  map f := { app X := normalizedChainComplexCoefficientMap f X
             naturality _ _ t := normalizedChainComplexCoefficientMap_naturality f t }
  map_id A := by
    apply NatTrans.ext
    funext X
    exact normalizedChainComplexCoefficientMap_id (A := A) X
  map_comp f g := by
    apply NatTrans.ext
    funext X
    exact normalizedChainComplexCoefficientMap_comp f g X

end Coefficients

variable (R : Type u) [CommRing R]

/-- The simplicial free module on a simplicial set, with one generator per simplex. -/
@[implicit_reducible]
noncomputable def freeSimplicialModule : SSet.{u} ⥤ SimplicialObject (ModuleCat.{u} R) :=
  (SimplicialObject.whiskering (Type u) (ModuleCat.{u} R)).obj (ModuleCat.free R)

noncomputable local instance : (freeSimplicialModule R).Monoidal :=
  inferInstanceAs
    (((Functor.whiskeringRight (SimplexCategoryᵒᵖ) (Type u) (ModuleCat.{u} R)).obj
      (ModuleCat.free R)).Monoidal)

/-- The tensor of free simplicial modules identifies with the free module on the product. -/
noncomputable def freeSimplicialModuleTensorIso (X Y : SSet.{u}) :
    (freeSimplicialModule R).obj X ⊗ (freeSimplicialModule R).obj Y ≅
      (freeSimplicialModule R).obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (freeSimplicialModule R) X Y

/-- The simplicial free module sends the cartesian unit to the tensor unit. -/
noncomputable def freeSimplicialModuleUnitIso :
    𝟙_ (SimplicialObject (ModuleCat.{u} R)) ≅ (freeSimplicialModule R).obj (𝟙_ SSet.{u}) :=
  Functor.Monoidal.εIso (freeSimplicialModule R)

open scoped TensorProduct in
/-- In each degree, the tensorator takes a pair of generators to the product generator. -/
lemma freeSimplicialModuleTensorIso_hom_generator
    (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) (x : X.obj d) (y : Y.obj d) :
    (freeSimplicialModuleTensorIso R X Y).hom.app d
      (ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk y) = ModuleCat.freeMk (x, y) := by
  change Functor.LaxMonoidal.μ (ModuleCat.free R) (X.obj d) (Y.obj d)
    (ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk y) = ModuleCat.freeMk (x, y)
  exact ModuleCat.free_μ_freeMk_tmul_freeMk R x y

open scoped TensorProduct in
/-- The inverse tensorator sends a product generator to the tensor of its two generators. -/
lemma freeSimplicialModuleTensorIso_inv_generator
    (X Y : SSet.{u}) (d : SimplexCategoryᵒᵖ) (x : X.obj d) (y : Y.obj d) :
    (freeSimplicialModuleTensorIso R X Y).inv.app d (ModuleCat.freeMk (x, y)) =
      ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk y := by
  change Functor.OplaxMonoidal.δ (ModuleCat.free R) (X.obj d) (Y.obj d) (ModuleCat.freeMk (x, y)) =
    ModuleCat.freeMk x ⊗ₜ[R] ModuleCat.freeMk y
  exact ModuleCat.free_δ_freeMk R (x, y)

/-- In every degree, the linearization unit takes one to the generator of the terminal simplex. -/
lemma freeSimplicialModuleUnitIso_hom_one (d : SimplexCategoryᵒᵖ) :
    (freeSimplicialModuleUnitIso R).hom.app d (1 : R) = ModuleCat.freeMk PUnit.unit := by
  change Functor.LaxMonoidal.ε (ModuleCat.free R) (1 : R) = ModuleCat.freeMk PUnit.unit
  exact ModuleCat.free_ε_one R

/-- The inverse linearization unit takes the terminal simplex generator to one. -/
lemma freeSimplicialModuleUnitIso_inv_generator (d : SimplexCategoryᵒᵖ) (x : PUnit.{u + 1}) :
    (freeSimplicialModuleUnitIso R).inv.app d (ModuleCat.freeMk x) = (1 : R) := by
  change Functor.OplaxMonoidal.η (ModuleCat.free R) (ModuleCat.freeMk x) = (1 : R)
  exact ModuleCat.free_η_freeMk R x

private noncomputable def freeCoproductIsoAt (T : Type u) :
    (ModuleCat.free R).obj T ≅
      (sigmaConst.obj (ModuleCat.of R R)).obj T :=
  (ModuleCat.finsuppCoconeIsColimit R R T).coconePointUniqueUpToIso
    (colimit.isColimit (Discrete.functor (fun _ : T ↦ ModuleCat.of R R)))

private lemma freeCoproductIsoAt_hom_generator (T : Type u) (x : T) :
    (freeCoproductIsoAt R T).hom (ModuleCat.freeMk x) =
      (Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of R R) x) (1 : R) := by
  have hi :
      (ModuleCat.finsuppCocone R R T).ι.app ⟨x⟩ ≫ (freeCoproductIsoAt R T).hom =
        Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of R R) x :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (ModuleCat.finsuppCoconeIsColimit R R T)
      (colimit.isColimit (Discrete.functor (fun _ : T ↦ ModuleCat.of R R))) ⟨x⟩
  have h := congrArg (fun k : ModuleCat.of R R ⟶ (sigmaConst.obj (ModuleCat.of R R)).obj T =>
    k (1 : R)) hi
  change (freeCoproductIsoAt R T).hom (ModuleCat.freeMk x) = _ at h
  exact h

private noncomputable def freeAsCoproduct :
    ModuleCat.free R ≅ (sigmaConst.obj (ModuleCat.of R R) : Type u ⥤ ModuleCat.{u} R) :=
  NatIso.ofComponents (freeCoproductIsoAt R) (fun {T U} f => by
    apply ModuleCat.free_hom_ext
    intro x
    let hmap : (∐ fun _ : T ↦ ModuleCat.of R R) ⟶ (∐ fun _ : U ↦ ModuleCat.of R R) :=
      Limits.Sigma.map' f (fun _ ↦ 𝟙 (ModuleCat.of R R))
    have hi : Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of R R) x ≫ hmap =
        Limits.Sigma.ι (fun _ : U ↦ ModuleCat.of R R) (f x) := by
      simp only [hmap, Limits.Sigma.ι_comp_map', Category.id_comp]
    change ((ModuleCat.free R).map f ≫ (freeCoproductIsoAt R U).hom) (ModuleCat.freeMk x) =
      ((freeCoproductIsoAt R T).hom ≫ hmap) (ModuleCat.freeMk x)
    simp only [ModuleCat.comp_apply, ModuleCat.free_map_apply, freeCoproductIsoAt_hom_generator]
    have h := congrArg (fun k : ModuleCat.of R R ⟶ (sigmaConst.obj (ModuleCat.of R R)).obj U =>
      k (1 : R)) hi
    have hApply :
        (Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of R R) x ≫ hmap) (1 : R) =
          hmap ((Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of R R) x) (1 : R)) :=
      ModuleCat.comp_apply (Limits.Sigma.ι (fun _ : T ↦ ModuleCat.of R R) x) hmap (1 : R)
    exact h.symm.trans hApply)

/-- Free alternating chains identify naturally with the ordinary chains of simplicial homology. -/
@[no_expose]
noncomputable def freeAlternatingComplexIso :
    freeSimplicialModule R ⋙ alternatingFaceMapComplex (ModuleCat.{u} R) ≅
      (chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R) :=
  Functor.isoWhiskerRight
    ((SimplicialObject.whiskering (Type u) (ModuleCat.{u} R)).mapIso (freeAsCoproduct R))
    (alternatingFaceMapComplex (ModuleCat.{u} R))

/-- The comparison identifies the free generator with the chosen simplex summand. -/
lemma freeAlternatingComplexIso_hom_generator (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) :
    ((freeAlternatingComplexIso R).hom.app X).f n (ModuleCat.freeMk x) =
      (X.ιChainComplex (R := ModuleCat.of R R) x) (1 : R) := by
  change (freeCoproductIsoAt R (X.obj (op ⦋n⦌))).hom (ModuleCat.freeMk x) =
    (Limits.Sigma.ι (fun _ : X.obj (op ⦋n⦌) ↦ ModuleCat.of R R) x) (1 : R)
  exact freeCoproductIsoAt_hom_generator R (X.obj (op ⦋n⦌)) x

variable (X Y : SSet.{u})

private lemma freeComparison_comp_projector :
    ((freeAlternatingComplexIso R).app X).hom ≫ PInfty =
      PInfty ≫ ((freeAlternatingComplexIso R).app X).hom := by
  let K := alternatingFaceMapComplex (ModuleCat.{u} R)
  let s := (SimplicialObject.whiskering (Type u) (ModuleCat.{u} R)).mapIso (freeAsCoproduct R)
  change K.map (s.hom.app X) ≫ PInfty = PInfty ≫ K.map (s.hom.app X)
  exact (natTransPInfty (ModuleCat.{u} R)).naturality (s.hom.app X)

private lemma inverseFreeComparison_comp_projector :
    ((freeAlternatingComplexIso R).app X).inv ≫ PInfty =
      PInfty ≫ ((freeAlternatingComplexIso R).app X).inv := by
  let K := alternatingFaceMapComplex (ModuleCat.{u} R)
  let s := (SimplicialObject.whiskering (Type u) (ModuleCat.{u} R)).mapIso (freeAsCoproduct R)
  change K.map (s.inv.app X) ≫ PInfty = PInfty ≫ K.map (s.inv.app X)
  exact (natTransPInfty (ModuleCat.{u} R)).naturality (s.inv.app X)

private lemma splitComparison_comp_inverse {D : Type*} [Category D] {A B K L : D}
    (i : A ⟶ K) (p : K ⟶ A) (j : B ⟶ L) (q : L ⟶ B) (e : K ≅ L)
    (hi : i ≫ p = 𝟙 A) (he : e.hom ≫ q ≫ j = p ≫ i ≫ e.hom) :
    (i ≫ e.hom ≫ q) ≫ j ≫ e.inv ≫ p = 𝟙 A := by
  calc
    _ = i ≫ (e.hom ≫ q ≫ j) ≫ e.inv ≫ p := by simp only [Category.assoc]
    _ = i ≫ (p ≫ i ≫ e.hom) ≫ e.inv ≫ p := by rw [he]
    _ = (i ≫ p) ≫ i ≫ (e.hom ≫ e.inv) ≫ p := by simp only [Category.assoc]
    _ = _ := by simp only [e.hom_inv_id, Category.id_comp, hi]

/-- The normalized Moore complex of the free simplicial module identifies with the normalized
complex on nondegenerate simplices. -/
@[no_expose]
noncomputable def freeMooreComplexIso :
    moore ((freeSimplicialModule R).obj X) ≅ X.normalizedChainComplex (ModuleCat.of R R) := by
  let M := (freeSimplicialModule R).obj X
  let e := (freeAlternatingComplexIso R).app X
  let i := inclusionOfMooreComplexMap M
  let p := PInftyToNormalizedMooreComplex M
  let j := X.fromNormalizedChainComplex (ModuleCat.of R R)
  let q := X.toNormalizedChainComplex (ModuleCat.of R R)
  have hpi : p ≫ i = PInfty := PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap M
  have hqj : q ≫ j = PInfty :=
    X.toNormalizedChainComplex_fromNormalizedChainComplex (ModuleCat.of R R)
  have he : e.hom ≫ q ≫ j = p ≫ i ≫ e.hom :=
    (congrArg (e.hom ≫ ·) hqj).trans
      ((freeComparison_comp_projector R X).trans
        ((congrArg (· ≫ e.hom) hpi.symm).trans (Category.assoc p i e.hom)))
  have heInv : e.inv ≫ p ≫ i = q ≫ j ≫ e.inv :=
    (congrArg (e.inv ≫ ·) hpi).trans
      ((inverseFreeComparison_comp_projector R X).trans
        ((congrArg (· ≫ e.inv) hqj.symm).trans (Category.assoc q j e.inv)))
  exact
    { hom := i ≫ e.hom ≫ q
      inv := j ≫ e.inv ≫ p
      hom_inv_id := splitComparison_comp_inverse i p j q e
        (splitMonoInclusionOfMooreComplexMap M).id he
      inv_hom_id := splitComparison_comp_inverse j q i p e.symm
        (X.fromNormalizedChainComplex_toNormalizedChainComplex (ModuleCat.of R R)) heInv }

private lemma freeMooreComplexIso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (normalizedMooreComplex (ModuleCat.{u} R)).map ((freeSimplicialModule R).map f) ≫
        (freeMooreComplexIso R Y).hom =
      (freeMooreComplexIso R X).hom ≫ normalizedChainComplexMap f (ModuleCat.of R R) := by
  let L := freeSimplicialModule R
  let N := normalizedMooreComplex (ModuleCat.{u} R)
  let K := alternatingFaceMapComplex (ModuleCat.{u} R)
  let g := L.map f
  let iX := inclusionOfMooreComplexMap (L.obj X)
  let iY := inclusionOfMooreComplexMap (L.obj Y)
  let eX := (freeAlternatingComplexIso R).hom.app X
  let eY := (freeAlternatingComplexIso R).hom.app Y
  let pX := X.toNormalizedChainComplex (ModuleCat.of R R)
  let pY := Y.toNormalizedChainComplex (ModuleCat.of R R)
  let c := chainComplexMap f (ModuleCat.of R R)
  let n := normalizedChainComplexMap f (ModuleCat.of R R)
  have hi : N.map g ≫ iY = iX ≫ K.map g :=
    (inclusionOfMooreComplex (ModuleCat.{u} R)).naturality g
  have he : K.map g ≫ eY = eX ≫ c := (freeAlternatingComplexIso R).hom.naturality f
  have hp : pX ≫ n = c ≫ pY :=
    toNormalizedChainComplex_normalizedChainComplexMap f (ModuleCat.of R R)
  change N.map g ≫ iY ≫ eY ≫ pY = (iX ≫ eX ≫ pX) ≫ n
  have hLeft : N.map g ≫ iY ≫ eY ≫ pY = iX ≫ eX ≫ c ≫ pY := by
    rw [← Category.assoc (N.map g) iY, hi, Category.assoc iX (K.map g),
      ← Category.assoc (K.map g) eY, he, Category.assoc eX c]
  have hRight : (iX ≫ eX ≫ pX) ≫ n = iX ≫ eX ≫ c ≫ pY := by
    rw [Category.assoc iX (eX ≫ pX), Category.assoc eX pX, hp]
  exact hLeft.trans hRight.symm

private lemma freeMooreComplexIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    normalizedChainComplexMap f (ModuleCat.of R R) ≫ (freeMooreComplexIso R Y).inv =
      (freeMooreComplexIso R X).inv ≫
        (normalizedMooreComplex (ModuleCat.{u} R)).map ((freeSimplicialModule R).map f) := by
  let eX := freeMooreComplexIso R X
  let eY := freeMooreComplexIso R Y
  let n := normalizedChainComplexMap f (ModuleCat.of R R)
  let m := (normalizedMooreComplex (ModuleCat.{u} R)).map ((freeSimplicialModule R).map f)
  have h : m ≫ eY.hom = eX.hom ≫ n := freeMooreComplexIso_hom_naturality R f
  apply (cancel_mono eY.hom).mp
  change (n ≫ eY.inv) ≫ eY.hom = (eX.inv ≫ m) ≫ eY.hom
  have hLeft : (n ≫ eY.inv) ≫ eY.hom = n := by
    rw [Category.assoc n eY.inv, eY.inv_hom_id, Category.comp_id]
  have hRight : (eX.inv ≫ m) ≫ eY.hom = n := by
    rw [Category.assoc eX.inv m, h, eX.inv_hom_id_assoc]
  exact hLeft.trans hRight.symm

/-- The signed shuffle on normalized chains of simplicial sets, transported from free modules. -/
noncomputable def normalizedChainShuffle :
    X.normalizedChainComplex (ModuleCat.of R R) ⊗ Y.normalizedChainComplex (ModuleCat.of R R) ⟶
      (X ⊗ Y).normalizedChainComplex (ModuleCat.of R R) :=
  HomologicalComplex.tensorHom (freeMooreComplexIso R X).inv (freeMooreComplexIso R Y).inv ≫
    normalizedShuffle ((freeSimplicialModule R).obj X) ((freeSimplicialModule R).obj Y) ≫
    (normalizedMooreComplex (ModuleCat.{u} R)).map (freeSimplicialModuleTensorIso R X Y).hom ≫
    (freeMooreComplexIso R (X ⊗ Y)).hom

/-- The Alexander–Whitney chain map for the normalized chains of a product of simplicial sets. -/
noncomputable def normalizedChainAlexanderWhitney :
    (X ⊗ Y).normalizedChainComplex (ModuleCat.of R R) ⟶
      X.normalizedChainComplex (ModuleCat.of R R) ⊗ Y.normalizedChainComplex (ModuleCat.of R R) :=
  (freeMooreComplexIso R (X ⊗ Y)).inv ≫
    (normalizedMooreComplex (ModuleCat.{u} R)).map (freeSimplicialModuleTensorIso R X Y).inv ≫
    mooreAlexanderWhitneyMap ((freeSimplicialModule R).obj X) ((freeSimplicialModule R).obj Y) ≫
    HomologicalComplex.tensorHom (freeMooreComplexIso R X).hom (freeMooreComplexIso R Y).hom

/-- On normalized simplicial-set chains, Alexander–Whitney splits the signed shuffle. -/
theorem normalizedChainShuffle_comp_alexanderWhitney :
    normalizedChainShuffle R X Y ≫ normalizedChainAlexanderWhitney R X Y =
      𝟙 (X.normalizedChainComplex (ModuleCat.of R R) ⊗ Y.normalizedChainComplex (ModuleCat.of R R)) := by
  let N := normalizedMooreComplex (ModuleCat.{u} R)
  let L := freeSimplicialModule R
  let e := freeSimplicialModuleTensorIso R X Y
  let uX := freeMooreComplexIso R X
  let uY := freeMooreComplexIso R Y
  let uXY := freeMooreComplexIso R (X ⊗ Y)
  let S := normalizedShuffle (L.obj X) (L.obj Y)
  let A := mooreAlexanderWhitneyMap (L.obj X) (L.obj Y)
  let U := HomologicalComplex.tensorHom uX.inv uY.inv
  let V := HomologicalComplex.tensorHom uX.hom uY.hom
  let C₁ := X.normalizedChainComplex (ModuleCat.of R R)
  let C₂ := Y.normalizedChainComplex (ModuleCat.of R R)
  let F := curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.down ℕ
  have hMap : N.map e.hom ≫ N.map e.inv = 𝟙 (N.obj (L.obj X ⊗ L.obj Y)) :=
    (N.map_comp e.hom e.inv).symm.trans
      ((congrArg N.map e.hom_inv_id).trans (N.map_id _))
  have hMoore : S ≫ A = 𝟙 (moore (L.obj X) ⊗ moore (L.obj Y)) :=
    normalizedShuffle_comp_mooreAlexanderWhitneyMap (L.obj X) (L.obj Y)
  have hTensor : U ≫ V = 𝟙 (C₁ ⊗ C₂) := by
    have hComp := HomologicalComplex.mapBifunctorMap_comp F c uX.inv uX.hom uY.inv uY.hom
    calc
      _ = HomologicalComplex.mapBifunctorMap (uX.inv ≫ uX.hom) (uY.inv ≫ uY.hom) F c :=
        hComp.symm
      _ = HomologicalComplex.mapBifunctorMap (𝟙 C₁) (𝟙 C₂) F c := by
        rw [uX.inv_hom_id, uY.inv_hom_id]
      _ = _ := HomologicalComplex.mapBifunctorMap_id F c C₁ C₂
  change (U ≫ S ≫ N.map e.hom ≫ uXY.hom) ≫ uXY.inv ≫ N.map e.inv ≫ A ≫ V =
    𝟙 (C₁ ⊗ C₂)
  have hMapTail : 𝟙 (N.obj (L.obj X ⊗ L.obj Y)) ≫ A ≫ V = A ≫ V :=
    Category.id_comp (A ≫ V)
  have hMooreTail : S ≫ A ≫ V = V :=
    (Category.assoc S A V).symm.trans
      ((congrArg (· ≫ V) hMoore).trans (Category.id_comp V))
  simp only [Category.assoc, uXY.hom_inv_id_assoc, reassoc_of% hMap]
  exact (congrArg (fun t => U ≫ S ≫ t) hMapTail).trans
    ((congrArg (U ≫ ·) hMooreTail).trans hTensor)

private lemma tensorHom_square {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : ChainComplex (ModuleCat.{u} R) ℕ}
    {f₁ : A₁ ⟶ B₁} {g₁ : B₁ ⟶ D₁} {f₂ : A₂ ⟶ B₂} {g₂ : B₂ ⟶ D₂}
    {h₁ : A₁ ⟶ C₁} {k₁ : C₁ ⟶ D₁} {h₂ : A₂ ⟶ C₂} {k₂ : C₂ ⟶ D₂}
    (hLeft : f₁ ≫ g₁ = h₁ ≫ k₁) (hRight : f₂ ≫ g₂ = h₂ ≫ k₂) :
    HomologicalComplex.tensorHom f₁ f₂ ≫ HomologicalComplex.tensorHom g₁ g₂ =
      HomologicalComplex.tensorHom h₁ h₂ ≫ HomologicalComplex.tensorHom k₁ k₂ := by
  let F := curriedTensor (ModuleCat.{u} R)
  let c := ComplexShape.down ℕ
  calc
    _ = HomologicalComplex.mapBifunctorMap (f₁ ≫ g₁) (f₂ ≫ g₂) F c :=
      (HomologicalComplex.mapBifunctorMap_comp F c f₁ g₁ f₂ g₂).symm
    _ = HomologicalComplex.mapBifunctorMap (h₁ ≫ k₁) (h₂ ≫ k₂) F c := by rw [hLeft, hRight]
    _ = _ := HomologicalComplex.mapBifunctorMap_comp F c h₁ k₁ h₂ k₂

/-- The signed shuffle on normalized simplicial chains commutes with simplicial maps. -/
theorem normalizedChainShuffle_naturality
    {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    HomologicalComplex.tensorHom (normalizedChainComplexMap f (ModuleCat.of R R))
      (normalizedChainComplexMap g (ModuleCat.of R R)) ≫ normalizedChainShuffle R X' Y' =
    normalizedChainShuffle R X Y ≫ normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R) := by
  let L := freeSimplicialModule R
  let N := normalizedMooreComplex (ModuleCat.{u} R)
  let f' := L.map f
  let g' := L.map g
  let fg := L.map (f ⊗ₘ g)
  let n := normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R)
  let nf := normalizedChainComplexMap f (ModuleCat.of R R)
  let ng := normalizedChainComplexMap g (ModuleCat.of R R)
  let e := freeSimplicialModuleTensorIso R X Y
  let e' := freeSimplicialModuleTensorIso R X' Y'
  let u := freeMooreComplexIso R (X ⊗ Y)
  let u' := freeMooreComplexIso R (X' ⊗ Y')
  let U := HomologicalComplex.tensorHom (freeMooreComplexIso R X).inv (freeMooreComplexIso R Y).inv
  let U' := HomologicalComplex.tensorHom
    (freeMooreComplexIso R X').inv (freeMooreComplexIso R Y').inv
  let H := HomologicalComplex.tensorHom nf ng
  let M := HomologicalComplex.tensorHom (N.map f') (N.map g')
  let S := normalizedShuffle (L.obj X) (L.obj Y)
  let S' := normalizedShuffle (L.obj X') (L.obj Y')
  have hTensor : H ≫ U' = U ≫ M :=
    tensorHom_square R (freeMooreComplexIso_inv_naturality R f)
      (freeMooreComplexIso_inv_naturality R g)
  have hShuffle : M ≫ S' = S ≫ N.map (f' ⊗ₘ g') :=
    normalizedShuffle_naturality (L.obj X) (L.obj Y) f' g'
  have hμ : (f' ⊗ₘ g') ≫ e'.hom = e.hom ≫ fg :=
    Functor.LaxMonoidal.μ_natural L f g
  have hMap : N.map (f' ⊗ₘ g') ≫ N.map e'.hom = N.map e.hom ≫ N.map fg :=
    (N.map_comp _ _).symm.trans ((congrArg N.map hμ).trans (N.map_comp _ _))
  have hComp : N.map fg ≫ u'.hom = u.hom ≫ n :=
    freeMooreComplexIso_hom_naturality R (f ⊗ₘ g)
  change H ≫ U' ≫ S' ≫ N.map e'.hom ≫ u'.hom = (U ≫ S ≫ N.map e.hom ≫ u.hom) ≫ n
  simp only [Category.assoc, reassoc_of% hTensor, reassoc_of% hShuffle, reassoc_of% hMap, hComp]

/-- Alexander–Whitney on normalized simplicial chains commutes with simplicial maps. -/
theorem normalizedChainAlexanderWhitney_naturality
    {X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R) ≫
        normalizedChainAlexanderWhitney R X' Y' =
      normalizedChainAlexanderWhitney R X Y ≫ HomologicalComplex.tensorHom
        (normalizedChainComplexMap f (ModuleCat.of R R))
        (normalizedChainComplexMap g (ModuleCat.of R R)) := by
  let L := freeSimplicialModule R
  let N := normalizedMooreComplex (ModuleCat.{u} R)
  let f' := L.map f
  let g' := L.map g
  let fg := L.map (f ⊗ₘ g)
  let n := normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R)
  let nf := normalizedChainComplexMap f (ModuleCat.of R R)
  let ng := normalizedChainComplexMap g (ModuleCat.of R R)
  let e := freeSimplicialModuleTensorIso R X Y
  let e' := freeSimplicialModuleTensorIso R X' Y'
  let u := freeMooreComplexIso R (X ⊗ Y)
  let u' := freeMooreComplexIso R (X' ⊗ Y')
  let V := HomologicalComplex.tensorHom (freeMooreComplexIso R X).hom (freeMooreComplexIso R Y).hom
  let V' := HomologicalComplex.tensorHom
    (freeMooreComplexIso R X').hom (freeMooreComplexIso R Y').hom
  let H := HomologicalComplex.tensorHom nf ng
  let M := HomologicalComplex.tensorHom (N.map f') (N.map g')
  let A := mooreAlexanderWhitneyMap (L.obj X) (L.obj Y)
  let A' := mooreAlexanderWhitneyMap (L.obj X') (L.obj Y')
  have hComp : n ≫ u'.inv = u.inv ≫ N.map fg :=
    freeMooreComplexIso_inv_naturality R (f ⊗ₘ g)
  have hδ : fg ≫ e'.inv = e.inv ≫ (f' ⊗ₘ g') :=
    (Functor.OplaxMonoidal.δ_natural L f g).symm
  have hMap : N.map fg ≫ N.map e'.inv = N.map e.inv ≫ N.map (f' ⊗ₘ g') :=
    (N.map_comp _ _).symm.trans ((congrArg N.map hδ).trans (N.map_comp _ _))
  have hAW : N.map (f' ⊗ₘ g') ≫ A' = A ≫ M :=
    mooreAlexanderWhitneyMap_naturality (L.obj X) (L.obj Y) f' g'
  have hTensor : M ≫ V' = V ≫ H :=
    tensorHom_square R (freeMooreComplexIso_hom_naturality R f)
      (freeMooreComplexIso_hom_naturality R g)
  change n ≫ u'.inv ≫ N.map e'.inv ≫ A' ≫ V' = (u.inv ≫ N.map e.inv ≫ A ≫ V) ≫ H
  simp only [Category.assoc, reassoc_of% hComp, reassoc_of% hMap, reassoc_of% hAW, hTensor]

end SSet
