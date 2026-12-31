/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

/-!
# Naturality of the degree-zero augmentation and of the canonical H₀ identification

This module proves naturality of the canonical augmentation from degree-zero
homology to the coefficient object, and functoriality/naturality of the
canonical H₀ identification with a coproduct of copies of the coefficient
object indexed by connected components.

For a simplicial map `f : X ⟶ Y`, the induced map on `H₀` commutes with the
augmentations `H₀ → R`. The proof first cancels the epimorphism `homologyπ`
from cycles to homology, uses naturality of `homologyπ` to reduce to a statement
about the induced map on cycles, and then checks equality on the coproduct
generators given by vertices. Each generator evaluation is the identity by the
existing vertex lemma.

The singular version follows by transport through the singular simplicial set
functor: singular homology and its augmentation are defined as the simplicial
ones of `toSSet`, so the simplicial naturality applied to `toSSet.map f`
gives the topological statement.

We reuse the functorial action of `ZerothHomotopy` on continuous maps and its
compatibility with `SSet.π₀` via `zerothHomotopyEquiv` from the extracted
`MathlibExt.Topology.Category.TopCat.ZerothHomotopy` core, and add the
coproduct functor and naturality of the canonical H₀ isomorphisms
`X.homology₀Iso R` and `X.singularHomology₀Iso R`.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits AlgebraicTopology Simplicial

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]

namespace TopCat

variable (R : C)

/-- The coproduct functor `X ↦ ∐_{ZerothHomotopy X} R`. -/
noncomputable def zerothHomotopyCoproductFunctor : TopCat.{w} ⥤ C :=
  zerothHomotopyFunctor ⋙ sigmaConst.obj R

@[simp]
theorem zerothHomotopyCoproductFunctor_obj (X : TopCat.{w}) :
    (zerothHomotopyCoproductFunctor (R := R)).obj X = ∐ (fun _ : ZerothHomotopy X => R) :=
  rfl

@[simp]
theorem zerothHomotopyCoproductFunctor_map {X Y : TopCat.{w}} (f : X ⟶ Y) :
    (zerothHomotopyCoproductFunctor (R := R)).map f =
      (sigmaConst.obj R).map (↾(zerothHomotopyMap f)) :=
  rfl

end TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

namespace SSet

variable {X Y : SSet.{w}} (f : X ⟶ Y) (R : C)

/-- Let `X` be a simplicial set and `R` an object of a preadditive category with coproducts and
homology. Two morphisms out of the degree-zero cycles of the chain complex of `X` with
coefficients in `R` are equal if, for every vertex of `X`, they have the same composite with the
morphism from `R` to the cycles given by that vertex. -/
private lemma cycles₀_hom_ext {X : SSet.{w}} {R T : C} {g h : (X.chainComplex R).cycles 0 ⟶ T}
    (e : ∀ x : X _⦋0⦌,
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫ g =
        (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫ h) :
    g = h := by
  apply (cancel_epi (X.chainComplex R).cycles₀Iso.inv).mp
  ext x
  have hx : X.ιChainComplex x ≫ (X.chainComplex R).cycles₀Iso.inv =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) :=
    (Iso.comp_inv_eq _).mpr (HomologicalComplex.liftCycles_i _ _ 0 (by simp) (by simp)).symm
  simpa only [reassoc_of% hx] using e x

@[reassoc (attr := simp)]
theorem homologyMap_comp_homology₀ε :
    SSet.homologyMap f R 0 ≫ Y.homology₀ε R = X.homology₀ε R := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  refine cycles₀_hom_ext fun x ↦ ?_
  simp only [HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ι_chainComplexMap_f,
    liftCycles_ιChainComplex_homologyπ_homology₀ε]

@[reassoc]
theorem homologyMap_comp_homology₀Iso_hom :
    SSet.homologyMap f R 0 ≫ (Y.homology₀Iso R).hom =
      (X.homology₀Iso R).hom ≫ (sigmaConst.obj R).map (SSet.π₀Functor.map f) := by
  change _ = (X.homology₀Iso R).hom ≫
    Sigma.map' (f := fun _ : π₀ Y ↦ R) (g := fun _ : π₀ X ↦ R) (mapπ₀ f) fun _ ↦ 𝟙 R
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  refine cycles₀_hom_ext fun x ↦ ?_
  simp only [HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ι_chainComplexMap_f,
    liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom,
    liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc, Sigma.ι_comp_map', mapπ₀_mk,
    Category.id_comp]

/-- The canonical degree-zero homology isomorphism is natural in the coefficient object. -/
@[reassoc]
theorem homology₀Iso_hom_naturality_coefficient
    (X : SSet.{w}) {R S : C} (a : R ⟶ S) :
    HomologicalComplex.homologyMap (((SSet.chainComplexFunctor C).map a).app X) 0 ≫
        (X.homology₀Iso S).hom =
      (X.homology₀Iso R).hom ≫ Limits.Sigma.map (fun _ : SSet.π₀ X => a) := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  refine cycles₀_hom_ext fun x ↦ ?_
  have ha : X.ιChainComplex x ≫ (((SSet.chainComplexFunctor C).map a).app X).f 0 =
      a ≫ X.ιChainComplex x := by
    simp [ιChainComplex, chainComplexFunctor]
  simp only [HomologicalComplex.liftCycles_comp_cyclesMap_assoc, ha,
    liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc, Limits.Sigma.ι_map]
  rw [← liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom,
    HomologicalComplex.comp_liftCycles_assoc]

end SSet

namespace TopCat

variable {X Y : TopCat.{w}} (f : X ⟶ Y) (R : C)

@[reassoc (attr := simp)]
theorem singularHomologyMap_comp_singularHomology₀ε :
    ((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map f ≫
      Y.singularHomology₀ε R = X.singularHomology₀ε R := by
  have h : SSet.homologyMap (TopCat.toSSet.map f) R 0 ≫
      (TopCat.toSSet.obj Y).homology₀ε R =
      (TopCat.toSSet.obj X).homology₀ε R :=
    SSet.homologyMap_comp_homology₀ε (TopCat.toSSet.map f) R
  convert h <;> rfl

/-- A map between path-connected spaces induces an isomorphism on singular
homology in degree zero. -/
theorem isIso_singularHomologyMap_zero_of_pathConnected
    [PathConnectedSpace X] [PathConnectedSpace Y] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map f) := by
  let hY : IsIso (Y.singularHomology₀ε R) := by infer_instance
  let hX : IsIso (X.singularHomology₀ε R) := by infer_instance
  exact @IsIso.of_isIso_fac_right C _ _ _ _ _ _ _ hY hX
    (singularHomologyMap_comp_singularHomology₀ε f R)

@[reassoc]
theorem singularHomologyMap_comp_singularHomology₀Iso_hom :
    ((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map f ≫
      (Y.singularHomology₀Iso R).hom =
      (X.singularHomology₀Iso R).hom ≫
        (zerothHomotopyCoproductFunctor R).map f := by
  change SSet.homologyMap (toSSet.map f) R 0 ≫ ((toSSet.obj Y).homology₀Iso R).hom ≫
      (sigmaConst.obj R).map zerothHomotopyEquiv.toIso.inv =
    (((toSSet.obj X).homology₀Iso R).hom ≫
      (sigmaConst.obj R).map zerothHomotopyEquiv.toIso.inv) ≫
        (sigmaConst.obj R).map (↾(zerothHomotopyMap f))
  have h : ↾(SSet.mapπ₀ (toSSet.map f)) ≫ zerothHomotopyEquiv.toIso.inv =
      zerothHomotopyEquiv.toIso.inv ≫ ↾(zerothHomotopyMap f) := by
    ext q
    exact zerothHomotopyEquiv_symm_naturality f q
  rw [Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp]
  exact (SSet.homologyMap_comp_homology₀Iso_hom_assoc (toSSet.map f) R _).trans
    (Category.assoc _ _ _)

/-- The canonical singular degree-zero homology isomorphism is natural in the coefficient object. -/
@[reassoc]
theorem singularHomology₀Iso_hom_naturality_coefficient
    (X : TopCat.{w}) {R S : C} (a : R ⟶ S) :
    ((AlgebraicTopology.singularHomologyFunctor C 0).map a).app X ≫
        (X.singularHomology₀Iso S).hom =
      (X.singularHomology₀Iso R).hom ≫
        Limits.Sigma.map (fun _ : ZerothHomotopy X => a) := by
  change HomologicalComplex.homologyMap
      (((SSet.chainComplexFunctor C).map a).app (TopCat.toSSet.obj X)) 0 ≫
      (((TopCat.toSSet.obj X).homology₀Iso S).hom ≫
        Sigma.map' (TopCat.zerothHomotopyEquiv (X := X)).symm (fun _ => 𝟙 S)) =
    (((TopCat.toSSet.obj X).homology₀Iso R).hom ≫
        Sigma.map' (TopCat.zerothHomotopyEquiv (X := X)).symm (fun _ => 𝟙 R)) ≫
      Limits.Sigma.map (fun _ : ZerothHomotopy X => a)
  rw [← Category.assoc, SSet.homology₀Iso_hom_naturality_coefficient,
    Category.assoc]
  have h_square :
      Limits.Sigma.map (fun _ : SSet.π₀ (TopCat.toSSet.obj X) => a) ≫
          Sigma.map' (TopCat.zerothHomotopyEquiv (X := X)).symm (fun _ => 𝟙 S) =
        Sigma.map' (TopCat.zerothHomotopyEquiv (X := X)).symm (fun _ => 𝟙 R) ≫
          Limits.Sigma.map (fun _ : ZerothHomotopy X => a) := by
    apply Sigma.hom_ext
    intro q
    simp
  simpa only [Category.assoc] using congrArg
    (fun k => ((TopCat.toSSet.obj X).homology₀Iso R).hom ≫ k) h_square

/-- The singular degree-zero augmentation is natural in the coefficient object. -/
@[reassoc (attr := simp)]
theorem singularHomology₀ε_naturality_coefficient
    (X : TopCat.{w}) {R S : C} (a : R ⟶ S) :
    ((AlgebraicTopology.singularHomologyFunctor C 0).map a).app X ≫
        X.singularHomology₀ε S =
      X.singularHomology₀ε R ≫ a := by
  have h_fold :
      Limits.Sigma.map (fun _ : ZerothHomotopy X => a) ≫
          Sigma.desc (fun _ => 𝟙 S) =
        Sigma.desc (fun _ => 𝟙 R) ≫ a := by
    apply Sigma.hom_ext
    intro q
    simp
  rw [← X.singularHomology₀Iso_sigma_desc_id S, ← X.singularHomology₀Iso_sigma_desc_id R,
    singularHomology₀Iso_hom_naturality_coefficient_assoc, h_fold, Category.assoc]

/-- Packages the objectwise canonical singular degree-zero homology isomorphisms
into a natural isomorphism from the degree-zero singular-homology functor at
coefficient `R` to the zeroth-homotopy-indexed coproduct functor, natural in
the space variable; coefficient naturality is supplied by the neighboring
theorem rather than this `NatIso`. -/
noncomputable def singularHomology₀NatIso (R : C) :
    (AlgebraicTopology.singularHomologyFunctor C 0).obj R ≅
      zerothHomotopyCoproductFunctor R :=
  NatIso.ofComponents (fun X => X.singularHomology₀Iso R)
    (fun f => singularHomologyMap_comp_singularHomology₀Iso_hom f R)

@[simp]
theorem singularHomology₀NatIso_app (X : TopCat.{w}) (R : C) :
    (singularHomology₀NatIso (R := R)).app X = X.singularHomology₀Iso R :=
  rfl

end TopCat

namespace AlgebraicTopology

section PointHomologyClass

variable (R : C)

/-- The degree-zero homology class of a point `x : X`: the inclusion of the
`R`-summand indexed by the path component of `x`, followed by the identification
of `H₀(X)` with the coproduct over path components. -/
noncomputable def pointHomologyClass (X : TopCat.{w}) (x : X) :
    R ⟶ ((singularHomologyFunctor C 0).obj R).obj X :=
  Sigma.ι (fun _ : ZerothHomotopy X => R) (ZerothHomotopy.mk x) ≫
    (X.singularHomology₀Iso R).inv

/-- Point classes are natural: the class of a point pushes forward to
the class of its image. -/
theorem pointHomologyClass_naturality (X Y : TopCat.{w}) (f : X ⟶ Y) (x : X) :
    pointHomologyClass R X x ≫ ((singularHomologyFunctor C 0).obj R).map f =
      pointHomologyClass R Y (f x) := by
  have key : (X.singularHomology₀Iso R).inv ≫
        (((singularHomologyFunctor C 0).obj R).map f ≫
          (Y.singularHomology₀Iso R).hom) =
      (TopCat.zerothHomotopyCoproductFunctor R).map f := by
    rw [TopCat.singularHomologyMap_comp_singularHomology₀Iso_hom]
    exact Iso.inv_hom_id_assoc _ _
  apply (cancel_mono (Y.singularHomology₀Iso R).hom).mp
  unfold pointHomologyClass
  simp only [Category.assoc]
  rw [key, Iso.inv_hom_id, Category.comp_id,
    TopCat.zerothHomotopyCoproductFunctor_map]
  simp only [sigmaConst_obj_map, Sigma.ι_comp_map', Category.id_comp]
  congr 1

end PointHomologyClass

end AlgebraicTopology
