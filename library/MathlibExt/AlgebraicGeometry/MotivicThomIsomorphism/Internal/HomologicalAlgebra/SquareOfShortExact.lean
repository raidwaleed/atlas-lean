/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.MayerVietorisRows
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.MooreExact
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# The exact square of a short exact sequence of complexes

A short exact sequence `0 → K₀ → K₁ ⊞ K₂ → K₃ → 0` of complexes gives an exact square in the
derived category; the normalized Moore complex is an additive functor.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicTopology AlgebraicTopology.DoldKan

universe w v u

instance additive_normalizedMooreComplex {A : Type*} [Category* A] [Abelian A] :
    (normalizedMooreComplex A).Additive where
  map_add {X Y f g} := by
    apply (cancel_mono (inclusionOfMooreComplexMap Y)).mp
    have hn (a : X ⟶ Y) : (normalizedMooreComplex A).map a ≫ inclusionOfMooreComplexMap Y =
        inclusionOfMooreComplexMap X ≫ (alternatingFaceMapComplex A).map a :=
      (inclusionOfMooreComplex A).naturality a
    have h : (alternatingFaceMapComplex A).map (f + g) =
        (alternatingFaceMapComplex A).map f + (alternatingFaceMapComplex A).map g := by ext n; rfl
    rw [hn, h, Preadditive.comp_add, Preadditive.add_comp, hn, hn]

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {K₀ K₁ K₂ K₃ : CochainComplex A ℤ} (f₁ : K₀ ⟶ K₁) (f₂ : K₀ ⟶ K₂) (g₁ : K₁ ⟶ K₃) (g₂ : K₂ ⟶ K₃)

/- The exact square in the derived category given by a short exact sequence of complexes whose
middle term is a biproduct. -/
def squareOfShortExact (hz : biprod.lift f₁ (-f₂) ≫ biprod.desc g₁ g₂ = 0)
    (h : (ShortComplex.mk _ _ hz).ShortExact) :
    Square (DerivedCategory.Q.obj K₀) (DerivedCategory.Q.obj K₁) (DerivedCategory.Q.obj K₂)
        (DerivedCategory.Q.obj K₃) where
  a₁ := DerivedCategory.Q.map f₁
  a₂ := DerivedCategory.Q.map f₂
  b₁ := DerivedCategory.Q.map g₁
  b₂ := DerivedCategory.Q.map g₂
  δ := DerivedCategory.triangleOfSESδ h
  distinguished := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (DerivedCategory.Q (C := A))
    refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished h) _
      (Triangle.isoMk _ _ (Iso.refl _) (DerivedCategory.Q.mapBiprod K₁ K₂).symm (Iso.refl _)
          ?_ ?_ ?_)
    · change biprod.lift (DerivedCategory.Q.map f₁) (-DerivedCategory.Q.map f₂)
        ≫ (DerivedCategory.Q.mapBiprod K₁ K₂).inv =
        𝟙 _ ≫ DerivedCategory.Q.map (biprod.lift f₁ (-f₂))
      rw [Category.id_comp, ← Functor.map_neg, biprod.lift_mapBiprod]
    · change biprod.desc (DerivedCategory.Q.map g₁) (DerivedCategory.Q.map g₂) ≫ 𝟙 _ =
        (DerivedCategory.Q.mapBiprod K₁ K₂).inv ≫ DerivedCategory.Q.map (biprod.desc g₁ g₂)
      rw [Category.comp_id, Iso.eq_inv_comp, biprod.mapBiprod_hom_desc]
    · change DerivedCategory.triangleOfSESδ h ≫ (shiftFunctor _ (1 : ℤ)).map (𝟙 _) = 𝟙 _
        ≫ DerivedCategory.triangleOfSESδ h
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
