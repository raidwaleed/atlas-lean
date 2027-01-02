/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.LevelwiseSections
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local surjectivity of the reduced free sequence of a covering square

If every simplex of the target lies locally in one of two pointed subspaces, the last map of the
presheaf sequence of reduced free modules is locally surjective.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.SpectraSource
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels EffectiveMotivicComplexModels

variable {k : Type} [Field k] {X₁ X₂ X₃ : PointedSpaces (k := k)}

/- Every simplex of the target lies locally in one of the two subspaces. -/
def LocallyCovered (b₁ : X₁ ⟶ X₃) (b₂ : X₂ ⟶ X₃) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (U : SmoothScheme k) (z : (X₃.right.obj (op U)).obj n),
    ∃ S ∈ nisnevichTopology (k := k) U, ∀ ⦃V : SmoothScheme k⦄ (f : V ⟶ U), S f →
      (∃ x, (b₁.right.app (op V)).app n x = (X₃.right.map f.op).app n z) ∨
        ∃ y, (b₂.right.app (op V)).app n y = (X₃.right.map f.op).app n z

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (F : ReducedFreeNisSystem k) (n : SimplexCategoryᵒᵖ)

/- The last map of the presheaf sequence is locally surjective. -/
theorem desc_locallySurjective {b₁ : X₁ ⟶ X₃} {b₂ : X₂ ⟶ X₃} (hc : LocallyCovered b₁ b₂) :
    Presheaf.IsLocallySurjective (nisnevichTopology (k := k))
      (biprod.desc ((F.functor.map b₁).app n) ((F.functor.map b₂).app n)) where
  imageSieve_mem {U} s := by
    let q := biprod.desc ((F.functor.map b₁).app n) ((F.functor.map b₂).app n)
    let φ (V : SmoothScheme k) := F.valueIso X₃ n (op V) PUnit.unit
    suffices key : ∀ v, Presheaf.imageSieve q ((φ U).inv v) ∈ nisnevichTopology (k := k) U by
      have := key ((φ U).hom s)
      rwa [show (φ U).inv ((φ U).hom s) = s from (φ U).hom_inv_id_apply s] at this
    intro v
    induction v using ReducedFreeModule.induction_on with
    | zero =>
      refine GrothendieckTopology.superset_covering _ ?_ (GrothendieckTopology.top_mem _ U)
      intro V f _
      exact ⟨0, by rw [map_zero, map_zero, map_zero]⟩
    | add v v' h h' =>
      refine GrothendieckTopology.superset_covering _ ?_
        (GrothendieckTopology.intersection_covering _ h h')
      rintro V f ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
      exact ⟨t + t', by rw [map_add, map_add, map_add, ht, ht']⟩
    | smul_mk r x =>
      obtain ⟨S, hS, h⟩ := hc n U x
      refine GrothendieckTopology.superset_covering _ ?_ hS
      intro V f hf
      have hr : ((F.functor.obj X₃).obj n).map f.op ((φ U).inv (ReducedFreeModule.mk ℤ x)) =
          (φ V).inv (ReducedFreeModule.mk ℤ ((X₃.right.map f.op).app n x)) := by
        have e := F.restriction_eq X₃ n (op U) (op V) f.op PUnit.unit PUnit.unit rfl x
        exact ((φ V).hom_inv_id_apply _).symm.trans (congrArg (φ V).inv e)
      have image {Y : PointedSpaces (k := k)} (b : Y ⟶ X₃) (y : (Y.right.obj (op V)).obj n) :
          ((F.functor.map b).app n).app (op V)
            ((F.valueIso Y n (op V) PUnit.unit).inv (ReducedFreeModule.mk ℤ y)) =
          (φ V).inv (ReducedFreeModule.mk ℤ ((b.right.app (op V)).app n y)) :=
        ((φ V).hom_inv_id_apply _).symm.trans
          (congrArg (φ V).inv (F.map_eq Y X₃ b n (op V) PUnit.unit y))
      have hl (t) : q.app (op V) ((biprod.inl : (F.functor.obj X₁).obj n ⟶ _).app (op V) t) =
          ((F.functor.map b₁).app n).app (op V) t :=
        ConcreteCategory.congr_hom
          (congrArg (fun a => NatTrans.app a (op V))
          (biprod.inl_desc ((F.functor.map b₁).app n) ((F.functor.map b₂).app n))) t
      have hr' (t) : q.app (op V) ((biprod.inr : (F.functor.obj X₂).obj n ⟶ _).app (op V) t) =
          ((F.functor.map b₂).app n).app (op V) t :=
        ConcreteCategory.congr_hom
          (congrArg (fun a => NatTrans.app a (op V))
          (biprod.inr_desc ((F.functor.map b₁).app n) ((F.functor.map b₂).app n))) t
      rcases h f hf with ⟨y, hy⟩ | ⟨y, hy⟩
      · refine ⟨r • (biprod.inl : (F.functor.obj X₁).obj n ⟶ _).app (op V)
          ((F.valueIso X₁ n (op V) PUnit.unit).inv (ReducedFreeModule.mk ℤ y)), ?_⟩
        rw [map_zsmul, map_zsmul, map_zsmul, hr, hl, image, hy]
      · refine ⟨r • (biprod.inr : (F.functor.obj X₂).obj n ⟶ _).app (op V)
          ((F.valueIso X₂ n (op V) PUnit.unit).inv (ReducedFreeModule.mk ℤ y)), ?_⟩
        rw [map_zsmul, map_zsmul, map_zsmul, hr, hr', image, hy]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
