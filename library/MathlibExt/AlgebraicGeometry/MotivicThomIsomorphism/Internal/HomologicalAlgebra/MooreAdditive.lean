/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Additive functors and normalized Moore complexes

An additive functor between abelian categories commutes with the normalized Moore complex. For an
endofunctor with a natural map to the identity, the isomorphism is compatible with the
projections, and so is the extension of complexes by zero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex

section Moore
variable {C : Type*} [Category* C] [Abelian C] (X : SimplicialObject C)

/- The inclusion of the normalized Moore complex. -/
def incl : (normalizedMooreComplex C).obj X ⟶ (alternatingFaceMapComplex C).obj X :=
  inclusionOfMooreComplexMap X

/- The retraction to the normalized Moore complex. -/
def retr : (alternatingFaceMapComplex C).obj X ⟶ (normalizedMooreComplex C).obj X :=
  DoldKan.PInftyToNormalizedMooreComplex X

/- The projector to normalized chains. -/
def pinf : (alternatingFaceMapComplex C).obj X ⟶ (alternatingFaceMapComplex C).obj X :=
  DoldKan.PInfty

lemma incl_retr : incl X ≫ retr X = 𝟙 _ := (DoldKan.splitMonoInclusionOfMooreComplexMap X).id

lemma retr_incl : retr X ≫ incl X = pinf X :=
  DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X

lemma pinf_retr : pinf X ≫ retr X = retr X :=
  DoldKan.PInfty_comp_PInftyToNormalizedMooreComplex X

lemma incl_natural {X Y : SimplicialObject C} (f : X ⟶ Y) :
    (normalizedMooreComplex C).map f ≫ incl Y = incl X ≫ (alternatingFaceMapComplex C).map f :=
  (inclusionOfMooreComplex C).naturality f

end Moore

section Additive
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (G : C ⥤ D) [G.Additive] (X : SimplicialObject C)

/- The alternating face complex commutes with an additive functor. -/
abbrev faceIso : (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj
    ((alternatingFaceMapComplex C).obj X) ≅
      (alternatingFaceMapComplex D).obj (((SimplicialObject.whiskering C D).obj G).obj X) :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso G).app X

lemma faceIso_pinf : (faceIso G X).inv ≫
    (G.mapHomologicalComplex (ComplexShape.down ℕ)).map (pinf X) ≫ (faceIso G X).hom =
      pinf (((SimplicialObject.whiskering C D).obj G).obj X) := by
  ext n
  refine Eq.trans ?_ (DoldKan.map_PInfty_f G X n).symm
  change 𝟙 _ ≫ G.map _ ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

/- **The normalized Moore complex commutes with an additive functor.** -/
def mooreAdditive : (normalizedMooreComplex D).obj
    (((SimplicialObject.whiskering C D).obj G).obj X) ≅
      (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj ((normalizedMooreComplex C).obj X) where
  hom := incl _ ≫ (faceIso G X).inv ≫ (G.mapHomologicalComplex _).map (retr X)
  inv := (G.mapHomologicalComplex _).map (incl X) ≫ (faceIso G X).hom ≫ retr _
  hom_inv_id := by
    have e : (G.mapHomologicalComplex (ComplexShape.down ℕ)).map (retr X) ≫
          (G.mapHomologicalComplex _).map (incl X) = (G.mapHomologicalComplex _).map (pinf X) := by
      rw [← Functor.map_comp, retr_incl]
    have e' := faceIso_pinf G X
    simp only [Category.assoc]
    rw [reassoc_of% e, reassoc_of% e', pinf_retr, incl_retr]
  inv_hom_id := by
    have e : retr (((SimplicialObject.whiskering C D).obj G).obj X) ≫ incl _ ≫ (faceIso G X).inv =
        (faceIso G X).inv ≫ (G.mapHomologicalComplex (ComplexShape.down ℕ)).map (pinf X) := by
      rw [← Category.assoc, retr_incl, ← faceIso_pinf G X]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc]
    rw [reassoc_of% e, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, pinf_retr,
      incl_retr, CategoryTheory.Functor.map_id]

end Additive

section Projection
variable {A : Type*} [Category* A] [Abelian A] {G : A ⥤ A} [G.Additive] (τ : G ⟶ 𝟭 A)

/- The projection of a complex, termwise, for any shape. -/
@[simps]
def projOf {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) :
    (G.mapHomologicalComplex c).obj K ⟶ K where
  f i := τ.app (K.X i)
  comm' i j _ := (τ.naturality (K.d i j)).symm

private lemma projOf_natural {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex A c} (f : K
    ⟶ L) :
    (G.mapHomologicalComplex c).map f ≫ projOf τ L = projOf τ K ≫ f := by
  ext i
  exact τ.naturality (f.f i)

/- The projection of a simplicial object, termwise. -/
@[simps]
def simpProj (X : SimplicialObject A) :
    ((SimplicialObject.whiskering A A).obj G).obj X ⟶ X where
  app n := τ.app (X.obj n)
  naturality _ _ f := τ.naturality (X.map f)

/- The isomorphism of Moore complexes is compatible with the projections. -/
private theorem mooreAdditive_proj (X : SimplicialObject A) :
    (mooreAdditive G X).hom ≫ projOf τ ((normalizedMooreComplex A).obj X) =
      (normalizedMooreComplex A).map (simpProj τ X) := by
  have h₁ : (faceIso G X).inv ≫ projOf τ ((alternatingFaceMapComplex A).obj X) =
      (alternatingFaceMapComplex A).map (simpProj τ X) := by
    ext n
    exact Category.id_comp _
  change (incl _ ≫ (faceIso G X).inv ≫ (G.mapHomologicalComplex _).map (retr X)) ≫ _ = _
  simp only [Category.assoc]
  rw [projOf_natural, reassoc_of% h₁, ← Category.assoc, ← incl_natural, Category.assoc, incl_retr,
    Category.comp_id]

/- Extension by zero is compatible with the projections. -/
private theorem extendIso_proj {ι ι' : Type} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (K : HomologicalComplex A c) :
    (G.mapHomologicalComplexExtendIso e).hom.app K ≫ projOf τ ((e.extendFunctor A).obj K) =
      (e.extendFunctor A).map (projOf τ K) := by
  ext i'
  by_cases h : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := h
    have h₁ := G.mapHomologicalComplexExtendIso_hom_app_f e K i i' hi
    have h₂ := τ.naturality (K.extendXIso e hi).hom
    have h₃ : (HomologicalComplex.extendMap (projOf τ K) e).f i' =
        (((G.mapHomologicalComplex c).obj K).extendXIso e hi).hom ≫ (projOf τ K).f i ≫
          (K.extendXIso e hi).inv := HomologicalComplex.extendMap_f _ _ hi
    apply (cancel_mono (K.extendXIso e hi).hom).1
    refine Eq.trans ?_ (congrArg (· ≫ (K.extendXIso e hi).hom) h₃).symm
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← h₁, Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg _ h₂.symm)
  · exact (HomologicalComplex.isZero_extend_X K e i' (fun i hi => h ⟨i, hi⟩)).eq_of_tgt _ _

/- The complex of a simplicial object, in nonpositive degrees. -/
abbrev simpComplex (X : SimplicialObject A) : CochainComplex A ℤ :=
  ((ComplexShape.embeddingUpIntLE 0).extendFunctor A).obj ((normalizedMooreComplex A).obj X)

/- The map of complexes of a map of simplicial objects. -/
abbrev simpComplexMap {X Y : SimplicialObject A} (f : X ⟶ Y) : simpComplex X ⟶ simpComplex Y :=
  ((ComplexShape.embeddingUpIntLE 0).extendFunctor A).map ((normalizedMooreComplex A).map f)

/- If a simplicial object is the image of another one, so is its complex, and the projections
correspond. -/
theorem exists_complexIso {X X' : SimplicialObject A}
    (s : ((SimplicialObject.whiskering A A).obj G).obj X ≅ X') (p : X' ⟶ X)
    (hp : s.hom ≫ p = simpProj τ X) :
    ∃ i : simpComplex X' ≅ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (simpComplex X),
      i.hom ≫ projOf τ (simpComplex X) = simpComplexMap p := by
  let e := ComplexShape.embeddingUpIntLE 0
  refine ⟨(e.extendFunctor A).mapIso ((normalizedMooreComplex A).mapIso s.symm ≪≫
    mooreAdditive G X) ≪≫ (G.mapHomologicalComplexExtendIso e).app _, ?_⟩
  have h₁ := extendIso_proj τ e ((normalizedMooreComplex A).obj X)
  have h₂ := mooreAdditive_proj τ X
  change ((e.extendFunctor A).map ((normalizedMooreComplex A).map s.inv ≫ (mooreAdditive G X).hom) ≫
    (G.mapHomologicalComplexExtendIso e).hom.app _) ≫ _ = _
  rw [Category.assoc]
  refine (congrArg _ h₁).trans ?_
  rw [← Functor.map_comp, Category.assoc, h₂, ← Functor.map_comp, ← hp, Iso.inv_hom_id_assoc]

end Projection

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Cylinder
