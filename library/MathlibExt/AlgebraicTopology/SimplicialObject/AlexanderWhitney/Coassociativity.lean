/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.ChainMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Coherence
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Alexander–Whitney associativity on alternating-face complexes

Let C be preadditive and monoidal with finite coproducts. Suppose both tensor variables are
additive and preserve finite coproducts. Preadditivity supplies the zero morphisms used by the
alternating-face functor A, whose term at X in degree n is X_n with boundary ∑_i(-1)^i d_i.
The Alexander–Whitney map
AW_{X,Y}:A(X⊗Y)→A(X)⊗A(Y) splits degree n over p+q=n by the front-p and back-q face maps.

For simplicial X,Y,Z, applying AW twice along the two parenthesizations gives equal maps after
the simplicial and chain tensor associators. This is an equality of the specified chain maps,
with arbitrary object and morphism universes.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace AlgebraicTopology.AlexanderWhitney

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [HasFiniteCoproducts C]
  [(curriedTensor C).Additive]
  [∀ T : C, ((curriedTensor C).obj T).Additive]
  [∀ T : C, PreservesFiniteCoproducts ((curriedTensor C).obj T)]
  [∀ T : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj T)]

noncomputable local instance : MonoidalCategory (ChainComplex C ℕ) :=
  HomologicalComplex.monoidalCategory C (ComplexShape.down ℕ)

local notation "𝓐" => Functor.obj (AlgebraicTopology.alternatingFaceMapComplex C)

omit [HasZeroObject C] [HasFiniteCoproducts C]
  [∀ T : C, PreservesFiniteCoproducts ((curriedTensor C).obj T)]
  [∀ T : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj T)] in
private lemma monoidalPreadditive : MonoidalPreadditive C where
  whiskerLeft_zero {X} := ((curriedTensor C).obj X).map_zero _ _
  zero_whiskerRight {X} := congr_app ((curriedTensor C).map_zero _ _) X
  whiskerLeft_add {X} _ _ _ _ := ((curriedTensor C).obj X).map_add
  add_whiskerRight {X} _ _ _ _ := congr_app (curriedTensor C).map_add X

/-- For simplicial objects X,Y,Z and degrees with q+r=s and p+s=n, the map from degree n of
A((X⊗Y)⊗Z) to degree n of A(X)⊗(A(Y)⊗A(Z)) that applies the associator, then the front p-face of X,
the middle q-face of Y and the back r-face of Z, and then the inclusion of the (p,q,r) summand.
As in the module overview, C is preadditive and monoidal with finite coproducts, and tensoring is
additive in both variables. -/
private noncomputable def tripleTerm (X Y Z : SimplicialObject C) {p q r s n : ℕ}
    (hqr : q + r = s) (hps : p + s = n) :
    (𝓐 ((X ⊗ Y) ⊗ Z)).X n ⟶
      (HomologicalComplex.tensorObj (𝓐 X) (HomologicalComplex.tensorObj (𝓐 Y) (𝓐 Z))).X n :=
  (α_ X Y Z).hom.app (Opposite.op (SimplexCategory.mk n)) ≫
    (frontFace X hps ⊗ₘ ((backFace Y hps ≫ frontFace Y hqr) ⊗ₘ (backFace Z hps ≫ backFace Z hqr))) ≫
    (𝟙 ((𝓐 X).X p) ⊗ₘ HomologicalComplex.ιTensorObj (𝓐 Y) (𝓐 Z) q r s hqr) ≫
    HomologicalComplex.ιTensorObj (𝓐 X) (HomologicalComplex.tensorObj (𝓐 Y) (𝓐 Z)) p s n hps

omit [HasZeroObject C] in
private lemma triple_inclusion_assoc
    (KX KY KZ : ChainComplex C ℕ) (p q r m s n : ℕ)
    (hpq : p + q = m) (hmr : m + r = n)
    (hqr : q + r = s) (hps : p + s = n) :
    ((HomologicalComplex.ιTensorObj KX KY p q m hpq ⊗ₘ 𝟙 (KZ.X r)) ≫
        HomologicalComplex.ιTensorObj
          (HomologicalComplex.tensorObj KX KY) KZ m r n hmr ≫
        (HomologicalComplex.associator KX KY KZ).hom.f n) =
      ((α_ (KX.X p) (KY.X q) (KZ.X r)).hom ≫
        (𝟙 (KX.X p) ⊗ₘ
          HomologicalComplex.ιTensorObj KY KZ q r s hqr) ≫
        HomologicalComplex.ιTensorObj KX
          (HomologicalComplex.tensorObj KY KZ) p s n hps) := by
  have h : p + q + r = n := by omega
  have h' := HomologicalComplex.ι_mapBifunctorAssociatorX_hom
    (MonoidalCategory.curriedAssociatorNatIso C)
    KX KY KZ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) p q r n h
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq
      (curriedTensor C) (curriedTensor C) KX KY KZ
      (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      p q r m n hpq hmr,
    HomologicalComplex.mapBifunctor₂₃.ι_eq
      (curriedTensor C) (curriedTensor C) KX KY KZ
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      p q r s n hqr hps] at h'
  simpa only [HomologicalComplex.ιTensorObj, HomologicalComplex.tensorObj,
    HomologicalComplex.associator,
    HomologicalComplex.mapBifunctorAssociator,
    MonoidalCategory.curriedTensor_map_app,
    MonoidalCategory.curriedTensor_obj_map,
    MonoidalCategory.curriedAssociatorNatIso_hom_app_app_app,
    HomologicalComplex.Hom.isoOfComponents_hom_f,
    tensorHom_id, id_tensorHom, Category.assoc] using h'

omit [HasZeroObject C] in
private lemma left_term (X Y Z : SimplicialObject C) {p q r k s n : ℕ}
    (hpq : p + q = k) (h : k + r = n) (hqr : q + r = s) (hps : p + s = n) :
    (frontFace (X ⊗ Y) h ⊗ₘ backFace Z h) ≫
        (((frontFace X hpq ⊗ₘ backFace Y hpq) ≫
          HomologicalComplex.ιTensorObj (𝓐 X) (𝓐 Y) p q k hpq) ⊗ₘ 𝟙 ((𝓐 Z).X r)) ≫
        HomologicalComplex.ιTensorObj (HomologicalComplex.tensorObj (𝓐 X) (𝓐 Y)) (𝓐 Z) k r n h ≫
        (HomologicalComplex.associator (𝓐 X) (𝓐 Y) (𝓐 Z)).hom.f n =
      tripleTerm X Y Z hqr hps := by
  rw [← Category.id_comp (𝟙 ((𝓐 Z).X r)), ← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    triple_inclusion_assoc _ _ _ _ _ _ _ _ _ hpq h hqr hps]
  subst k s
  change ((frontFace X _ ⊗ₘ frontFace Y _) ⊗ₘ _) ≫ (_ ⊗ₘ 𝟙 (Z _⦋r⦌)) ≫ _ = _
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    frontFace_assoc X _ _ _ _ h, middleFace_assoc Y _ _ _ _ h, Category.comp_id,
    ← backFace_assoc Z _ _ _ _ h]
  exact MonoidalCategory.associator_naturality_assoc _ _ _ _

omit [HasZeroObject C] in
private lemma left_expand (X Y Z : SimplicialObject C) (k r n : ℕ) (h : k + r = n) :
    (frontFace (X ⊗ Y) h ⊗ₘ backFace Z h) ≫
        HomologicalComplex.ιTensorObj (𝓐 (X ⊗ Y)) (𝓐 Z) k r n h ≫
        (HomologicalComplex.tensorHom (alternatingMap X Y) (𝟙 _)).f n ≫
        (HomologicalComplex.associator (𝓐 X) (𝓐 Y) (𝓐 Z)).hom.f n =
      ∑ p : Fin (k + 1), tripleTerm X Y Z (p := p) (q := k - p) (r := r) rfl (by omega) := by
  have := monoidalPreadditive (C := C)
  rw [HomologicalComplex.ι_mapBifunctorMap_assoc]
  rw [← Category.assoc (((curriedTensor C).map _).app _), HomologicalComplex.id_f]
  change _ ≫ (((alternatingMap X Y).f k ▷ _) ≫ (_ ◁ 𝟙 _)) ≫ _ ≫ _ = _
  rw [← MonoidalCategory.tensorHom_def, alternatingMap_f, alternatingComponent, sum_tensor]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun p _ => left_term X Y Z _ _ _ _

omit [HasZeroObject C]
  [∀ T : C, PreservesFiniteCoproducts ((curriedTensor C).obj T)]
  [∀ T : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj T)] in
private lemma right_expand (X Y Z : SimplicialObject C) (p s n : ℕ) (h : p + s = n) :
    (α_ X Y Z).hom.app (Opposite.op (SimplexCategory.mk n)) ≫
        (frontFace X h ⊗ₘ backFace (Y ⊗ Z) h) ≫
        HomologicalComplex.ιTensorObj (𝓐 X) (𝓐 (Y ⊗ Z)) p s n h ≫
        (HomologicalComplex.tensorHom (𝟙 _) (alternatingMap Y Z)).f n =
      ∑ q : Fin (s + 1), tripleTerm X Y Z (q := q) (r := s - q) (by omega) h := by
  have := monoidalPreadditive (C := C)
  rw [HomologicalComplex.ι_mapBifunctorMap]
  rw [← Category.assoc (((curriedTensor C).map _).app _), HomologicalComplex.id_f]
  change _ ≫ _ ≫ (𝟙 _ ▷ _ ≫ _ ◁ (alternatingMap Y Z).f s) ≫ _ = _
  rw [← MonoidalCategory.tensorHom_def, alternatingMap_f, alternatingComponent, tensor_sum]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ ≫ (_ ⊗ₘ (backFace Y h ⊗ₘ backFace Z h)) ≫ _ = _ ≫ (_ ⊗ₘ _) ≫ (𝟙 _ ⊗ₘ _) ≫ _
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc]

omit [HasZeroObject C] in
/-- Let C be a preadditive monoidal category with independent object and morphism universes and
finite coproducts. Assume tensoring in each variable is additive and preserves finite
coproducts. Write A for the alternating-face functor from simplicial objects to nonnegative
chain complexes. Write AW_{U,V} for the Alexander–Whitney chain map
AlgebraicTopology.AlexanderWhitney.alternatingMap U V.
For simplicial objects X,Y,Z, the equality is
AW_{X⊗Y,Z}≫(AW_{X,Y}⊗id_{A(Z)})≫α_{A(X),A(Y),A(Z)}=A(α_{X,Y,Z})≫AW_{X,Y⊗Z}≫(id_{A(X)}⊗AW_{Y,Z}).
Both sides map A((X⊗Y)⊗Z) to A(X)⊗(A(Y)⊗A(Z)) using the canonical associators. -/
theorem alternatingMap_assoc (X Y Z : SimplicialObject C) :
    alternatingMap (X ⊗ Y) Z ≫
        HomologicalComplex.tensorHom (alternatingMap X Y) (𝟙 _) ≫
        (HomologicalComplex.associator
          ((AlgebraicTopology.alternatingFaceMapComplex C).obj X)
          ((AlgebraicTopology.alternatingFaceMapComplex C).obj Y)
          ((AlgebraicTopology.alternatingFaceMapComplex C).obj Z)).hom =
      (AlgebraicTopology.alternatingFaceMapComplex C).map (α_ X Y Z).hom ≫
        alternatingMap X (Y ⊗ Z) ≫
        HomologicalComplex.tensorHom (𝟙 _) (alternatingMap Y Z) := by
  ext n
  simp only [HomologicalComplex.comp_f, alternatingMap_f]
  rw [alternatingComponent, alternatingComponent]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, left_expand,
    AlgebraicTopology.alternatingFaceMapComplex_map_f, right_expand]
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Finset.sum_bij (fun a _ => ⟨⟨a.2, by omega⟩, ⟨a.1 - a.2, by simp; omega⟩⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨⟨k, hk⟩, ⟨p, hp⟩⟩ - ⟨⟨k', hk'⟩, ⟨p', hp'⟩⟩ - h
    simp only [Sigma.mk.injEq, Fin.mk.injEq] at h hp hp'
    obtain ⟨rfl, h⟩ := h
    have := congrArg Fin.val (eq_of_heq h)
    obtain rfl : k = k' := by simp at this; omega
    rfl
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ -
    exact ⟨⟨⟨p + q, by simp at hq; omega⟩, ⟨p, by simp⟩⟩, Finset.mem_univ _, by simp⟩
  · rintro ⟨⟨k, hk⟩, ⟨p, hp⟩⟩ -
    simp only at hp ⊢
    congr 1 <;> omega

end AlgebraicTopology.AlexanderWhitney
