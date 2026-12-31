/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TailShift

/-!
# The total complex of a bifunctor at a mapping cone, second variable

The statements of `HomologicalAlgebra/TensorCone.lean` for a mapping cone in the second variable.
The signs of the homotopy and of the shift isomorphism cancel.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

private lemma totMap_zero₂ {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (g : X ⟶ X') :
    totMap F g (0 : Y ⟶ Y') = 0 := by
  ext n i j h
  simp

variable (X : CochainComplex C₁ ℤ) {A B : CochainComplex C₂ ℤ} (f : A ⟶ B)

/- The first inclusion of the mapping cone, tensored with `X`, as a cochain of degree `-1`. -/
def coneCochain₂ : Cochain (tot F X A) (tot F X (mappingCone f)) (-1) :=
  Cochain.ofHomotopy (mapBifunctorMapHomotopy₂ (𝟙 X)
    (homotopyCofiber.inrCompHomotopy f (fun j => ⟨j - 1, by simp⟩)) F (ComplexShape.up ℤ))

lemma δ_coneCochain₂ :
    δ (-1) 0 (coneCochain₂ F X f) =
      Cochain.ofHom (totMap F (𝟙 X) f ≫ totMap F (𝟙 X) (mappingCone.inr f)) := by
  rw [coneCochain₂, δ_ofHomotopy, totMap_comp, Category.comp_id]
  change _ - Cochain.ofHom (totMap F (𝟙 X) 0) = _
  rw [totMap_zero₂, Cochain.ofHom_zero, sub_zero]
  rfl

lemma ι_coneCochain₂ (i j p q : ℤ) (h : i + j = p) (hq : p + -1 = q) (j' : ℤ) (hj : j + -1 = j') :
    ιMapBifunctor X A F (ComplexShape.up ℤ) i j p h ≫ (coneCochain₂ F X f).v p q hq =
      i.negOnePow • (F.obj (X.X i)).map ((mappingCone.inl f).v j j' hj) ≫
        ιMapBifunctor X (mappingCone f) F (ComplexShape.up ℤ) i j' q (by
          change i + j' = q; omega) := by
  have hr : (ComplexShape.up ℤ).prev j = j' :=
    (ComplexShape.up ℤ).prev_eq' (by change j' + 1 = j; omega)
  have hrel : (ComplexShape.up ℤ).Rel j' j := by change j' + 1 = j; omega
  refine (mapBifunctorMapHomotopy.ιMapBifunctor_hom₂ _ _ F _ i j' j p q h hr).trans ?_
  rw [homotopyCofiber.inrCompHomotopy_hom f _ j j' hrel,
    ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (by change i + j' = q; omega)]
  simp only [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/- The shift of the second variable. -/
abbrev shiftIso₂ (Y : CochainComplex C₂ ℤ) : tot F X (Y⟦(1 : ℤ)⟧) ≅ (tot F X Y)⟦(1 : ℤ)⟧ :=
  mapBifunctorShift₂Iso X Y F 1

/- The tensored inclusion followed by the tensored boundary is the shift, with a sign. -/
lemma coneCochain₂_bd (p q : ℤ) (hq : p + -1 = q) :
    (coneCochain₂ F X f).v p q hq ≫ (totMap F (𝟙 X) (bd f)).f q ≫ (shiftIso₂ F X A).hom.f q =
      -((tot F X A).shiftFunctorObjXIso 1 q p (by omega)).inv := by
  apply mapBifunctor.hom_ext
  intro i j h
  have h : i + j = p := h
  have e := ι_mapBifunctorShift₂Iso_hom_f X A F 1 i (j + -1) q (by omega) j p (by omega) (by omega)
  have hb : (mappingCone.inl f).v j (j + -1) rfl ≫ (bd f).f (j + -1) =
      -(A.shiftFunctorObjXIso 1 (j + -1) j (by omega)).inv :=
    mappingCone.inl_v_triangle_mor₃_f f j (j + -1) rfl
  have hm : (F.obj (X.X i)).map ((mappingCone.inl f).v j (j + -1) rfl) ≫
      (F.obj (X.X i)).map ((bd f).f (j + -1)) ≫
        (F.obj (X.X i)).map (A.shiftFunctorObjXIso 1 (j + -1) j (by omega)).hom = -𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, hb, Preadditive.neg_comp,
      Iso.inv_hom_id, Functor.map_neg, CategoryTheory.Functor.map_id]
  rw [← Category.assoc, ι_coneCochain₂ F X f i j p q h hq (j + -1) rfl, Linear.units_smul_comp,
    Category.assoc, ι_mapBifunctorMap_assoc]
  simp only [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  erw [e]
  rw [Linear.comp_units_smul, Linear.comp_units_smul, smul_smul, mul_one, Int.units_mul_self,
    one_smul, ← Category.assoc, ← Category.assoc, Category.assoc ((F.obj (X.X i)).map _), hm,
    Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp]

variable {F X f} {A' B' : CochainComplex D ℤ} {f' : A' ⟶ B'} (φ : A' ⟶ tot F X A)
  (ψ : B' ⟶ tot F X B) (w : f' ≫ ψ = φ ≫ totMap F (𝟙 X) f)

/- The induced map on mapping cones. -/
def coneMap₂ : mappingCone f' ⟶ tot F X (mappingCone f) :=
  mappingCone.desc f' ((Cochain.ofHom φ).comp (coneCochain₂ F X f) (zero_add (-1)))
    (ψ ≫ totMap F (𝟙 X) (mappingCone.inr f)) (by
      rw [δ_ofHom_comp, δ_coneCochain₂, ← Cochain.ofHom_comp, ← Category.assoc, ← w,
          Category.assoc])

private lemma inr_coneMap₂ :
    mappingCone.inr f' ≫ coneMap₂ φ ψ w = ψ ≫ totMap F (𝟙 X) (mappingCone.inr f) :=
  mappingCone.inr_desc _ _ _ _

/- The induced map is compatible with the boundary maps. -/
theorem coneMap₂_bd :
    coneMap₂ φ ψ w ≫ totMap F (𝟙 X) (bd f) ≫ (shiftIso₂ F X A).hom = bd f' ≫ φ⟦(1 : ℤ)⟧' := by
  ext q
  apply mappingCone.ext_from f' (q + 1) q rfl
  · have e₁ : (mappingCone.inl f').v (q + 1) q (by omega) ≫ (coneMap₂ φ ψ w).f q =
        φ.f (q + 1) ≫ (coneCochain₂ F X f).v (q + 1) q (by omega) := by
      rw [coneMap₂, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    have e₂ : (mappingCone.inl f').v (q + 1) q (by omega) ≫ (bd f').f q =
        -(A'.shiftFunctorObjXIso 1 q (q + 1) rfl).inv :=
      mappingCone.inl_v_triangle_mor₃_f f' (q + 1) q (by omega)
    rw [comp_f, comp_f, comp_f, ← Category.assoc, e₁, Category.assoc,
      coneCochain₂_bd F X f (q + 1) q (by omega), ← Category.assoc, e₂]
    simp
  · have h : mappingCone.inr f ≫ bd f = 0 := by simp [bd]
    have h' : mappingCone.inr f' ≫ bd f' = 0 := by simp [bd]
    have e : mappingCone.inr f' ≫ coneMap₂ φ ψ w ≫ totMap F (𝟙 X) (bd f) ≫ (shiftIso₂ F X A).hom =
        mappingCone.inr f' ≫ bd f' ≫ φ⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc, inr_coneMap₂, Category.assoc, ← Category.assoc (totMap F _ _),
        totMap_comp, h, totMap_zero₂, zero_comp, comp_zero, ← Category.assoc, h', zero_comp]
    exact congrArg (fun a => a.f q) e

/- The induced map is compatible with the projection to a cokernel. -/
theorem coneMap₂_desc {Z : CochainComplex C₂ ℤ} {Z' : CochainComplex D ℤ} (g : B ⟶ Z) (g' : B' ⟶ Z')
    (hg : f ≫ g = 0) (hg' : f' ≫ g' = 0) (χ : Z' ⟶ tot F X Z)
    (w' : g' ≫ χ = ψ ≫ totMap F (𝟙 X) g) :
    coneMap₂ φ ψ w ≫ totMap F (𝟙 X) (mappingCone.desc f 0 g (by simp [hg])) =
      mappingCone.desc f' 0 g' (by simp [hg']) ≫ χ := by
  ext q
  apply mappingCone.ext_from f' (q + 1) q rfl
  · have e₁ : (mappingCone.inl f').v (q + 1) q (by omega) ≫ (coneMap₂ φ ψ w).f q =
        φ.f (q + 1) ≫ (coneCochain₂ F X f).v (q + 1) q (by omega) := by
      rw [coneMap₂, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    have e₂ : (coneCochain₂ F X f).v (q + 1) q (by omega) ≫
        (totMap F (𝟙 X) (mappingCone.desc f 0 g (by simp [hg]))).f q = 0 := by
      apply mapBifunctor.hom_ext
      intro i j h
      have h : i + j = q + 1 := h
      rw [← Category.assoc, ι_coneCochain₂ F X f i j (q + 1) q h (by omega) (j + -1) rfl,
        Linear.units_smul_comp, Category.assoc, ι_mapBifunctorMap]
      simp only [id_f, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      rw [← Category.assoc, ← Functor.map_comp, mappingCone.inl_v_desc_f]
      simp
    rw [comp_f, comp_f, ← Category.assoc, e₁, Category.assoc, e₂, comp_zero, ← Category.assoc,
      mappingCone.inl_v_desc_f]
    simp
  · have e : mappingCone.inr f' ≫ coneMap₂ φ ψ w ≫
        totMap F (𝟙 X) (mappingCone.desc f 0 g (by simp [hg])) =
        mappingCone.inr f' ≫ mappingCone.desc f' 0 g' (by simp [hg']) ≫ χ := by
      rw [← Category.assoc, inr_coneMap₂, Category.assoc, totMap_comp, mappingCone.inr_desc,
        Category.comp_id, ← Category.assoc, mappingCone.inr_desc, w']
    exact congrArg (fun a => a.f q) e

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
