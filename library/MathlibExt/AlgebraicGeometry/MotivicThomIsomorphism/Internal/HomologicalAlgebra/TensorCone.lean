/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The total complex of a bifunctor at a mapping cone

For a biadditive functor `F` and a chain map `f : A ⟶ B`, chain maps from `A'` and `B'` to the
total complexes of `F` at `(A, Y)` and `(B, Y)` that commute with `f' : A' ⟶ B'` extend to the
mapping cones, compatibly with the boundary map of the cone.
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

/- The total complex of a bifunctor at two cochain complexes. -/
abbrev tot (X : CochainComplex C₁ ℤ) (Y : CochainComplex C₂ ℤ) : CochainComplex D ℤ :=
  HomologicalComplex.mapBifunctor X Y F (ComplexShape.up ℤ)

/- Its functoriality. -/
abbrev totMap {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (f : X ⟶ X') (g : Y ⟶ Y') :
    tot F X Y ⟶ tot F X' Y' :=
  mapBifunctorMap f g F (ComplexShape.up ℤ)

lemma totMap_comp {X X' X'' : CochainComplex C₁ ℤ} {Y Y' Y'' : CochainComplex C₂ ℤ} (f : X ⟶ X')
    (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    totMap F f g ≫ totMap F f' g' = totMap F (f ≫ f') (g ≫ g') := by
  ext n i j h
  simp

lemma totMap_zero {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (g : Y ⟶ Y') :
    totMap F (0 : X ⟶ X') g = 0 := by
  ext n i j h
  simp

variable {A B : CochainComplex C₁ ℤ} (f : A ⟶ B) (Y : CochainComplex C₂ ℤ)

/- The first inclusion of the mapping cone, tensored with `Y`, as a cochain of degree `-1`. -/
def coneCochain : Cochain (tot F A Y) (tot F (mappingCone f) Y) (-1) :=
  Cochain.ofHomotopy (mapBifunctorMapHomotopy₁
    (homotopyCofiber.inrCompHomotopy f (fun j => ⟨j - 1, by simp⟩)) (𝟙 Y) F (ComplexShape.up ℤ))

lemma δ_coneCochain :
    δ (-1) 0 (coneCochain F f Y) =
      Cochain.ofHom (totMap F f (𝟙 Y) ≫ totMap F (mappingCone.inr f) (𝟙 Y)) := by
  rw [coneCochain, δ_ofHomotopy, totMap_comp, Category.comp_id]
  change _ - Cochain.ofHom (totMap F 0 (𝟙 Y)) = _
  rw [totMap_zero, Cochain.ofHom_zero, sub_zero]
  rfl

lemma ι_coneCochain (i j p q : ℤ) (h : i + j = p) (hq : p + -1 = q) (i' : ℤ) (hi : i + -1 = i') :
    ιMapBifunctor A Y F (ComplexShape.up ℤ) i j p h ≫ (coneCochain F f Y).v p q hq =
      (F.map ((mappingCone.inl f).v i i' hi)).app (Y.X j) ≫
        ιMapBifunctor (mappingCone f) Y F (ComplexShape.up ℤ) i' j q (by
          change i' + j = q; omega) := by
  have hr : (ComplexShape.up ℤ).prev i = i' :=
    (ComplexShape.up ℤ).prev_eq' (by change i' + 1 = i; omega)
  have hrel : (ComplexShape.up ℤ).Rel i' i := by change i' + 1 = i; omega
  refine (mapBifunctorMapHomotopy.ιMapBifunctor_hom₁ _ _ F _ i' i j p q h hr).trans ?_
  rw [homotopyCofiber.inrCompHomotopy_hom f _ i i' hrel,
    ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ (by change i' + j = q; omega)]
  simp only [id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  exact one_smul _ _

/- The boundary map of a mapping cone. -/
abbrev bd : mappingCone f ⟶ A⟦(1 : ℤ)⟧ := (mappingCone.triangle f).mor₃

/- The shift of the first variable. -/
abbrev shiftIso (X : CochainComplex C₁ ℤ) : tot F (X⟦(1 : ℤ)⟧) Y ≅ (tot F X Y)⟦(1 : ℤ)⟧ :=
  mapBifunctorShift₁Iso X Y F 1

/- The tensored inclusion followed by the tensored boundary is the shift, with a sign. -/
lemma coneCochain_bd (p q : ℤ) (hq : p + -1 = q) :
    (coneCochain F f Y).v p q hq ≫ (totMap F (bd f) (𝟙 Y)).f q ≫ (shiftIso F Y A).hom.f q =
      -((tot F A Y).shiftFunctorObjXIso 1 q p (by omega)).inv := by
  apply mapBifunctor.hom_ext
  intro i j h
  have h : i + j = p := h
  rw [← Category.assoc, ι_coneCochain F f Y i j p q h hq (i + -1) rfl, Category.assoc,
    ι_mapBifunctorMap_assoc]
  have e := ι_mapBifunctorShift₁Iso_hom_f A Y F 1 (i + -1) j q (by omega) i p (by omega) (by omega)
  have hb : (mappingCone.inl f).v i (i + -1) rfl ≫ (bd f).f (i + -1) =
      -(A.shiftFunctorObjXIso 1 (i + -1) i (by omega)).inv :=
    mappingCone.inl_v_triangle_mor₃_f f i (i + -1) rfl
  rw [Preadditive.comp_neg]
  simp only [id_f, CategoryTheory.Functor.map_id, Category.id_comp]
  erw [e]
  rw [← Category.assoc, ← NatTrans.comp_app, ← F.map_comp, hb, ← Category.assoc,
    ← NatTrans.comp_app, ← F.map_comp, Preadditive.neg_comp, Iso.inv_hom_id, F.map_neg]
  simp

variable {F f Y} {A' B' : CochainComplex D ℤ} {f' : A' ⟶ B'} (φ : A' ⟶ tot F A Y)
  (ψ : B' ⟶ tot F B Y) (w : f' ≫ ψ = φ ≫ totMap F f (𝟙 Y))

/- The induced map on mapping cones. -/
def coneMap : mappingCone f' ⟶ tot F (mappingCone f) Y :=
  mappingCone.desc f' ((Cochain.ofHom φ).comp (coneCochain F f Y) (zero_add (-1)))
    (ψ ≫ totMap F (mappingCone.inr f) (𝟙 Y)) (by
      rw [δ_ofHom_comp, δ_coneCochain, ← Cochain.ofHom_comp, ← Category.assoc, ← w, Category.assoc])

lemma inr_coneMap : mappingCone.inr f' ≫ coneMap φ ψ w = ψ ≫ totMap F (mappingCone.inr f) (𝟙 Y) :=
  mappingCone.inr_desc _ _ _ _

/- The induced map is compatible with the boundary maps. -/
theorem coneMap_bd :
    coneMap φ ψ w ≫ totMap F (bd f) (𝟙 Y) ≫ (shiftIso F Y A).hom = bd f' ≫ φ⟦(1 : ℤ)⟧' := by
  ext q
  apply mappingCone.ext_from f' (q + 1) q rfl
  · have e₁ : (mappingCone.inl f').v (q + 1) q (by omega) ≫ (coneMap φ ψ w).f q =
        φ.f (q + 1) ≫ (coneCochain F f Y).v (q + 1) q (by omega) := by
      rw [coneMap, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    have e₂ : (mappingCone.inl f').v (q + 1) q (by omega) ≫ (bd f').f q =
        -(A'.shiftFunctorObjXIso 1 q (q + 1) rfl).inv :=
      mappingCone.inl_v_triangle_mor₃_f f' (q + 1) q (by omega)
    rw [comp_f, comp_f, comp_f, ← Category.assoc, e₁, Category.assoc,
      coneCochain_bd F f Y (q + 1) q (by omega), ← Category.assoc, e₂]
    simp
  · have h : mappingCone.inr f ≫ bd f = 0 := by simp [bd]
    have h' : mappingCone.inr f' ≫ bd f' = 0 := by simp [bd]
    have e : mappingCone.inr f' ≫ coneMap φ ψ w ≫ totMap F (bd f) (𝟙 Y) ≫ (shiftIso F Y A).hom =
        mappingCone.inr f' ≫ bd f' ≫ φ⟦(1 : ℤ)⟧' := by
      rw [← Category.assoc, inr_coneMap, Category.assoc, ← Category.assoc (totMap F _ _),
        totMap_comp, h, totMap_zero, zero_comp, comp_zero, ← Category.assoc, h', zero_comp]
    exact congrArg (fun a => a.f q) e

/- The induced map is compatible with the projection to a cokernel. -/
theorem coneMap_desc {Z : CochainComplex C₁ ℤ} {Z' : CochainComplex D ℤ} (g : B ⟶ Z) (g' : B' ⟶ Z')
    (hg : f ≫ g = 0) (hg' : f' ≫ g' = 0) (χ : Z' ⟶ tot F Z Y)
    (w' : g' ≫ χ = ψ ≫ totMap F g (𝟙 Y)) :
    coneMap φ ψ w ≫ totMap F (mappingCone.desc f 0 g (by simp [hg])) (𝟙 Y) =
      mappingCone.desc f' 0 g' (by simp [hg']) ≫ χ := by
  ext q
  apply mappingCone.ext_from f' (q + 1) q rfl
  · have e₁ : (mappingCone.inl f').v (q + 1) q (by omega) ≫ (coneMap φ ψ w).f q =
        φ.f (q + 1) ≫ (coneCochain F f Y).v (q + 1) q (by omega) := by
      rw [coneMap, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
    have e₂ : (coneCochain F f Y).v (q + 1) q (by omega) ≫
        (totMap F (mappingCone.desc f 0 g (by simp [hg])) (𝟙 Y)).f q = 0 := by
      apply mapBifunctor.hom_ext
      intro i j h
      have h : i + j = q + 1 := h
      rw [← Category.assoc, ι_coneCochain F f Y i j (q + 1) q h (by omega) (i + -1) rfl,
        Category.assoc, ι_mapBifunctorMap, ← Category.assoc, ← NatTrans.comp_app, ← F.map_comp,
        mappingCone.inl_v_desc_f]
      simp
    rw [comp_f, comp_f, ← Category.assoc, e₁, Category.assoc, e₂, comp_zero, ← Category.assoc,
      mappingCone.inl_v_desc_f]
    simp
  · have e : mappingCone.inr f' ≫ coneMap φ ψ w ≫
        totMap F (mappingCone.desc f 0 g (by simp [hg])) (𝟙 Y) =
        mappingCone.inr f' ≫ mappingCone.desc f' 0 g' (by simp [hg']) ≫ χ := by
      rw [← Category.assoc, inr_coneMap, Category.assoc, totMap_comp, mappingCone.inr_desc,
        Category.comp_id, ← Category.assoc, mappingCone.inr_desc, w']
    exact congrArg (fun a => a.f q) e

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
