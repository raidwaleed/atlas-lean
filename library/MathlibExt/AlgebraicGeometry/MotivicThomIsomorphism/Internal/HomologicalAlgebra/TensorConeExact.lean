/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TensorCone
public import MathlibExt.Algebra.Homology.CellularFlat

/-!
# Total complexes of a bifunctor and quasi-isomorphisms

The total complex of a biadditive functor sends degreewise split sequences to short exact ones,
commutes with mapping cones up to quasi-isomorphism, and preserves quasi-isomorphisms in one
variable when the other one keeps acyclic complexes acyclic.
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

/- The image of a sequence of complexes under the total complex functor. -/
abbrev totSeq (S : ShortComplex (CochainComplex C₁ ℤ)) (Y : CochainComplex C₂ ℤ) :
    ShortComplex (CochainComplex D ℤ) :=
  ShortComplex.mk (totMap F S.f (𝟙 Y)) (totMap F S.g (𝟙 Y)) (by
    rw [totMap_comp, S.zero, totMap_zero])

/- Degreewise split sequences stay short exact. -/
theorem totSeq_shortExact (S : ShortComplex (CochainComplex C₁ ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C₁ (ComplexShape.up ℤ) n)).Splitting)
    (Y : CochainComplex C₂ ℤ) : (totSeq F S Y).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let ρ (i : ℤ) : S.X₂.X i ⟶ S.X₁.X i := (σ i).r
  let τ (i : ℤ) : S.X₃.X i ⟶ S.X₂.X i := (σ i).s
  have f_r (i : ℤ) : S.f.f i ≫ ρ i = 𝟙 _ := (σ i).f_r
  have s_g (i : ℤ) : τ i ≫ S.g.f i = 𝟙 _ := (σ i).s_g
  have hid (i : ℤ) : ρ i ≫ S.f.f i + S.g.f i ≫ τ i = 𝟙 _ := (σ i).id
  let r : (tot F S.X₂ Y).X n ⟶ (tot F S.X₁ Y).X n := mapBifunctorDesc (fun i j h =>
    (F.map (ρ i)).app (Y.X j) ≫ ιMapBifunctor S.X₁ Y F (ComplexShape.up ℤ) i j n h)
  let s : (tot F S.X₃ Y).X n ⟶ (tot F S.X₂ Y).X n := mapBifunctorDesc (fun i j h =>
    (F.map (τ i)).app (Y.X j) ≫ ιMapBifunctor S.X₂ Y F (ComplexShape.up ℤ) i j n h)
  have hr (i j : ℤ) (h : i + j = n) : ιMapBifunctor S.X₂ Y F (ComplexShape.up ℤ) i j n h ≫ r =
      (F.map (ρ i)).app (Y.X j) ≫ ιMapBifunctor S.X₁ Y F (ComplexShape.up ℤ) i j n h :=
    ι_mapBifunctorDesc _ _ _ _
  have hs (i j : ℤ) (h : i + j = n) : ιMapBifunctor S.X₃ Y F (ComplexShape.up ℤ) i j n h ≫ s =
      (F.map (τ i)).app (Y.X j) ≫ ιMapBifunctor S.X₂ Y F (ComplexShape.up ℤ) i j n h :=
    ι_mapBifunctorDesc _ _ _ _
  have hm {X X' : CochainComplex C₁ ℤ} (g : X ⟶ X') (i j : ℤ) (h : i + j = n) :
      ιMapBifunctor X Y F (ComplexShape.up ℤ) i j n h ≫ (totMap F g (𝟙 Y)).f n =
        (F.map (g.f i)).app (Y.X j) ≫ ιMapBifunctor X' Y F (ComplexShape.up ℤ) i j n h := by
    rw [ι_mapBifunctorMap]
    simp
  refine ShortComplex.Splitting.shortExact (s := {
    r := r
    s := s
    f_r := ?_
    s_g := ?_
    id := ?_ })
  · apply mapBifunctor.hom_ext
    intro i j h
    change _ ≫ (totMap F S.f (𝟙 Y)).f n ≫ r = _ ≫ 𝟙 _
    rw [← Category.assoc, hm S.f i j h, Category.assoc, hr i j h, ← Category.assoc,
      ← NatTrans.comp_app, ← F.map_comp, f_r]
    simp
  · apply mapBifunctor.hom_ext
    intro i j h
    change _ ≫ s ≫ (totMap F S.g (𝟙 Y)).f n = _ ≫ 𝟙 _
    rw [← Category.assoc, hs i j h, Category.assoc, hm S.g i j h, ← Category.assoc,
      ← NatTrans.comp_app, ← F.map_comp, s_g]
    simp
  · apply mapBifunctor.hom_ext
    intro i j h
    change _ ≫ (r ≫ (totMap F S.f (𝟙 Y)).f n + (totMap F S.g (𝟙 Y)).f n ≫ s) = _ ≫ 𝟙 _
    rw [Preadditive.comp_add, ← Category.assoc, hr i j h, Category.assoc, hm S.f i j h,
      ← Category.assoc _ _ s, hm S.g i j h, Category.assoc, hs i j h, ← Category.assoc,
      ← Category.assoc, ← Preadditive.add_comp, ← NatTrans.comp_app, ← NatTrans.comp_app,
      ← F.map_comp, ← F.map_comp, ← NatTrans.app_add, ← F.map_add, hid]
    simp

section Cone
variable {C : Type*} [Category* C] [Abelian C] {A B : CochainComplex C ℤ} (f : A ⟶ B)

/- The degreewise split sequence of a mapping cone. -/
abbrev coneSeq : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (mappingCone.inr f) (bd f) (mappingCone.inr_triangleδ f)

/- Its splittings. -/
def coneSplitting (n : ℤ) :
    ((coneSeq f).map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting := by
  have hb : (mappingCone.inl f).v (n + 1) n (by omega) ≫ (bd f).f n =
      -(A.shiftFunctorObjXIso 1 n (n + 1) rfl).inv :=
    mappingCone.inl_v_triangle_mor₃_f f (n + 1) n (by omega)
  have hb' : (mappingCone.inr f).f n ≫ (bd f).f n = 0 := mappingCone.inr_f_triangle_mor₃_f f n
  let ρ : (mappingCone f).X n ⟶ B.X n := (mappingCone.snd f).v n n (add_zero n)
  let τ : (A⟦(1 : ℤ)⟧).X n ⟶ (mappingCone f).X n :=
    -((A.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ (mappingCone.inl f).v (n + 1) n (by omega))
  have h₁ : (mappingCone.inr f).f n ≫ ρ = 𝟙 _ := mappingCone.inr_f_snd_v f n
  have h₂ : τ ≫ (bd f).f n = 𝟙 _ := by
    rw [Preadditive.neg_comp, Category.assoc, hb, Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
  have h₃ : ρ ≫ (mappingCone.inr f).f n + (bd f).f n ≫ τ = 𝟙 _ := by
    apply mappingCone.ext_from f (n + 1) n rfl
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc _ ((bd f).f n), hb]
      simp [ρ, τ]
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc _ ((bd f).f n), hb', h₁]
      simp
  exact { r := ρ, s := τ, f_r := h₁, s_g := h₂, id := h₃ }

end Cone

variable {A B : CochainComplex C₁ ℤ} (f : A ⟶ B) (Y : CochainComplex C₂ ℤ)

/- The comparison of the cone of the total complexes with the total complex of the cone. -/
def coneComparison : mappingCone (totMap F f (𝟙 Y)) ⟶ tot F (mappingCone f) Y :=
  coneMap (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])

instance coneComparison_isIso : IsIso (coneComparison F f Y) := by
  have h₁ : (coneSeq (totMap F f (𝟙 Y))).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (fun n => (coneSplitting (totMap F f (𝟙 Y)) n).shortExact)
  have h₂ := totSeq_shortExact F (coneSeq f) (coneSplitting f) Y
  have h : coneComparison F f Y ≫ totMap F (bd f) (𝟙 Y) ≫ (shiftIso F Y A).hom =
      bd (totMap F f (𝟙 Y)) := by
    refine (coneMap_bd (F := F) (f := f) (Y := Y) (𝟙 (tot F A Y)) (𝟙 (tot F B Y)) _).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  let φ : coneSeq (totMap F f (𝟙 Y)) ⟶ totSeq F (coneSeq f) Y := {
    τ₁ := 𝟙 _
    τ₂ := coneComparison F f Y
    τ₃ := (shiftIso F Y A).inv
    comm₁₂ := (Category.id_comp _).trans ((inr_coneMap _ _ _).trans (Category.id_comp _)).symm
    comm₂₃ := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans h) }
  have q₁ : IsIso φ.τ₁ := inferInstanceAs (IsIso (𝟙 _))
  have q₃ : IsIso φ.τ₃ := inferInstanceAs (IsIso (shiftIso F Y A).inv)
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ h₁ h₂

variable {F Y}

/- A complex that keeps acyclic complexes acyclic preserves quasi-isomorphisms. -/
theorem quasiIso_totMap_left (hY : ∀ H : CochainComplex C₁ ℤ, H.Acyclic → (tot F H Y).Acyclic)
    {X X' : CochainComplex C₁ ℤ} (h : X ⟶ X') [QuasiIso h] : QuasiIso (totMap F h (𝟙 Y)) := by
  have h₁ : (mappingCone h).Acyclic :=
    (MathlibExt.RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone h).1 inferInstance
  have h₂ := hY _ h₁
  rw [MathlibExt.RightDerivedKInjective.quasiIso_iff_acyclic_mappingCone]
  exact fun n => (exactAt_iff_of_quasiIsoAt (coneComparison F h Y) n).2 (h₂ n)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
