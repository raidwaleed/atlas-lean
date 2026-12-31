/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TensorConeSecond
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Functors of two variables on derived categories, compared with total complexes

A tensor model of a biadditive functor `F` is a functor of two variables on derived categories
with a natural comparison map to the total complex of `F`, invertible at a resolution of each
argument. Maps in the derived category out of a pair of complexes at which the comparison is
invertible induce maps of total complexes. This is functorial and compatible with the shift of
either variable.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex DerivedCategory

section Second
variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/- The shift isomorphism of the second variable is natural in both variables. -/
private theorem shiftIso₂_natural {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ}
    (g : X ⟶ X') (h : Y ⟶ Y') : totMap F g (h⟦(1 : ℤ)⟧') ≫ (shiftIso₂ F X' Y').hom =
      (shiftIso₂ F X Y).hom ≫ (totMap F g h)⟦(1 : ℤ)⟧' := by
  ext n p q e
  have e : p + q = n := e
  simp [ι_mapBifunctorShift₂Iso_hom_f _ _ _ _ _ _ _ _ (q + 1) (n + 1) rfl rfl,
    ι_mapBifunctorShift₂Iso_hom_f_assoc _ _ _ _ _ _ _ _ (q + 1) (n + 1) rfl rfl]

private lemma quasiIso_flip {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (g : X ⟶ X')
    (h : Y ⟶ Y') [F.flip.Additive] [∀ Z, (F.flip.obj Z).Additive] :
    QuasiIso (totMap F.flip h g) ↔ QuasiIso (totMap F g h) := by
  have e := mapBifunctorFlipIso_hom_naturality g h F (ComplexShape.up ℤ)
  constructor
  · intro
    have : QuasiIso ((mapBifunctorFlipIso X Y F (ComplexShape.up ℤ)).hom ≫ totMap F g h) := by
      rw [← e]
      exact quasiIso_comp _ _
    exact quasiIso_of_comp_left (mapBifunctorFlipIso X Y F (ComplexShape.up ℤ)).hom _
  · intro
    have :
        QuasiIso (totMap F.flip h g ≫ (mapBifunctorFlipIso X' Y' F (ComplexShape.up ℤ)).hom) := by
      rw [e]
      exact quasiIso_comp _ _
    exact quasiIso_of_comp_right _ (mapBifunctorFlipIso X' Y' F (ComplexShape.up ℤ)).hom

/- For a fixed map of the first variable, the second arguments at which it induces a
quasi-isomorphism are closed under shifts. -/
private theorem good₂_shift {X X' : CochainComplex C₁ ℤ} (ε : X ⟶ X') (Y : CochainComplex C₂ ℤ)
    (h : QuasiIso (totMap F ε (𝟙 Y))) : QuasiIso (totMap F ε (𝟙 (Y⟦(1 : ℤ)⟧))) := by
  have : F.flip.Additive := { }
  have (Z : C₂) : (F.flip.obj Z).Additive := { }
  exact (quasiIso_flip F ε _).1 (good_shift F.flip ε Y ((quasiIso_flip F ε _).2 h))

/- They are closed under mapping cones. -/
private theorem good₂_cone {X X' : CochainComplex C₁ ℤ} (ε : X ⟶ X') {A B : CochainComplex C₂ ℤ}
    (f : A ⟶ B) (hA : QuasiIso (totMap F ε (𝟙 A))) (hB : QuasiIso (totMap F ε (𝟙 B))) :
    QuasiIso (totMap F ε (𝟙 (mappingCone f))) := by
  have : F.flip.Additive := { }
  have (Z : C₂) : (F.flip.obj Z).Additive := { }
  exact (quasiIso_flip F ε _).1 (good_cone F.flip ε f ((quasiIso_flip F ε _).2 hA)
    ((quasiIso_flip F ε _).2 hB))

end Second

section Shift
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/- The shift of a map in the derived category, between the images of shifted complexes. -/
def dsh {X P : CochainComplex C ℤ} (w : Q.obj X ⟶ Q.obj P) :
    Q.obj (X⟦(1 : ℤ)⟧) ⟶ Q.obj (P⟦(1 : ℤ)⟧) :=
  (Q.commShiftIso (1 : ℤ)).hom.app X ≫ w⟦(1 : ℤ)⟧' ≫ (Q.commShiftIso (1 : ℤ)).inv.app P

lemma dsh_comp {X P R : CochainComplex C ℤ} (w : Q.obj X ⟶ Q.obj P) (w' : Q.obj P ⟶ Q.obj R) :
    dsh (w ≫ w') = dsh w ≫ dsh w' := by
  simp [dsh]

lemma dsh_Q {X P : CochainComplex C ℤ} (g : X ⟶ P) : dsh (Q.map g) = Q.map (g⟦(1 : ℤ)⟧') := by
  unfold dsh
  rw [← Category.assoc, ← Q.commShiftIso_hom_naturality, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

instance dsh_isIso {X P : CochainComplex C ℤ} (w : Q.obj X ⟶ Q.obj P) [IsIso w] :
    IsIso (dsh w) := by
  unfold dsh
  infer_instance

end Shift

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/- A functor of two variables on derived categories with a comparison map to total complexes. -/
structure TensorModel where
  /- The functor on derived categories. -/
  functor : DerivedCategory C₁ ⥤ DerivedCategory C₂ ⥤ DerivedCategory D
  /- The comparison with the total complex. -/
  cmp : ∀ (X : CochainComplex C₁ ℤ) (Y : CochainComplex C₂ ℤ),
    (functor.obj (Q.obj X)).obj (Q.obj Y) ⟶ Q.obj (tot F X Y)
  natural : ∀ {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (f : X ⟶ X') (g : Y ⟶ Y'),
    ((functor.map (Q.map f)).app (Q.obj Y) ≫ (functor.obj (Q.obj X')).map (Q.map g)) ≫ cmp X' Y' =
      cmp X Y ≫ Q.map (totMap F f g)
  res₁ : ∀ X : CochainComplex C₁ ℤ, ∃ (X' : CochainComplex C₁ ℤ) (ρ : X' ⟶ X),
    QuasiIso ρ ∧ ∀ Y, IsIso (cmp X' Y)
  res₂ : ∀ Y : CochainComplex C₂ ℤ, ∃ (Y' : CochainComplex C₂ ℤ) (ρ : Y' ⟶ Y),
    QuasiIso ρ ∧ ∀ X, IsIso (cmp X Y')

namespace TensorModel
variable {F} (T : TensorModel F)

/- The map of the functor induced by two maps in the derived categories. -/
def dmap {X X' : DerivedCategory C₁} {Y Y' : DerivedCategory C₂} (w : X ⟶ X') (v : Y ⟶ Y') :
    (T.functor.obj X).obj Y ⟶ (T.functor.obj X').obj Y' :=
  (T.functor.map w).app Y ≫ (T.functor.obj X').map v

lemma dmap_comp {X X' X'' : DerivedCategory C₁} {Y Y' Y'' : DerivedCategory C₂} (w : X ⟶ X')
    (v : Y ⟶ Y') (w' : X' ⟶ X'') (v' : Y' ⟶ Y'') :
    T.dmap w v ≫ T.dmap w' v' = T.dmap (w ≫ w') (v ≫ v') := by
  simp only [dmap, Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

lemma dmap_id (X : DerivedCategory C₁) (Y : DerivedCategory C₂) :
    T.dmap (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  simp [dmap]

private lemma dmap_isIso {X X' : DerivedCategory C₁} {Y Y' : DerivedCategory C₂} (w : X ⟶ X')
    (v : Y ⟶ Y') [IsIso w] [IsIso v] : IsIso (T.dmap w v) := by
  unfold dmap
  infer_instance

variable {X P R : CochainComplex C₁ ℤ} {Y L M : CochainComplex C₂ ℤ}

lemma natural' {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (f : X ⟶ X')
    (g : Y ⟶ Y') : T.dmap (Q.map f) (Q.map g) ≫ T.cmp X' Y' =
      T.cmp X Y ≫ Q.map (totMap F f g) := T.natural f g

/- Invertibility of the comparison, tested by a resolution of the first variable. -/
private lemma isIso_iff₁ {X' : CochainComplex C₁ ℤ} (ρ : X' ⟶ X) (hρ : QuasiIso ρ)
    (h : IsIso (T.cmp X' Y)) : IsIso (T.cmp X Y) ↔ QuasiIso (totMap F ρ (𝟙 Y)) := by
  have hq : IsIso (Q.map ρ) := (isIso_Q_map_iff_quasiIso _ _).2 hρ
  have hd : IsIso (T.dmap (Q.map ρ) (Q.map (𝟙 Y))) := T.dmap_isIso _ _
  have e := T.natural' ρ (𝟙 Y)
  rw [← isIso_Q_map_iff_quasiIso]
  constructor
  · intro hc
    have : IsIso (T.cmp X' Y ≫ Q.map (totMap F ρ (𝟙 Y))) := by rw [← e]; infer_instance
    exact IsIso.of_isIso_comp_left (T.cmp X' Y) _
  · intro hc
    have : IsIso (T.dmap (Q.map ρ) (Q.map (𝟙 Y)) ≫ T.cmp X Y) := by rw [e]; infer_instance
    exact IsIso.of_isIso_comp_left (T.dmap (Q.map ρ) (Q.map (𝟙 Y))) _

/- Invertibility of the comparison, tested by a resolution of the second variable. -/
private lemma isIso_iff₂ {Y' : CochainComplex C₂ ℤ} (ρ : Y' ⟶ Y) (hρ : QuasiIso ρ)
    (h : IsIso (T.cmp X Y')) : IsIso (T.cmp X Y) ↔ QuasiIso (totMap F (𝟙 X) ρ) := by
  have hq : IsIso (Q.map ρ) := (isIso_Q_map_iff_quasiIso _ _).2 hρ
  have hd : IsIso (T.dmap (Q.map (𝟙 X)) (Q.map ρ)) := T.dmap_isIso _ _
  have e := T.natural' (𝟙 X) ρ
  rw [← isIso_Q_map_iff_quasiIso]
  constructor
  · intro hc
    have : IsIso (T.cmp X Y' ≫ Q.map (totMap F (𝟙 X) ρ)) := by rw [← e]; infer_instance
    exact IsIso.of_isIso_comp_left (T.cmp X Y') _
  · intro hc
    have : IsIso (T.dmap (Q.map (𝟙 X)) (Q.map ρ) ≫ T.cmp X Y) := by rw [e]; infer_instance
    exact IsIso.of_isIso_comp_left (T.dmap (Q.map (𝟙 X)) (Q.map ρ)) _

theorem isIso_shift₁ (h : IsIso (T.cmp X Y)) : IsIso (T.cmp (X⟦(1 : ℤ)⟧) Y) := by
  obtain ⟨Y', ρ, hρ, hY⟩ := T.res₂ Y
  exact (T.isIso_iff₂ ρ hρ (hY _)).2 (good_shift F ρ X ((T.isIso_iff₂ ρ hρ (hY _)).1 h))

theorem isIso_shift₂ (h : IsIso (T.cmp X Y)) : IsIso (T.cmp X (Y⟦(1 : ℤ)⟧)) := by
  obtain ⟨X', ρ, hρ, hX⟩ := T.res₁ X
  exact (T.isIso_iff₁ ρ hρ (hX _)).2 (good₂_shift F ρ Y ((T.isIso_iff₁ ρ hρ (hX _)).1 h))

theorem isIso_cone₂ {A B : CochainComplex C₂ ℤ} (f : A ⟶ B) (hA : IsIso (T.cmp X A))
    (hB : IsIso (T.cmp X B)) : IsIso (T.cmp X (mappingCone f)) := by
  obtain ⟨X', ρ, hρ, hX⟩ := T.res₁ X
  exact (T.isIso_iff₁ ρ hρ (hX _)).2 (good₂_cone F ρ f ((T.isIso_iff₁ ρ hρ (hX _)).1 hA)
    ((T.isIso_iff₁ ρ hρ (hX _)).1 hB))

/- The map of total complexes induced by two maps in the derived categories. -/
def hom (_h : IsIso (T.cmp X Y)) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    Q.obj (tot F X Y) ⟶ Q.obj (tot F P L) :=
  (asIso (T.cmp X Y)).inv ≫ T.dmap w v ≫ T.cmp P L

section Calculus
variable (h : IsIso (T.cmp X Y))

lemma cmp_hom (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    T.cmp X Y ≫ T.hom h w v = T.dmap w v ≫ T.cmp P L :=
  (asIso (T.cmp X Y)).hom_inv_id_assoc _

lemma hom_unique (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L)
    (a : Q.obj (tot F X Y) ⟶ Q.obj (tot F P L))
    (ha : T.cmp X Y ≫ a = T.dmap w v ≫ T.cmp P L) : T.hom h w v = a := by
  apply (cancel_epi (T.cmp X Y)).mp
  rw [ha, cmp_hom]

lemma hom_Q (g : X ⟶ P) (l : Y ⟶ L) : T.hom h (Q.map g) (Q.map l) = Q.map (totMap F g l) :=
  T.hom_unique h _ _ _ (T.natural' g l).symm

lemma hom_comp (h' : IsIso (T.cmp P L)) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L)
    (w' : Q.obj P ⟶ Q.obj R) (v' : Q.obj L ⟶ Q.obj M) :
    T.hom h w v ≫ T.hom h' w' v' = T.hom h (w ≫ w') (v ≫ v') := by
  refine (T.hom_unique h _ _ _ ?_).symm
  rw [← Category.assoc, cmp_hom, Category.assoc, cmp_hom, ← Category.assoc, dmap_comp]

lemma hom_id : T.hom h (𝟙 (Q.obj X)) (𝟙 (Q.obj Y)) = 𝟙 _ := by
  apply T.hom_unique
  rw [dmap_id, Category.comp_id, Category.id_comp]

lemma hom_isIso (h' : IsIso (T.cmp P L)) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L)
    [IsIso w] [IsIso v] : IsIso (T.hom h w v) :=
  ⟨T.hom h' (inv w) (inv v),
    by rw [hom_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, hom_id],
    by rw [hom_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, hom_id]⟩

lemma hom_Q_comp {X' : CochainComplex C₁ ℤ} {Y' : CochainComplex C₂ ℤ} (h' : IsIso (T.cmp X' Y'))
    (i : X' ⟶ X) (l : Y' ⟶ Y) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    Q.map (totMap F i l) ≫ T.hom h w v = T.hom h' (Q.map i ≫ w) (Q.map l ≫ v) := by
  rw [← T.hom_Q h', hom_comp]

lemma hom_comp_Q {P' : CochainComplex C₁ ℤ} {L' : CochainComplex C₂ ℤ} (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) (a : P ⟶ P') (b : L ⟶ L') :
    T.hom h (w ≫ Q.map a) (v ≫ Q.map b) = T.hom h w v ≫ Q.map (totMap F a b) := by
  apply T.hom_unique
  rw [← Category.assoc, cmp_hom, Category.assoc, ← natural', ← Category.assoc, dmap_comp]

/- Every map in the derived category is a roof over a complex at which the comparison is
invertible for every second argument. -/
lemma roof (w : Q.obj X ⟶ Q.obj P) : ∃ (X' : CochainComplex C₁ ℤ) (i : X' ⟶ X)
    (_ : IsIso (Q.map i)) (g : X' ⟶ P), (∀ Y, IsIso (T.cmp X' Y)) ∧ Q.map i ≫ w = Q.map g := by
  obtain ⟨X₁, s, hs, g, rfl⟩ := right_fac w
  obtain ⟨X', ρ, hρ, hX⟩ := T.res₁ X₁
  have : IsIso (Q.map ρ) := (isIso_Q_map_iff_quasiIso _ _).2 hρ
  refine ⟨X', ρ ≫ s, ?_, ρ ≫ g, hX, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/- Induced maps are compatible with the shift of the first variable. -/
theorem hom_shift₁ (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    T.hom (T.isIso_shift₁ h) (dsh w) v ≫ Q.map (shiftIso F L P).hom =
      Q.map (shiftIso F Y X).hom ≫ dsh (T.hom h w v) := by
  obtain ⟨X', i, hi, g, hX', ew⟩ := T.roof w
  obtain ⟨Y', l, hl, m, hv⟩ := right_fac v
  have ev : Q.map l ≫ v = Q.map m := by rw [hv, IsIso.hom_inv_id_assoc]
  have h' := hX' Y'
  have hi' : IsIso (Q.map (i⟦(1 : ℤ)⟧')) := by rw [← dsh_Q]; infer_instance
  have hE : IsIso (Q.map (totMap F (i⟦(1 : ℤ)⟧') l)) := by
    rw [← T.hom_Q (T.isIso_shift₁ h')]
    exact T.hom_isIso _ (T.isIso_shift₁ h) _ _
  have n₁ := congrArg Q.map (shiftIso_natural F g m)
  have n₂ := congrArg Q.map (shiftIso_natural F i l)
  rw [Q.map_comp, Q.map_comp] at n₁ n₂
  apply (cancel_epi (Q.map (totMap F (i⟦(1 : ℤ)⟧') l))).mp
  rw [← Category.assoc, T.hom_Q_comp _ (T.isIso_shift₁ h'), ← dsh_Q, ← dsh_comp, ew, ev, dsh_Q,
    hom_Q, n₁, ← Category.assoc, n₂, Category.assoc, ← dsh_Q (totMap F i l), ← dsh_comp,
    T.hom_Q_comp _ h', ew, ev, hom_Q, dsh_Q]

/- Induced maps are compatible with the shift of the second variable. -/
theorem hom_shift₂ (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    T.hom (T.isIso_shift₂ h) w (dsh v) ≫ Q.map (shiftIso₂ F P L).hom =
      Q.map (shiftIso₂ F X Y).hom ≫ dsh (T.hom h w v) := by
  obtain ⟨X', i, hi, g, hX', ew⟩ := T.roof w
  obtain ⟨Y', l, hl, m, hv⟩ := right_fac v
  have ev : Q.map l ≫ v = Q.map m := by rw [hv, IsIso.hom_inv_id_assoc]
  have h' := hX' Y'
  have hl' : IsIso (Q.map (l⟦(1 : ℤ)⟧')) := by rw [← dsh_Q]; infer_instance
  have hE : IsIso (Q.map (totMap F i (l⟦(1 : ℤ)⟧'))) := by
    rw [← T.hom_Q (T.isIso_shift₂ h')]
    exact T.hom_isIso _ (T.isIso_shift₂ h) _ _
  have n₁ := congrArg Q.map (shiftIso₂_natural F g m)
  have n₂ := congrArg Q.map (shiftIso₂_natural F i l)
  rw [Q.map_comp, Q.map_comp] at n₁ n₂
  apply (cancel_epi (Q.map (totMap F i (l⟦(1 : ℤ)⟧')))).mp
  rw [← Category.assoc, T.hom_Q_comp _ (T.isIso_shift₂ h'), ← dsh_Q, ← dsh_comp, ew, ev, dsh_Q,
    hom_Q, n₁, ← Category.assoc, n₂, Category.assoc, ← dsh_Q (totMap F i l), ← dsh_comp,
    T.hom_Q_comp _ h', ew, ev, hom_Q, dsh_Q]

end Calculus

end TensorModel

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
