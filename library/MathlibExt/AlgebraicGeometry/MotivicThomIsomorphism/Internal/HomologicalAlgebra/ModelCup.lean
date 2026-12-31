/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.ModelBoundary
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TailShiftSecond

/-!
# Products of classes of arbitrary degree and boundary maps

In a tensor model, two classes of degrees `p` and `r` and a map of coefficients have a product of
degree `p + r` (`cup`). Up to the sign `(-1) ^ p` it commutes with the boundary map of a short exact
sequence in the second variable (`cup_boundary₂`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory

section Classes
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/- A class of degree `p` as a map to the shifted complex. -/
def unsh {X P : CochainComplex C ℤ} {p : ℤ} (u : Q.obj X ⟶ (Q.obj P)⟦p⟧) : Q.obj X ⟶ Q.obj (P⟦p⟧) :=
  u ≫ (Q.commShiftIso p).inv.app P

private lemma dsh_hom {X P : CochainComplex C ℤ} (a : Q.obj X ⟶ Q.obj P) :
    dsh a ≫ (Q.commShiftIso (1 : ℤ)).hom.app P =
      (Q.commShiftIso (1 : ℤ)).hom.app X ≫ a⟦(1 : ℤ)⟧' := by
  simp [dsh]

private lemma unsh_connect {X Z P : CochainComplex C ℤ} (c : Q.obj Z ⟶ Q.obj (X⟦(1 : ℤ)⟧)) {m n : ℤ}
    (h : m + 1 = n) (x : Q.obj X ⟶ (Q.obj P)⟦m⟧) :
    unsh ((c ≫ (Q.commShiftIso (1 : ℤ)).hom.app X) ≫ x⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) m 1 n h).inv.app (Q.obj P)) =
      c ≫ dsh (unsh x) ≫ Q.map ((shiftFunctorAdd' (CochainComplex C ℤ) m 1 n h).inv.app P) := by
  unfold unsh dsh
  rw [Functor.commShiftIso_add' Q h, Functor.CommShift.isoAdd'_inv_app]
  simp

private lemma commShift_add' (P : CochainComplex C ℤ) {m n : ℤ} (h : m + 1 = n) :
    Q.map ((shiftFunctorAdd' (CochainComplex C ℤ) m 1 n h).inv.app P) ≫
        (Q.commShiftIso n).hom.app P =
      (Q.commShiftIso (1 : ℤ)).hom.app (P⟦m⟧) ≫ ((Q.commShiftIso m).hom.app P)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) m 1 n h).inv.app (Q.obj P) := by
  rw [Functor.commShiftIso_add' Q h, Functor.CommShift.isoAdd'_hom_app, ← Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app]
  simp

end Classes

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D]
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]

omit [∀ J : Type, HasColimitsOfShape (Discrete J) D] in
/- The common last step of both boundary formulas. -/
private lemma tail_step {A' Z' : CochainComplex D ℤ} {m n : ℤ}
    {R : CochainComplex D ℤ} (h : m + 1
        = n) (c : Q.obj Z' ⟶ Q.obj (A'⟦(1 : ℤ)⟧)) {K : CochainComplex D ℤ}
    (x : Q.obj A' ⟶ Q.obj K) (τ : K ⟶ R⟦m⟧) :
    (c ≫ dsh x) ≫ Q.map (τ⟦(1 : ℤ)⟧') ≫
        Q.map ((shiftFunctorAdd' (CochainComplex D ℤ) m 1 n h).inv.app R) ≫
          (Q.commShiftIso n).hom.app R =
      (c ≫ (Q.commShiftIso (1 : ℤ)).hom.app A') ≫
        (x ≫ Q.map τ ≫ (Q.commShiftIso m).hom.app R)⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' (DerivedCategory D) m 1 n h).inv.app (Q.obj R) := by
  rw [commShift_add', ← dsh_Q τ, Category.assoc, ← Category.assoc (dsh x), ← dsh_comp,
    ← Category.assoc (dsh _), dsh_hom]
  simp only [Category.assoc, Functor.map_comp]

namespace TensorModel
variable (T : TensorModel F) {P : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ}
  {R : CochainComplex D ℤ} (μ : tot F P L ⟶ R)

/- The product of two classes, pulled back along a chain map. -/
def cup {X : CochainComplex C₁ ℤ} {Y : CochainComplex C₂ ℤ} {X' : CochainComplex D ℤ}
    (h : IsIso (T.cmp X Y)) (φ : X' ⟶ tot F X Y) (p r : ℤ) (u : Q.obj X ⟶ (Q.obj P)⟦p⟧)
    (v : Q.obj Y ⟶ (Q.obj L)⟦r⟧) : Q.obj X' ⟶ (Q.obj R)⟦p + r⟧ :=
  Q.map φ ≫ T.hom h (unsh u) (unsh v) ≫ Q.map (totTail F μ p r) ≫
    (Q.commShiftIso (p + r)).hom.app R

/- The shift isomorphism of a total complex in both variables. -/
abbrev _root_.MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone.totShift
    (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive] (P : CochainComplex C₁ ℤ)
    (L : CochainComplex C₂ ℤ) (p r : ℤ) : tot F (P⟦p⟧) (L⟦r⟧) ≅ (tot F P L)⟦p + r⟧ :=
  CochainComplex.mapBifunctorShift₁Iso P (L⟦r⟧) F p ≪≫
    (shiftFunctor _ p).mapIso (CochainComplex.mapBifunctorShift₂Iso P L F r) ≪≫
      ((shiftFunctorAdd' _ r p (p + r) (by omega)).app (tot F P L)).symm

/- The product computed with a shift isomorphism of the functor on derived categories. -/
theorem cup_eq_of_shift {X : CochainComplex C₁ ℤ} {Y : CochainComplex C₂ ℤ}
    {X' : CochainComplex D ℤ} (h : IsIso (T.cmp X Y)) (φ : X' ⟶ tot F X Y) (p r : ℤ)
    (u : Q.obj X ⟶ (Q.obj P)⟦p⟧) (v : Q.obj Y ⟶ (Q.obj L)⟦r⟧)
    (s : (T.functor.obj ((Q.obj P)⟦p⟧)).obj ((Q.obj L)⟦r⟧) ⟶
      ((T.functor.obj (Q.obj P)).obj (Q.obj L))⟦p + r⟧)
    (hs : s ≫ (T.cmp P L)⟦p + r⟧' =
      T.dmap ((Q.commShiftIso p).inv.app P) ((Q.commShiftIso r).inv.app L) ≫
        T.cmp (P⟦p⟧) (L⟦r⟧) ≫ Q.map (totShift F P L p r).hom ≫
          (Q.commShiftIso (p + r)).hom.app (tot F P L)) :
    Q.map φ ≫ (asIso (T.cmp X Y)).inv ≫ T.dmap u v ≫ s ≫ (T.cmp P L ≫ Q.map μ)⟦p + r⟧' =
      T.cup μ h φ p r u v := by
  have hc := Functor.commShiftIso_hom_naturality Q μ (p + r)
  have ht : totTail F μ p r = (totShift F P L p r).hom ≫ μ⟦p + r⟧' := by
    simp only [totTail, totShift, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Iso.app_inv, Category.assoc]
  have hd : T.dmap u v ≫ T.dmap ((Q.commShiftIso p).inv.app P) ((Q.commShiftIso r).inv.app L) =
      T.dmap (unsh u) (unsh v) := T.dmap_comp u v _ _
  unfold cup hom
  rw [ht]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hs, reassoc_of% hd, hc]

section Second
variable {S : ShortComplex (CochainComplex C₂ ℤ)} {S' : ShortComplex (CochainComplex D ℤ)}
  {X : CochainComplex C₁ ℤ} (hS : S.ShortExact) (hS' : S'.ShortExact)
  (φ : S'.X₁ ⟶ tot F X S.X₁) (ψ : S'.X₂ ⟶ tot F X S.X₂) (χ : S'.X₃ ⟶ tot F X S.X₃)
  (w : S'.f ≫ ψ = φ ≫ totMap F (𝟙 X) S.f) (w' : S'.g ≫ χ = ψ ≫ totMap F (𝟙 X) S.g)
  (hA : IsIso (T.cmp X S.X₁)) (hB : IsIso (T.cmp X S.X₂)) (hZ : IsIso (T.cmp X S.X₃))

include w w' hB in
/- **Products commute up to a sign with boundary maps in the second variable.** -/
theorem cup_boundary₂ (p : ℤ) (u : Q.obj X ⟶ (Q.obj P)⟦p⟧) {m n : ℤ} (h : m + 1 = n)
    (h' : p + m + 1 = p + n) (x : Q.obj S.X₁ ⟶ (Q.obj L)⟦m⟧) :
    T.cup μ hZ χ p n u (triangleOfSESδ hS ≫ x⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C₂) m 1 n h).inv.app (Q.obj L)) =
      p.negOnePow • triangleOfSESδ hS' ≫ (T.cup μ hA φ p m u x)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory D) (p + m) 1 (p + n) h').inv.app (Q.obj R) := by
  have b := T.hom_boundary₂ S.zero (coneTo_isIso hS) S'.zero (coneTo_isIso hS') φ ψ χ w w' hA hB hZ
    (unsh u) (unsh x)
  have t := congrArg Q.map (totTail_shift₂ F μ p h h')
  rw [Q.map_comp, Functor.map_units_smul, Q.map_comp, Q.map_comp] at t
  have e : T.hom hZ (unsh u) ((bdy S.zero (coneTo_isIso hS) ≫ dsh (unsh x)) ≫
      Q.map ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).inv.app L)) =
        T.hom hZ (unsh u) (bdy S.zero (coneTo_isIso hS) ≫ dsh (unsh x)) ≫
          Q.map (totMap F (𝟙 (P⟦p⟧))
            ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).inv.app L)) := by
    rw [← T.hom_comp_Q, CategoryTheory.Functor.map_id, Category.comp_id]
  unfold cup
  rw [triangleOfSESδ_eq hS, triangleOfSESδ_eq hS', unsh_connect, ← Category.assoc (bdy _ _), e]
  simp only [Category.assoc]
  rw [reassoc_of% t]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [reassoc_of% b]
  congr 1
  refine Eq.trans ?_ ((tail_step h' (bdy S'.zero (coneTo_isIso hS'))
    (Q.map φ ≫ T.hom hA (unsh u) (unsh x)) (totTail F μ p m)).trans ?_)
  · simp only [Category.assoc]
  · simp only [Category.assoc]

end Second

end TensorModel

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
