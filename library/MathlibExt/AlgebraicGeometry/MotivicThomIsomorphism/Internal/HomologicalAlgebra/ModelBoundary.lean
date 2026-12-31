/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TensorModel

/-!
# The boundary formula for a tensor model

Maps of total complexes induced by maps in the derived category are compatible with the boundary
map of a sequence of complexes in the second variable (`hom_boundary₂`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex DerivedCategory

section Connect
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

omit [HasDerivedCategory C] in
/- The condition for a map out of a mapping cone with zero homotopy. -/
lemma cone_condition {K L M : CochainComplex C ℤ} {f : K ⟶ L} {g : L ⟶ M} (hg : f ≫ g = 0) :
    HomComplex.δ (-1) 0 (0 : HomComplex.Cochain K M (-1)) =
      HomComplex.Cochain.ofHom (f ≫ g) := by
  simp [hg]

/- The map from the mapping cone of `f` to a complex that receives a map vanishing on `f`. -/
abbrev coneTo {K L M : CochainComplex C ℤ} {f : K ⟶ L} {g : L ⟶ M} (hg : f ≫ g = 0) :
    mappingCone f ⟶ M :=
  mappingCone.desc f 0 g (cone_condition hg)

/- The boundary map of a sequence whose mapping cone is a resolution of the last term. -/
def bdy {A B Z : CochainComplex C ℤ} {f : A ⟶ B} {g : B ⟶ Z} (hg : f ≫ g = 0)
    (_hq : IsIso (Q.map (coneTo hg))) : Q.obj Z ⟶ Q.obj (A⟦(1 : ℤ)⟧) :=
  inv (Q.map (coneTo hg)) ≫ Q.map (bd f)

lemma coneTo_bdy {A B Z : CochainComplex C ℤ} {f : A ⟶ B} {g : B ⟶ Z} (hg : f ≫ g = 0)
    (hq : IsIso (Q.map (coneTo hg))) : Q.map (coneTo hg) ≫ bdy hg hq = Q.map (bd f) := by
  rw [bdy, IsIso.hom_inv_id_assoc]

lemma coneTo_isIso {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    IsIso (Q.map (coneTo S.zero)) :=
  (isIso_Q_map_iff_quasiIso _ _).2 (mappingCone.quasiIso_descShortComplex hS)

lemma triangleOfSESδ_eq {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact) :
    triangleOfSESδ hS = bdy S.zero (coneTo_isIso hS) ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁ :=
  (Category.assoc _ _ _).symm

end Connect

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D]
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]

namespace TensorModel
variable (T : TensorModel F)

section Second
variable {A B Z : CochainComplex C₂ ℤ} {X : CochainComplex C₁ ℤ} {A' B' Z' : CochainComplex D ℤ}
  {f : A ⟶ B} {g : B ⟶ Z} (hg : f ≫ g = 0) (hq : IsIso (Q.map (coneTo hg)))
  {f' : A' ⟶ B'} {g' : B' ⟶ Z'} (hg' : f' ≫ g' = 0) (hq' : IsIso (Q.map (coneTo hg')))
  (φ : A' ⟶ tot F X A) (ψ : B' ⟶ tot F X B) (χ : Z' ⟶ tot F X Z)
  (w : f' ≫ ψ = φ ≫ totMap F (𝟙 X) f) (w' : g' ≫ χ = ψ ≫ totMap F (𝟙 X) g)
  (hA : IsIso (T.cmp X A)) (hB : IsIso (T.cmp X B)) (hZ : IsIso (T.cmp X Z))

include w w' hA hB in
/- The boundary formula in the second variable. -/
private theorem hom_bdy₂ :
    Q.map χ ≫ T.hom hZ (𝟙 (Q.obj X)) (bdy hg hq) ≫ Q.map (shiftIso₂ F X A).hom =
      bdy hg' hq' ≫ Q.map (φ⟦(1 : ℤ)⟧') := by
  have h₁ := congrArg Q.map (coneMap₂_bd φ ψ w)
  have h₂ := congrArg Q.map (coneMap₂_desc φ ψ w g g' hg hg' χ w')
  simp only [Q.map_comp] at h₁ h₂
  have hc := T.isIso_cone₂ f hA hB
  have e₂ : Q.map (totMap F (𝟙 X) (coneTo hg)) ≫ T.hom hZ (𝟙 (Q.obj X)) (bdy hg hq) =
      Q.map (totMap F (𝟙 X) (bd f)) := by
    rw [T.hom_Q_comp hZ hc, coneTo_bdy, CategoryTheory.Functor.map_id, Category.id_comp,
      ← CategoryTheory.Functor.map_id Q X, hom_Q]
  apply (cancel_epi (Q.map (coneTo hg'))).mp
  rw [← Category.assoc, ← h₂, Category.assoc, ← Category.assoc _ (T.hom hZ _ _), e₂,
    ← Category.assoc _ (bdy hg' hq'), coneTo_bdy]
  exact h₁

include w w' hB in
/- The boundary formula in the second variable, with coefficients. -/
theorem hom_boundary₂ {P : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ} (u : Q.obj X ⟶ Q.obj P)
    (x : Q.obj A ⟶ Q.obj L) :
    Q.map χ ≫ T.hom hZ u (bdy hg hq ≫ dsh x) ≫ Q.map (shiftIso₂ F P L).hom =
      bdy hg' hq' ≫ dsh (Q.map φ ≫ T.hom hA u x) := by
  have e : T.hom hZ u (bdy hg hq ≫ dsh x) =
      T.hom hZ (𝟙 (Q.obj X)) (bdy hg hq) ≫ T.hom (T.isIso_shift₂ hA) u (dsh x) := by
    rw [hom_comp, Category.id_comp]
  have b := T.hom_bdy₂ hg hq hg' hq' φ ψ χ w w' hA hB hZ
  rw [e, dsh_comp, dsh_Q, Category.assoc, T.hom_shift₂ hA, ← Category.assoc, ← Category.assoc,
    Category.assoc (Q.map χ), b, Category.assoc]

end Second

end TensorModel

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
