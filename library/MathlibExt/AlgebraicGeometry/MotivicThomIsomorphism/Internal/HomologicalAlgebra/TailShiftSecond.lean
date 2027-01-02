/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TailShift

/-!
# Shifting the second factor of a total complex once more

The analogue of `HomologicalAlgebra/TailShift.lean` for the second variable. Here a sign appears:
moving the extra shift past a shift by `p` of the first factor costs `(-1) ^ p`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  {P : CochainComplex C₁ ℤ} {L : CochainComplex C₂ ℤ} {R : CochainComplex D ℤ}

/- The map of `totTail`, with the shift of the second factor taken out first. -/
private lemma totTail_eq (μ : tot F P L ⟶ R) (p r : ℤ) :
    totTail F μ p r = (p * r).negOnePow •
      (CochainComplex.mapBifunctorShift₂Iso (P⟦p⟧) L F r).hom ≫
        ((CochainComplex.mapBifunctorShift₁Iso P L F p).hom ≫ μ⟦p⟧')⟦r⟧' ≫
          (shiftFunctorAdd' (CochainComplex D ℤ) p r (p + r) rfl).inv.app R := by
  have a : (CochainComplex.mapBifunctorShift₁Iso P (L⟦r⟧) F p).hom ≫
      ((CochainComplex.mapBifunctorShift₂Iso P L F r).hom)⟦p⟧' =
        (p * r).negOnePow • (CochainComplex.mapBifunctorShift₂Iso (P⟦p⟧) L F r).hom ≫
          ((CochainComplex.mapBifunctorShift₁Iso P L F p).hom)⟦r⟧' ≫
            (shiftFunctorComm (CochainComplex D ℤ) p r).hom.app (tot F P L) :=
    congrArg Iso.hom (CochainComplex.mapBifunctorShift₁Iso_trans_mapBifunctorShift₂Iso P L F p r)
  have b : (shiftFunctorComm (CochainComplex D ℤ) p r).hom.app (tot F P L) ≫
      (shiftFunctorAdd' (CochainComplex D ℤ) r p (p + r) (by omega)).inv.app (tot F P L) =
        (shiftFunctorAdd' (CochainComplex D ℤ) p r (p + r) rfl).inv.app (tot F P L) := by
    rw [shiftFunctorComm_eq (CochainComplex D ℤ) p r (p + r) rfl]
    simp
  have n := (shiftFunctorAdd' (CochainComplex D ℤ) p r (p + r) rfl).inv.naturality μ
  dsimp only [Functor.comp_map, Functor.comp_obj] at n
  unfold totTail
  rw [reassoc_of% a]
  simp only [Linear.units_smul_comp, Category.assoc, Functor.map_comp]
  rw [reassoc_of% b, ← n]

/- Shifting the second factor once more shifts this map up to the sign `(-1) ^ p`. -/
theorem totTail_shift₂ (μ : tot F P L ⟶ R) (p : ℤ) {m n : ℤ} (h : m + 1 = n)
    (h' : p + m + 1 = p + n) :
    totMap F (𝟙 (P⟦p⟧)) ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).inv.app L) ≫
        totTail F μ p n =
      p.negOnePow • (CochainComplex.mapBifunctorShift₂Iso (P⟦p⟧) (L⟦m⟧) F 1).hom ≫
        (totTail F μ p m)⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' (CochainComplex D ℤ) (p + m) 1 (p + n) h').inv.app R := by
  let G := F.map₂CochainComplex.obj (P⟦p⟧)
  have c : (CochainComplex.mapBifunctorShift₂Iso (P⟦p⟧) L F n).hom =
      totMap F (𝟙 (P⟦p⟧)) ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).hom.app L) ≫
        (CochainComplex.mapBifunctorShift₂Iso (P⟦p⟧) (L⟦m⟧) F 1).hom ≫
        ((CochainComplex.mapBifunctorShift₂Iso (P⟦p⟧) L F m).hom)⟦(1 : ℤ)⟧' ≫
          (shiftFunctorAdd' (CochainComplex D ℤ) m 1 n h).inv.app (tot F (P⟦p⟧) L) := by
    have e := congrArg (fun i => i.hom.app L) (Functor.commShiftIso_add' G h)
    exact e.trans (Functor.CommShift.isoAdd'_hom_app _ _ _ _)
  have i : totMap F (𝟙 (P⟦p⟧)) ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).inv.app L) ≫
      totMap F (𝟙 (P⟦p⟧)) ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).hom.app L) = 𝟙 _ := by
    have e := (G.map_comp ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).inv.app L)
      ((shiftFunctorAdd' (CochainComplex C₂ ℤ) m 1 n h).hom.app L)).symm
    rw [Iso.inv_hom_id_app, G.map_id] at e
    exact e
  let β : tot F (P⟦p⟧) L ⟶ R⟦p⟧ := (CochainComplex.mapBifunctorShift₁Iso P L F p).hom ≫ μ⟦p⟧'
  have n₁ := (shiftFunctorAdd' (CochainComplex D ℤ) m 1 n h).inv.naturality β
  have a := shiftFunctorAdd'_assoc_inv_app (C := CochainComplex D ℤ) p m 1 (p + m) n (p + n)
    rfl h h' R
  have s : (p * n).negOnePow = p.negOnePow * (p * m).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    subst h
    ring
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₁ a
  rw [totTail_eq F μ p n, totTail_eq F μ p m, c, s]
  simp only [Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
    Category.assoc]
  change _ • totMap F _ _ ≫ totMap F _ _ ≫ _ ≫ _ ≫ _ ≫ β⟦n⟧' ≫ _ =
    _ • _ ≫ (_ ≫ β⟦m⟧' ≫ _)⟦(1 : ℤ)⟧' ≫ _
  rw [reassoc_of% i, ← reassoc_of% n₁, ← a]
  simp only [Functor.map_comp, Category.assoc]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
