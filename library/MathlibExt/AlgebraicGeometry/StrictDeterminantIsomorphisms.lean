/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedDeterminantTransportModels
public import MathlibExt.AlgebraicGeometry.DeterminantLineScalars

/-!
# Strict functoriality of the bounded determinant

For bounded complexes of finite projective modules over a commutative ring, determinant
transport along cochain isomorphisms respects identities and composition, including the
identification of ordered supports in the last step.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory CategoryTheory.MonoidalCategory ProjectiveDeterminantModules

variable {R : Type} [CommRing R]

private lemma determinantEquiv_trans {M N P : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (a : M ≃ₗ[R] N) (b : N ≃ₗ[R] P) :
    determinantEquiv (a.trans b) = (determinantEquiv a).trans (determinantEquiv b) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (ExteriorAlgebra.map_comp_map a.toLinearMap b.toLinearMap).symm x.val

/-- For a module over a commutative ring, the identity linear equivalence induces the identity
on the determinant module. -/
lemma determinantEquiv_refl (M : Type) [AddCommGroup M] [Module R M] :
    determinantEquiv (LinearEquiv.refl R M) = LinearEquiv.refl R _ := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun ExteriorAlgebra.map_id x.val

variable {C D E : Complex R} (a : C.cochain ≅ D.cochain) (b : D.cochain ≅ E.cochain)

private lemma cast_trans {A B C X Y Z : ModuleCat.{0} R}
    (ha : A = X) (hb : B = Y) (hc : C = Z)
    {hab : (A ≅ B) = (X ≅ Y)} {hbc : (B ≅ C) = (Y ≅ Z)} {hac : (A ≅ C) = (X ≅ Z)}
    (f : X ≅ Y) (g : Y ≅ Z) :
    Eq.mpr hac (f ≪≫ g) = Eq.mpr hab f ≪≫ Eq.mpr hbc g := by
  subst X Y Z
  rfl

private lemma termIso_trans (i : ℤ) :
    termIso R C E (a ≪≫ b) i = termIso R C D a i ≪≫ termIso R D E b i := by
  classical
  let f := ((HomologicalComplex.eval _ _ i).mapIso a).toLinearEquiv
  let g := ((HomologicalComplex.eval _ _ i).mapIso b).toLinearEquiv
  have h : ((HomologicalComplex.eval _ _ i).mapIso (a ≪≫ b)).toLinearEquiv = f.trans g := by
    ext; rfl
  by_cases hi : Even i
  · have he (K : Complex R) : term R K i = ModuleCat.of R (determinantModule R (K.cochain.X i)) :=
      by simp [term, hi]
    simp only [termIso, hi, dite_true, h, determinantEquiv_trans]
    exact cast_trans (he C) (he D) (he E) (determinantEquiv f).toModuleIso
      (determinantEquiv g).toModuleIso
  · have ho (K : Complex R) : term R K i =
        ModuleCat.of R (Module.Dual R (determinantModule R (K.cochain.X i))) := by simp [term, hi]
    simp only [termIso, hi, dite_false, h, determinantEquiv_trans]
    exact cast_trans (ho C) (ho D) (ho E) (determinantEquiv f).symm.dualMap.toModuleIso
      (determinantEquiv g).symm.dualMap.toModuleIso

private lemma tensorTermsIso_trans (l : List ℤ) :
    tensorTermsIso R C E (a ≪≫ b) l = tensorTermsIso R C D a l ≪≫ tensorTermsIso R D E b l := by
  induction l with
  | nil => exact (Iso.refl_trans (Iso.refl (𝟙_ (ModuleCat.{0} R)))).symm
  | cons i l ih =>
    have aux {A B C D E F : ModuleCat.{0} R} (f : A ≅ B) (g : B ≅ C) (r : D ≅ E) (s : E ≅ F) :
        tensorIso (f ≪≫ g) (r ≪≫ s) = tensorIso f r ≪≫ tensorIso g s := by
      apply Iso.ext
      simp only [tensorIso_hom, Iso.trans_hom, tensorHom_comp_tensorHom]
    rw [tensorTermsIso, tensorTermsIso, tensorTermsIso, termIso_trans, ih]
    exact aux _ _ _ _

/-- For two composable cochain isomorphisms of bounded complexes of finite projectives over a
commutative ring, the determinant isomorphism of the composite is the composite of their
determinant isomorphisms. -/
lemma determinantIso_trans :
    determinantIso R C E (a ≪≫ b) = determinantIso R C D a ≪≫ determinantIso R D E b := by
  have natural (l k : List ℤ) (h : l = k) :
      eqToIso (congrArg (tensorTerms R D) h) ≪≫ tensorTermsIso R D E b k =
        tensorTermsIso R D E b l ≪≫ eqToIso (congrArg (tensorTerms R E) h) := by
    subst k
    simp
  simp only [determinantIso, determinantObject, tensorTermsIso_trans, Iso.trans_assoc]
  rw [← Iso.trans_assoc (eqToIso (congrArg (tensorTerms R D) (degrees_eq_of_iso R C D a)))
    (tensorTermsIso R D E b (degrees R D)), natural _ _ (degrees_eq_of_iso R C D a),
    Iso.trans_assoc]
  simp

/-- The identity cochain isomorphism of a bounded complex of finite projectives over a
commutative ring induces the identity on its determinant. -/
lemma determinantIso_refl (C : Complex R) :
    determinantIso R C C (Iso.refl _) = Iso.refl _ := by
  have h := determinantIso_trans (C := C) (D := C) (E := C) (Iso.refl _) (Iso.refl _)
  rw [Iso.refl_trans] at h
  apply Iso.ext
  exact (cancel_epi (determinantIso R C C (Iso.refl _)).hom).mp (by
    rw [Iso.refl_hom, Category.comp_id]
    exact congrArg Iso.hom h.symm)

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
