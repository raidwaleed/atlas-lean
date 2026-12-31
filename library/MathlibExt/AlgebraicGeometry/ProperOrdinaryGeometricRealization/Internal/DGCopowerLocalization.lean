/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGInjectiveDetection
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightLifting
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction

/-!
# Localising the Hom complexes used in a copower

Precomposition into a K-injective complex inverts quasi-isomorphisms. A K-projective source
likewise computes morphisms into the derived category, by splitting denominators up to homotopy.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {X Y Z : CochainComplex A ℤ}

private theorem class_homotopy {f g : X ⟶ Y} (e : Homotopy f g) : homClass k f = homClass k g := by
  rw [homClass, homClass, DGExt.mk_eq_mk_iff, mem_boundaries (m := -1) (by omega)]
  exact ⟨Cochain.ofHomotopy e, (CochainComplex.linearHomComplex_d_hom_apply k X Y _ _ _).trans
    (δ_ofHomotopy e)⟩

private theorem split_denominator [X.IsKProjective] (f : Y ⟶ X) [QuasiIso f] :
    ∃ g : X ⟶ Y, homClass k (g ≫ f) = DGExt.id k X := by
  obtain ⟨g, ⟨hg⟩⟩ := lift_acyclic (𝟙 X) f
  exact ⟨g, (class_homotopy hg).trans (homClass_id X)⟩

private theorem asDerived_projective [X.IsKProjective] (n : ℤ) :
    Function.Bijective (derivedMap k X Y n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨W, f, hf, he⟩ := refine_zero x h
    obtain ⟨g, hg⟩ := split_denominator (k := k) f
    have a := pre_pre f g x
    rw [he, map_zero] at a
    change 0 = (homClass k (g ≫ f)).comp x (zero_add n) at a
    rw [hg, DGExt.id_comp] at a
    exact a.symm
  · intro y
    obtain ⟨W, f, hf, a, ha⟩ := asDerived_of_fraction k y
    obtain ⟨g, ⟨hg⟩⟩ := lift_acyclic (𝟙 X) f
    refine ⟨pre k g n Y a, ?_⟩
    change asDerived ((homClass k g).comp a (zero_add n)) = y
    rw [asDerived_pre, ← ha, ← Category.assoc, ← Functor.map_comp,
      DerivedCategory.Q_map_eq_of_homotopy _ hg, CategoryTheory.Functor.map_id, Category.id_comp]

/- Composition with a quasi-isomorphism is bijective on classes from a K-projective `X`. -/
theorem post_bijective [X.IsKProjective] (f : Y ⟶ Z) [QuasiIso f] (n : ℤ) :
    Function.Bijective (fun a : DGExt k n X Y => a.comp (homClass k f) (add_zero n)) := by
  apply (Function.Bijective.of_comp_iff' (asDerived_projective (k := k) (X := X) (Y := Z) n) _).1
  have e : derivedMap k X Z n ∘ (fun a : DGExt k n X Y => a.comp (homClass k f) (add_zero n)) =
      (fun t => t ≫ (DerivedCategory.Q.map f)⟦n⟧') ∘ derivedMap k X Y n :=
    funext fun x => asDerived_post x f
  rw [e]
  exact Function.Bijective.comp ⟨fun _ _ he => (cancel_mono _).1 he,
    fun t => ⟨t ≫ inv ((DerivedCategory.Q.map f)⟦n⟧'), by simp⟩⟩ (asDerived_projective n)

variable (k) in
/- Precomposition with `f`, on Hom complexes. -/
def preMap (f : X ⟶ Y) (Z : CochainComplex A ℤ) : dgHomComplex k Y Z ⟶ dgHomComplex k X Z :=
  postMap (op Z) (Y := op Y) (Z := op X) (k := k)
    (Cochain.ofHom f) (by rw [dgDifferential_op, dgDifferential_linearHomComplex, δ_ofHom])

/- The map `preMap k f Z` sends `z` to the composite of `f` and `z`. -/
theorem preMap_apply (f : X ⟶ Y) (n : ℤ) (z : DGHom k n Y Z) :
    ((preMap k f Z).f n).hom z = dgComp k (Cochain.ofHom f : DGHom k 0 X Y) z (zero_add n) := by
  change dgComp k (C := (CochainComplex A ℤ)ᵒᵖ) (X := op Z) (Y := op Y) (Z := op X)
    z (Cochain.ofHom f) (add_zero n) = _
  rw [dgComp_op, mul_zero, Int.negOnePow_zero, one_smul]

/- Precomposition with a quasi-isomorphism is one on Hom complexes into K-injectives. -/
theorem preMap_quasiIso (f : X ⟶ Y) [QuasiIso f] (Z : CochainComplex A ℤ) [Z.IsKInjective] :
    QuasiIso (preMap k f Z) := by
  apply postMap_quasiIso
  intro n
  have he : ∀ a : DGExt k n (op Z) (op Y),
      a.comp (DGExt.mk (Cochain.ofHom f : DGHom k 0 (op Y) (op X))
        (by rw [dgDifferential_op, dgDifferential_linearHomComplex, δ_ofHom])) (add_zero n) =
      pre k f n Z a := by
    intro a
    obtain ⟨b, hb, rfl⟩ := a.exists_rep
    rw [DGExt.mk_comp_mk, pre, DGExt.compLeft_apply, homClass]
    erw [DGExt.mk_comp_mk]
    exact (show ∀ (x y : DGHom k n X Z) (hx : dgDifferential k n x = 0)
        (hy : dgDifferential k n y = 0), x = y → DGExt.mk x hx = DGExt.mk y hy from
      fun _ _ _ _ h => by subst h; rfl) _ _ _ _ (preMap_apply f n b)
  exact (congrArg Function.Bijective (funext he)).mpr (pre_bijective f n)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
