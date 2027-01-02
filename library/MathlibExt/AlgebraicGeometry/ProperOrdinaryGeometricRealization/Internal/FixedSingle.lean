/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FixedComparison
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CoveringVanishing

/-!
# Derived comparison for complexes with acyclic terms

Higher Ext vanishing from a fixed object implies that its maps in the homotopy category
compute the derived maps to any bounded complex whose terms have this vanishing. Hence maps
from the fixed object see a quasi-isomorphism from such a complex to a K-injective one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Abelian
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
open HomologicalComplex

universe u v w w'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A]
    (X Y : A)

/- The object `X` in degree `0`, in the homotopy category. -/
abbrev test (X : A) := (HomotopyCategory.singleFunctor A 0).obj X

private theorem same_degree : At DerivedCategory.Qh (test X) (test Y) := by
  let F := HomotopyCategory.singleFunctor A 0
  let G := DerivedCategory.Qh (C := A)
  have hF : F.Full := inferInstanceAs (CochainComplex.singleFunctor A 0 ⋙
    HomotopyCategory.quotient A (.up ℤ)).Full
  let e := (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor A 0)).ofIso
    (DerivedCategory.singleFunctorIsoCompQh A 0)
  have : (F ⋙ G).Faithful := e.faithful
  have : (F ⋙ G).Full := e.full
  constructor
  · intro a b hab
    obtain ⟨u, rfl⟩ := F.map_surjective (X := X) (Y := Y) a
    obtain ⟨v, rfl⟩ := F.map_surjective (X := X) (Y := Y) b
    exact congrArg F.map ((F ⋙ G).map_injective (a₁ := u) (a₂ := v) hab)
  · intro f
    obtain ⟨u, rfl⟩ := (F ⋙ G).map_surjective (X := X) (Y := Y) f
    exact ⟨F.map u, rfl⟩

omit [HasDerivedCategory A] in
private theorem homotopy_zero (j : ℤ) (hj : j ≠ 0)
    (f : test X ⟶ (HomotopyCategory.singleFunctor A j).obj Y) : f = 0 := by
  let G := HomotopyCategory.quotient A (.up ℤ)
  obtain ⟨u, rfl⟩ := G.map_surjective (X := (single A (.up ℤ) 0).obj X)
    (Y := (single A (.up ℤ) j).obj Y) f
  have hu : u = 0 := by
    apply from_single_hom_ext
    exact (isZero_single_obj_X (.up ℤ) j Y 0 hj.symm).eq_of_tgt _ _
  rw [hu, G.map_zero]

variable [HasExt.{w} A] (h : ∀ (n : ℕ), 0 < n → ∀ x : Ext.{w} X Y n, x = 0)

include h in
/- Without higher extensions, derived maps from `X` to `Y` in a nonzero degree vanish. -/
theorem derived_zero (j : ℤ) (hj : j ≠ 0)
    (f : (DerivedCategory.singleFunctor A 0).obj X ⟶ (DerivedCategory.singleFunctor A j).obj Y) :
    f = 0 := by
  rcases hj.lt_or_gt with hj | hj
  · let n := (-j).toNat
    have hn : 0 < n := by omega
    let e := ((DerivedCategory.singleFunctors A).shiftIso (n : ℤ) j 0 (by omega)).app Y
    let a : Ext.{w} X Y n := Ext.homEquiv.symm (f ≫ e.inv)
    have he : f ≫ e.inv = 0 := by
      have ht : a.hom = f ≫ e.inv := Ext.homEquiv.apply_symm_apply _
      rw [← ht, h n hn a, Ext.zero_hom]
    exact (cancel_mono e.inv).1 (he.trans zero_comp.symm)
  · exact (DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE
      ((CochainComplex.singleFunctor A 0).obj X) ((CochainComplex.singleFunctor A j).obj Y)
      0 j hj).elim _ _

include h in
private theorem at_single (j : ℤ) : At DerivedCategory.Qh (test X)
    ((HomotopyCategory.singleFunctor A j).obj Y) := by
  by_cases hj : j = 0
  · subst j
    exact same_degree X Y
  refine ⟨fun a b _ => (homotopy_zero X Y j hj a).trans (homotopy_zero X Y j hj b).symm, ?_⟩
  intro f
  let e₁ := (DerivedCategory.singleFunctorIsoCompQh A 0).app X
  let e₂ := (DerivedCategory.singleFunctorIsoCompQh A j).app Y
  have he := derived_zero X Y h j hj (e₁.hom ≫ f ≫ e₂.inv)
  refine ⟨0, ?_⟩
  rw [Functor.map_zero, ← cancel_epi e₁.hom, ← cancel_mono e₂.inv, Category.assoc,
    Category.assoc, he, zero_comp, comp_zero]

include h in
/- The single complex on `Y` computes maps from `X`, if there are no higher extensions. -/
theorem single_computes (j : ℤ) : Computes (test X) ((single A (.up ℤ) j).obj Y) := by
  intro n
  let e := ((HomotopyCategory.singleFunctors A).shiftIso n (j - n) j (by omega)).app Y
  exact retract DerivedCategory.Qh (test X) (Retract.ofIso e) (at_single X Y h _)

section Maps

variable {V W : CochainComplex A ℤ} (s : V ⟶ W)

omit [HasExt A] in
/- If `V` computes maps from `X`, composition with `s` is bijective on homotopy classes. -/
theorem computes_iff [QuasiIso s] [W.IsKInjective] (hV : Computes (test X) V) (i : ℤ) :
    let G := HomotopyCategory.quotient A (.up ℤ)
    Function.Bijective (fun f : test X ⟶ (G.obj V)⟦i⟧ => f ≫ (G.map s)⟦i⟧') := by
  let G := HomotopyCategory.quotient A (.up ℤ)
  have hW : At DerivedCategory.Qh (test X) ((G.obj W)⟦i⟧) :=
    retract _ _ (Retract.ofIso ((G.commShiftIso i).app W).symm)
      (CochainComplex.IsKInjective.Qh_map_bijective _ (W⟦i⟧))
  have hs : IsIso (DerivedCategory.Qh.map (G.map s)) := by
    apply (isIso_comp_right_iff _ ((DerivedCategory.quotientCompQhIso A).hom.app W)).1
    rw [DerivedCategory.quotientCompQhIso_hom_naturality]
    infer_instance
  let t := (G.map s)⟦i⟧'
  let F := DerivedCategory.Qh (C := A)
  have ht : IsIso (F.map t) := by
    apply (isIso_comp_right_iff (F.map t) ((F.commShiftIso i).hom.app _)).1
    rw [show t = _ from rfl, Functor.commShiftIso_hom_naturality]
    infer_instance
  constructor
  · intro f g e
    apply (hV i).1
    rw [← cancel_mono (F.map t), ← F.map_comp, ← F.map_comp]
    exact congrArg F.map e
  · intro f
    obtain ⟨g, hg⟩ := (hV i).2 (F.map f ≫ inv (F.map t))
    refine ⟨g, hW.1 ?_⟩
    change F.map (g ≫ t) = F.map f
    rw [F.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end Maps

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FixedComparison
