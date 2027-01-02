/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SliceModuleExtension
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCochainAdjunction

/-!
# K-injective complexes under a right adjoint with exact left adjoint

Maps from acyclic complexes to the right adjoint vanish up to homotopy. The proof transposes
both the cocycle and its primitive by the cochain Hom adjunction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
open CochainComplex CochainComplex.HomComplex

universe u v w

variable {A : Type u} {B : Type w} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Additive] (h : F ⊣ G) {Y : CochainComplex B ℤ}

include h in
private theorem kInjective_of_exact [F.Additive] [F.PreservesHomology] [Y.IsKInjective] :
    CochainComplex.IsKInjective (applied G Y) where
  nonempty_homotopy_zero {X} f hX := by
    have hA : (applied F X).Acyclic := by
      intro i
      have h' : ((HomologicalComplex.shortComplexFunctor A (.up ℤ) i).obj X).Exact := hX i
      exact h'.map_of_preservesLeftHomologyOf F
    obtain ⟨a, ha⟩ := (DGCochainAdjunction.equiv h X Y 0).surjective
      (Cochain.ofHom f)
    have hd : δ 0 1 a = 0 := by
      apply (DGCochainAdjunction.equiv h X Y 1).injective
      rw [map_zero]
      exact (equiv_d h a).symm.trans (by rw [ha, δ_ofHom])
    let z := Cocycle.mk a 1 (by omega) hd
    obtain ⟨b, hb⟩ := CochainComplex.IsKInjective.eq_δ_of_cocycle z hA (-1) (by omega)
    refine ⟨(Cochain.equivHomotopy _ _).symm
      ⟨DGCochainAdjunction.equiv h X Y (-1) b, ?_⟩⟩
    rw [Cochain.ofHom_zero, add_zero, ← ha]
    have e := equiv_d h b
    rw [neg_add_cancel] at e
    rw [e, hb]
    rfl

include h in
/- The right adjoint `G` preserves K-injective complexes if `F` preserves monomorphisms. -/
theorem kInjective_of_mono [F.PreservesMonomorphisms] [Y.IsKInjective] :
    CochainComplex.IsKInjective (applied G Y) := by
  obtain ⟨ha, he⟩ := exact_left F h
  exact kInjective_of_exact h

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension
