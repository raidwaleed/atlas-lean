/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Lifting lemmas for K-projective complexes

A map from a K-projective complex with projective terms lifts through a degreewise epimorphic
quasi-isomorphism (`CochainComplex.IsKProjective.exists_lift`). We describe the morphisms from a
K-projective complex in the derived category (`DerivedCategory.Q_map_eq_iff_of_isKProjective`,
`DerivedCategory.exists_Q_map_eq_of_isKProjective`,
`DerivedCategory.subsingleton_shift_iff_of_isKProjective`).
-/

@[expose] public section

open CategoryTheory Limits CochainComplex.HomComplex

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The mapping cocone of an identity is contractible. -/
noncomputable def mappingCocone.homotopyToZeroOfId (K : CochainComplex C ℤ) :
    Homotopy (𝟙 (mappingCocone (𝟙 K))) 0 :=
  (Homotopy.ofEq ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map_id _).symm).trans
    (((mappingCone.homotopyToZeroOfId K).shift (-1)).trans (Homotopy.ofEq (by
      exact (CategoryTheory.shiftFunctor (CochainComplex C ℤ) (-1 : ℤ)).map_zero _ _)))

/-- A map from a K-projective complex with projective terms lifts through a degreewise epimorphic
quasi-isomorphism. -/
theorem IsKProjective.exists_lift {K X Y : CochainComplex C ℤ} [K.IsKProjective]
    [∀ i, Projective (K.X i)] (f : K ⟶ Y) (q : X ⟶ Y) [QuasiIso q] [∀ i, Epi (q.f i)] :
    ∃ g : K ⟶ X, g ≫ q = f := by
  let := HasDerivedCategory.standard C
  obtain ⟨g₀, ⟨h⟩⟩ : ∃ g₀ : K ⟶ X, Nonempty (Homotopy f (g₀ ≫ q)) := by
    let i := DerivedCategory.quotientCompQhIso C
    obtain ⟨g, hg⟩ := (Qh_map_bijective K ((HomotopyCategory.quotient _ _).obj X)).surjective
      (i.hom.app K ≫ DerivedCategory.Q.map f ≫ inv (DerivedCategory.Q.map q) ≫ i.inv.app X)
    obtain ⟨g₀, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
    refine ⟨g₀, ⟨HomotopyCategory.homotopyOfEq _ _ ((Qh_map_bijective K
      ((HomotopyCategory.quotient _ _).obj Y)).injective ?_)⟩⟩
    have hf := i.hom.naturality f
    have hq := i.inv.naturality q
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hg, Category.assoc,
      Category.assoc, Category.assoc]
    refine Eq.trans ?_ (congrArg (fun φ ↦ i.hom.app K ≫ DerivedCategory.Q.map f ≫
      inv (DerivedCategory.Q.map q) ≫ φ) hq)
    rw [IsIso.inv_hom_id_assoc]
    refine (cancel_mono (i.hom.app Y)).1 (hf.trans ?_)
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    exact (congrArg _ (Category.comp_id _)).symm
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ h
  let z' : Cochain K X (-1) := Cochain.mk fun a b hab ↦ Projective.factorThru (z.v a b hab) (q.f b)
  have hz' : z'.comp (Cochain.ofHom q) (add_zero (-1)) = z := by
    refine Cochain.ext _ _ fun a b hab ↦ ?_
    rw [Cochain.comp_v _ _ (add_zero (-1)) a b b hab (add_zero b), Cochain.ofHom_v]
    exact Projective.factorThru_comp _ _
  have hc : δ 0 1 (Cochain.ofHom g₀ + δ (-1) 0 z') = 0 := by
    rw [δ_add, δ_ofHom, δ_δ, add_zero]
  refine ⟨(Cocycle.mk _ 1 (zero_add 1) hc).homOf, Cochain.ofHom_injective ?_⟩
  rw [hz, ← hz', Cochain.ofHom_comp, Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.mk_coe,
    Cochain.add_comp, ← Cochain.ofHom_comp, add_comm, δ_comp_ofHom]

end CochainComplex

/-! ### Morphisms from K-projective complexes -/

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {K L : CochainComplex C ℤ} [K.IsKProjective]

/-- Two morphisms from a K-projective complex have the same image in the derived category if and
only if they are homotopic. -/
theorem Q_map_eq_iff_of_isKProjective (φ ψ : K ⟶ L) :
    Q.map φ = Q.map ψ ↔ Nonempty (Homotopy φ ψ) := by
  have h (φ : K ⟶ L) : Q.map φ = (quotientCompQhIso C).inv.app K ≫
      Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map φ) ≫ (quotientCompQhIso C).hom.app L :=
    (NatIso.naturality_1 (quotientCompQhIso C) φ).symm
  rw [h, h, cancel_epi, cancel_mono]
  constructor
  · intro h'
    exact ⟨HomotopyCategory.homotopyOfEq _ _
      ((CochainComplex.IsKProjective.Qh_map_bijective K _).injective h')⟩
  · rintro ⟨h'⟩
    exact congrArg _ (HomotopyCategory.eq_of_homotopy _ _ h')

/-- Every morphism in the derived category from a K-projective complex is the image of a morphism of
complexes. -/
theorem exists_Q_map_eq_of_isKProjective (f : Q.obj K ⟶ Q.obj L) : ∃ φ : K ⟶ L, Q.map φ = f := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient C (.up ℤ)).obj L)).surjective
      ((quotientCompQhIso C).hom.app K ≫ f ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective g
  refine ⟨φ, (NatIso.naturality_1 (quotientCompQhIso C) φ).symm.trans ?_⟩
  refine (congrArg (fun z ↦ (quotientCompQhIso C).inv.app K ≫ z ≫
    (quotientCompQhIso C).hom.app L) hg).trans ?_
  simp

/-- The morphisms of degree `n` in the derived category from a K-projective complex vanish if and
only if every cocycle of degree `n` is a coboundary. -/
theorem subsingleton_shift_iff_of_isKProjective (n : ℤ) :
    Subsingleton (Q.obj K ⟶ (Q.obj L)⟦n⟧) ↔ ∀ z : Cocycle K L n, z ∈ coboundaries K L n := by
  have h (z : Cocycle K L n) : z ∈ coboundaries K L n ↔
      Q.map (Cocycle.equivHomShift.symm z) = Q.map (0 : K ⟶ L⟦n⟧) := by
    rw [← CohomologyClass.toHom_mk_eq_zero_iff, CohomologyClass.toHom_mk,
      HomotopyCategory.quotient_map_eq_zero_iff, Q_map_eq_iff_of_isKProjective]
  let e : Q.obj (L⟦n⟧) ≅ (Q.obj L)⟦n⟧ := (Q.commShiftIso n).app L
  constructor
  · intro h' z
    rw [h, ← cancel_mono e.hom]
    exact Subsingleton.elim _ _
  · intro h'
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    obtain ⟨φ, hφ⟩ := exists_Q_map_eq_of_isKProjective (f ≫ e.inv)
    have h₁ := (h (Cocycle.equivHomShift φ)).1 (h' _)
    rw [AddEquiv.symm_apply_apply, hφ, Functor.map_zero] at h₁
    rw [← cancel_mono e.inv, h₁, zero_comp]

end DerivedCategory
