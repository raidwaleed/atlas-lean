/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusAcyclicTerms
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition

/-!
# Composition of bounded-below right-derived functors

Let `F : C → D` and `G : D → E` be additive functors between abelian categories,
with enough injectives in `C` and `D` and chosen derived categories. The native
right-derived universal property gives a comparison
`R(G ∘ F) → RG ∘ RF`, whose unit equation contains the two original units.

If `G` is left exact and every `F(I)` is `G`-acyclic for injective objects `I`
of `C`, this comparison is invertible. The acyclic-term criterion applies to
the literal `F`-image of a bounded-below injective complex. The native bounded
injective model then transfers invertibility to every object of the derived
category. No preservation of injective objects by `F` is assumed.

This comparison identifies derived composites. It does not construct a
spectral sequence or identify its pages and edge maps.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC wC uD vD wD uE vE wE

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- The composition comparison is the native right-derived comparison for the
two termwise cochain functors and their original bounded-derived units. -/
def rightDerivedFunctorPlusComp :
    (F ⋙ G).rightDerivedFunctorPlus ⟶
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  natTransOfIsRightDerivedFunctorComp (Iso.refl _)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit

/-- The composite unit factors through the two original derived units. -/
@[reassoc]
theorem rightDerivedFunctorPlusComp_fac_app (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (F.rightDerivedFunctorPlusComp G).app (DerivedCategory.Plus.Q.obj K) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  simpa only [rightDerivedFunctorPlusComp, Iso.refl_inv, NatTrans.id_app,
    Functor.map_id, Category.id_comp] using
    comp_natTransOfIsRightDerivedFunctorComp_app (Iso.refl _)
      DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
      G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit K

/-- The original termwise image of a bounded-below injective complex has
invertible `G`-unit when `F` sends injective objects to `G`-acyclic objects. -/
theorem isIso_rightDerivedFunctorPlusUnit_map_injective_of_acyclic_images
    [PreservesFiniteLimits G]
    (hFG : ∀ (I : C), Injective I →
      ∀ r : ℕ, IsZero ((G.rightDerived (r + 1)).obj (F.obj I)))
    (I : CochainComplex.Plus (InjectiveObject C)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app
      (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))) := by
  apply G.isIso_rightDerivedFunctorPlusUnit_of_acyclic_terms
  intro i r
  exact hFG ((InjectiveObject.ι C).obj (I.obj.X i)) inferInstance r

/-- On a bounded-below injective complex, all three required unit isomorphisms
are proved: two by the native injective model and one by acyclic terms. -/
theorem isIso_rightDerivedFunctorPlusComp_on_injective_complex
    [PreservesFiniteLimits G]
    (hFG : ∀ (I : C), Injective I →
      ∀ r : ℕ, IsZero ((G.rightDerived (r + 1)).obj (F.obj I)))
    (I : CochainComplex.Plus (InjectiveObject C)) :
    IsIso ((F.rightDerivedFunctorPlusComp G).app
      (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))) := by
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  letI := F.isIso_rightDerivedFunctorPlusUnit_map_injective_of_acyclic_images G hFG I
  exact isIso_natTransOfIsRightDerivedFunctorComp_app (Iso.refl _)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) F.rightDerivedFunctorPlusUnit
    G.rightDerivedFunctorPlusUnit (F ⋙ G).rightDerivedFunctorPlusUnit K

/-- The standard injective-to-acyclic hypothesis makes the composition
comparison invertible on every bounded-below derived object. -/
theorem isIso_rightDerivedFunctorPlusComp_app_of_acyclic_images
    [PreservesFiniteLimits G]
    (hFG : ∀ (I : C), Injective I →
      ∀ r : ℕ, IsZero ((G.rightDerived (r + 1)).obj (F.obj I)))
    (X : DerivedCategory.Plus C) :
    IsIso ((F.rightDerivedFunctorPlusComp G).app X) := by
  obtain ⟨b, hb⟩ := X.property
  letI : X.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff X b).1 hb
  obtain ⟨I, hI, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso X b
  letI := hI
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  let L := (F ⋙ G).rightDerivedFunctorPlus
  let R := F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus
  letI : IsIso ((F.rightDerivedFunctorPlusComp G).app (DerivedCategory.Plus.Q.obj K)) :=
    F.isIso_rightDerivedFunctorPlusComp_on_injective_complex G hFG I
  have h : L.map e.hom ≫ (F.rightDerivedFunctorPlusComp G).app X =
      (F.rightDerivedFunctorPlusComp G).app (DerivedCategory.Plus.Q.obj K) ≫ R.map e.hom :=
    (F.rightDerivedFunctorPlusComp G).naturality e.hom
  letI : IsIso (L.map e.hom ≫ (F.rightDerivedFunctorPlusComp G).app X) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (L.map e.hom) ((F.rightDerivedFunctorPlusComp G).app X)

/-- The resulting natural isomorphism has the native comparison as its hom. -/
def rightDerivedFunctorPlusCompIsoOfAcyclicImages
    [PreservesFiniteLimits G]
    (hFG : ∀ (I : C), Injective I →
      ∀ r : ℕ, IsZero ((G.rightDerived (r + 1)).obj (F.obj I))) :
    (F ⋙ G).rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  NatIso.ofComponents (fun X => by
    letI := F.isIso_rightDerivedFunctorPlusComp_app_of_acyclic_images G hFG X
    exact asIso ((F.rightDerivedFunctorPlusComp G).app X))
    (fun f => (F.rightDerivedFunctorPlusComp G).naturality f)

@[simp]
theorem rightDerivedFunctorPlusCompIsoOfAcyclicImages_hom
    [PreservesFiniteLimits G]
    (hFG : ∀ (I : C), Injective I →
      ∀ r : ℕ, IsZero ((G.rightDerived (r + 1)).obj (F.obj I))) :
    (F.rightDerivedFunctorPlusCompIsoOfAcyclicImages G hFG).hom =
      F.rightDerivedFunctorPlusComp G := rfl

end CategoryTheory.Functor
