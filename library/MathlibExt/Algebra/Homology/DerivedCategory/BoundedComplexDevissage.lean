/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import MathlibExt.CategoryTheory.Triangulated.IsHomBijective

/-!
# Dévissage of bounded complexes along their terms

A property of objects of the derived category which is stable under isomorphisms and extensions, and
which holds for the terms of a bounded complex placed in all degrees, holds for the complex
(`DerivedCategory.prop_of_bounded`). We deduce a criterion for an exact functor to be bijective on
graded morphisms between bounded complexes in the derived category
(`CategoryTheory.Functor.isHomBijective_mapDerivedCategory`).

The analogous statement for the homology objects of an object of the derived category is
`MathlibExt.BoundedDevissage.prop_of_finite`.
-/

public section

open CategoryTheory Limits Pretriangulated

universe t t' w w' v v' u u'

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Dévissage of bounded complexes.** -/
theorem prop_of_bounded (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
    (hP₀ : ∀ X, IsZero X → P X)
    (hP : ∀ T : Triangle (DerivedCategory C), T ∈ distTriang (DerivedCategory C) → P T.obj₁ →
      P T.obj₃ → P T.obj₂) (K : CochainComplex C ℤ) (a : ℤ) (m : ℕ)
    (hK : ∀ i, i < a ∨ a + m ≤ i → IsZero (K.X i))
    (hK' : ∀ i j, P (Q.obj ((HomologicalComplex.single C (.up ℤ) j).obj (K.X i)))) :
    P (Q.obj K) := by
  induction m generalizing K a with
  | zero =>
    have : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      ext i
      exact (hK i (by omega)).eq_of_src _ _
    exact hP₀ _ (Q.map_isZero this)
  | succ m ih =>
    let π : K ⟶ (HomologicalComplex.single C (.up ℤ) a).obj (K.X a) :=
      HomologicalComplex.mkHomToSingle (𝟙 _) fun i hi ↦
        (hK i (Or.inl (by rw [ComplexShape.up_Rel] at hi; omega))).eq_of_src _ _
    have hπa : IsIso (π.f a) := by
      rw [HomologicalComplex.mkHomToSingle_f, Category.id_comp]
      infer_instance
    have hπ₀ (i : ℤ) (hi : i ≠ a) :
        IsZero (((HomologicalComplex.single C (.up ℤ) a).obj (K.X a)).X i) :=
      HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
    have hπ (i : ℤ) : Epi (π.f i) := by
      by_cases hi : i = a
      · subst hi
        infer_instance
      · exact (hπ₀ i hi).epi _
    have : Epi π := HomologicalComplex.epi_of_epi_f π hπ
    let S : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have hSi (i : ℤ) := hS.map_of_exact (HomologicalComplex.eval C (.up ℤ) i)
    have h₁ : IsZero ((kernel π).X a) := by
      have h := (hSi a).mono_f
      have h' : (kernel.ι π).f a = 0 := by
        rw [← cancel_mono (π.f a), zero_comp, ← HomologicalComplex.comp_f, kernel.condition]
        rfl
      rw [IsZero.iff_id_eq_zero]
      refine (cancel_mono ((kernel.ι π).f a)).1 ?_
      rw [h', comp_zero, comp_zero]
    have h₂ (i : ℤ) (hi : i ≠ a) : IsIso ((kernel.ι π).f i) := by
      have h := (hSi i).mono_f
      have h' : Epi ((kernel.ι π).f i) := (hSi i).exact.epi_f ((hπ₀ i hi).eq_of_tgt _ _)
      exact isIso_of_mono_of_epi _
    refine hP _ (triangleOfSES_distinguished hS) (ih (kernel π) (a + 1) ?_ ?_) (hK' a a)
    · intro i hi
      by_cases h : i = a
      · subst h
        exact h₁
      · have := h₂ i h
        exact (hK i (by omega)).of_iso (asIso ((kernel.ι π).f i))
    · intro i j
      by_cases h : i = a
      · subst h
        exact hP₀ _ (Q.map_isZero ((HomologicalComplex.single C (.up ℤ) j).map_isZero h₁))
      · have := h₂ i h
        exact P.prop_of_iso (Q.mapIso ((HomologicalComplex.single C (.up ℤ) j).mapIso
          (asIso ((kernel.ι π).f i)))).symm (hK' i j)

/-- There are no morphisms of negative degree between objects in degree zero. -/
theorem subsingleton_singleFunctor_of_neg (X Y : C) {n : ℤ} (hn : n < 0) :
    Subsingleton ((singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) := by
  have h (f : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧) : f = 0 := by
    have := TStructure.t.isGE_shift ((singleFunctor C 0).obj Y) 0 n (0 - n)
    exact TStructure.t.zero f 0 (0 - n) (by omega)
  exact ⟨fun f g ↦ by rw [h f, h g]⟩

end DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Dévissage for exact functors.** An exact functor is bijective on graded morphisms between two
bounded complexes in the derived category as soon as it is for the terms of these complexes. -/
theorem isHomBijective_mapDerivedCategory (K L : CochainComplex C ℤ) (a b : ℤ) (m n : ℕ)
    (hK : ∀ i, i < a ∨ a + m ≤ i → IsZero (K.X i)) (hL : ∀ i, i < b ∨ b + n ≤ i → IsZero (L.X i))
    (h : ∀ i j, F.mapDerivedCategory.IsHomBijective
      ((DerivedCategory.singleFunctor C 0).obj (K.X i))
      ((DerivedCategory.singleFunctor C 0).obj (L.X j))) :
    F.mapDerivedCategory.IsHomBijective (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) := by
  have shift (X : C) (j : ℤ) : ((DerivedCategory.singleFunctor C 0).obj X)⟦-j⟧ ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single C (.up ℤ) j).obj X) :=
    ((DerivedCategory.singleFunctors C).shiftIso (-j) j 0 (by omega)).app X
  have h₁ (i : ℤ) : F.mapDerivedCategory.IsHomBijective
      ((DerivedCategory.singleFunctor C 0).obj (K.X i)) (DerivedCategory.Q.obj L) := by
    let P : ObjectProperty (DerivedCategory C) := fun Y ↦
      F.mapDerivedCategory.IsHomBijective ((DerivedCategory.singleFunctor C 0).obj (K.X i)) Y
    have : P.IsClosedUnderIsomorphisms := ⟨fun e hY ↦ hY.of_iso (Iso.refl _) e⟩
    exact DerivedCategory.prop_of_bounded P (fun Y hY ↦ isHomBijective_of_isZero_right _ _ hY)
      (fun T hT h₁ h₃ ↦ h₁.of_triangle_right hT h₃) L b n hL fun i' j ↦
        ((h i i').shift_right (-j)).of_iso (Iso.refl _) (shift _ j)
  let P : ObjectProperty (DerivedCategory C) := fun X ↦
    F.mapDerivedCategory.IsHomBijective X (DerivedCategory.Q.obj L)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e hX ↦ hX.of_iso e (Iso.refl _)⟩
  exact DerivedCategory.prop_of_bounded P (fun X hX ↦ isHomBijective_of_isZero_left _ hX _)
    (fun T hT h₁ h₃ ↦ h₁.of_triangle_left hT h₃) K a m hK fun i j ↦
      ((h₁ i).shift_left (-j)).of_iso (shift _ j) (Iso.refl _)

/-- An exact functor is bijective on graded morphisms between two objects in degree zero if it is
bijective on morphisms, and if the Ext groups of positive degree vanish on both sides. -/
theorem isHomBijective_singleFunctor [HasExt.{t} C] [HasExt.{t'} D] {X Y : C}
    (h₀ : Function.Bijective (F.map : (X ⟶ Y) → _))
    (h₁ : ∀ (n : ℕ) (e : Abelian.Ext.{t} X Y (n + 1)), e = 0)
    (h₂ : ∀ (n : ℕ) (e : Abelian.Ext.{t'} (F.obj X) (F.obj Y) (n + 1)), e = 0) :
    F.mapDerivedCategory.IsHomBijective ((DerivedCategory.singleFunctor C 0).obj X)
      ((DerivedCategory.singleFunctor C 0).obj Y) := by
  let G := F.mapDerivedCategory
  let e := F.mapDerivedCategorySingleFunctor 0
  refine isHomBijective_of_shift G fun n ↦ ?_
  have trans (n : ℤ) (h : Subsingleton ((DerivedCategory.singleFunctor D 0).obj (F.obj X) ⟶
      ((DerivedCategory.singleFunctor D 0).obj (F.obj Y))⟦n⟧)) :
      Subsingleton (G.obj ((DerivedCategory.singleFunctor C 0).obj X) ⟶
        G.obj (((DerivedCategory.singleFunctor C 0).obj Y)⟦n⟧)) :=
    @Equiv.subsingleton _ _ (Iso.homCongr (e.app X) ((G.commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (e.app Y))) h
  have of_subsingleton (n : ℤ) (h : Subsingleton ((DerivedCategory.singleFunctor C 0).obj X ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦n⟧))
      (h' : Subsingleton ((DerivedCategory.singleFunctor D 0).obj (F.obj X) ⟶
        ((DerivedCategory.singleFunctor D 0).obj (F.obj Y))⟦n⟧)) :
      Function.Bijective (G.map : ((DerivedCategory.singleFunctor C 0).obj X ⟶
        ((DerivedCategory.singleFunctor C 0).obj Y)⟦n⟧) → _) := by
    have := trans n h'
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  obtain hn | rfl | hn := lt_trichotomy n 0
  · exact of_subsingleton n (DerivedCategory.subsingleton_singleFunctor_of_neg X Y hn)
      (DerivedCategory.subsingleton_singleFunctor_of_neg _ _ hn)
  · refine G.bijective_map_of_iso (Iso.refl _) ((shiftFunctorZero (DerivedCategory C) ℤ).symm.app _)
      ?_
    have h : (G.map : ((DerivedCategory.singleFunctor C 0).obj X ⟶
        (DerivedCategory.singleFunctor C 0).obj Y) → _) ∘ (DerivedCategory.singleFunctor C 0).map =
          (Iso.homCongr (e.app X) (e.app Y)).symm ∘ (DerivedCategory.singleFunctor D 0).map ∘
            (F.map : (X ⟶ Y) → _) := by
      funext φ
      refine (Equiv.eq_symm_apply _).2 ?_
      refine (Iso.homCongr_apply _ _ _).trans ?_
      have h₃ := e.hom.naturality φ
      refine (congrArg (e.inv.app X ≫ ·) h₃).trans ?_
      exact Iso.inv_hom_id_app_assoc e X _
    rw [← Function.Bijective.of_comp_iff _ ((FullyFaithful.ofFullyFaithful
      (DerivedCategory.singleFunctor C 0)).map_bijective X Y), h]
    exact (Equiv.bijective _).comp (((FullyFaithful.ofFullyFaithful
      (DerivedCategory.singleFunctor D 0)).map_bijective _ _).comp h₀)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
    refine of_subsingleton _ ?_ ?_
    · have : Subsingleton (Abelian.Ext.{t} X Y (m + 1)) := ⟨fun a b ↦ by rw [h₁ m a, h₁ m b]⟩
      exact Abelian.Ext.homEquiv.symm.subsingleton
    · have : Subsingleton (Abelian.Ext.{t'} (F.obj X) (F.obj Y) (m + 1)) :=
        ⟨fun a b ↦ by rw [h₂ m a, h₂ m b]⟩
      exact Abelian.Ext.homEquiv.symm.subsingleton

end CategoryTheory.Functor
