/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.AlgebraicGeometry.AffineSpace
import MathlibExt.AlgebraicGeometry.AffineAnalyticCartanB
import MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
import MathlibExt.AlgebraicGeometry.SmoothAffineAnalyticRealization

/-!
# Tests for Cartan's theorem B on smooth affine schemes

Finite free modules are finitely presented, so on the analytification of every smooth affine scheme
their cohomology vanishes in positive degrees; the affine line is an example. In degree zero there
are nonzero classes as soon as there is a complex point. In a short exact sequence of modules whose
first term is finitely presented, global sections of the last term lift.
-/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted

attribute [local instance] HasDerivedCategory.standard

/-! ### Finite free modules -/

section

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]

/-- A finite free module is the cokernel of a map from the free module on the empty type. -/
private def freePresentation (I : Type) :
    (SheafOfModules.free (R := holomorphicRingSheaf X d) I).Presentation :=
  SheafOfModules.presentationOfIsCokernelFree (ι := PEmpty) 0 (𝟙 _) zero_comp
    (CokernelCofork.IsColimit.ofId _ rfl)

private theorem isFinitePresentation_free (I : Type) [Finite I] :
    SheafOfModules.IsFinitePresentation (SheafOfModules.free (R := holomorphicRingSheaf X d) I) :=
  ⟨(freePresentation X d I).quasicoherentData, ⟨fun _ ↦
    { isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
      isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty)⟩ }⟩⟩

end

/-- The cohomology of finite free holomorphic modules vanishes in positive degrees, for the
constructed realization of a smooth affine scheme. -/
example (X : ComplexScheme) (d : ℕ) [IsAffine X.left] [SmoothOfRelativeDimension d X.hom]
    (I : Type) [Finite I] (n : ℕ) (hn : 0 < n) :
    letI _atlas : AnalyticManifold X d := (smoothAffineAnalyticRealization X d).1
    Subsingleton (((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        (SheafOfModules.unit (holomorphicRingSheaf X d))) ⟶
      ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj (SheafOfModules.free I))
        ⟦(n : ℤ)⟧) := by
  let _atlas : AnalyticManifold X d := (smoothAffineAnalyticRealization X d).1
  let _regular : RegularFunctions X d := (smoothAffineAnalyticRealization X d).2
  have := isFinitePresentation_free X d I
  exact positive_cohomology_subsingleton X d _ n hn

open scoped AlgebraicGeometry in
private abbrev line : ComplexScheme := Over.mk (𝔸(Fin 1; Spec (.of ℂ)) ↘ Spec (.of ℂ))

open scoped AlgebraicGeometry in
private local instance : IsAffine line.left := inferInstanceAs (IsAffine 𝔸(Fin 1; Spec (.of ℂ)))

private local instance : SmoothOfRelativeDimension 1 line.hom :=
  AffineSpace.smoothOfRelativeDimension_of_card_eq (n := Fin 1) _ (by simp)

/-- On the affine line, every first cohomology class of a finitely presented module vanishes. -/
example [AnalyticManifold line 1] [RegularFunctions line 1] (M : AnalyticModules line 1)
    [SheafOfModules.IsFinitePresentation M]
    (ξ : ((DerivedCategory.singleFunctor (AnalyticModules line 1) 0).obj
        (SheafOfModules.unit (holomorphicRingSheaf line 1))) ⟶
      ((DerivedCategory.singleFunctor (AnalyticModules line 1) 0).obj M)⟦((1 : ℕ) : ℤ)⟧) :
    ξ = 0 :=
  (positive_cohomology_subsingleton line 1 M 1 one_pos).elim _ _

/-! ### Degree zero -/

/-- The degree must be positive: in degree zero the structure module has nonzero classes as soon as
there is a complex point. -/
example (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d] (p : space X) :
    ¬ Subsingleton (((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        (SheafOfModules.unit (holomorphicRingSheaf X d))) ⟶
      ((DerivedCategory.singleFunctor (AnalyticModules X d) 0).obj
        (SheafOfModules.unit (holomorphicRingSheaf X d)))⟦((0 : ℕ) : ℤ)⟧) := by
  intro h
  have : HasExt (AnalyticModules X d) := hasExt_of_hasDerivedCategory _
  let O := SheafOfModules.unit (holomorphicRingSheaf X d)
  have h₁ : Subsingleton (Abelian.Ext O O 0) := Abelian.Ext.homEquiv.subsingleton
  have h₂ : 𝟙 O = 0 := (Abelian.Ext.mk₀_bijective O O).1 (h₁.elim _ _)
  have h₃ : (1 : (holomorphicRingSheaf X d).obj.obj (op ⊤)) = 0 :=
    congr(($h₂).val.app (op ⊤) (1 : (holomorphicRingSheaf X d).obj.obj (op ⊤)))
  have h₄ := congrArg (valueAt X d p ⊤ trivial) h₃
  rw [map_one, map_zero] at h₄
  exact one_ne_zero h₄

/-! ### Exactness of global sections -/

/-- Global sections of a quotient by a finitely presented module lift. -/
example (X : ComplexScheme) (d : ℕ) [IsAffine X.left] [SmoothOfRelativeDimension d X.hom]
    [AnalyticManifold X d] [RegularFunctions X d] {S : ShortComplex (AnalyticModules X d)}
    (hS : S.ShortExact) [SheafOfModules.IsFinitePresentation S.X₁]
    (s : SheafOfModules.unit (holomorphicRingSheaf X d) ⟶ S.X₃) :
    ∃ t : SheafOfModules.unit (holomorphicRingSheaf X d) ⟶ S.X₂, t ≫ S.g = s := by
  have : HasExt (AnalyticModules X d) := hasExt_of_hasDerivedCategory _
  have h₁ := positive_cohomology_subsingleton X d S.X₁ 1 one_pos
  have h₂ : Subsingleton (Abelian.Ext (SheafOfModules.unit (holomorphicRingSheaf X d)) S.X₁ 1) :=
    Abelian.Ext.homEquiv.subsingleton
  obtain ⟨t, ht⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS (Abelian.Ext.mk₀ s)
    (zero_add 1) (h₂.elim _ _)
  obtain ⟨t, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 t
  refine ⟨t, (Abelian.Ext.mk₀_bijective _ _).1 ?_⟩
  rw [← ht, Abelian.Ext.mk₀_comp_mk₀]
