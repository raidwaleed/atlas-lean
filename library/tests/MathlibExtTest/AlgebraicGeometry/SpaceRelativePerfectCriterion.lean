/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SpaceRelativePerfectCriterion

/-! # Extracting chart witnesses in the two directions of the relative-perfect criterion -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources
  (RelativePerfectComplex PseudoCoherentResolution restrictedTensorComplex)

universe u

variable (O : ∀ S : Scheme.{u}, EtaleStructureSource S) [SourceTheory.{u}]
  (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (T : FamilyTest D)
  (E : Derived (familySpace D T)) (U : EtaleChart (familySpace D T)) (x : U.scheme)

example (h : IsCanonicalRelativelyPerfect L J R D T E) :
    ∃ C : RelativeAffineChart T, ∃ f : C.chart ⟶ U, x ∈ Set.range f.schemeMap ∧
      ∃ V : RelativePerfectComplex C.coefficient,
        Nonempty ((affineRestriction L R C).obj E ≅ associatedEtaleDerived (J C.B) V.complex) :=
  (native_space_relative_perfect_criterion O L J R D T E).mp h U x

example (h : IsRelativelyPerfect L J R D T E) :
    ∃ C : RelativeAffineChart T, ∃ f : C.chart ⟶ U, x ∈ Set.range f.schemeMap ∧
      ∃ K : CochainComplex (ModuleCat.{u} C.B) ℤ,
        Nonempty ((affineRestriction L R C).obj E ≅ associatedEtaleDerived (J C.B) K) ∧
        ∃ (P : PseudoCoherentResolution C.B K) (l : ℤ), ∀ M,
          (restrictedTensorComplex C.coefficient P M).ExactAt (l - 1) := by
  obtain ⟨C, f, hx, K, ⟨P, l, _, ht⟩, e⟩ :=
    (native_space_relative_perfect_criterion O L J R D T E).mpr h U x
  exact ⟨C, f, hx, K, e, P, l, fun M => (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    (ht M _ (.inl (by omega)))⟩
