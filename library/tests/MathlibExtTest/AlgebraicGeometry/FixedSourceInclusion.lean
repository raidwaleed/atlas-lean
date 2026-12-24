/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FixedSourceInclusion

/-! # Restriction of the fixed source inclusion to individual trivial characters -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj AlgebraicGeometry
open MathlibExt.AlgebraicGeometry IntegralChowChernModels AlgebraicWeightBundleModels
open TorusFixedSchemeModels DerivedTwoTermObstructionModels EquivariantDerivedObstructionModels
open FixedDerivedObstructionMaps EquivariantPerfectObstructionTheoryModels
open EquivariantVirtualClassModels WantedExt.AlgebraicGeometry.VirtualLocalizationSources

variable (X : Over base) [ModObj Gm X] (E : EquivariantPOT X) (F : SchemeData)
    (i : F.scheme ⟶ X) (hi : FixedPoint Gm X i) (W : FixedTerms E.terms i hi)
    (B : FixedBundleData E.terms i hi W)

local notation "φ" => actual_fixed_source_inclusion X E F i hi W B

/-- The summand selected in degree zero is included by its original bundle map. -/
example (j : {j // IsTrivialCharacter (W.degreeZero.character j)}) :
    letI := Fintype.ofFinite {j // IsTrivialCharacter (W.degreeZero.character j)}
    biproduct.ι (fun j : {j // IsTrivialCharacter (W.degreeZero.character j)} =>
        W.degreeZero.bundle j.val) j ≫ sourceZeroInclusion (fixedModel E.terms i hi W B) ≫
        (φ).map.f 0 = W.degreeZero.inclusion j.val ≫
          (Scheme.Modules.pullback i.left).map (sourceZeroInclusion E.terms.obstruction.model) := by
  classical
  erw [(actual_fixed_source_inclusion X E F i hi W B).zero]
  unfold WeightDecomposition.fixedInclusion
  erw [biproduct.ι_desc_assoc]

/-- The shifted source summand has no extra minus sign. -/
example (j : {j // IsTrivialCharacter (W.negative.character j)}) :
    letI := Fintype.ofFinite {j // IsTrivialCharacter (W.negative.character j)}
    biproduct.ι (fun j : {j // IsTrivialCharacter (W.negative.character j)} =>
        W.negative.bundle j.val) j ≫ sourceNegativeInclusion (fixedModel E.terms i hi W B) ≫
        (φ).map.f (-1) = W.negative.inclusion j.val ≫
          (Scheme.Modules.pullback i.left).map
            (sourceNegativeInclusion E.terms.obstruction.model) := by
  classical
  erw [(actual_fixed_source_inclusion X E F i hi W B).negative]
  unfold WeightDecomposition.fixedInclusion
  erw [biproduct.ι_desc_assoc]
