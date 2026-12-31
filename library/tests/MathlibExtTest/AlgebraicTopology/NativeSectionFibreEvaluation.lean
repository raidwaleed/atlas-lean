/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.NativeSectionFibreEvaluation

/-! On every section vertex, the fibre map followed by the fibre projection is the evaluation. -/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicTopology.NativeInitialSectionModels
open MathlibExt.AlgebraicTopology.SimplicialCovariantModels
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open scoped Simplicial

example {E B A : SSet} (p : E ⟶ B) (q : A ⟶ B) (x : A _⦋0⦌) (s : (sectionsOver p q) _⦋0⦌) :
    (pullback.fst p (SSet.const (baseVertex q x) : Δ[0] ⟶ B)).app _
      ((native_section_fibre_evaluation p q x).map.app _ s) = (sectionValue p q x).app _ s :=
  congrArg (fun (f : sectionsOver p q ⟶ E) => f.app _ s)
    (native_section_fibre_evaluation p q x).normalization
