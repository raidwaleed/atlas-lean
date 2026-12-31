/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.NativeInitialSectionModels

/-!
# The fibre map of the whole section evaluation

A section simplex over `q` lies over `q` in every simplicial degree, so its evaluation at a
vertex `x` lies over the constant base vertex `q x`. The evaluation therefore factors through
the actual fibre of `p` at that vertex, by the universal property of the pullback.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicTopology.NativeInitialSectionModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open CategoricalCocartesianSections SimplicialCovariantModels
open scoped Simplicial

universe u

/-- Construct the native fibre map of the fixed whole section evaluation. -/
def native_section_fibre_evaluation {E B A : SSet.{u}}
    (p : E ⟶ B) (q : A ⟶ B) (x : A _⦋0⦌) : SectionFibreEvaluation p q x where
  map := pullback.lift (sectionValue p q x) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    ext n ⟨a, ha⟩
    have hs : IsSectionSimplexOver p q n a := ha
    exact (hs.1 n (𝟙 n) (A.map (n.unop.const ⦋0⦌ 0).op x)).trans
      (NatTrans.naturality_apply q (n.unop.const ⦋0⦌ 0).op x))
  normalization := pullback.lift_fst _ _ _

end MathlibExt.AlgebraicTopology.NativeInitialSectionModels
