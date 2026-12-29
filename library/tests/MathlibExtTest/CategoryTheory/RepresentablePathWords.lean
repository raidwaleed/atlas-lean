/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.RepresentablePathWords

/-!
# Degree zero and the Koszul sign for diagonal paths

For a DG category over a field, check the value of the module in bar degree zero
and the action of a degree-one arrow on a middle word of degree `-1`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
open CochainComplex.HomComplex

universe u

variable {k : Type u} [Field k] (C : DGCat k)

/-- For a DG category over a field, the module of a single vertex is pointwise
isomorphic to its enveloping representable. -/
noncomputable example (z : C) (x : (enveloping C C)ᵒᵖ) :
    let v : PathVertices C 0 := ⟨[z], rfl⟩
    ((dg_free_diagonal_system k C).free 0 v).module.toEnrichedFunctor.obj x ≅
      (pathRepresentable v).toEnrichedFunctor.obj x := by
  intro v
  exact (((dg_free_diagonal_system k C).free 0 v).valueIso x) ≪≫
    (λ_ ((pathRepresentable v).toEnrichedFunctor.obj x))

/-- For any bar path in a DG category over a field, a degree-one arrow acts on a
tensor of a middle word of degree `-1` and a representable vector of any degree
by the negative of its action on the representable factor. -/
example {n : ℕ} (v : PathVertices C n) (x y : (enveloping C C)ᵒᵖ)
    (a : DGHom k 1 x y) (m : (middleComplex v).X (-1)) (j : ℤ)
    (w : ((pathRepresentable v).toEnrichedFunctor.obj x).X j) :
    let F := (dg_free_diagonal_system k C).free n v
    let R := (pathRepresentable v).toEnrichedFunctor
    ((F.valueIso y).hom.f j)
      (((F.module.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v (-1 + j) j (by omega))
        (((F.valueIso x).inv.f (-1 + j)) (tensorElement (middleComplex v) (R.obj x) rfl m w))) =
      -tensorElement (middleComplex v) (R.obj y) (r := j) (by omega) m
        (((R.dgMap 1 a : Cochain _ _ 1).v j (j + 1) rfl) w) := by
  simpa only [one_mul, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul] using
    ((dg_free_diagonal_system k C).free n v).action x y 1 (-1) j (-1 + j) j rfl
      (by omega) a m w
