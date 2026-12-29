/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGRelativeCYCospanCyclicData

open CategoryTheory Limits
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.CategoryTheory.DGRelativeCYCospanGluing
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.RelativeCyclicGluing
open WantedExt.AlgebraicGeometry.DGRelativeCYDiagramLedgerWanted

universe u
variable {k : Type u} [Field k] (P : Cospan (k := k)) (S : NegativeTraceSystem k)
  (n : ℤ) (D : ModuleData P S n)

-- Both splittings send the common summand to its prescribed position.
example : (S.map D.AB.inr).map ≫ (relative_cy_cospan_cyclic_data k P S n D).left.iso.hom =
    biprod.inr :=
  (relative_cy_cospan_cyclic_data k P S n D).left.inr_eq

example : (S.map D.BC.inl).map ≫ (relative_cy_cospan_cyclic_data k P S n D).right.iso.hom =
    biprod.inl :=
  (relative_cy_cospan_cyclic_data k P S n D).right.inl_eq

-- The exterior functor uses the composites into Z on both sides.
example : (S.map D.outerFunctor.functor).map =
    (relative_cy_cospan_cyclic_data k P S n D).outer.iso.hom ≫
      biprod.desc ((S.map P.e).map ≫ (S.map P.i).map) ((S.map P.h).map ≫ (S.map P.j).map) := by
  rw [(relative_cy_cospan_cyclic_data k P S n D).outer.map_eq D.outerFunctor.functor,
    D.outerFunctor.inl_eq, D.outerFunctor.inr_eq, S.map_comp, S.map_comp]

-- The full signed cone formula holds definitionally in every degree.
example (r : ℤ) : (relative_cy_cospan_cyclic_data k P S n D).gluing.map.f r =
    gluingDegree (S.map P.e).map (S.map P.f).map (S.map P.g).map (S.map P.h).map
      (S.map P.i).map (S.map P.j).map r := rfl
