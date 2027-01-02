/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticBundlePrestack

/-!
# Tests for the analytic bundle prestack
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AnalyticGroupTorsorSites
open MathlibExt.AlgebraicGeometry.AnalyticBundlePrestackModels
open WantedExt.AlgebraicGeometry.AnalyticBundlePrestack

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E]
  (G : Over (Spec (.of E))) [GrpObj G]
  (H : ∀ X : ESpace p E, GroupDescent p E G X) (P : PullbackPreservation p E G H)

-- Over each space the fibre and its forgetful functor use the original torsor groupoid.
example (X : ESpace p E) :
    (bundlePrestack p E G H P).functor.obj (LocallyDiscrete.mk (op X)) =
      Cat.of (Torsors p E G X (H X)) ∧
    HEq ((bundlePrestack p E G H P).forget.app (LocallyDiscrete.mk (op X)))
      (forgetBundles p E G H X).toCatHom :=
  ⟨(bundlePrestack p E G H P).object_normalized X,
    (bundlePrestack p E G H P).forget_normalized X⟩

-- The composite still has the prescribed pullback and the specified comparison on sheaves.
example {X Y Z : ESpace p E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    HEq ((bundlePrestack p E G H P).functor.map (g.op.toLoc ≫ f.op.toLoc))
      (bundlePullback p E G H P (f ≫ g)).toCatHom ∧
    HEq ((bundlePrestack p E G H P).forget.naturality (g.op.toLoc ≫ f.op.toLoc))
      (Cat.Hom.isoMk (underlyingPullback p E G H P (f ≫ g))) :=
  ⟨(bundlePrestack p E G H P).map_normalized (f ≫ g),
    (bundlePrestack p E G H P).naturality_normalized (f ≫ g)⟩
