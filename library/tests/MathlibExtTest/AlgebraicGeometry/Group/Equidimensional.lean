/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.Equidimensional

/-!
# Tests for the dimension of group schemes over a field

The local rings of a group scheme locally of finite type over a field at two closed points have the
same dimension. If the group scheme has dimension zero, its local rings at the closed points have
dimension zero.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)]
  [LocallyOfFiniteType f]

example {g g' : G} (hg : IsClosed {g}) (hg' : IsClosed {g'}) :
    ringKrullDim (G.presheaf.stalk g) = ringKrullDim (G.presheaf.stalk g') :=
  (ringKrullDim_stalk_eq_of_grpObj_of_isClosed f hg).trans
    (ringKrullDim_stalk_eq_of_grpObj_of_isClosed f hg').symm

open WantedExt.AlgebraicGeometry.GroupSchemeEquidimensional in
example {g : G} (hg : IsClosed {g}) (h : topologicalKrullDim G = 0) :
    ringKrullDim (G.presheaf.stalk g) = 0 :=
  ((equidimensional_of_grpObj f).2.2 g hg).symm.trans h
