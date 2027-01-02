/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClosedPointDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Tests for the dimension of a scheme through its local rings at the closed points

Finite flat morphisms preserve the dimension of the local rings. If the local rings of a nonempty
scheme locally of finite type over a field have dimension `d` at the closed points, the scheme has
dimension `d`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

example {X Y : Scheme.{u}} (φ : X ⟶ Y) [Flat φ] [IsFinite φ] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (φ x)) :=
  ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite φ x

example {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] {d : ℕ}
    (h : ∀ x : X, IsClosed {x} → ringKrullDim (X.presheaf.stalk x) = d) :
    topologicalKrullDim X = d :=
  have := LocallyOfFiniteType.jacobsonSpace f
  topologicalKrullDim_eq_of_forall_isClosed h

end AlgebraicGeometry
