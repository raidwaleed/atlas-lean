/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PointSectionCoordinates

/-!
# Pulling a scalar multiple back to a smaller open

Given a scheme morphism, a section of a module sheaf and a function on the same target
open, pullback to any source open mapping into it takes their product to the product
of their pullbacks.
-/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.GenericSectionMaps

set_option backward.isDefEq.respectTransparency false

example {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) (a : Γ(X,U)) :
    localPullbackSection f M U V h (a • s) =
      f.appLE U V h a • localPullbackSection f M U V h s := by
  have he := localPullbackSection_smul_of_restrict f (M := M) le_rfl le_rfl s (a • s)
    a (by simp) le_rfl le_rfl h h h
  simpa using he.symm
