/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricallyConnectedConstantSections
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Tests for the global functions on a geometrically reduced and geometrically connected scheme

The theorem gives the case of a geometrically integral scheme, and the structure map to the global
functions is an isomorphism of rings.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExtTest.AlgebraicGeometry.GeometricallyConnectedConstantSections

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

-- A geometrically integral scheme is geometrically reduced and geometrically connected.
example [GeometricallyIntegral f] : HasConstantGlobalSections f :=
  have : GeometricallyConnected f := ⟨by
    intro K _ y Z fst snd h
    have := GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ h
    infer_instance⟩
  .of_geometricallyReduced_of_geometricallyConnected f

-- The structure map is an isomorphism of rings.
example [GeometricallyReduced f] [GeometricallyConnected f] : Nonempty (k ≃+* Γ(X, ⊤)) :=
  ⟨.ofBijective _ (HasConstantGlobalSections.of_geometricallyReduced_of_geometricallyConnected
    f).bijective⟩

end MathlibExtTest.AlgebraicGeometry.GeometricallyConnectedConstantSections
