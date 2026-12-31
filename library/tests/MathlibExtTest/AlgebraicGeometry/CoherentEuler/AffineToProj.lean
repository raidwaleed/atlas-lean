/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.AffineToProj

/-!
# Tests for ampleness from an affine morphism to projective space

The projective space `ℙ⁰` over a ring has a single chart, where the unit section of the structure
sheaf satisfies the hypotheses. So the structure sheaf of a scheme which is affine over `ℙ⁰` is
ample. In particular the structure sheaf of `ℙ⁰` itself is ample.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open _root_.AlgebraicGeometry.Scheme.Modules (IsFrameOn)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem isAmple_of_isAffineHom_zero {R : Type u} [CommRing R] {X : Scheme.{u}}
    (p : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 1) R)) [IsAffineHom p] :
    IsAmple (structureModule X) := by
  have h {U V : X.Opens} (hU : U ≤ V) : (structureModule X).presheaf.map (homOfLE hU).op
      (1 : Γ(X, V)) = (1 : Γ(X, U)) := map_one (X.presheaf.map (homOfLE hU).op).hom
  refine isAmple_of_isAffineHom (n := 0) p (fun _ ↦ (1 : Γ(X, ⊤))) (fun i W hW _ ↦ ?_) fun i j ↦ ?_
  · refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr Function.bijective_id
    exact (congrArg (g • ·) (h hW)).trans (mul_one g)
  · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [ProjSpace.ratio_self, map_one, map_one]
    exact one_smul _ _

-- The structure sheaf of `ℙ⁰` is ample.
example (R : Type u) [CommRing R] :
    IsAmple (structureModule (Proj (MvPolynomial.homogeneousSubmodule (Fin 1) R))) :=
  isAmple_of_isAffineHom_zero (𝟙 _)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
