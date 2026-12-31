/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ProjFinitePoints
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for `MathlibExt.AlgebraicGeometry.ProjFinitePoints`

* Every finite set of points of a projective space over a finite field is contained in an affine
  open subset.
* A scheme with finitely many points and a closed immersion into `Proj 𝒜` is affine, for every
  graded ring `𝒜`, graded by the natural numbers.
* If `Proj 𝒜` has finitely many points, it is affine. -/

public section

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

example (p n : ℕ) [Fact p.Prime]
    {T : Set (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ZMod p)))} (hT : T.Finite) :
    ∃ U : (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ZMod p))).Opens,
      IsAffineOpen U ∧ T ⊆ U :=
  Proj.exists_isAffineOpen_of_finite _ hT

variable {σ : Type*} {R : Type u} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

private theorem isAffine_of_finite {X : Scheme.{u}} [Finite X] (φ : X ⟶ Proj 𝒜)
    [IsClosedImmersion φ] : IsAffine X := by
  obtain ⟨U, hU, h⟩ := exists_isAffineOpen_of_finite_of_isAffineHom φ (Set.finite_univ (α := X))
  obtain rfl : U = ⊤ := top_le_iff.1 fun x _ ↦ h (Set.mem_univ x)
  have : IsAffine (⊤ : X.Opens) := hU
  exact .of_isIso X.topIso.inv

example [Finite (Proj 𝒜)] : IsAffine (Proj 𝒜) := isAffine_of_finite (𝟙 (Proj 𝒜))

end AlgebraicGeometry
