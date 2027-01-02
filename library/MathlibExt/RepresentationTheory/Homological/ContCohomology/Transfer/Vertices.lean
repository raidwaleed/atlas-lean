/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Pullback on continuous homogeneous cochains before taking invariants

Pullback along a continuous map of vertices commutes with the homogeneous differential. If the
vertex map is equivariant and the coefficient map intertwines the two actions, the pullback of an
invariant cochain is subgroup-invariant.
-/

@[expose] public noncomputable section

namespace ContinuousCohomology.VertexTransfer

open CategoryTheory TopRep ContRepresentation

variable {k : Type*} [Ring k] [TopologicalSpace k]
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] (X : TopRep k H) (Y : TopRep k G)

/-- Apply `a` to the coefficient and `r` to each vertex of an iterated continuous map. -/
def pull (r : C(G, H)) (a : X →L[k] Y) : (n : ℕ) →
    (resolutionX X n).V →L[k] (resolutionX Y n).V
  | 0 => a
  | n + 1 =>
    ((pull r a n).compLeftContinuous k G).comp (ContinuousMap.compCLM k _ r)

/-- Pullback commutes with the alternating homogeneous differential. -/
theorem pull_d (r : C(G, H)) (a : X →L[k] Y) (n : ℕ) (F : (resolutionX X n).V) :
    pull X Y r a (n + 1) ((d X n).hom F) = (d Y n).hom (pull X Y r a n F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply ContinuousMap.ext
    intro x
    change pull X Y r a (n + 1) (F - (d X n).hom (F (r x))) =
      pull X Y r a (n + 1) F - (d Y n).hom (pull X Y r a n (F (r x)))
    rw [map_sub, ih]

/-- Equivariance with respect to a subgroup acting on vertices and coefficients. -/
theorem pull_action (r : C(G, H)) (a : X →L[k] Y) (φ : H →* G)
    (hr : ∀ h x, r (φ h * x) = h * r x) (ha : ∀ h v, a (X.ρ h v) = Y.ρ (φ h) (a v))
    (n : ℕ) (h : H) (F : (resolutionX X n).V) :
    pull X Y r a n ((resolutionX X n).ρ h F) =
      (resolutionX Y n).ρ (φ h) (pull X Y r a n F) := by
  induction n with
  | zero => exact ha _ _
  | succ n ih =>
    apply ContinuousMap.ext
    intro x
    change pull X Y r a n ((resolutionX X n).ρ h (F (h⁻¹ * r x))) =
      (resolutionX Y n).ρ (φ h) (pull X Y r a n (F (r ((φ h)⁻¹ * x))))
    rw [← map_inv, hr, ih]

end ContinuousCohomology.VertexTransfer
