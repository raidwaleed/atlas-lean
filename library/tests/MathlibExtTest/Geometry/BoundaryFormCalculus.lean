/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.BoundaryFormCalculus

/-! # Boundary form calculus on the model half-plane and half-space -/

open WantedExt.Geometry.BoundaryDifferentialFormsWanted
open scoped Manifold

namespace MathlibExtTest.Geometry.BoundaryFormCalculus

/-- At the origin the boundary of the half-plane has a one-dimensional tangent space. -/
public theorem finrank_at_origin :
    Module.finrank ℝ (boundaryTangent (n := 2) (0 : EuclideanHalfSpace 2)) = 1 := by
  have hb : (𝓡∂ 2).IsBoundaryPoint (0 : EuclideanHalfSpace 2) := by
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    rfl
  exact ((boundaryFormCalculus (n := 2) (M := EuclideanHalfSpace 2)).boundary_tangent 0 hb).1

/-- A three-form on the half-plane has no increasing triple of basis indices. -/
public theorem three_form_on_half_plane (α : Form 2 (EuclideanHalfSpace 2) 3)
    (e : Chart 2 (EuclideanHalfSpace 2))
    (z : EuclideanSpace ℝ (Fin 2)) (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    chartForm α e z v = 0 := by
  rw [(boundaryFormCalculus (n := 2) (M := EuclideanHalfSpace 2)).expansion]
  exact Finset.sum_eq_zero fun i _ ↦ (by simpa using Fintype.card_le_of_injective i i.injective :
    False).elim

/-- The top-degree coordinate wedge vanishes on triples tangent to the boundary plane. -/
public theorem volume_wedge_on_boundary (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ r, v r 0 = 0) : coordinateWedge (fun r : Fin 3 ↦ r) v = 0 :=
  (boundaryFormCalculus (n := 3) (M := EuclideanHalfSpace 3)).normal_wedge 3
    (OrderIso.refl (Fin 3)).toOrderEmbedding ⟨0, rfl⟩ v hv

end MathlibExtTest.Geometry.BoundaryFormCalculus
