/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211

/-!
# Magic configurations of weighted planar points

We represent a weighting of a finite point set by a function on the whole plane. Only its
restriction to the set enters the conditions, and every weighting on the set extends by zero.

**Magic weighting.** Let $P$ be a finite set in the real plane. A real-valued function $w$
on the plane is a magic weighting of $P$ exactly when it is strictly positive on $P$ and, on
every affine line through two distinct points of $P$, the weights of all points of $P$ on that
line sum to one. For fewer than two points only the positivity condition remains.
-/

public section

namespace MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPointsWanted

open Classical in
@[expose]
def isMagicWeighting (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ p ∈ P, 0 < w p) ∧
    ∀ L ∈ MathlibExt.Geometry.ConnectingLinesLowerBoundErdosProblem211Wanted.connectingLines P,
      ∑ p ∈ P.filter (fun p => p ∈ L), w p = 1

/-- **Magic configuration of weighted planar points.** On the domain of finite sets `P` of
at least two points in `ℝ²`, this predicate holds exactly when there is a real weighting `w`
positive at every point of `P` with sum one over the points of `P` on each affine line
determined by two distinct points of `P`.

Source: E. Ackerman, K. Buchin, C. Knauer, R. Pinchasi, and G. Rote, *There Are Not Too Many
Magic Configurations*, Discrete Comput. Geom. 39 (2008), 3–16, §1, pp. 3–4,
https://doi.org/10.1007/s00454-007-9023-0; The Open Problems Project, problem 65,
https://topp.openproblem.net/p65. -/
def magicConfiguration :
    { pred : { S : Finset (EuclideanSpace ℝ (Fin 2)) // 2 ≤ S.card } → Prop //
      ∀ P, pred P ↔ ∃ w, isMagicWeighting P.1 w } :=
  ⟨fun P => ∃ w, isMagicWeighting P.1 w, fun _ => Iff.rfl⟩

end MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPointsWanted
