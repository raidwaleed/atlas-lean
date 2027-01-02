/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The upper half-space metric

The upper half-space model of hyperbolic `n`-space (`n ≥ 2`) has points `(u, h)` with `u ∈ ℝⁿ⁻¹` and
height `h > 0`. At the point `(u, h)` its Riemannian metric is the Euclidean inner product of `ℝⁿ`
divided by `h²`:
```
g_(u,h)(v, w) = ⟪v, w⟫ / h²    for tangent vectors v, w ∈ ℝⁿ.
```
This file defines the points and the pointwise metric formula for every natural number `n`. Natural
subtraction gives the horizontal factor `ℝ⁰` for `n = 0`, as for `n = 1`. For `n = 0` the tangent
vectors also lie in `ℝ⁰`, so the formula is identically `0`.

## Main declarations

* `MathlibExt.Hyperbolic.UpperHalfSpace n`: the points `(u, h)`, `u ∈ ℝⁿ⁻¹`, `h > 0`.
* `MathlibExt.Hyperbolic.UpperHalfSpace.metric`: the metric `⟪v, w⟫ / h²` at a point.

## References

* B. Martelli, *An Introduction to Geometric Topology*, version 4 (September 2025), §2.1.8,
  Proposition 2.1.23, p. 54 (not read; unverified).
* J. W. Cannon, W. J. Floyd, R. Kenyon and W. R. Parry, "Hyperbolic Geometry", in *Flavors of
  Geometry*, MSRI Publications 31 (1997), §7, pp. 70–71 (not read; unverified).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Hyperbolic

/-- **The points of the upper half-space model** of hyperbolic `n`-space: pairs `(u, h)` with
`u ∈ ℝⁿ⁻¹` (as `EuclideanSpace ℝ (Fin (n - 1))`) and real height `h > 0`, that is, the set
`ℝⁿ⁻¹ × (0, ∞)`. The definition is made for every `n`; the model is meant for `n ≥ 2`. Since
`n - 1` is natural-number subtraction, for `n = 0` the horizontal factor is `ℝ⁰`, as for
`n = 1`. -/
structure UpperHalfSpace (n : ℕ) where
  /-- The horizontal coordinate `u ∈ ℝⁿ⁻¹` of a point `(u, h)`. -/
  horizontal : EuclideanSpace ℝ (Fin (n - 1))
  /-- The height `h` of a point `(u, h)`. -/
  height : ℝ
  /-- The height is positive. -/
  height_pos : 0 < height

namespace UpperHalfSpace

variable {n : ℕ}

/-- **The upper half-space metric.** At a point `p = (u, h)` of `UpperHalfSpace n` (so
`u ∈ ℝⁿ⁻¹` and `h > 0`), the value on tangent vectors `v, w ∈ ℝⁿ` (as
`EuclideanSpace ℝ (Fin n)`) is the Euclidean inner product divided by the square of the height:
`p.metric v w = ⟪v, w⟫ / h²`. The division is a genuine one since `h > 0`. It does not depend
on `u`. The model is meant for `n ≥ 2`; the formula is defined for every `n`, and for `n = 0` it
is identically `0`, since `ℝ⁰` has only the zero vector.

Sources: B. Martelli, *An Introduction to Geometric Topology*, version 4 (September 2025), §2.1.8,
Proposition 2.1.23, p. 54 (not read; unverified); J. W. Cannon, W. J. Floyd, R. Kenyon and
W. R. Parry, "Hyperbolic Geometry", in *Flavors of Geometry*, MSRI Publications 31 (1997), §7,
pp. 70–71 (not read; unverified). -/
def metric (p : UpperHalfSpace n) (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ v w / p.height ^ 2

end UpperHalfSpace

end MathlibExt.Hyperbolic
