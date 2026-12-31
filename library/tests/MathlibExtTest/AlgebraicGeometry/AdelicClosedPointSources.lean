/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicClosedPointSources

/-!
# Degree of a closed point

The positive degree is computed with the residue field of the original point.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicClosedCycleHeights
open WantedExt.AlgebraicGeometry.AdelicClosedCycleHeights

attribute [local instance] residueAlgebra

example (K : Type) [Field K] (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom]
    (p : ClosedSchemePoint X) : 0 < closedDegree (closedPointSources K X) p := by
  have := ((closedPointSources K X).point p).finite
  exact Module.finrank_pos (R := K) (M := X.left.residueField p.val)
