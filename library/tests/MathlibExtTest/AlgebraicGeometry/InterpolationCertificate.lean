/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.InterpolationCertificate

namespace MathlibExt.LinearAlgebra.PackedElimination.Jets

-- The largest degree case and the case with one simple point.
example {g : Poly} (hg : DegreeBelow 257 g) (hp : ∀ i, VanishesTo (points i) 81 g) :
    g = 0 :=
  uniform (d := 256) (m := 81) (by decide) hg hp

example {g : Poly} (hg : DegreeBelow 7 g)
    (hp : ∀ i : Fin 10, i.val < 9 → VanishesTo (points i) 2 g)
    (hlast : VanishesTo (points 9) 1 g) : g = 0 := by
  apply exceptional hg
  intro i
  split
  · exact hp i ‹_›
  · rwa [show i = 9 by omega]

end MathlibExt.LinearAlgebra.PackedElimination.Jets
