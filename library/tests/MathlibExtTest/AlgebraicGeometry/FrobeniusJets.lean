/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FrobeniusJets

namespace MathlibExt.LinearAlgebra.PackedElimination.Jets

-- Multiplying by Y selects the odd Y coefficients of a translated square.
example (p : Fin 2 → Scalar) (g : Poly) :
    planeJet p 2 1 (lift 0 1 g) = planeJet p 1 0 g ^ 2 :=
  jet_lift (a := 0) (b := 1) (e := 0) (f := 1) (by decide) (by decide)
    (by decide) (by decide) p 1 0 g

example (g : Poly) (h : DegreeBelow 4 g) (p : Fin 10 → Fin 2 → Scalar)
    (hp : ∀ i, VanishesTo (p i) 3 g) :
    ∃ u v w z : Poly, g = lift 0 0 u + lift 0 1 v + lift 1 0 w + lift 1 1 z ∧
      ∀ i, VanishesTo (p i) 1 u := by
  obtain ⟨u, v, w, z, he, _, _, _, _, hu, _⟩ := split_jets h hp (k := 1) (by decide)
  exact ⟨u, v, w, z, he, hu⟩

end MathlibExt.LinearAlgebra.PackedElimination.Jets
