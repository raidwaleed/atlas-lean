/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.PlaneJetMotion

namespace MathlibExt.PlaneInterpolation

-- Assume the order at the first of two simple points cannot increase within degree one.
-- Moving that point preserves the condition at the second.
example {p : Fin 10 → Fin 2 → ℂ} (h : Independent p) {f : MvPolynomial (Fin 2) ℂ}
    (hf : f ≠ 0) (hd : DegreeBelow 2 f)
    (hp : ∀ i, VanishesTo (p i) (if i.val < 2 then 1 else 0) f)
    (hmax : ∀ u : MvPolynomial (Fin 2) ℂ, u ≠ 0 → DegreeBelow 2 u →
      (∀ i, VanishesTo (p i) (if i.val < 2 then 1 else 0) u) → ¬VanishesTo (p 0) 2 u) :
    ∃ u : MvPolynomial (Fin 2) ℂ, DegreeBelow 2 u ∧ VanishesTo (p 1) 1 u ∧
      planeJet (p 0) 0 0 u ≠ 0 := by
  obtain ⟨u, hu, hv, hn⟩ := h.motion (k := 0) hf hd hp (by decide) hmax
  refine ⟨u, hu, hv 1, fun h0 => hn ?_⟩
  intro i j hij
  change i + j < 1 at hij
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  exact h0

end MathlibExt.PlaneInterpolation
