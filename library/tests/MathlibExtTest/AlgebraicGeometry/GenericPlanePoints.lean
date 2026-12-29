/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.GenericPlanePoints

namespace MathlibExt.PlaneInterpolation

example : ∃ p, Independent p ∧ Function.Injective p := by
  obtain ⟨p, h⟩ := exists_independent
  exact ⟨p, h, fun i j e => h.coordinate 1 (congrFun e 1)⟩

example {p : Fin 10 → Fin 2 → ℂ} (h : Independent p)
    {f : MvPolynomial (Fin 2) ℂ} (hf : f ≠ 0) (hd : DegreeBelow 2 f)
    (hp : VanishesTo (p 0) 1 f) :
    ∃ g : MvPolynomial (Fin 2) ℤ, g ≠ 0 ∧ DegreeBelow 2 g ∧ VanishesTo 0 1 g := by
  have hv (i : Fin 10) : VanishesTo (p i) (if i = 0 then 1 else 0) f := by
    split
    · subst i
      exact hp
    · exact fun _ _ hlt => False.elim (Nat.not_lt_zero _ hlt)
  obtain ⟨g, hg, hdg, hvg⟩ := h.specialize hf hd hv (B := ℤ) (fun _ _ => 0)
  exact ⟨g, hg, hdg, hvg 0⟩

end MathlibExt.PlaneInterpolation
