/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPoints
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.NormNum

namespace MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPointsWanted

open Classical

variable {P : Finset (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)}

/-- On a collinear set, every determined line contains the entire set, so uniform weights work. -/
example (hP : 2 ≤ P.card) (hcol : Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    magicConfiguration.1 ⟨P, hP⟩ := by
  rw [magicConfiguration.2]
  have hpos : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  refine ⟨fun _ => (P.card : ℝ)⁻¹, fun _ _ => inv_pos.mpr hpos, ?_⟩
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  have hfilter : P.filter (fun z => z ∈ line[ℝ, x, y]) = P :=
    Finset.filter_eq_self.mpr fun _ hz => hcol.mem_affineSpan_of_mem_of_ne hx hy hz hxy
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- Even on a two-point set, positivity alone does not suffice. -/
example (hpq : p ≠ q) : ¬ isMagicWeighting {p, q} (fun _ => 1) := by
  intro h
  have hsum := h.2 (line[ℝ, p, q]) ⟨p, by simp, q, by simp, hpq, rfl⟩
  have hfilter : ({p, q} : Finset _).filter (fun z => z ∈ line[ℝ, p, q]) = {p, q} := by
    apply Finset.filter_eq_self.mpr
    simp [left_mem_affineSpan_pair, right_mem_affineSpan_pair]
  rw [hfilter] at hsum
  norm_num [hpq] at hsum

/-- A zero weight at one of the points is forbidden, independently of the line sums. -/
example (hp : p ∈ P) (w : EuclideanSpace ℝ (Fin 2) → ℝ) (hw : w p = 0) :
    ¬ isMagicWeighting P w :=
  fun h => (h.1 p hp).ne' hw

end MathlibExt.Geometry.MagicConfigurationsWeightedPlanarPointsWanted
