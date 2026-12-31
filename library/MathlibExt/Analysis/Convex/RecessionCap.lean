/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import MathlibExt.Combinatorics.HPolyhedronRecessionCone
import MathlibExt.Analysis.Convex.Straszewicz
import Mathlib.Analysis.Normed.Affine.AsymptoticCone
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# A uniform hemisphere for unit recession directions

We use `MathlibExt.Analysis.Convex.Straszewicz.IsCompact.convexHull_of_compact` for the unit
directions and `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.recessionCone` for
the coordinate version of the conclusion.

## References

* [The Mathlib Community, *Mathlib* (not_bounded_iff_exists_ne_zero_mem_asymptoticCone,
  Convex.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone, exists_norm_eq_iInf_of_complete_convex
  and norm_eq_iInf_iff_real_inner_le_zero)][mathlib-v4-36-0]
-/

open Set Metric
open scoped RealInnerProductSpace
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (recessionCone)

namespace MathlibExt.Analysis.Convex.RecessionCap

local notation "E" => EuclideanSpace ℝ (Fin 3)

-- Cancellation between two nonzero recession rays would give both halves of a line.
private lemma convex_nonzero_recession (C : Set E) (hne : C.Nonempty)
    (hline : ¬ ∃ p ∈ C, ∃ w : E, w ≠ 0 ∧ ∀ t : ℝ, p + t • w ∈ C) :
    Convex ℝ {v : E | v ≠ 0 ∧ ∀ p ∈ C, ∀ t : ℝ, 0 ≤ t → p + t • v ∈ C} := by
  rintro v ⟨hv, hvC⟩ w ⟨hw, hwC⟩ a b ha hb hab
  constructor
  · intro h
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by simpa [ha0] using hab
      exact hw (by simpa [ha0, hb1] using h)
    obtain ⟨p, hp⟩ := hne
    refine hline ⟨p, hp, a • v, smul_ne_zero ha0 hv, fun t => ?_⟩
    rcases le_total 0 t with ht | ht
    · rw [← mul_smul]
      exact hvC p hp _ (mul_nonneg ht ha)
    · have he : t • a • v = (-t) • b • w := by
        rw [← neg_eq_of_add_eq_zero_right h, smul_neg, neg_smul, neg_neg]
      rw [he, ← mul_smul]
      exact hwC p hp _ (mul_nonneg (neg_nonneg.mpr ht) hb)
  · intro p hp t ht
    rw [smul_add, ← add_assoc, ← mul_smul, ← mul_smul]
    exact hwC _ (hvC p hp _ (mul_nonneg ht ha)) _ (mul_nonneg ht hb)

/-- **A uniform open hemisphere for a line-free recession cone.** If `C` in Euclidean three-space
is nonempty, closed, convex, unbounded and contains no affine line, there is a unit vector `u`
and one constant `a > 0` such that every unit vector `v` translating each point of `C` along a
nonnegative ray in `C` satisfies `a ≤ ⟪u, v⟫`. No interior point is assumed.

The bound is derived here. The cited exercise supplies the motivating surface problem.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*
(arXiv:2012.11814v7, §12D, Exercise 12.19, p. 109,
semisolution p. 198)][petrunin2025curvesv7] (not read; unverified) -/
public theorem uniform_hemisphere (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hcv : Convex ℝ C) (hub : ¬ Bornology.IsBounded C)
    (hline : ¬ ∃ p ∈ C, ∃ w : E, w ≠ 0 ∧ ∀ t : ℝ, p + t • w ∈ C) :
    ∃ (u : E) (a : ℝ), ‖u‖ = 1 ∧ 0 < a ∧ ∀ v : E, ‖v‖ = 1 →
      (∀ p ∈ C, ∀ t : ℝ, 0 ≤ t → p + t • v ∈ C) → a ≤ ⟪u, v⟫ := by
  let R := {v : E | ∀ p ∈ C, ∀ t : ℝ, 0 ≤ t → p + t • v ∈ C}
  let K := sphere (0 : E) 1 ∩ R
  have hR : IsClosed R := by
    simp only [R, ofPred_forall]
    refine isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun _ => ?_
    exact hcl.preimage (show Continuous (fun v : E => p + t • v) by fun_prop)
  have hK : K.Nonempty := by
    obtain ⟨v, hv, hvC⟩ := not_bounded_iff_exists_ne_zero_mem_asymptoticCone.mp hub
    refine ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv), ?_⟩
    intro p hp t ht
    rw [← mul_smul, add_comm]
    exact hcv.smul_vadd_mem_of_isClosed_of_mem_asymptoticCone hcl
      (mul_nonneg ht (inv_nonneg.mpr (norm_nonneg v))) hvC hp
  have hcompact := Straszewicz.IsCompact.convexHull_of_compact
    ((isCompact_sphere (0 : E) 1).inter_right hR)
  have hconv := convex_convexHull ℝ K
  obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hK.mono (subset_convexHull ℝ K)) hcompact.isComplete hconv 0
  have hz0 : z ≠ 0 := by
    have hsub : K ⊆ {v : E | v ≠ 0 ∧ v ∈ R} :=
      fun _ hv => ⟨Metric.ne_of_mem_sphere hv.1 one_ne_zero, hv.2⟩
    exact (convexHull_min hsub (convex_nonzero_recession C hne hline) hz).1
  have hpos := norm_pos_iff.mpr hz0
  refine ⟨‖z‖⁻¹ • z, ‖z‖, norm_smul_inv_norm (𝕜 := ℝ) hz0, hpos, ?_⟩
  intro v hv hvC
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hconv hz).mp hmin v
    (subset_convexHull ℝ K ⟨mem_sphere_zero_iff_norm.mpr hv, hvC⟩)
  rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
    real_inner_self_eq_norm_sq, sq] at hproj
  rwa [real_inner_smul_left, le_inv_mul_iff₀ hpos]

/-- **Open hemisphere inclusion.** For a nonempty, closed, convex, unbounded set in Euclidean
three-space containing no affine line, the unit vectors in its coordinate recession cone lie
in one open hemisphere. This is the strict consequence of `uniform_hemisphere`, using
`recessionCone` on the coordinates of the original set. The citation is for motivation only.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*
(arXiv:2012.11814v7, §12D, Exercise 12.19, p. 109,
semisolution p. 198)][petrunin2025curvesv7] (not read; unverified) -/
public theorem recessionCone_subset_open_hemisphere (C : Set E) (hne : C.Nonempty)
    (hcl : IsClosed C) (hcv : Convex ℝ C) (hub : ¬ Bornology.IsBounded C)
    (hline : ¬ ∃ p ∈ C, ∃ w : E, w ≠ 0 ∧ ∀ t : ℝ, p + t • w ∈ C) :
    ∃ u : E, ‖u‖ = 1 ∧ sphere (0 : E) 1 ∩
      {v : E | v.ofLp ∈ recessionCone (WithLp.toLp 2 ⁻¹' C)} ⊆ {v | 0 < ⟪u, v⟫} := by
  obtain ⟨u, a, hu, ha, h⟩ := uniform_hemisphere C hne hcl hcv hub hline
  refine ⟨u, hu, ?_⟩
  rintro v ⟨hv, hr⟩
  refine ha.trans_le (h v (mem_sphere_zero_iff_norm.mp hv) ?_)
  intro p hp t ht
  exact hr p.ofLp hp t ht

end MathlibExt.Analysis.Convex.RecessionCap
