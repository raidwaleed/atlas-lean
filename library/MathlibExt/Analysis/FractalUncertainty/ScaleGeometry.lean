/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Porosity under dilation and frequency enlargement

Use a tube of fixed radius in the dilated coordinates. The spectral radius added at one
step and the whole old tube fit in the next tube. A strict margin in the line holes
allows the use of closed balls throughout.
-/

open Set Metric

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Set E} {ν p h r M T D : ℝ}

/-- Frequencies within distance `p/2` of a point of `r • Y` in the new coordinates.
The set need not be closed, and no nearest point in `Y` is required. -/
@[expose] public def tube (Y : Set E) (p r : ℝ) : Set E :=
  {z | ∃ y ∈ Y, dist z (r • y) ≤ p / 2}

/-- For `p > 0` and any `r`, the dilation by `r` of a point of `Y` lies in its tube. -/
public lemma mem_tube_of_mem (hp : 0 < p) {x : E} (hx : x ∈ Y) : r • x ∈ tube Y p r :=
  ⟨x, hx, by rw [dist_self]; positivity⟩

/-- For `r,T > 0` and `p/2 + M ≤ T * (p/2)`, if `r • x` lies in the tube at scale `r`,
then every frequency within `M/r` of `x` dilates into the tube at scale `r/T`. -/
public lemma tube_step (hr : 0 < r) (hT : 0 < T) (hM : p / 2 + M ≤ T * (p / 2))
    {x z : E} (hx : r • x ∈ tube Y p r) (hz : dist z x ≤ M / r) :
    (r / T) • z ∈ tube Y p (r / T) := by
  obtain ⟨y, hy, hxy⟩ := hx
  rw [dist_smul₀, Real.norm_of_nonneg hr.le] at hxy
  refine ⟨y, hy, ?_⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hT]
  linarith [mul_le_mul_of_nonneg_left (dist_triangle z x y) hr.le, (le_div_iff₀' hr).mp hz]

/-- For `0 < h < r` and `p ≤ 1`, a radius bound `D/h` on `Y` gives a radius bound
`(D+1) * r/h` on the tube at scale `r`. -/
public lemma tube_radius (hr : 0 < r) (hh : h < r) (hh0 : 0 < h) (hp : p ≤ 1)
    (hY : ∀ y ∈ Y, ‖y‖ ≤ D / h) (z : E) (hz : z ∈ tube Y p r) :
    ‖z‖ ≤ (D + 1) * (r / h) := by
  obtain ⟨y, hy, hzy⟩ := hz
  have he := norm_le_norm_add_norm_sub (r • y) z
  rw [norm_smul, Real.norm_of_nonneg hr.le, norm_sub_rev, ← dist_eq_norm] at he
  have h₁ := mul_le_mul_of_nonneg_left (hY y hy) hr.le
  rw [show r * (D / h) = D * (r / h) by ring] at h₁
  linarith [(one_lt_div hh0).mpr hh]

/-- If `0 < p`, `2p ≤ ν`, `0 < r < 1` and `Y` has `ν`-line holes on `(1,1/h)`, then
its tube at scale `r` has `p`-line holes on `(1,r/h)`. -/
public lemma tube_lines (hp : 0 < p) (hpν : 2 * p ≤ ν) (hr : 0 < r) (hr' : r < 1)
    (hY : ∀ l ∈ Ioo (1 : ℝ) h⁻¹, ∀ a b : E, dist a b = l →
      ∃ z ∈ segment ℝ a b, closedBall z (ν * l) ∩ Y = ∅) :
    ∀ l ∈ Ioo (1 : ℝ) (r / h), ∀ a b : E, dist a b = l →
      ∃ z ∈ segment ℝ a b, closedBall z (p * l) ∩ tube Y p r = ∅ := by
  intro l hl a b hab
  have hl' : l / r ∈ Ioo (1 : ℝ) h⁻¹ := by
    refine ⟨(one_lt_div hr).mpr (hr'.trans hl.1), (div_lt_iff₀ hr).mpr ?_⟩
    rw [inv_mul_eq_div]
    exact hl.2
  have hd : dist (r⁻¹ • a) (r⁻¹ • b) = l / r := by
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity), hab, inv_mul_eq_div]
  obtain ⟨z, hz, hgap⟩ := hY _ hl' _ _ hd
  refine ⟨r • z, ?_, ?_⟩
  · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
    refine ⟨u, v, hu, hv, huv, ?_⟩
    rw [smul_add, smul_comm r u, smul_comm r v, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne']
  rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_left]
  intro u hu ht
  obtain ⟨y, hy, huy⟩ := ht
  have hdist := (dist_triangle (r • y) u (r • z)).trans
    (add_le_add ((dist_comm _ _).le.trans huy) (mem_closedBall.mp hu))
  rw [dist_smul₀, Real.norm_of_nonneg hr.le] at hdist
  have hyz : y ∈ closedBall z (ν * (l / r)) := by
    rw [mem_closedBall, ← mul_div_assoc, le_div_iff₀' hr]
    linarith [mul_le_mul_of_nonneg_right hpν (zero_lt_one.trans hl.1).le,
      mul_lt_mul_of_pos_left hl.1 hp]
  exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hgap) hyz hy

/-- Exterior of the physical neighborhood in coordinates dilated by `r⁻¹`. -/
@[expose] public def exterior (X : Set E) (r a : ℝ) : Set E :=
  (fun x ↦ r • x) ⁻¹' (thickening (a * r) X)ᶜ

/-- The exterior is closed for any set `X`. -/
public lemma closed_exterior (X : Set E) (r a : ℝ) : IsClosed (exterior X r a) :=
  isOpen_thickening.isClosed_compl.preimage (continuous_const.smul continuous_id)

private lemma mem_exterior_iff {x : E} {a : ℝ} : x ∈ exterior X r a ↔
    ∀ y ∈ X, a * r ≤ dist (r • x) y := by
  simp [exterior, mem_thickening_iff]

/-- If `p,r > 0`, `2p ≤ ν`, and every point is within `r/2` of the center of a closed
`ν*r`-ball missing `X`, each point in rescaled coordinates is within `1/2` of a center
whose closed `p/4`-ball lies in `exterior X r (3*p/2)`. -/
public lemma exterior_holes (hp : 0 < p) (hpν : 2 * p ≤ ν) (hr : 0 < r)
    (hX : ∀ y : E, ∃ x ∈ closedBall y (r / 2), closedBall x (ν * r) ∩ X = ∅) (a : E) :
    ∃ c ∈ closedBall a (1 / 2), closedBall c (p / 4) ⊆ exterior X r (3 * p / 2) := by
  obtain ⟨x, hx, hgap⟩ := hX (r • a)
  let c := r⁻¹ • x
  have he : r • c = x := smul_inv_smul₀ hr.ne' x
  refine ⟨c, ?_, ?_⟩
  · have h := mem_closedBall.mp hx
    rw [← he, dist_smul₀, Real.norm_of_nonneg hr.le] at h
    rw [mem_closedBall]
    exact le_of_mul_le_mul_left (by linarith) hr
  intro z hz
  rw [mem_exterior_iff]
  intro y hy
  have hn : y ∉ closedBall x (ν * r) := fun h ↦
    Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hgap) h hy
  rw [mem_closedBall, ← he, dist_comm] at hn
  have htr := dist_triangle (r • c) (r • z) y
  rw [dist_smul₀, Real.norm_of_nonneg hr.le, dist_comm c z] at htr
  linarith [mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hr.le,
    mul_le_mul_of_nonneg_right hpν hr.le, mul_pos hp hr]

/-- For `r > 0`, a displacement of length at most `p/2` from `exterior X r (3*p/2)`
stays in `exterior X r p`. -/
public lemma exterior_mono (hr : 0 < r) {x z : E} (hx : x ∈ exterior X r (3 * p / 2))
    (hz : dist x z ≤ p / 2) : z ∈ exterior X r p := by
  rw [mem_exterior_iff] at hx ⊢
  intro y hy
  have ht := dist_triangle (r • x) (r • z) y
  rw [dist_smul₀, Real.norm_of_nonneg hr.le] at ht
  linarith [hx y hy, mul_le_mul_of_nonneg_left hz hr.le]

end FractalUncertainty
