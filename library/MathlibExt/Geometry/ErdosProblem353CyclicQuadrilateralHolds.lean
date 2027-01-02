/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/353.lean` (google-deepmind/formal-conjectures, commit
ee045733ed45dd6c40352d322ca2268ea8abc3a5):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.Geometry.TwoD
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.MeasureTheory.Measure.Lebesgue.TriangleArea
import Mathlib.Analysis.Convex.Join
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Cyclic quadrilaterals of area one

Every measurable set of infinite planar measure contains a cyclic kite of area one.
-/

@[expose] public section

open EuclideanGeometry MeasureTheory Metric Set Filter
open scoped EuclideanSpace NNReal ENNReal Topology

namespace MathlibExt.Geometry.ErdosProblem353Wanted

/-- Infinite-measure sets contain area-1 cyclic quadrilaterals. -/
def cyclicQuadrilateral : Prop :=
  ∀ A : Set ℝ², MeasurableSet A → volume A = ⊤ →
    ∃ Q : Set ℝ², Q ⊆ A ∧ Q.ncard = 4 ∧ Cospherical Q ∧
      volume (convexHull ℝ Q) = 1

local notation "ω" => (positiveOrientation : Orientation ℝ ℝ² (Fin 2))

-- The short chord is perpendicular to the diameter `c x` and has half-length `1 / ‖x - c‖`.
private noncomputable def inset (t : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * t ^ 2)) / 2

private noncomputable def tip (c : ℝ²) (σ : ℝ) (x : ℝ²) : ℝ² :=
  let v := x - c
  let t := 1 / ‖v‖ ^ 2
  x - inset t • v + (σ * t) • (ω).rightAngleRotation v

private lemma inset_spec {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    0 ≤ inset t ∧ inset t ≤ t ∧ inset t * (1 - inset t) = t ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 - 4 * t ^ 2 by nlinarith)
  have hp := Real.sqrt_nonneg (1 - 4 * t ^ 2)
  unfold inset
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

private lemma kite_hull (c x y z : ℝ²)
    (hm : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ segment ℝ c x) :
    convexHull ℝ ({c, x, y, z} : Set ℝ²) =
      convexHull ℝ ({c, x, y} : Set ℝ²) ∪ convexHull ℝ ({c, x, z} : Set ℝ²) := by
  refine Subset.antisymm ?_ (union_subset (convexHull_mono (by grind))
    (convexHull_mono (by grind)))
  rw [← convexJoin_segments]
  intro p hp
  obtain ⟨u, hu, w, ⟨a, b, ha, hb, hab, rfl⟩, hpw⟩ := mem_convexJoin.mp hp
  have h (q : ℝ²) : segment ℝ c x ⊆ convexHull ℝ ({c, x, q} : Set ℝ²) :=
    segment_subset_convexHull (by simp) (by simp)
  have hw {q r : ℝ²} {a b : ℝ} (hb : 0 ≤ b) (hab : a + b = 1) (hba : b ≤ a)
      (hm : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • r ∈ segment ℝ c x) :
      a • q + b • r ∈ convexHull ℝ ({c, x, q} : Set ℝ²) := by
    convert convex_convexHull ℝ _ (h q hm) (subset_convexHull ℝ _ (by simp : q ∈ _))
      (show 0 ≤ 2 * b by linarith) (sub_nonneg.mpr hba) (by linarith) using 1
    module
  rcases le_total b a with hba | hab'
  · exact .inl ((convex_convexHull ℝ _).segment_subset (h y hu) (hw hb hab hba hm) hpw)
  · rw [add_comm] at hab hm hpw
    exact .inr ((convex_convexHull ℝ _).segment_subset (h z hu) (hw ha hab hab' hm) hpw)

private lemma kite_area (c x y z : ℝ²)
    (hm : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z ∈ segment ℝ c x)
    (hy : (ω).areaForm (x - c) (y - c) = 1)
    (hz : (ω).areaForm (x - c) (z - c) = -1) :
    ({c, x, y, z} : Set ℝ²).ncard = 4 ∧ volume (convexHull ℝ ({c, x, y, z} : Set ℝ²)) = 1 := by
  let f := (ω).areaForm (x - c)
  have hx : f x = f c := sub_eq_zero.mp (by rw [← map_sub]; exact (ω).areaForm_apply_self _)
  change f (y - c) = 1 at hy
  change f (z - c) = -1 at hz
  rw [map_sub] at hy hz
  constructor
  · have hcx : c ≠ x := by
      rintro rfl
      simp [f] at hy
    refine ncard_eq_four.mpr ⟨c, x, y, z, hcx, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> grind
  let T (q : ℝ²) := convexHull ℝ ({c, x, q} : Set ℝ²)
  have hT (q : ℝ²) : IsCompact (T q) :=
    (by simp : ({c, x, q} : Set ℝ²).Finite).isCompact_convexHull ℝ
  have hpos : T y ⊆ {p | f c ≤ f p} := by
    apply convexHull_min _ (convex_halfSpace_ge f.isLinear (f c))
    rintro p (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith
  have hneg : T z ⊆ {p | f p ≤ f c} := by
    apply convexHull_min _ (convex_halfSpace_le f.isLinear (f c))
    rintro p (rfl | rfl | rfl) <;> simp only [mem_ofPred_eq] <;> linarith
  let D := AffineSubspace.mk' c (LinearMap.ker f)
  have hD (p : ℝ²) : p ∈ D ↔ f p = f c := by
    unfold D
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero]
  have hne : D ≠ ⊤ := by
    intro he
    have := (hD y).mp (by rw [he]; trivial)
    linarith
  have hzero : volume (T y ∩ T z) = 0 := by
    apply measure_mono_null _ (volume.addHaar_affineSubspace D hne)
    exact fun p hp ↦ (hD p).mpr (le_antisymm (hneg hp.2) (hpos hp.1))
  have htri (q : ℝ²) : (volume (T q)).toReal = |(f q - f c) / 2| := by
    rw [← map_sub]
    change (volume (T q)).toReal = |orientedTriangleArea x q c|
    unfold T
    rw [toReal_volume_convexHull_triangle, orientedTriangleArea_eq_det, abs_div]
    norm_num [Matrix.det_fin_three, PiLp.sub_apply]
    ring_nf
  rw [kite_hull c x y z hm, measure_union₀ (hT z).measurableSet.nullMeasurableSet hzero,
    ← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (hT y).measure_lt_top.ne
      (hT z).measure_lt_top.ne, htri, htri, hy, hz]
  norm_num

private lemma kite_geometry (c x : ℝ²) (hr : 2 ≤ ‖x - c‖) :
    let Q : Set ℝ² := {c, x, tip c 1 x, tip c (-1) x}
    Q.ncard = 4 ∧ Cospherical Q ∧ volume (convexHull ℝ Q) = 1 := by
  let v := x - c
  let t := 1 / ‖v‖ ^ 2
  have hv : 2 ≤ ‖v‖ := hr
  have hv' : 0 < ‖v‖ := by linarith
  have ht : t ≤ 1 / 4 := by
    unfold t
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  obtain ⟨ha, ha', he⟩ := inset_spec (by positivity) ht
  have hm : (1 / 2 : ℝ) • tip c 1 x + (1 / 2 : ℝ) • tip c (-1) x ∈ segment ℝ c x := by
    refine ⟨inset t, 1 - inset t, ha, by linarith, by ring, ?_⟩
    dsimp only [tip, t, v]
    module
  have htip (σ : ℝ) : tip c σ x - c = (1 - inset t) • v + (σ * t) • (ω).rightAngleRotation v := by
    dsimp only [tip, t, v]
    module
  have harea (σ : ℝ) : (ω).areaForm (x - c) (tip c σ x - c) = σ := by
    rw [htip]
    change (ω).areaForm v _ = _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Orientation.areaForm_apply_self,
      mul_zero, zero_add, Orientation.areaForm_rightAngleRotation_right, real_inner_self_eq_norm_sq]
    unfold t
    field_simp
  obtain ⟨hn, hvol⟩ := kite_area c x _ _ hm (harea 1) (harea (-1))
  -- By Thales' theorem both tips lie on the circle with diameter `c x`.
  have hd (σ : ℝ) (hσ : σ ^ 2 = 1) : tip c σ x ∈ Sphere.ofDiameter c x := by
    rw [← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, vsub_eq_sub, vsub_eq_sub,
      ← neg_sub, htip, show x - tip c σ x = v - (tip c σ x - c) by unfold v; abel, htip]
    simp only [inner_neg_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, Orientation.inner_rightAngleRotation_left,
      Orientation.inner_rightAngleRotation_right, Orientation.areaForm_apply_self,
      Orientation.areaForm_rightAngleRotation_left, map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (-inner ℝ v v) * he + t ^ 2 * inner ℝ v v * hσ
  have hcx := Sphere.isDiameter_ofDiameter c x
  refine ⟨hn, (Sphere.ofDiameter c x).cospherical.subset ?_, hvol⟩
  rintro p (rfl | rfl | rfl | rfl)
  exacts [hcx.left_mem, hcx.right_mem, hd 1 (by norm_num), hd (-1) (by norm_num)]

private lemma inset_lipschitz {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 4)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) : |inset s - inset t| ≤ |s - t| := by
  obtain ⟨_, ha, he⟩ := inset_spec hs hs'
  obtain ⟨_, hb, hf⟩ := inset_spec ht ht'
  have h : (inset s - inset t) * (1 - inset s - inset t) = (s - t) * (s + t) := by
    linear_combination he - hf
  have hpos : 0 < 1 - inset s - inset t := by linarith
  rw [← mul_le_mul_iff_left₀ hpos]
  nth_rw 1 [← abs_of_pos hpos]
  rw [← abs_mul, h, abs_mul, abs_of_nonneg (add_nonneg hs ht)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private lemma tip_bound (σ a b : ℝ) (hσ : |σ| = 1) (hab : |a| ≤ |b|) (v : ℝ²) :
    ‖(σ * b) • (ω).rightAngleRotation v - a • v‖ ≤ 2 * |b| * ‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hσ,
    LinearIsometryEquiv.norm_map]
  linarith [mul_le_mul_of_nonneg_right hab (norm_nonneg v)]

private lemma tip_displacement (c x : ℝ²) (σ : ℝ) (hσ : |σ| = 1) (hr : 2 ≤ ‖x - c‖) :
    dist (tip c σ x) x ≤ 2 / ‖x - c‖ := by
  let v := x - c
  let t := 1 / ‖v‖ ^ 2
  have hv : 2 ≤ ‖v‖ := hr
  have hv' : 0 < ‖v‖ := by linarith
  have ht : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ht₀ : 0 ≤ t := by positivity
  obtain ⟨ha, ha', _⟩ := inset_spec ht₀ ht
  rw [dist_eq_norm_sub, show tip c σ x - x = (σ * t) • (ω).rightAngleRotation v - inset t • v by
    dsimp only [tip, t, v]; abel]
  refine (tip_bound σ _ _ hσ (by rwa [abs_of_nonneg ha, abs_of_nonneg ht₀]) v).trans ?_
  rw [abs_of_nonneg ht₀]
  change 2 * (1 / ‖v‖ ^ 2) * ‖v‖ ≤ 2 / ‖v‖
  apply le_of_eq
  field_simp

-- In the change of the coefficient, the factor ‖w‖ from scalar multiplication cancels.
private lemma chord_change (v w : ℝ²) (hv : 2 ≤ ‖v‖) (hw : 2 ≤ ‖w‖) :
    |1 / ‖v‖ ^ 2 - 1 / ‖w‖ ^ 2| * ‖w‖ ≤ 1 / ‖v‖ * ‖v - w‖ := by
  have hv' : 0 < ‖v‖ := by linarith
  have hw' : 0 < ‖w‖ := by linarith
  have hsum : 1 / ‖v‖ + 1 / ‖w‖ ≤ 1 := by
    linarith [one_div_le_one_div_of_le (by norm_num) hv, one_div_le_one_div_of_le (by norm_num) hw]
  rw [show 1 / ‖v‖ ^ 2 - 1 / ‖w‖ ^ 2 = 1 / ‖v‖ * ((1 / ‖v‖ + 1 / ‖w‖) * (‖w‖ - ‖v‖)) / ‖w‖ by
    field_simp; ring, abs_div, abs_norm, div_mul_cancel₀ _ hw'.ne', abs_mul, abs_mul,
    abs_of_pos (by positivity), abs_of_pos (by positivity), abs_sub_comm]
  gcongr
  exact (mul_le_of_le_one_left (abs_nonneg _) hsum).trans (abs_norm_sub_norm_le v w)

private lemma tip_error (c x y : ℝ²) (σ : ℝ) (hσ : |σ| = 1)
    (hx : 2 ≤ ‖x - c‖) (hy : 2 ≤ ‖y - c‖) :
    ‖tip c σ x - tip c σ y - (x - y)‖ ≤ 4 / ‖x - c‖ * ‖x - y‖ := by
  let v := x - c
  let w := y - c
  let s := 1 / ‖v‖ ^ 2
  let t := 1 / ‖w‖ ^ 2
  have hv : 2 ≤ ‖v‖ := hx
  have hw : 2 ≤ ‖w‖ := hy
  have hs : s ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have ht : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hs₀ : 0 ≤ s := by positivity
  obtain ⟨ha, ha', _⟩ := inset_spec hs₀ hs
  have hst := inset_lipschitz hs₀ hs (by positivity) ht
  have hdiff : tip c σ x - tip c σ y - (x - y) =
      ((σ * s) • (ω).rightAngleRotation (v - w) - inset s • (v - w)) +
      ((σ * (s - t)) • (ω).rightAngleRotation w - (inset s - inset t) • w) := by
    dsimp only [tip, s, t, v, w]
    simp only [map_sub]
    module
  rw [hdiff]
  refine (norm_add_le_of_le (tip_bound σ (inset s) s hσ
    (by rwa [abs_of_nonneg ha, abs_of_nonneg hs₀]) (v - w)) (tip_bound σ _ _ hσ hst w)).trans ?_
  have h1 : s ≤ 1 / ‖v‖ := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have h2 : |s - t| * ‖w‖ ≤ 1 / ‖v‖ * ‖v - w‖ := chord_change v w hv hw
  rw [abs_of_nonneg hs₀, show x - y = v - w by unfold v w; abel]
  change _ ≤ 4 / ‖v‖ * ‖v - w‖
  rw [show 4 / ‖v‖ = 4 * (1 / ‖v‖) by ring]
  linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (v - w))]

private lemma exists_kite_tips (A : Set ℝ²) (hA : MeasurableSet A) (hvol : volume A = ⊤) :
    ∃ c ∈ A, ∃ x ∈ A, 2 ≤ ‖x - c‖ ∧ tip c 1 x ∈ A ∧ tip c (-1) x ∈ A := by
  obtain ⟨K, hKA, hK, hpos⟩ := hA.exists_lt_isCompact
    (by rw [hvol]; exact ENNReal.zero_lt_top)
  let m : ℝ≥0 := 1 / 2
  have hm : (m : ℝ≥0∞) < ENNReal.ofReal |(ContinuousLinearMap.id ℝ ℝ²).det| := by
    norm_num [m, ContinuousLinearMap.det]
  obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det volume _ hm).and
    self_mem_nhdsWithin).exists
  have hδ' : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδpos
  let ε := (m : ℝ≥0∞) * volume K / 2
  have hε : 0 < ε := ENNReal.half_pos (mul_ne_zero (by unfold m; positivity) hpos.ne')
  obtain ⟨U, hKU, hU, -, hgap⟩ :=
    hK.measurableSet.exists_isOpen_sdiff_lt (hK.measure_lt_top (μ := volume)).ne hε.ne'
  obtain ⟨ρ, hρ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨c, hc, hfar⟩ : ∃ c ∈ A, ∀ x ∈ K, 2 + 2 / ρ + 4 / (δ : ℝ) < ‖x - c‖ := by
    by_contra! hb
    have hsub : A ⊆ cthickening (2 + 2 / ρ + 4 / (δ : ℝ)) K := fun c hc ↦
      let ⟨x, hx, hxc⟩ := hb c hc
      mem_cthickening_of_dist_le c x _ K hx (by rwa [dist_comm, dist_eq_norm_sub])
    exact ((hK.isBounded.cthickening.subset hsub).measure_lt_top (μ := volume)).ne hvol
  have hr (x : ℝ²) (hx : x ∈ K) :
      2 ≤ ‖x - c‖ ∧ 2 / ‖x - c‖ < ρ ∧ 4 / ‖x - c‖ ≤ (δ : ℝ) := by
    have ht : 0 < 2 / ρ := by positivity
    have hd : 0 < 4 / (δ : ℝ) := by positivity
    have h := hfar x hx
    exact ⟨by linarith, (div_lt_comm₀ hρ (by linarith)).mp (by linarith),
      (div_le_comm₀ hδ' (by linarith)).mp (by linarith)⟩
  -- Both bad sets have images in the small gap, and neither map shrinks much volume.
  let bad (σ : ℝ) := {x ∈ K | tip c σ x ∉ K}
  have hbad (σ : ℝ) (hσ : |σ| = 1) : (m : ℝ≥0∞) * volume (bad σ) < ε := by
    refine lt_of_le_of_lt (hδ (bad σ) (tip c σ) ?_) ((measure_mono ?_).trans_lt hgap)
    · intro x hx y hy
      exact (tip_error c x y σ hσ (hr x hx.1).1 (hr y hy.1).1).trans
        (mul_le_mul_of_nonneg_right (hr x hx.1).2.2 (norm_nonneg _))
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hthick (mem_thickening_iff.mpr ⟨x, hx.1,
        (tip_displacement c x σ hσ (hr x hx.1).1).trans_lt (hr x hx.1).2.1⟩), hx.2⟩
  by_contra! h
  have hcover : K ⊆ bad 1 ∪ bad (-1) := by
    intro x hx
    by_cases hy : tip c 1 x ∈ K
    · exact Or.inr ⟨hx, fun hz ↦ h c hc x (hKA hx) (hr x hx).1 (hKA hy) (hKA hz)⟩
    · exact Or.inl ⟨hx, hy⟩
  exact ((mul_le_mul_right ((measure_mono hcover).trans (measure_union_le _ _)) _).trans_lt
    (mul_add (m : ℝ≥0∞) _ _ ▸ ENNReal.add_lt_add (hbad 1 (by norm_num))
      (hbad (-1) (by norm_num)))).ne (ENNReal.add_halves _).symm

/--
Resolved true: Every formalized target is proved. Koizumi (arXiv:2501.01914, Proc. Amer. Math.
Soc.) proved that every measurable planar set of infinite measure contains the vertices of an
isosceles trapezoid, an isosceles triangle, and a right-angled triangle of area 1; Kovač and
Predojević (arXiv:2412.11725) proved the cyclic-quadrilateral case. Their negative answer for
convex polygons with congruent sides concerns a source variant that is not formalized here
(erdosproblems.com/353, checked 2026-10-22: proved (Lean)). This target holds: Kovač and
Predojević (arXiv:2412.11725): such a set contains four distinct points on a circle whose
quadrilateral has area 1. Source: Junnosuke Koizumi, Isosceles trapezoids of unit area with
vertices in sets of infinite planar measure, arXiv:2501.01914 (trapezoid, isosceles-triangle,
and right-triangle parts), Proc. Amer. Math. Soc. 153 (2025), 4753–4758,
https://arxiv.org/abs/2501.01914; Kovač–Predojević [KoPr24], Polygons of unit area with vertices
in sets of infinite planar measure, arXiv:2412.11725 (cyclic-quadrilateral positive and
congruent-sides negative parts), https://arxiv.org/abs/2412.11725. Moved from
`OpenConjectures/Geometry/ErdosProblem353`.
-/
public theorem cyclicQuadrilateral_holds : cyclicQuadrilateral := by
  intro A hA hvol
  obtain ⟨c, hc, x, hx, hr, hy, hz⟩ := exists_kite_tips A hA hvol
  exact ⟨_, insert_subset hc (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))),
    kite_geometry c x hr⟩

end MathlibExt.Geometry.ErdosProblem353Wanted
