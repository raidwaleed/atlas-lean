/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticFunctionLimits

import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.Analysis.Complex.SeveralVariables.Germ.AtPoint
import MathlibExt.Analysis.Complex.SeveralVariables.ZeroSet

/-!
# Balls in charts and reduced fractions of holomorphic functions

Every complex point has arbitrarily small neighbourhoods that a chart identifies with a ball. The
points of such a neighbourhood at which a holomorphic function does not vanish form a connected
dense set, unless the function is zero. A quotient of two holomorphic functions can be reduced near
a point.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf

open TopologicalSpace Filter Topology Metric
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.SeveralComplexVariables

variable {X : ComplexScheme} {d : ℕ} [AnalyticManifold X d]

variable (d) in
/-- The part of the domain of the preferred chart at a point that is sent to a ball around the image
of the point. -/
def chartBall (y : space X) (ρ : ℝ) : Opens (space X) :=
  ⟨(chartAt (CoordinateSpace d) y).source ∩ chartAt (CoordinateSpace d) y ⁻¹'
    ball (chartAt (CoordinateSpace d) y y) ρ,
    (chartAt (CoordinateSpace d) y).isOpen_inter_preimage isOpen_ball⟩

theorem mem_chartBall_iff {y q : space X} {ρ : ℝ} : q ∈ chartBall d y ρ ↔
    q ∈ (chartAt (CoordinateSpace d) y).source ∧
      chartAt (CoordinateSpace d) y q ∈ ball (chartAt (CoordinateSpace d) y y) ρ := by
  exact Iff.rfl

theorem mem_chartBall (y : space X) {ρ : ℝ} (hρ : 0 < ρ) : y ∈ chartBall d y ρ :=
  mem_chartBall_iff.2 ⟨mem_chart_source _ y, mem_ball_self hρ⟩

variable (d) in
/-- Every neighbourhood of a point contains a ball in the preferred chart. -/
theorem exists_chartBall_le {O : Opens (space X)} {y : space X} (hy : y ∈ O) : ∃ ρ > 0,
    chartBall d y ρ ≤ O ∧ ball (chartAt (CoordinateSpace d) y y) ρ ⊆
      (chartAt (CoordinateSpace d) y).target := by
  have hys := mem_chart_source (CoordinateSpace d) y
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 ((isOpen_chartSet (d := d) y O.2).mem_nhds
    (show chartAt (CoordinateSpace d) y y ∈ chartSet d y O from
      ⟨(chartAt (CoordinateSpace d) y).map_source hys, by
        rw [Set.mem_preimage, (chartAt (CoordinateSpace d) y).left_inv hys]
        exact hy⟩))
  refine ⟨ρ, hρ, fun q hq ↦ ?_, fun z hz ↦ (h hz).1⟩
  obtain ⟨hqs, hq⟩ := mem_chartBall_iff.1 hq
  have h₁ := (h hq).2
  rwa [Set.mem_preimage, (chartAt (CoordinateSpace d) y).left_inv hqs] at h₁

section NonVanishing

variable {y : space X} {ρ : ℝ} (hρ : ball (chartAt (CoordinateSpace d) y y) ρ ⊆
  (chartAt (CoordinateSpace d) y).target) {w : space X → ℂ} (hw : HolOn X d (chartBall d y ρ) w)

include hρ in
private theorem symm_mem_chartBall {z : CoordinateSpace d}
    (hz : z ∈ ball (chartAt (CoordinateSpace d) y y) ρ) :
    (chartAt (CoordinateSpace d) y).symm z ∈ chartBall d y ρ :=
  mem_chartBall_iff.2 ⟨(chartAt (CoordinateSpace d) y).map_target (hρ hz), by
    rwa [(chartAt (CoordinateSpace d) y).right_inv (hρ hz)]⟩

include hρ hw in
private theorem differentiableOn_ball : DifferentiableOn ℂ
    (fun z ↦ w ((chartAt (CoordinateSpace d) y).symm z))
      (ball (chartAt (CoordinateSpace d) y y) ρ) :=
  (hw.differentiableOn (chartBall d y ρ).2 y).mono fun _ hz ↦ ⟨hρ hz, symm_mem_chartBall hρ hz⟩

include hρ in
private theorem image_ne_zero : (chartAt (CoordinateSpace d) y).symm ''
    {z | z ∈ ball (chartAt (CoordinateSpace d) y y) ρ ∧
      w ((chartAt (CoordinateSpace d) y).symm z) ≠ 0} =
        {q | q ∈ chartBall d y ρ ∧ w q ≠ 0} := by
  ext q
  constructor
  · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
    exact ⟨symm_mem_chartBall hρ hz, hw⟩
  · rintro ⟨hq, hw⟩
    obtain ⟨hqs, hq⟩ := mem_chartBall_iff.1 hq
    refine ⟨chartAt (CoordinateSpace d) y q, ⟨hq, ?_⟩, (chartAt (CoordinateSpace d) y).left_inv hqs⟩
    rwa [(chartAt (CoordinateSpace d) y).left_inv hqs]

variable (hne : ∃ q ∈ chartBall d y ρ, w q ≠ 0)

include hρ hw hne in
/-- The points of a ball in a chart at which a holomorphic function does not vanish form a connected
set. -/
theorem isPreconnected_ne_zero : IsPreconnected {q | q ∈ chartBall d y ρ ∧ w q ≠ 0} := by
  rw [← image_ne_zero hρ]
  obtain ⟨q, hq, hq₀⟩ := hne
  obtain ⟨hqs, hq⟩ := mem_chartBall_iff.1 hq
  refine (isConnected_setOf_ne_zero isOpen_ball (convex_ball _ _).isPreconnected
    (differentiableOn_ball hρ hw) ⟨_, hq, ?_⟩).isPreconnected.image _ ?_
  · rwa [(chartAt (CoordinateSpace d) y).left_inv hqs]
  · exact (chartAt (CoordinateSpace d) y).continuousOn_symm.mono fun z hz ↦ hρ hz.1

include hρ hw hne in
/-- The points of a ball in a chart at which a holomorphic function does not vanish form a dense
subset of the ball. -/
theorem mem_closure_ne_zero {q : space X} (hq : q ∈ chartBall d y ρ) :
    q ∈ closure {q | q ∈ chartBall d y ρ ∧ w q ≠ 0} := by
  rw [← image_ne_zero hρ]
  obtain ⟨q₀, hq₀, hw₀⟩ := hne
  obtain ⟨hqs₀, hq₀⟩ := mem_chartBall_iff.1 hq₀
  obtain ⟨hqs, hq⟩ := mem_chartBall_iff.1 hq
  have h₁ := subset_closure_setOf_ne_zero isOpen_ball (convex_ball _ _).isPreconnected
    (differentiableOn_ball hρ hw) ⟨_, hq₀, by
      rwa [(chartAt (CoordinateSpace d) y).left_inv hqs₀]⟩ hq
  have h₂ : ContinuousAt (chartAt (CoordinateSpace d) y).symm
      (chartAt (CoordinateSpace d) y q) :=
    (chartAt (CoordinateSpace d) y).continuousAt_symm (hρ hq)
  have h₃ := h₂.continuousWithinAt.mem_closure_image h₁
  rwa [(chartAt (CoordinateSpace d) y).left_inv hqs] at h₃

end NonVanishing

/-! ### Reduced fractions -/

/-- On a complex scheme with a complex analytic manifold structure of dimension `d`, the
preferred chart at `y` expressed in the product coordinates of `ℂᵈ`. -/
private def coordChart (y : space X) : OpenPartialHomeomorph (space X) (Fin d → ℂ) :=
  (chartAt (CoordinateSpace d) y).transHomeomorph (EuclideanSpace.equiv (Fin d) ℂ).toHomeomorph

/-- The coordinates of a point in the preferred chart at `y`. -/
private def crd (y q : space X) : Fin d → ℂ := coordChart y q

/-- The point with given coordinates in the preferred chart at `y`. -/
private def pt (y : space X) (z : Fin d → ℂ) : space X := (coordChart y).symm z

private theorem analyticAt_comp_pt {y : space X} {N : Opens (space X)} (hy : y ∈ N)
    {w : space X → ℂ} (hw : HolOn X d N w) :
    AnalyticAt ℂ (fun z ↦ w (pt (d := d) y z)) (crd y y) := by
  let e := EuclideanSpace.equiv (Fin d) ℂ
  have hys := mem_chart_source (CoordinateSpace d) y
  have h₁ : IsOpen (e.symm ⁻¹' chartSet d y N) := (isOpen_chartSet y N.2).preimage
    e.symm.continuous
  have h₂ : DifferentiableOn ℂ (fun z ↦ w (pt (d := d) y z)) (e.symm ⁻¹' chartSet d y N) :=
    (hw.differentiableOn N.2 y).comp e.symm.differentiable.differentiableOn fun _ hz ↦ hz
  refine analyticAt_of_differentiableOn h₁ h₂ ?_
  have h₃ : e.symm (crd (d := d) y y) = chartAt (CoordinateSpace d) y y :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  rw [Set.mem_preimage, h₃]
  refine ⟨(chartAt (CoordinateSpace d) y).map_source hys, ?_⟩
  rw [Set.mem_preimage, (chartAt (CoordinateSpace d) y).left_inv hys]
  exact hy

private theorem exists_holOn_comp_crd {y : space X} {W : (Fin d → ℂ) → ℂ}
    (hW : AnalyticAt ℂ W (crd y y)) : ∃ N : Opens (space X), y ∈ N ∧
      HolOn X d N fun q ↦ W (crd y q) := by
  let e := EuclideanSpace.equiv (Fin d) ℂ
  obtain ⟨S, hS, hSo, hyS⟩ := _root_.mem_nhds_iff.1 hW.eventually_analyticAt
  have h₁ : DifferentiableOn ℂ (fun z ↦ W (e z)) (e ⁻¹' S) := fun z hz ↦
    ((hS hz).differentiableAt.comp z e.differentiable.differentiableAt).differentiableWithinAt
  have h₂ := holOn_of_differentiableOn y (hSo.preimage e.continuous) h₁
  exact ⟨⟨_, (chartAt (CoordinateSpace d) y).isOpen_inter_preimage (hSo.preimage e.continuous)⟩,
    ⟨mem_chart_source _ y, hyS⟩, h₂⟩

private def toGerm {y : space X} {N : Opens (space X)} (hy : y ∈ N) {w : space X → ℂ}
    (hw : HolOn X d N w) : holomorphicGermsAt (crd (d := d) y y) :=
  ⟨((fun z ↦ w (pt (d := d) y z)) : Germ (𝓝 (crd (d := d) y y)) ℂ), _, analyticAt_comp_pt hy hw,
    rfl⟩

/-- An equality of germs gives an equality of functions near the point. -/
private theorem eventually_eq_of_germ {y : space X} {W : (Fin d → ℂ) → ℂ} {w : space X → ℂ}
    (h : (W : Germ (𝓝 (crd (d := d) y y)) ℂ) = (w ∘ pt y : (Fin d → ℂ) → ℂ)) :
    ∀ᶠ q in 𝓝 y, w q = W (crd y q) := by
  let e := coordChart (d := d) y
  have hy : y ∈ e.source := mem_chart_source _ y
  have he : W =ᶠ[𝓝 (e y)] w ∘ e.symm := Germ.coe_eq.1 h
  filter_upwards [(e.continuousAt hy).tendsto.eventually he, e.eventually_left_inverse hy]
    with q hq hq'
  exact (congrArg w hq').symm.trans hq.symm

/-- On the complex points of a scheme with a complex manifold structure of dimension `d`, let
`w` be holomorphic on an open neighbourhood `N` of `y`. If `A` and `B` represent holomorphic germs
`a` and `b` at the coordinates of `y` and their product is the germ of `w` in this chart, then
`w` agrees near `y` with the product of `A` and `B` evaluated in these coordinates. -/
private theorem eventually_mul_of_germ {y : space X} {A B : (Fin d → ℂ) → ℂ}
    {a b : holomorphicGermsAt (crd (d := d) y y)} (hA : (A : Germ _ ℂ) = a.val)
    (hB : (B : Germ _ ℂ) = b.val) {N : Opens (space X)} {hy : y ∈ N} {w : space X → ℂ}
    {hw : HolOn X d N w} (h : a * b = toGerm hy hw) :
    ∀ᶠ q in 𝓝 y, w q = A (crd y q) * B (crd y q) := by
  refine eventually_eq_of_germ (W := A * B) ?_
  rw [Germ.coe_mul, hA, hB]
  exact congrArg Subtype.val h

/-- **Reduced fractions.** Let `u` and `v` be holomorphic near a point, with `v` not zero near the
point. After division by a common factor, every holomorphic function `c` with `c * u` divisible
by `v` near the point is divisible by the denominator. -/
theorem exists_reduced_fraction {y : space X} {O : Opens (space X)} (hy : y ∈ O)
    {u v : space X → ℂ} (hu : HolOn X d O u) (hv : HolOn X d O v)
    (hv₀ : ∃ᶠ q in 𝓝 y, v q ≠ 0) :
    ∃ (U : Opens (space X)) (g t h : space X → ℂ), y ∈ U ∧ HolOn X d U g ∧ HolOn X d U t ∧
      HolOn X d U h ∧ (∀ q ∈ U, u q = g q * t q ∧ v q = g q * h q) ∧
      ∀ (N : Opens (space X)) (c s : space X → ℂ), y ∈ N → HolOn X d N c → HolOn X d N s →
        (∀ q ∈ N, c q * u q = s q * v q) → ∃ (N' : Opens (space X)) (e : space X → ℂ),
          y ∈ N' ∧ HolOn X d N' e ∧ ∀ q ∈ N', c q = h q * e q := by
  have hV : toGerm hy hv ≠ 0 := by
    intro h₀
    have hz := eventually_eq_of_germ (y := y) (d := d) (w := v) (W := 0)
      (congrArg Subtype.val h₀.symm)
    exact hv₀ (hz.mono fun _ hq h ↦ h hq)
  obtain ⟨h₀, t₀, g₀, hrel, hgh, hgt⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hV (toGerm hy hu)
  have hg₀ : g₀ ≠ 0 := fun h ↦ hV (by rw [← hgh, h, zero_mul])
  obtain ⟨H, hHa, hH⟩ := h₀.2
  obtain ⟨T, hTa, hT⟩ := t₀.2
  obtain ⟨G, hGa, hG⟩ := g₀.2
  obtain ⟨Nh, hyh, hNh⟩ := exists_holOn_comp_crd hHa
  obtain ⟨Nt, hyt, hNt⟩ := exists_holOn_comp_crd hTa
  obtain ⟨Ng, hyg, hNg⟩ := exists_holOn_comp_crd hGa
  obtain ⟨S, hS, hSo, hyS⟩ := _root_.mem_nhds_iff.1
    ((eventually_mul_of_germ hG hT hgt).and (eventually_mul_of_germ hG hH hgh))
  let U : Opens (space X) := (Nh ⊓ (Nt ⊓ Ng)) ⊓ ⟨S, hSo⟩
  have hUh : (U : Set (space X)) ⊆ Nh := fun q hq ↦ hq.1.1
  have hUt : (U : Set (space X)) ⊆ Nt := fun q hq ↦ hq.1.2.1
  have hUg : (U : Set (space X)) ⊆ Ng := fun q hq ↦ hq.1.2.2
  refine ⟨U, fun q ↦ G (crd y q), fun q ↦ T (crd y q), fun q ↦ H (crd y q),
    ⟨⟨hyh, hyt, hyg⟩, hyS⟩, hNg.mono hUg, hNt.mono hUt, hNh.mono hUh, fun _ hq ↦ hS hq.2,
    fun N c s hyN hc hs hcs ↦ ?_⟩
  · -- Cancel the common factor in the ring of germs.
    have h₃ : toGerm hyN hc * toGerm hy hu = toGerm hyN hs * toGerm hy hv := by
      let e := coordChart (d := d) y
      refine Subtype.ext (Germ.coe_eq (f := (c * u) ∘ e.symm) (g := (s * v) ∘ e.symm) |>.2 ?_)
      exact ((e.tendsto_symm (mem_chart_source _ y)).eventually (N.2.mem_nhds hyN)).mono
        fun _ hz ↦ hcs _ hz
    have h₄ : toGerm hyN hc * t₀ = toGerm hyN hs * h₀ := by
      refine mul_left_cancel₀ hg₀ ?_
      rw [mul_left_comm, hgt, h₃, mul_left_comm, hgh]
    obtain ⟨e₀, he₀⟩ : h₀ ∣ toGerm hyN hc :=
      hrel.dvd_of_dvd_mul_right (h₄ ▸ dvd_mul_left _ _)
    obtain ⟨E, hEa, hE⟩ := e₀.2
    obtain ⟨Ne, hye, hNe⟩ := exists_holOn_comp_crd hEa
    obtain ⟨S', hS', hSo', hyS'⟩ := _root_.mem_nhds_iff.1 (eventually_mul_of_germ hH hE he₀.symm)
    exact ⟨Ne ⊓ ⟨S', hSo'⟩, fun q ↦ E (crd y q), ⟨hye, hyS'⟩,
      hNe.mono fun _ hq ↦ hq.1, fun _ hq ↦ hS' hq.2⟩

end MathlibExt.AlgebraicGeometry.AnalyticFunctionSheaf
