/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.AnalyticChange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regular pieces of a stationary locus

Where `dg = e dt` holds on a neighbourhood and `dt` is nonzero, the selected critical value
has derivative `e` relative to the corresponding piece of the set of parameters.
-/

@[expose] public section

open Filter Set Topology Module
open scoped ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f d : ℝ → ℝ} {S : Set X} {t g e : X → ℝ} {x : X}

private theorem constant_on_slice {A : X →L[ℝ] ℝ} {U : Set X} (hU : Convex ℝ U)
    (h : ∀ z ∈ U, HasFDerivAt g (e z • A) z) {z w : X} (hz : z ∈ U) (hw : w ∈ U)
    (heq : A z = A w) : g z = g w := by
  let l : ℝ → X := fun s ↦ z + s • (w - z)
  have hl : MapsTo l (Icc 0 1) U := by
    intro s hs
    have he : l s = (1 - s) • z + s • w := by unfold l; module
    rw [he]
    exact hU hz hw (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (g ∘ l) 0 s := by
    intro s hs
    have hd : HasDerivAt l (w - z) s := by
      simpa [l] using (((hasDerivAt_id' s).smul_const (w - z)).const_add z)
    exact ((h _ (hl hs)).comp_hasDerivAt s hd).congr_deriv (by simp [heq])
  have h₀ := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ ↦ 0) (C := 0) (fun s hs ↦ (hder s hs).hasDerivWithinAt) (by simp)
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  simpa [l, sub_eq_zero] using h₀

private theorem linear_piece {A : X →L[ℝ] ℝ} {v : X} (hv : A v = 1) {U : Set X}
    (hu : IsOpen U) (hU : Convex ℝ U) (h : ∀ z ∈ U, HasFDerivAt g (e z • A) z) (hS : S ⊆ U)
    (hf : ∀ z ∈ S, f (A z) = g z) (hd : ∀ z ∈ S, d (A z) = e z) : Sloped f d (A '' S) := by
  apply Sloped.single
  rintro _ ⟨z, hz, rfl⟩
  let l : ℝ → X := fun r ↦ z + (r - A z) • v
  have hl : HasDerivAt l v (A z) := by
    simpa [l] using ((((hasDerivAt_id' (A z)).sub_const (A z)).smul_const v).const_add z)
  have he : l (A z) = z := by simp [l]
  have hder : HasDerivAt (g ∘ l) (d (A z)) (A z) := by
    apply ((h z (hS hz)).comp_hasDerivAt_of_eq (A z) hl he.symm).congr_deriv
    simp [hv, hd z hz]
  refine hder.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [he, hf z hz])
  have hmem : ∀ᶠ r in 𝓝 (A z), l r ∈ U :=
    hl.continuousAt.eventually (hu.mem_nhds (he.symm ▸ hS hz))
  filter_upwards [self_mem_nhdsWithin, hmem.filter_mono nhdsWithin_le_nhds] with r hr hrU
  obtain ⟨w, hw, rfl⟩ := hr
  rw [hf w hw, Function.comp_apply]
  exact constant_on_slice hU h (hS hw) hrU (by simp [l, hv])

private theorem flatten_differential {G : X → X} {A : X →L[ℝ] ℝ} {z : X}
    (hd : fderiv ℝ g (G z) = e (G z) • fderiv ℝ t (G z))
    (hg : AnalyticAt ℝ g (G z)) (ht : AnalyticAt ℝ t (G z)) (hG : AnalyticAt ℝ G z)
    (he : ∀ᶠ u in 𝓝 z, t (G u) = A u) : HasFDerivAt (g ∘ G) ((e ∘ G) z • A) z := by
  have ht' := ht.differentiableAt.hasFDerivAt.comp z hG.differentiableAt.hasFDerivAt
  have hA : A = (fderiv ℝ t (G z)).comp (fderiv ℝ G z) :=
    A.hasFDerivAt.unique (ht'.congr_of_eventuallyEq (he.mono fun _ h ↦ h.symm))
  apply (hg.differentiableAt.hasFDerivAt.comp z hG.differentiableAt.hasFDerivAt).congr_fderiv
  rw [hd, hA]
  rfl

/- In a complete space, near a point of an analytic locus where the parameter differential is
nonzero and the stationarity identity holds in a neighbourhood, the parameter image admits a
countable slope cover. -/
theorem AnalyticLocus.regular [CompleteSpace X] (h : AnalyticLocus f d S t g e) (hx : x ∈ S)
    (hne : fderiv ℝ t x ≠ 0) (hh : ∀ᶠ z in 𝓝 x, fderiv ℝ g z = e z • fderiv ℝ t z) :
    ∃ U ∈ 𝓝 x, Sloped f d (t '' (S ∩ U)) := by
  let A := fderiv ℝ t x
  obtain ⟨F, G, v, hv, hF, hi, hc, ha, hl, hr⟩ := analytic_straighten (h.parameter x hx) hne
  have hG : Tendsto G (𝓝 (F x)) (𝓝 x) := by simpa only [hi] using ha.continuousAt.tendsto
  have h₁ : ∀ᶠ z in 𝓝 (F x), HasFDerivAt (g ∘ G) ((e ∘ G) z • A) z := by
    filter_upwards [ha.eventually_analyticAt, hG.eventually hh,
      hG.eventually (h.action x hx).eventually_analyticAt,
      hG.eventually (h.parameter x hx).eventually_analyticAt, eventually_eventually_nhds.mpr hr]
      with z hz hd hg ht he
    exact flatten_differential hd hg ht hz he
  obtain ⟨r, hr₀, hder⟩ := Metric.eventually_nhds_iff_ball.mp h₁
  let U := {y | G (F y) = y ∧ F y ∈ Metric.ball (F x) r}
  have hu : U ∈ 𝓝 x := hl.and (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr₀))
  refine ⟨U, hu, ?_⟩
  let T := F '' (S ∩ U)
  have hT : T ⊆ Metric.ball (F x) r := by
    rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
    exact hy.2
  have hf' : ∀ z ∈ T, f (A z) = (g ∘ G) z := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rw [Function.comp_apply, hy'.1, hF, h.value_eq y hy]
  have hd' : ∀ z ∈ T, d (A z) = (e ∘ G) z := by
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    rw [Function.comp_apply, hy'.1, hF, h.slope_eq y hy]
  apply (linear_piece hv Metric.isOpen_ball (convex_ball _ _) hder hT hf' hd').mono
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨F y, ⟨y, hy, rfl⟩, hF y⟩

/- If the parameter differential vanishes in a neighbourhood of a point of an analytic locus, the
local parameter image admits a countable slope cover. -/
theorem AnalyticLocus.constant (h : AnalyticLocus f d S t g e) (hx : x ∈ S)
    (hh : ∀ᶠ z in 𝓝 x, fderiv ℝ t z = 0) : ∃ U ∈ 𝓝 x, Sloped f d (t '' (S ∩ U)) := by
  obtain ⟨r, hr, hrt⟩ := Metric.eventually_nhds_iff_ball.mp
    (hh.and (h.parameter x hx).eventually_analyticAt)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds _ hr, (Sloped.singleton f d (t x)).mono ?_⟩
  rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
  have h₁ : ∀ y ∈ Metric.ball x r, HasFDerivAt t (0 : X →L[ℝ] ℝ) y := fun y hy ↦
    (hrt y hy).2.differentiableAt.hasFDerivAt.congr_fderiv (hrt y hy).1
  have h₂ := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun _ ↦ (0 : X →L[ℝ] ℝ)) (C := 0) (fun y hy ↦ (h₁ y hy).hasFDerivWithinAt)
    (by simp) (Metric.mem_ball_self hr) hz
  simpa only [mem_singleton_iff, zero_mul, norm_le_zero_iff, sub_eq_zero] using h₂

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
