/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonpositive spatial parameters of a hinged unit beam

## i. Overview

The profile and its first derivative are differentiated within the closed interval.
The next two derivatives are needed only in the interior. No continuity of the curvature
at the supports is assumed.

## ii. Key results

* `HingedKernel.nonpositive_mode_zero`: no nonpositive real number is a spatial eigenvalue.

## iii. Table of contents

* A. Secants at the supports
* B. Convexity and vanishing of the profile

## iv. References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (ed. 6, version 6.12, §5.2, pp. 282–283)][lebl2026diffyqs612] (not read; unverified).
-/

public section

namespace HingedKernel

open Set Filter
open scoped Topology

variable {f g k l : ℝ → ℝ} {r : ℝ}

/-! ## A. Secants at the supports -/

private lemma slope_point (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (k x) (Icc 0 1) x)
    {b v : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hne : b ≠ v) :
    ∃ u ∈ uIoo b v, k u = slope g b v := by
  have ordered {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : x < y) :
      ∃ u ∈ Ioo x y, k u = slope g x y := by
    rw [slope_def_field]
    apply exists_hasDerivAt_eq_slope g k h
    · exact fun u hu => (hg u (Icc_subset_Icc hx.1 hy.2 hu)).continuousWithinAt.mono
        (Icc_subset_Icc hx.1 hy.2)
    · intro u hu
      have h₀ := hx.1.trans_lt hu.1
      have h₁ := hu.2.trans_le hy.2
      exact (hg u ⟨h₀.le, h₁.le⟩).hasDerivAt (Icc_mem_nhds h₀ h₁)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIoo_of_lt h]
    exact ordered hb hv h
  · rw [uIoo_of_gt h, slope_comm]
    exact ordered hv hb h

-- Use a secant slope of g instead of assuming continuity of the curvature at b.
private lemma small_near_support (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (k x) (Icc 0 1) x)
    {b t ε : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hne : b ≠ t)
    (fb : f b = 0) (kb : k b = 0) (hε : 0 < ε) :
    ∃ u ∈ uIoo b t, k u ^ 2 - r * f u ^ 2 < ε := by
  have sub : uIoo b t ⊆ Icc (0 : ℝ) 1 := (uIoo_subset_Ioo hb ht).trans Ioo_subset_Icc_self
  have : NeBot (𝓝[uIoo b t] b) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_uIoo hne]
    exact left_mem_uIcc)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' left_notMem_uIoo).mp ((hg b hb).mono sub)
  rw [kb] at hs
  have small : ∀ᶠ v in 𝓝[uIoo b t] b, slope g b v ^ 2 < ε / 2 :=
    (hs.pow 2).eventually (gt_mem_nhds (by simpa using half_pos hε))
  have lim : Tendsto (fun x => -r * f x ^ 2) (𝓝[Icc (0 : ℝ) 1] b) (𝓝 0) := by
    simpa [fb] using ((hf b hb).tendsto.pow 2).const_mul (-r)
  obtain ⟨δ, hδ, hbound⟩ := Metric.mem_nhdsWithin_iff.mp (lim (gt_mem_nhds (half_pos hε)))
  have near : ∀ᶠ v in 𝓝[uIoo b t] b, dist v b < δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ)
  obtain ⟨v, hv, hd, hv'⟩ := (eventually_mem_nhdsWithin.and (near.and small)).exists
  obtain ⟨u, hu, he⟩ := slope_point hg hb (sub hv) (fun e => left_notMem_uIoo (e ▸ hv))
  have hu' : u ∈ uIoo b t := uIoo_subset_Ioo left_mem_uIcc (uIoo_subset_uIcc_self hv) hu
  have hud : dist u b < δ := by
    rw [dist_comm] at hd ⊢
    exact (Real.dist_left_le_of_mem_uIcc (uIoo_subset_uIcc_self hu)).trans_lt hd
  have huε : -r * f u ^ 2 < ε / 2 := hbound ⟨hud, sub hu'⟩
  exact ⟨u, hu', by rw [he]; linarith⟩

/-! ## B. Convexity and vanishing of the profile -/

private lemma convex_energy (hr : r ≤ 0)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (k x) x)
    (hk : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt k (l x) x)
    (hl : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt l (r * f x) x) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun x => k x ^ 2 - r * f x ^ 2) := by
  let F (x : ℝ) := k x ^ 2 - r * f x ^ 2
  let G (x : ℝ) := 2 * (k x * l x - r * (f x * g x))
  have hF (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (G x) x := by
    apply (((hk x hx).pow 2).sub (((hf x hx).pow 2).const_mul r)).congr_deriv
    simp [G]
    ring
  -- The terms involving f times k cancel by the spatial equation.
  have hG (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt G (2 * (l x ^ 2 - r * g x ^ 2)) x := by
    apply ((((hk x hx).mul (hl x hx)).sub
      (((hf x hx).mul (hg x hx)).const_mul r)).const_mul 2).congr_deriv
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo 0 1) (f := F) (f' := G)
    (f'' := fun x => 2 * (l x ^ 2 - r * g x ^ 2))
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hF x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (hG x (interior_subset hx)).hasDerivWithinAt) ?_
  exact fun x _ => mul_nonneg zero_le_two (sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _)).trans (sq_nonneg _)))

/-- Let `r ≤ 0` be real and let `g` and `k` be the first two successive derivatives of a
real profile `f` within `[0,1]`. Suppose the third derivative is `l` and the fourth is
`r * f` on `(0,1)`. If the displacement `f` and curvature `k` vanish at both ends, then
`f` vanishes on `[0,1]`. This excludes nonpositive spatial eigenvalues for a hinged unit beam.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (ed. 6, version
6.12, §5.2, pp. 282–283, spatial equation following (5.5), hinged boundary conditions and
Exercise 5.2.1, p. 283)][lebl2026diffyqs612] (not read; unverified). -/
lemma nonpositive_mode_zero (hr : r ≤ 0)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (k x) (Icc 0 1) x)
    (hk : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt k (l x) x)
    (hl : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt l (r * f x) x)
    (f₀ : f 0 = 0) (f₁ : f 1 = 0) (k₀ : k 0 = 0) (k₁ : k 1 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  have fc : ContinuousOn f (Icc (0 : ℝ) 1) := fun x hx => (hf x hx).continuousWithinAt
  have hconv := convex_energy hr
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx => (hg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hk hl
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : k t = 0 := by
    rw [interior_Icc] at ht
    have hle : k t ^ 2 - r * f t ^ 2 ≤ 0 := by
      by_contra! hpos
      have ht' := Ioo_subset_Icc_self ht
      obtain ⟨u, hu, hlt⟩ := small_near_support (r := r) fc hg h₀ ht' ht.1.ne f₀ k₀ hpos
      obtain ⟨v, hv, hgt⟩ := small_near_support (r := r) fc hg h₁ ht' ht.2.ne' f₁ k₁ hpos
      rw [uIoo_of_lt ht.1] at hu
      rw [uIoo_of_gt ht.2] at hv
      have hmax := hconv.le_max_of_mem_Icc ⟨hu.1, hu.2.trans ht.2⟩
        ⟨ht.1.trans hv.1, hv.2⟩ (show t ∈ Icc u v from ⟨hu.2.le, hv.1.le⟩)
      exact (max_lt hlt hgt).not_ge hmax
    exact sq_eq_zero_iff.mp (le_antisymm ((sub_nonpos.mp hle).trans
      (mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _))) (sq_nonneg _))
  have df (x : ℝ) (hx : x ∈ interior (Icc (0 : ℝ) 1)) :=
    (hf x (interior_subset hx)).mono interior_subset
  have dg (x : ℝ) (hx : x ∈ interior (Icc (0 : ℝ) 1)) :=
    (hg x (interior_subset hx)).mono interior_subset
  have upper := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) fc df dg
    (fun x hx => (hzero x hx).ge)
  have lower := concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) fc df dg
    (fun x hx => (hzero x hx).le)
  intro x hx
  exact le_antisymm (by simpa [f₀, f₁] using upper.le_max_of_mem_Icc h₀ h₁ hx)
    (by simpa [f₀, f₁] using lower.min_le_of_mem_Icc h₀ h₁ hx)

end HingedKernel
