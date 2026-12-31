/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Continuous selections from countably many branches

A continuous real function on a half-line with a bounded derivative along each member of a
countable cover is locally absolutely continuous if the bounds are uniform on compact intervals.
Its derivative agrees almost everywhere with the prescribed derivatives on the cover.
-/

@[expose] public section

open Filter Set MeasureTheory Topology

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {f d : ℝ → ℝ} {a b : ℝ}

/- The ray `[a, ∞)` is covered by countably many sets, relative to each of which the function `f`
has the prescribed derivative `d`. The sets need not be intervals or measurable. -/
def HasBranchSlopes (f d : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ s : ℕ → Set ℝ, Ici a ⊆ ⋃ n, s n ∧ ∀ n, ∀ x ∈ s n, HasDerivWithinAt f (d x) (s n) x

private theorem HasBranchSlopes.left_limits (h : HasBranchSlopes f d a) :
    ∃ T : Set ℝ, T.Countable ∧ ∀ x, a ≤ x → x ∉ T →
      ∃ S : Set ℝ, S ⊆ Iio x ∧ (𝓝[S] x).NeBot ∧ Tendsto (slope f x) (𝓝[S] x) (𝓝 (d x)) := by
  obtain ⟨s, hcov, hd⟩ := h
  refine ⟨⋃ n, {x ∈ s n | 𝓝[s n ∩ Iio x] x = ⊥},
    countable_iUnion fun n ↦ countable_setOfPred_isolated_left_within, ?_⟩
  intro x hx hT
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
  refine ⟨s n ∩ Iio x, inter_subset_right, neBot_iff.mpr fun hbot ↦ ?_, ?_⟩
  · exact hT (mem_iUnion.mpr ⟨n, hn, hbot⟩)
  · exact (hasDerivWithinAt_iff_tendsto_slope.mp (hd n x hn)).mono_left
      (nhdsWithin_mono _ fun y hy ↦ ⟨hy.1, ne_of_lt hy.2⟩)

private theorem slope_comparison {x y K : ℝ} (hc : ContinuousOn f (Icc x y)) (hxy : x ≤ y)
    {T : Set ℝ} (hT : T.Countable) (hs : ∀ z ∈ Ioc x y, z ∉ T →
      ∃ S : Set ℝ, S ⊆ Iio z ∧ (𝓝[S] z).NeBot ∧ Tendsto (slope f z) (𝓝[S] z) (𝓝 (d z)))
    (hK : ∀ z ∈ Ioc x y, d z < K) : f y - f x ≤ K * (y - x) := by
  let g := fun t ↦ f t - K * t
  have hg : ContinuousOn g (Icc x y) := hc.sub (continuousOn_const.mul continuousOn_id)
  by_contra! h
  have hlt : g x < g y := by unfold g; linarith
  have hsub : Ioo (g x) (g y) ⊆ g '' T := by
    intro w hw
    have hw' := intermediate_value_Icc hxy hg (show w ∈ Icc (g x) (g y) from ⟨hw.1.le, hw.2.le⟩)
    have hcomp : IsCompact (Icc x y ∩ g ⁻¹' {w}) :=
      isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton) inter_subset_left
    obtain ⟨z, ⟨hz, hzw⟩, hmin⟩ := hcomp.exists_isLeast (by
      obtain ⟨u, hu, hu'⟩ := hw'
      exact ⟨u, hu, hu'⟩)
    change g z = w at hzw
    have hxz : x < z := lt_of_le_of_ne hz.1 fun heq ↦ hw.1.ne (heq.symm ▸ hzw)
    refine ⟨z, ?_, hzw⟩
    by_contra hzT
    obtain ⟨S, hS, hne, hlim⟩ := hs z ⟨hxz, hz.2⟩ hzT
    refine (not_le.mpr (hK z ⟨hxz, hz.2⟩)) (ge_of_tendsto hlim ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hxz)] with t ht hxt
    have htz : t < z := hS ht
    have hxy' : Icc x t ⊆ Icc x y := Icc_subset_Icc_right (htz.le.trans hz.2)
    have htw : g t < w := by
      by_contra! htw
      obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hxt.le (hg.mono hxy')
        (show w ∈ Icc (g x) (g t) from ⟨hw.1.le, htw⟩)
      exact (not_le.mpr (hu.2.trans_lt htz)) (hmin ⟨hxy' hu, hu'⟩)
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr htz)]
    unfold g at hzw htw
    linarith
  have hzero := ((hT.image g).mono hsub).measure_zero volume
  rw [Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' hzero

/- On a closed ray, a continuous function with branch slopes bounded on each compact interval is
absolutely continuous on each such interval and has the given derivative almost everywhere in the
interior. -/
theorem HasBranchSlopes.regularity (h : HasBranchSlopes f d a) (hc : ContinuousOn f (Ici a))
    (hb : ∀ b, a ≤ b → ∃ L, ∀ x ∈ Icc a b, |d x| ≤ L) :
    (∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b) ∧
    (∀ᵐ x : ℝ, a < x → HasDerivAt f (d x) x) := by
  obtain ⟨T, hT, hs⟩ := h.left_limits
  have hn : HasBranchSlopes (-f) (-d) a := by
    obtain ⟨s, hcov, hd⟩ := h
    exact ⟨s, hcov, fun n x hx ↦ (hd n x hx).neg⟩
  obtain ⟨T', hT', hs'⟩ := hn.left_limits
  have hac : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b := by
    intro b hab
    obtain ⟨L, hL⟩ := hb b hab
    have hpos : 0 ≤ L + 1 := by linarith [hL a ⟨le_rfl, hab⟩, abs_nonneg (d a)]
    have hdist : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (f x) (f y) ≤ (L + 1) * dist x y := by
      intro x hx y hy hxy
      have h₀ : Icc x y ⊆ Ici a := fun z hz ↦ hx.1.trans hz.1
      have hz : Ioc x y ⊆ Icc a b := fun z h ↦ ⟨hx.1.trans h.1.le, h.2.trans hy.2⟩
      have h₁ := slope_comparison (d := d) (K := L + 1) (hc.mono h₀) hxy hT
        (fun z h ↦ hs z (hz h).1) (fun z h ↦ by linarith [(abs_le.mp (hL z (hz h))).2])
      have h₂ := slope_comparison (d := -d) (K := L + 1) (hc.neg.mono h₀) hxy hT'
        (fun z h ↦ hs' z (hz h).1) (fun z h ↦ by
          rw [Pi.neg_apply]; linarith [(abs_le.mp (hL z (hz h))).1])
      simp only [Pi.neg_apply] at h₂
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
      exact abs_le.mpr (by constructor <;> linarith)
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := (⟨L + 1, hpos⟩ : NNReal))
    rw [uIcc_of_le hab]
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact hdist x hx y hy hxy
    · rw [dist_comm x y, dist_comm (f x)]
      exact hdist y hy x hx hyx
  refine ⟨hac, ?_⟩
  have hd : ∀ᵐ x : ℝ, ∀ n : ℕ, x ∈ uIcc a (a + n) → DifferentiableAt ℝ f x :=
    ae_all_iff.mpr fun n ↦ (hac _ (le_add_of_nonneg_right n.cast_nonneg)).ae_differentiableAt
  filter_upwards [hT.ae_notMem volume, hd] with x hxT hx hax
  obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
  have hdiff := hx n (Icc_subset_uIcc ⟨hax.le, by linarith⟩)
  obtain ⟨S, hS, hne, hlim⟩ := hs x hax.le hxT
  have hlim' := hdiff.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono x (show S ⊆ {x}ᶜ from fun y hy ↦ ne_of_lt (hS hy)))
  exact hdiff.hasDerivAt.congr_deriv (tendsto_nhds_unique hlim' hlim)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
