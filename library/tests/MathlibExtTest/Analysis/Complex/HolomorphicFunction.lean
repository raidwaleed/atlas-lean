/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HolomorphicFunction
import Mathlib.Analysis.Complex.Conformal

/-!
# Checks for holomorphic functions on a subset of the complex plane
-/

open Filter Metric Set MathlibExt.Analysis.Complex
open scoped ComplexConjugate Topology

namespace MathlibExtTest.Analysis.Complex.HolomorphicFunction

-- The definition written out: the disk is contained in `G`, and the limit at each of its points is
-- taken over `G`.
example {G : Set ℂ} (f : G → ℂ) (z₀ : ℂ) : HolomorphicAt f z₀ ↔
    ∃ r > 0, ball z₀ r ⊆ G ∧ ∀ a : G, (a : ℂ) ∈ ball z₀ r → ∃ w : ℂ,
      ∀ ε > 0, ∃ δ > 0, ∀ z : G, 0 < ‖(z : ℂ) - a‖ → ‖(z : ℂ) - a‖ < δ →
        ‖(f z - f a) / (z - a) - w‖ < ε := by
  simp [HolomorphicAt, HolomorphicOn, isOpen_ball, tendsto_nhdsWithin_nhds, Subtype.ext_iff,
    Subtype.dist_eq, dist_eq_norm, sub_eq_zero]

-- The reciprocal is holomorphic on the punctured plane, where it is defined.
example : HolomorphicOn (fun z : ({0}ᶜ : Set ℂ) ↦ (z : ℂ)⁻¹) {0}ᶜ :=
  holomorphicOn_domRestrict_iff.2 ⟨isOpen_compl_singleton, Subset.rfl, differentiableOn_inv⟩

-- On the closed unit disk, even the identity is not holomorphic at the boundary point `1`.
example : ¬ HolomorphicAt (fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ)) 1 := by
  rintro ⟨r, hr, -, hsub, -⟩
  have h : ((1 + r / 2 : ℝ) : ℂ) ∈ ball 1 r := by simp [abs_of_pos hr, hr]
  have h1 := mem_closedBall_zero_iff.1 (hsub h)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  linarith

-- `HolomorphicOn` is about open sets only, and the empty set is one of them.
example {G : Set ℂ} (f : G → ℂ) (a : ℂ) : HolomorphicOn f ∅ ∧ ¬ HolomorphicOn f {a} :=
  ⟨⟨isOpen_empty, empty_subset _, fun _ h ↦ h.elim⟩, fun h ↦ not_isOpen_singleton a h.1⟩

-- A complex derivative at the point alone does not suffice: `z ↦ z * conj z` has one at `0` but at
-- no other point.
example : DifferentiableAt ℂ (fun z : ℂ ↦ z * conj z) 0 ∧
    ¬ HolomorphicAt (fun z : (univ : Set ℂ) ↦ (z : ℂ) * conj (z : ℂ)) 0 := by
  constructor
  · refine HasDerivAt.differentiableAt (f' := 0) (hasDerivAt_iff_tendsto_slope.2 ?_)
    refine ((Complex.continuous_conj.tendsto' 0 0 (map_zero _)).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [slope_def_field, mul_div_cancel_left₀ _ (show z ≠ 0 from hz)]
  · intro h
    have hF := (holomorphicAt_domRestrict_iff (F := fun z ↦ z * conj z)).1 h |>.2
    obtain ⟨z, hz, hz0⟩ := ((hF.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
    have hconj : DifferentiableAt ℂ conj z := by
      refine (hz.differentiableAt.div differentiableAt_id hz0).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [mul_div_cancel_left₀ _ hw]
    have hCR := (differentiableAt_complex_iff_differentiableAt_real.1 hconj).2
    rw [show fderiv ℝ conj z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) from Complex.conjCLE.fderiv] at hCR
    simp [CharZero.neg_eq_self_iff] at hCR

-- A statement about `f : U → ℂ` reduces to Mathlib's notions: holomorphic functions are continuous.
example {U : Set ℂ} {f : U → ℂ} (hf : HolomorphicOn f U) : Continuous f := by
  obtain ⟨F, rfl⟩ : ∃ F : ℂ → ℂ, U.domRestrict F = f :=
    ⟨Function.extend Subtype.val f 0, funext (Subtype.val_injective.extend_apply f 0 ·)⟩
  exact (holomorphicOn_domRestrict_iff.1 hf).2.2.continuousOn.domRestrict

end MathlibExtTest.Analysis.Complex.HolomorphicFunction
