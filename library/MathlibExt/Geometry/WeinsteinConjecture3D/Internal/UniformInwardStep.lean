/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# A uniform inward step

A continuous direction field pointing inward at the level set gives a common positive step
size on every compact subset of the sublevel set.
-/

open Metric Set

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- On a compact subset of a sublevel set of a `C¹` function, a continuous direction field
which decreases the function strictly at the level keeps the subset in that sublevel set for
all sufficiently short nonnegative steps. -/
public theorem exists_uniform_inward_step {G : E → ℝ} (hG : Differentiable ℝ G)
    (hD : Continuous (fderiv ℝ G)) {V : E → E} (hV : Continuous V)
    {K : Set E} (hK : IsCompact K) {a : ℝ} (hsub : ∀ y ∈ K, G y ≤ a)
    (hd : ∀ y ∈ K, G y = a → fderiv ℝ G y (V y) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ h : ℝ, 0 ≤ h → h < δ → G (y + h • V y) ≤ a := by
  let O : Set (E × (ℝ × ℝ)) := {p | G (p.1 + p.2.1 • V p.1) < a ∨
    fderiv ℝ G (p.1 + p.2.2 • V p.1) (V p.1) < 0}
  have ho : IsOpen O := (isOpen_lt (hG.continuous.comp
    (continuous_fst.add (continuous_snd.fst.smul (hV.comp continuous_fst)))) continuous_const).union
      (isOpen_lt ((hD.comp (continuous_fst.add (continuous_snd.snd.smul
        (hV.comp continuous_fst)))).clm_apply (hV.comp continuous_fst)) continuous_const)
  have hi : K ×ˢ {(0 : ℝ × ℝ)} ⊆ O := by
    rintro ⟨y, u⟩ ⟨hy, hu⟩
    obtain rfl : u = 0 := hu
    simpa [O] using (hsub y hy).lt_or_eq.imp_right (hd y hy)
  obtain ⟨_, B, _, hB, hK', h0, hO⟩ := generalized_tube_lemma hK isCompact_singleton ho hi
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp hB _ (h0 (mem_singleton _))
  refine ⟨δ, hδ, ?_⟩
  intro y hy h hh hsmall
  by_contra! hbad
  let f := fun t : ℝ => G (y + t • V y)
  have hd' (t : ℝ) : HasDerivAt f (fderiv ℝ G (y + t • V y) (V y)) t := by
    have hl : HasDerivAt (fun r : ℝ => y + r • V y) (V y) t := by
      simpa using ((hasDerivAt_id' t).smul_const (V y)).const_add y
    exact (hG _).hasFDerivAt.comp_hasDerivAt t hl
  have hle : ∀ t ∈ interior (Icc 0 h), deriv f t ≤ 0 := by
    intro t ht
    have ht' := interior_subset ht
    have hu : (h, t) ∈ B := hδB (by
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hh, abs_of_nonneg ht'.1, max_eq_left ht'.2]
      exact hsmall)
    rw [(hd' t).deriv]
    exact ((hO (show (y, (h, t)) ∈ _ ×ˢ B from ⟨hK' hy, hu⟩)).resolve_left
      (not_lt_of_ge hbad.le)).le
  have hdiff : Differentiable ℝ f := fun t => (hd' t).differentiableAt
  have hm := (convex_Icc (0 : ℝ) h).image_sub_le_mul_sub_of_deriv_le
    hdiff.continuous.continuousOn hdiff.differentiableOn hle 0 (left_mem_Icc.mpr hh) h
    (right_mem_Icc.mpr hh) hh
  simp only [f, zero_smul, add_zero, zero_mul] at hm
  linarith [hsub y hy]

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
