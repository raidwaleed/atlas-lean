/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recession vectors and points on growing segments

The base point of a rescaled displacement may be outside the convex set. Moving it to a point
of the set changes the displacement by a term tending to zero.
-/

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.Convex.RescaledSegments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma fixed_radius {x v : E} {y : ℕ → E} {t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (hv : Tendsto (fun n => t n • (y n - x)) atTop (𝓝 v)) (z : E) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p : ℕ → E, (∀ᶠ n in atTop, ∀ q : E,
        (q ∈ affineSegment ℝ z (y n) ∧ dist q z = r * ‖v‖) ↔ q = p n) ∧
      Tendsto p atTop (𝓝 (z + r • v)) ∧ (v = 0 → ∀ n, p n = z) := by
  by_cases h : v = 0
  · subst v
    refine ⟨fun _ => z, Eventually.of_forall fun n q => ?_, by simp, fun _ _ => rfl⟩
    simp only [norm_zero, mul_zero, dist_eq_zero, and_iff_right_iff_imp]
    rintro rfl
    exact left_mem_affineSegment _ _ _
  let u (n : ℕ) := t n • (y n - z)
  have hu : Tendsto u atTop (𝓝 v) := by
    simpa only [← smul_add, sub_add_sub_cancel, zero_smul, add_zero, u] using
      hv.add (ht₀.smul_const (x - z))
  let R := r * ‖v‖
  have hR : 0 ≤ R := mul_nonneg hr (norm_nonneg _)
  refine ⟨fun n => z + R • NormedSpace.normalize (y n - z), ?_, ?_, fun hz => (h hz).elim⟩
  · have hlt := (ht₀.mul_const R).eventually_lt hu.norm (by simpa using norm_pos_iff.mpr h)
    filter_upwards [hlt] with n hn
    unfold u at hn
    rw [norm_smul, Real.norm_of_nonneg (ht n).le] at hn
    have hlen := lt_of_mul_lt_mul_left hn (ht n).le
    have hpos := hR.trans_lt hlen
    intro q
    rw [affineSegment_eq_segment, segment_eq_image', NormedSpace.normalize, smul_smul,
      ← div_eq_mul_inv]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hq⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1] at hq
      rw [(eq_div_iff hpos.ne').mpr (show a * ‖y n - z‖ = R from hq)]
    · rintro rfl
      have ha := div_nonneg hR hpos.le
      refine ⟨⟨_, ⟨ha, (div_le_one hpos).mpr hlen.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha,
        div_mul_cancel₀ _ hpos.ne']
  · have hd : Tendsto (fun n => NormedSpace.normalize (u n)) atTop
        (𝓝 (NormedSpace.normalize v)) := (hu.norm.inv₀ (norm_ne_zero_iff.mpr h)).smul hu
    simpa only [R, u, NormedSpace.normalize_smul_of_pos (ht _), mul_smul,
      NormedSpace.norm_smul_normalize] using (hd.const_smul R).const_add z

/-- **Recession vectors as limits of rescaled displacements.** Let `C` be a nonempty closed
convex set in a real normed space. Fix any `x`, possibly outside `C`. A vector `v` satisfies
`z + r • v ∈ C` for every `z ∈ C` and `r ≥ 0` if and only if it is the limit of
`t n • (y n - x)` for a sequence in `C` and positive scalars tending to zero.

For every such pair of sequences, every `z ∈ C` and every `r ≥ 0`, the segment from `z` to `y n`
eventually contains exactly one point `p n` at distance `r * ‖v‖` from `z`. The sequence `p`
converges to `z + r • v`. When `v = 0`, all these points are `z`, including at the initial indices.

Source: derived here. Conventions: [The Mathlib Community, *Mathlib*, revision
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Convex, affineSegment and
Metric.tendsto_atTop)][mathlib-v4-36-0]. -/
public theorem recession_and_fixed_radius (C : Set E) (hne : C.Nonempty) (hcl : IsClosed C)
    (hcv : Convex ℝ C) (x v : E) :
    ((∀ z ∈ C, ∀ r : ℝ, 0 ≤ r → z + r • v ∈ C) ↔
      ∃ (y : ℕ → E) (t : ℕ → ℝ), (∀ n, y n ∈ C) ∧ (∀ n, 0 < t n) ∧
        Tendsto t atTop (𝓝 0) ∧ Tendsto (fun n => t n • (y n - x)) atTop (𝓝 v)) ∧
    ∀ (y : ℕ → E) (t : ℕ → ℝ), (∀ n, y n ∈ C) → (∀ n, 0 < t n) →
      Tendsto t atTop (𝓝 0) → Tendsto (fun n => t n • (y n - x)) atTop (𝓝 v) →
      ∀ z ∈ C, ∀ r : ℝ, 0 ≤ r → ∃ p : ℕ → E,
        (∀ᶠ n in atTop, ∀ q : E, (q ∈ affineSegment ℝ z (y n) ∧ dist q z = r * ‖v‖) ↔ q = p n) ∧
        Tendsto p atTop (𝓝 (z + r • v)) ∧ (v = 0 → ∀ n, p n = z) := by
  refine ⟨⟨?_, ?_⟩, fun y t _ ht ht₀ hv z _ r hr => fixed_radius ht ht₀ hv z hr⟩
  · intro hv
    obtain ⟨w, hw⟩ := hne
    let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
    have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun n => w + ((n : ℝ) + 1) • v, t, fun n => hv w hw _ (by positivity),
      fun n => by unfold t; positivity, ht, ?_⟩
    have hlim : Tendsto (fun n => t n • (w - x) + v) atTop (𝓝 v) := by
      simpa using (ht.smul_const (w - x)).add_const v
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change t n • (w - x) + v = t n • (w + ((n : ℝ) + 1) • v - x)
    rw [add_sub_right_comm, smul_add, show t n = ((n : ℝ) + 1)⁻¹ by simp [t],
      inv_smul_smul₀ (by positivity)]
  · rintro ⟨y, t, hy, ht, ht₀, hv⟩ z hz r hr
    obtain ⟨p, hp, hpv, _⟩ := fixed_radius ht ht₀ hv z hr
    refine hcl.mem_of_tendsto hpv ?_
    filter_upwards [hp] with n hn
    have hm := ((hn (p n)).mpr rfl).1
    rw [affineSegment_eq_segment] at hm
    exact hcv.segment_subset hz (hy n) hm

end MathlibExt.Analysis.Convex.RescaledSegments
