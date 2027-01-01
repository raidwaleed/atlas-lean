/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear separation at a transverse intersection

`MathlibExt.transverse_iff_local_separation` characterizes transversality of two planar
curves by a lower bound on the distance between their points near an intersection.
-/

open Filter Topology ContinuousLinearMap

namespace MathlibExt

/-- Two curves on open real intervals meet at parameters `r₀` and `t₀` and have velocities
`v` and `w` there. Their velocity determinant is nonzero if and only if, for all pairs of
parameters in the intervals with sufficiently small sum of absolute displacements, the
Euclidean distance between the points is at least a fixed positive multiple of that sum.

The curves may be extended arbitrarily off their intervals. Only differentiability at the
specified parameters is required. Order-connectedness records that the domains are intervals;
the local argument uses only openness. -/
public theorem transverse_iff_local_separation (I J : Set ℝ)
    (s u : ℝ → EuclideanSpace ℝ (Fin 2)) (r₀ t₀ : ℝ) (v w : EuclideanSpace ℝ (Fin 2))
    (hI : IsOpen I) (_hIc : I.OrdConnected) (hJ : IsOpen J) (_hJc : J.OrdConnected)
    (hr : r₀ ∈ I) (ht : t₀ ∈ J) (hmeet : s r₀ = u t₀)
    (hs : HasDerivAt s v r₀) (hu : HasDerivAt u w t₀) :
    v 0 * w 1 - v 1 * w 0 ≠ 0 ↔ ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r ∈ I, ∀ t ∈ J,
      |r - r₀| + |t - t₀| < δ → c * (|r - r₀| + |t - t₀|) ≤ ‖u t - s r‖ := by
  let p := (r₀, t₀)
  let F (q : ℝ × ℝ) := u q.2 - s q.1
  let L := (toSpanSingleton ℝ w).comp (snd ℝ ℝ ℝ) - (toSpanSingleton ℝ v).comp (fst ℝ ℝ ℝ)
  have du := hu.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have ds := hs.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hF : HasFDerivAt F L p := du.sub ds
  have hzero : F p = 0 := sub_eq_zero.mpr hmeet.symm
  -- The two velocity rows are independent exactly when (a,b) ↦ b • w - a • v is injective.
  have hker : v 0 * w 1 - v 1 * w 0 ≠ 0 ↔ LinearMap.ker L.toLinearMap = ⊥ := by
    let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (e ∘ ![v, w])
    have hdet : A.det = v 0 * w 1 - v 1 * w 0 := by rw [Matrix.det_fin_two]; rfl
    have hrow : LinearIndependent ℝ A.row ↔ LinearIndependent ℝ ![v, w] :=
      e.toLinearMap.linearIndependent_iff e.ker
    rw [← hdet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_row_iff_isUnit, hrow, LinearIndependent.pair_iff,
      LinearMap.ker_eq_bot']
    constructor
    · rintro h ⟨a, b⟩ hab
      change b • w - a • v = 0 at hab
      obtain ⟨ha, hb⟩ := h (-a) b (by rw [neg_smul, add_comm, ← sub_eq_add_neg]; exact hab)
      exact Prod.ext (neg_eq_zero.mp ha) hb
    · intro h a b hab
      have eq := h (-a, b) (by
        change b • w - (-a) • v = 0
        rw [neg_smul, sub_neg_eq_add, add_comm, hab])
      exact ⟨neg_eq_zero.mp (congrArg Prod.fst eq), congrArg Prod.snd eq⟩
  have hmax (q : ℝ × ℝ) : ‖q - p‖ ≤ |q.1 - r₀| + |q.2 - t₀| :=
    max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [hker]
  constructor
  · intro h
    have hL := LinearMap.isClosedEmbedding_of_injective h
    obtain ⟨K, hK, hbound⟩ := (hF.isTheta_sub hL.isInducing).isBigO_symm.exists_pos
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound.bound
    refine ⟨(2 * K)⁻¹, δ, by positivity, hδ, ?_⟩
    intro r _ t _ hrt
    have hq := hball (y := (r, t)) (by rw [dist_eq_norm]; exact (hmax _).trans_lt hrt)
    rw [hzero, sub_zero] at hq
    apply (inv_mul_le_iff₀ (by positivity : 0 < 2 * K)).mpr
    rw [mul_assoc, two_mul]
    exact add_le_add ((norm_fst_le _).trans hq) ((norm_snd_le _).trans hq)
  · rintro ⟨c, δ, hc, hδ, hsep⟩
    have hsmall : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - r₀| + |q.2 - t₀| < δ := by
      apply ContinuousAt.eventually_lt _ continuousAt_const
      · simpa [p] using hδ
      · fun_prop
    have hlower : ∀ᶠ q in 𝓝 p, c * ‖q - p‖ ≤ ‖F q‖ := by
      filter_upwards [(hI.prod hJ).eventually_mem (x := p) ⟨hr, ht⟩, hsmall] with q hq hδq
      exact (mul_le_mul_of_nonneg_left (hmax q) hc.le).trans (hsep _ hq.1 _ hq.2 hδq)
    -- A nonzero kernel direction would make the error term alone meet the lower bound.
    refine LinearMap.ker_eq_bot'.mpr fun x hx ↦ ?_
    change L x = 0 at hx
    by_contra hne
    have hline : Tendsto (fun a : ℝ ↦ p + a • x) (𝓝[≠] 0) (𝓝 p) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hcont : Continuous (fun a : ℝ ↦ p + a • x) := by fun_prop
      simpa using hcont.tendsto 0
    obtain ⟨a, ha, hlo, herr⟩ := (eventually_mem_nhdsWithin.and
      (hline.eventually (hlower.and (hF.isLittleO.bound (half_pos hc))))).exists
    rw [add_sub_cancel_left] at hlo herr
    rw [hzero, sub_zero, map_smul, hx, smul_zero, sub_zero] at herr
    exact (mul_lt_mul_of_pos_right (half_lt_self hc)
      (norm_pos_iff.mpr (smul_ne_zero ha hne))).not_ge (hlo.trans herr)

end MathlibExt
