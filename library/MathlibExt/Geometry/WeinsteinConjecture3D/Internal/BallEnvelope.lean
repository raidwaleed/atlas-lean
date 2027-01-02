/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Maximum of a concave quadratic function on a ball

For a positive definite symmetric operator `S` on a finite-dimensional real inner product space, the
maximum of `⟪b, j⟫ - ⟪b, S b⟫ / 2` over the ball `‖b‖ ≤ R` is a differentiable function of `R > 0`
and `j`. Its derivative in `j` is the maximizer, which solves `S b + ν b = j` for a multiplier
`ν ≥ 0` that vanishes unless `‖b‖ = R`.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/- The supremum of `⟪b, j⟫ - ⟪b, S b⟫ / 2` over the closed ball of radius `R`. For `R ≥ 0` it is
the maximum. -/
noncomputable def ballEnvelope (S : V →L[ℝ] V) (R : ℝ) (j : V) : ℝ :=
  sSup ((fun b ↦ ⟪b, j⟫ - ⟪b, S b⟫ / 2) '' closedBall (0 : V) R)

-- The first-order conditions use the multiplier of the squared norm constraint.
private structure BallOpt (S : V →L[ℝ] V) (R : ℝ) (j b : V) (t : ℝ) : Prop where
  bound : ‖b‖ ≤ R
  nonneg : 0 ≤ t
  station : S b + t • b = j
  slack : ‖b‖ < R → t = 0

section Optimality

omit [FiniteDimensional ℝ V]

variable {S : V →L[ℝ] V} {R R' t t' μ : ℝ} {j j' b b' : V}

-- This inequality also compares points lying in balls of different radii.
private lemma BallOpt.support (h : BallOpt S R j b t) (hb' : ‖b'‖ ≤ R') :
    ⟪b' - b, j - S b⟫ ≤ (t * R) * (R' - R) := by
  rw [← h.station, add_sub_cancel_left, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq]
  rcases h.bound.lt_or_eq with hi | he
  · simp [h.slack hi]
  · rw [← he]
    have hin : ⟪b', b⟫ ≤ R' * ‖b‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
    linarith [mul_le_mul_of_nonneg_left hin h.nonneg]

private lemma BallOpt.estimate (h : BallOpt S R j b t) (h' : BallOpt S R j' b' t')
    (hμ : 0 < μ) (hpos : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S x⟫) :
    dist b b' ≤ μ⁻¹ * dist j j' := by
  rw [dist_eq_norm, dist_eq_norm, le_inv_mul_iff₀ hμ]
  by_cases hz : b = b'
  · simp [hz]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  apply le_of_mul_le_mul_left _ hp
  have ha := h.support h'.bound
  have hb := h'.support h.bound
  have hc := hpos (b - b')
  have hd := real_inner_le_norm (b - b') (j - j')
  simp only [map_sub, inner_sub_left, inner_sub_right] at ha hb hc hd
  linarith

private lemma BallOpt.scale (h : BallOpt S 1 (R⁻¹ • j) b t) (hR : 0 < R) :
    BallOpt S R j (R • b) t := by
  refine ⟨?_, h.nonneg, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le h.bound
  · rw [map_smul, smul_comm t R, ← smul_add, h.station, smul_inv_smul₀ hR.ne']
  · intro hl
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at hl
    apply h.slack
    exact lt_of_mul_lt_mul_left (by simpa using hl : R * ‖b‖ < R * 1) hR.le

private lemma BallOpt.compare (h : BallOpt S R j b t)
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (hpos : ∀ x, 0 ≤ ⟪x, S x⟫)
    (hx : ‖b'‖ ≤ R') (k : V) :
    (⟪b', k⟫ - ⟪b', S b'⟫ / 2) - (⟪b, j⟫ - ⟪b, S b⟫ / 2) ≤
      t * R * (R' - R) + ⟪b', k - j⟫ := by
  have hs := h.support hx
  have hq := hpos (b' - b)
  have hsym : ⟪b, S b'⟫ = ⟪b', S b⟫ := by rw [← hS, real_inner_comm]
  simp only [map_sub, inner_sub_left, inner_sub_right, hsym] at hs hq ⊢
  linarith

private lemma BallOpt.value (h : BallOpt S R j b t)
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (hpos : ∀ x, 0 ≤ ⟪x, S x⟫) :
    ballEnvelope S R j = ⟪b, j⟫ - ⟪b, S b⟫ / 2 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨b, mem_closedBall_zero_iff.mpr h.bound, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [sub_nonpos] using h.compare hS hpos (mem_closedBall_zero_iff.mp hx) j

-- Compare the two optima in both directions. Each error is bounded by the variation of
-- one coefficient of the proposed differential times the size of the increment.
private lemma envelope_derivative (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    (hpos : ∀ x, 0 ≤ ⟪x, S x⟫) {β : ℝ × V → V} {ν : ℝ × V → ℝ}
    (hop : ∀ q : ℝ × V, 0 < q.1 → BallOpt S q.1 q.2 (β q) (ν q))
    {p : ℝ × V} (hp : 0 < p.1) (hβ : ContinuousAt β p) (hν : ContinuousAt ν p) :
    HasFDerivAt (fun q : ℝ × V => ballEnvelope S q.1 q.2)
      ((ν p * p.1) • ContinuousLinearMap.fst ℝ ℝ V +
        (innerSL ℝ (β p)).comp (ContinuousLinearMap.snd ℝ ℝ V)) p := by
  let a := fun q => ν q * q.1
  have ha : ContinuousAt a p := hν.mul continuousAt_fst
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp),
    hβ.eventually (ball_mem_nhds _ hε), ha.eventually (ball_mem_nhds _ hε)] with q hq hb hν'
  have op := hop p hp
  have oq := hop q hq
  have hb' : ‖β q - β p‖ ≤ ε := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hb).le
  have ha' : |a q - a p| ≤ ε := by simpa [Real.dist_eq] using (mem_ball.mp hν').le
  rw [Real.norm_eq_abs]
  change |ballEnvelope S q.1 q.2 - ballEnvelope S p.1 p.2 -
      (a p * (q.1 - p.1) + ⟪β p, q.2 - p.2⟫)| ≤ ε * ‖q - p‖
  rw [op.value hS hpos, oq.value hS hpos, abs_le]
  constructor
  · have he : (a q - a p) * (p.1 - q.1) ≤ ε * ‖q - p‖ := by
      have ht : |p.1 - q.1| ≤ ‖q - p‖ := by
        rw [abs_sub_comm, ← Real.norm_eq_abs]
        exact norm_fst_le (q - p)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ha' ht (abs_nonneg _) hε.le
    have hc := oq.compare hS hpos op.bound p.2
    unfold a at he ⊢
    rw [inner_sub_right] at hc ⊢
    linarith
  · have he : ⟪β q - β p, q.2 - p.2⟫ ≤ ε * ‖q - p‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul hb' (norm_snd_le (q - p)) (norm_nonneg _) hε.le)
    rw [inner_sub_left] at he
    unfold a
    linarith [op.compare hS hpos oq.bound q.2]

-- At a maximum on the unit ball the residual is an outward normal. Its norm is precisely
-- the multiplier, including when the residual vanishes.
private lemma unit_normal {p : V} (hb : ‖b‖ ≤ 1)
    (h : ∀ x : V, ‖x‖ ≤ 1 → ⟪x - b, p⟫ ≤ 0) :
    ‖p‖ • b = p ∧ (‖b‖ < 1 → ‖p‖ = 0) := by
  by_cases hp : p = 0
  · simp [hp]
  have hn := norm_pos_iff.mpr hp
  have hu : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hp
  have htest := h _ hu.le
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
    inv_mul_cancel_left₀ hn.ne'] at htest
  have hl : ‖p‖ ≤ ⟪b, p⟫ := by linarith
  have he : ‖b‖ = 1 := le_antisymm hb
    (le_of_mul_le_mul_right (by simpa using hl.trans (real_inner_le_norm b p)) hn)
  have hi : ⟪b, p⟫ = ‖b‖ * ‖p‖ := le_antisymm (real_inner_le_norm _ _) (by simpa [he])
  exact ⟨by simpa [he] using inner_eq_norm_mul_iff_real.mp hi,
    fun hlt => (hlt.ne he).elim⟩

end Optimality

private theorem unit_opt (S : V →L[ℝ] V) (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (j : V) :
    ∃ b, BallOpt S 1 j b ‖j - S b‖ := by
  let f := fun x => ⟪x, j⟫ - ⟪x, S x⟫ * (2 : ℝ)⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨b, hb, hm⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf.continuousOn
  have hid : HasFDerivAt (fun x : V => x) (ContinuousLinearMap.id ℝ V) b := hasFDerivAt_id _
  have hj : HasFDerivAt (fun _ : V => j) (0 : V →L[ℝ] V) b := hasFDerivAt_const _ _
  have hd := (hid.inner ℝ hj).sub ((hid.inner ℝ S.hasFDerivAt).mul_const (2 : ℝ)⁻¹)
  have htest (x : V) (hx : ‖x‖ ≤ 1) : ⟪x - b, j - S b⟫ ≤ 0 := by
    have ht := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_closedBall (0 : V) 1).segment_subset hb (mem_closedBall_zero_iff.mpr hx))
    have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt ht
    have he : ⟪b, S (x - b)⟫ = ⟪x - b, S b⟫ := by rw [← hS, real_inner_comm]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.id_apply, zero_apply, fderivInnerCLM_apply, inner_zero_right,
      he, smul_eq_mul] at h
    rw [inner_sub_right]
    linarith
  have hnorm := mem_closedBall_zero_iff.mp hb
  obtain ⟨he, hs⟩ := unit_normal hnorm htest
  exact ⟨b, hnorm, norm_nonneg _, by rw [he, add_sub_cancel], hs⟩

/- **Maximizer and multiplier.** Let `S` be symmetric and positive definite. There are functions
`β`, the maximizer, and `ν ≥ 0`, the multiplier, of `R > 0` and `j`, with `S β + ν β = j`, `‖β‖ ≤ R`
and `ν = 0` unless `‖β‖ = R`. Both are locally Lipschitz, the envelope is differentiable with
derivative `ν R` in `R` and `β` in `j`, and `β` is the only point of the ball with a multiplier. -/
theorem exists_ballEnvelope_maximizer (S : V →L[ℝ] V) (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S x⟫) :
    ∃ (β : ℝ × V → V) (ν : ℝ × V → ℝ),
      (∀ R > 0, ∀ j, ‖β (R, j)‖ ≤ R ∧ 0 ≤ ν (R, j) ∧ S (β (R, j)) + ν (R, j) • β (R, j) = j ∧
        (‖β (R, j)‖ < R → ν (R, j) = 0) ∧
        ballEnvelope S R j = ⟪β (R, j), j⟫ - ⟪β (R, j), S (β (R, j))⟫ / 2) ∧
      (∀ R > 0, ∀ j b, ∀ t : ℝ, ‖b‖ ≤ R → 0 ≤ t → S b + t • b = j → (‖b‖ < R → t = 0) →
        b = β (R, j)) ∧
      LocallyLipschitzOn (Ioi 0 ×ˢ univ) β ∧ LocallyLipschitzOn (Ioi 0 ×ˢ univ) ν ∧
      ∀ R > 0, ∀ j, HasFDerivAt (fun q : ℝ × V ↦ ballEnvelope S q.1 q.2)
        ((ν (R, j) * R) • ContinuousLinearMap.fst ℝ ℝ V +
          (innerSL ℝ (β (R, j))).comp (ContinuousLinearMap.snd ℝ ℝ V)) (R, j) := by
  choose u hu using unit_opt S hS
  let P := fun q : ℝ × V => q.1⁻¹ • q.2
  let β := fun q : ℝ × V => q.1 • u (P q)
  let ν := fun q : ℝ × V => ‖P q - S (u (P q))‖
  let D : Set (ℝ × V) := Ioi 0 ×ˢ univ
  have hop (q : ℝ × V) (h : 0 < q.1) : BallOpt S q.1 q.2 (β q) (ν q) :=
    (hu (P q)).scale h
  have hn (x : V) : 0 ≤ ⟪x, S x⟫ := (mul_nonneg hμ.le (sq_nonneg _)).trans (hpos x)
  have hP : LocallyLipschitzOn D P := by
    have hne : ∀ q ∈ D, q.1 ≠ 0 := fun q hq => (show 0 < q.1 from hq.1).ne'
    have hc : ContDiffOn ℝ 1 P D := (contDiffOn_fst.inv hne).smul contDiffOn_snd
    exact hc.locallyLipschitzOn ((convex_Ioi _).prod convex_univ)
  have hLip : LipschitzWith ⟨μ⁻¹, by positivity⟩ u :=
    LipschitzWith.of_dist_le_mul fun j j' => (hu j).estimate (hu j') hμ hpos
  have huP := hLip.locallyLipschitz.comp hP.restrict
  have hβ : LocallyLipschitzOn D β := by
    rw [locallyLipschitzOn_iff_restrict]
    have sm : ContDiff ℝ 1 (fun p : ℝ × V => p.1 • p.2) := by fun_prop
    exact sm.locallyLipschitz.comp
      (((LipschitzWith.prod_fst.comp (LipschitzWith.subtype_val D)).locallyLipschitz).prodMk huP)
  have hν : LocallyLipschitzOn D ν := by
    rw [locallyLipschitzOn_iff_restrict]
    exact lipschitzWith_one_norm.locallyLipschitz.comp
      (hP.restrict.sub (S.lipschitzWith.locallyLipschitz.comp huP))
  refine ⟨β, ν, ?_, ?_, hβ, hν, ?_⟩
  · intro R hR j
    have h := hop (R, j) hR
    exact ⟨h.bound, h.nonneg, h.station, h.slack, h.value hS hn⟩
  · intro R hR j b t hb ht hj hs
    have h : BallOpt S R j b t := ⟨hb, ht, hj, hs⟩
    exact dist_le_zero.mp (by simpa using h.estimate (hop (R, j) hR) hμ hpos)
  · intro R hR j
    have hd : D ∈ 𝓝 (R, j) := (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hR, mem_univ _⟩
    exact envelope_derivative hS hn hop (p := (R, j)) hR
      (hβ.continuousOn.continuousAt hd) (hν.continuousOn.continuousAt hd)

/- Let `S` be symmetric and positive definite. When the solution `b` of `S b = j` lies in the open
ball, the envelope is `⟪b, S b⟫ / 2`, and as a function of the radius and of the vector it is smooth
at `(R, j)`. -/
theorem ballEnvelope_of_norm_lt (S : V →L[ℝ] V) (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S x⟫) {R : ℝ} {j b : V} (hb : S b = j)
    (hR : ‖b‖ < R) : ballEnvelope S R j = ⟪b, S b⟫ / 2 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × V ↦ ballEnvelope S q.1 q.2) (R, j) := by
  have hi : Function.Injective S.toLinearMap := by
    intro x y h
    have hz : S (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hx := hpos (x - y)
    rw [hz, inner_zero_right] at hx
    by_contra hne
    exact (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).not_ge hx
  let e := (LinearEquiv.ofInjectiveEndo S.toLinearMap hi).toContinuousLinearEquiv
  have he : e.symm j = b := by rw [← hb]; exact e.symm_apply_apply b
  have hn (x : V) : 0 ≤ ⟪x, S x⟫ := (mul_nonneg hμ.le (sq_nonneg _)).trans (hpos x)
  have hval (r : ℝ) (y : V) (hy : ‖e.symm y‖ < r) :
      ballEnvelope S r y = ⟪e.symm y, y⟫ / 2 := by
    have hSy : S (e.symm y) = y := e.apply_symm_apply y
    have ho : BallOpt S r y (e.symm y) 0 :=
      ⟨hy.le, le_rfl, by simp [hSy], fun _ => rfl⟩
    rw [ho.value hS hn, hSy]
    ring
  constructor
  · rw [hval R j (by rwa [he]), he, hb]
  · have hi : ContDiff ℝ ∞ (fun q : ℝ × V => e.symm q.2) := by fun_prop
    have hc : ContDiff ℝ ∞ (fun q : ℝ × V => ⟪e.symm q.2, q.2⟫ / 2) :=
      (hi.inner ℝ contDiff_snd).div_const 2
    apply hc.contDiffAt.congr_of_eventuallyEq
    have hlt : ‖e.symm j‖ < R := by rwa [he]
    have hcont : Continuous (fun q : ℝ × V => ‖e.symm q.2‖) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_fst
      (x₀ := (R, j)) hlt] with q hq
    exact hval q.1 q.2 hq

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
