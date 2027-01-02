/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Meridian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Section moments of the meridian

Compare the two moments of a cut with those of the unit sphere. On each wing, the
endpoint parameter runs over the whole fixed interval: the square root in the integrand
already vanishes beyond the cut. The core difference then cancels the wing difference.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

local notation "Pair" => ℝ × ℝ
local notation "u₀" => (1 / 10 : ℝ)
local notation "r₀" => (√(1 / 10 : ℝ))

private def cutPair (n : ℕ) (e u : ℝ) (f : ℝ → ℝ) (x : ℝ) : Pair :=
  sectionPair n (x + e * bumpOffset.shift u) (f x - bumpOffset.height 1 e u x)

private def sphereHeight (x : ℝ) : ℝ := 1 - x ^ 2

private lemma continuous_cutPair {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (n : ℕ) (e u : ℝ) : ContinuousOn (cutPair n e u f) s := by
  unfold cutPair sectionPair Offset.height
  fun_prop

private lemma cutPair_core (n : ℕ) (e u x : ℝ) :
    cutPair n e u sphereHeight x =
      sectionPair n (x + e * bumpOffset.shift u) (bumpOffset.coreGap id u e x) := by
  unfold cutPair sphereHeight Offset.height Offset.coreGap
  simp only [id_eq]
  congr 1
  ring

private lemma height_diff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (e x : ℝ) :
    bumpOffset.height 1 e v x - bumpOffset.height 1 e u x =
      (u - v) * bumpOffset.factor id u v e x := by
  unfold Offset.height Offset.factor
  simp only [id_eq]
  by_cases he : e = 0
  · rw [he]
    field_simp
    ring
  have h := gap_eq bumpOffset.smooth_linear bumpOffset.smooth_square hu hv (x / e)
  unfold gapFactor at h
  field_simp at h ⊢
  linear_combination h

private lemma cutPair_wing {n : ℕ} {e u v x : ℝ} {f : ℝ → ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Icc u₀ 1) (he : f x = bumpOffset.height 1 e v x)
    (hpos : ∀ t ∈ Icc u₀ 1, 0 < bumpOffset.factor id t v e x) :
    cutPair n e u f x = √(u - v) ^ n • bumpOffset.column n id u v e x := by
  have hv0 := lt_of_lt_of_le (by norm_num : 0 < u₀) hv.1
  have h : √(f x - bumpOffset.height 1 e u x) =
      √(u - v) * √(bumpOffset.factor id u v e x) := by
    rw [he]
    rcases le_total u₀ u with hau|hau
    · rw [height_diff hu.1 hv0, mul_comm (u - v), Real.sqrt_mul (hpos u ⟨hau, hu.2⟩).le,
        mul_comm]
    have h1 : bumpOffset.height 1 e v x ≤ bumpOffset.height 1 e u₀ x := by
      rw [← sub_nonpos, height_diff (by norm_num : 0 < u₀) hv0]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.1) (hpos u₀ (by norm_num)).le
    have h2 : bumpOffset.height 1 e u₀ x ≤ bumpOffset.height 1 e u x := by
      obtain ⟨hl, hq, _⟩ := bumpOffset.zero u (by linarith)
      obtain ⟨hl', hq', _⟩ := bumpOffset.zero u₀ (by norm_num)
      simp only [Offset.height, hl, hq, hl', hq', mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (one_div_le_one_div_of_le hu.1 hau) le_rfl)
        (sq_nonneg x)
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (h1.trans h2)),
      Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (hau.trans hv.1)), zero_mul]
  unfold cutPair Offset.column sectionPair
  simp only [h, id_eq, mul_pow, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

private def wingPair (n : ℕ) (e u : ℝ) (X V : ℝ → Pair) (v : ℝ) : Pair :=
  √(u - v) ^ n • bumpOffset.wings n id u v e (X v) (V v)

/-- For `u ∈ (0,1]`, a wing `w` on side `σ` with `σ ^ 2 = 1`, a profile `g` with `g (σ x) = f x`
for `x ≥ √(1/10)`, and factors at parameters `s, t` and coordinate `σ * distanceAt X t` positive
for all `s, t ∈ [1/10,1]`, the speed times `√(u - t) ^ n` times the moment column is integrable
in `t` on `[1/10,1]`, and its integral is that of the cut over the wing. -/
private lemma wing_integral {n : ℕ} {e u σ : ℝ} {X V f g : ℝ → ℝ} (w : Wing σ e X V f)
    (hσ : σ ^ 2 = 1) (hu : u ∈ Ioc (0 : ℝ) 1) (hg : ∀ x, r₀ ≤ x → g (σ * x) = f x)
    (hf : ∀ s ∈ Icc u₀ 1, ∀ t ∈ Icc u₀ 1,
      0 < bumpOffset.factor id s t e (σ * distanceAt X t)) :
    let h (t : ℝ) := speedAt V t • (√(u - t) ^ n •
      bumpOffset.column n id u t e (σ * distanceAt X t))
    IntervalIntegrable h volume u₀ 1 ∧
      (∫ x in r₀..distanceAt X 1, cutPair n e u g (σ * x)) = ∫ t in u₀..1, h t := by
  have h01 : u₀ ≤ 1 := by norm_num
  have hdn : ContinuousOn (fun t => bumpOffset.column n id u t e (σ * distanceAt X t))
      (Icc u₀ 1) := by
    have h1 := (smooth_meanSlope bumpOffset.smooth_linear).continuous
    have h2 := (smooth_meanSlope bumpOffset.smooth_square).continuous
    have h3 := w.continuous
    have hne : ∀ t ∈ Icc u₀ 1, u * t ≠ 0 := fun t ht =>
      mul_ne_zero hu.1.ne' (ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < u₀) ht.1))
    unfold Offset.column Offset.factor sectionPair
    simp only [id_eq]
    fun_prop (disch := exact hne)
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h01]
    exact w.speed.smul ((by fun_prop : ContinuousOn (fun t => √(u - t) ^ n) (Icc u₀ 1)).smul hdn)
  · have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := u₀) (b := 1) (g := fun x => cutPair n e u g (σ * x)) (f' := speedAt V)
      w.continuous.continuousOn (by rw [min_eq_left h01, max_eq_right h01]; exact w.derivative)
      (by rw [min_eq_left h01, max_eq_right h01]; exact fun t ht => (w.positive t ht).le)
    rw [w.start] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h01] at ht
    refine congrArg (fun p : Pair => speedAt V t • p)
      (cutPair_wing hu ht ?_ fun s hs => hf s hs t ht)
    rw [hg _ (w.start ▸ w.increasing.monotoneOn (left_mem_Icc.mpr h01) ht ht.1), w.graph t ht]
    unfold Offset.height
    linear_combination -(distanceAt X t ^ 2 * (1 / t - 1)) * hσ

/-- For `u ∈ (0,1]`, wings `p` on side `1` and `q` on side `-1` of the same amplitude whose
factors are positive on the parameter square `[1/10,1]²`, and a profile `F` continuous between
the two tips with `F x = f x` and `F (-x) = g x` for `x ≥ √(1/10)`, the wing integrand is
integrable on `[1/10,1]`, and the integral of the cut between the tips is that over the core
plus that of the wing integrand. -/
private lemma integral_split {n : ℕ} {e u : ℝ} {X V : ℝ → Pair} {f g F : ℝ → ℝ}
    (p : Wing 1 e (fun t => (X t).1) (fun t => (V t).1) f)
    (q : Wing (-1) e (fun t => (X t).2) (fun t => (V t).2) g) (hu : u ∈ Ioc (0 : ℝ) 1)
    (hc : ContinuousOn F (Icc (-distanceAt (fun t => (X t).2) 1) (distanceAt (fun t => (X t).1) 1)))
    (hf : ∀ x, r₀ ≤ x → F x = f x) (hg : ∀ x, r₀ ≤ x → F (-x) = g x)
    (h : ∀ s ∈ Icc u₀ 1, ∀ t ∈ Icc u₀ 1, 0 < bumpOffset.factor id s t e (√t + (X t).1) ∧
      0 < bumpOffset.factor id s t e (-(√t + (X t).2))) :
    IntervalIntegrable (wingPair n e u X V) volume u₀ 1 ∧
    (∫ x in -distanceAt (fun t => (X t).2) 1..distanceAt (fun t => (X t).1) 1,
      cutPair n e u F x) =
      (∫ x in -r₀..r₀, cutPair n e u F x) + ∫ v in u₀..1, wingPair n e u X V v := by
  obtain ⟨ip, ep⟩ := wing_integral (n := n) (g := F) p (by norm_num) hu (by simpa using hf)
    fun s hs t ht => by simpa only [one_mul] using! (h s hs t ht).1
  obtain ⟨iq, eq⟩ := wing_integral (n := n) (g := F) q (by norm_num) hu (by simpa using hg)
    fun s hs t ht => by simpa only [neg_one_mul] using! (h s hs t ht).2
  have hw : wingPair n e u X V = _ := funext fun v => (smul_add _ _ _).trans
    (congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _))
  simp only [one_mul] at ip ep
  simp only [neg_one_mul] at iq eq
  have h0 := neg_le_self (Real.sqrt_nonneg u₀)
  have h1 := neg_le_neg q.beyond.le
  have h2 := p.beyond.le
  have hi {s t : ℝ} (hs : -distanceAt (fun t => (X t).2) 1 ≤ s) (hst : s ≤ t)
      (ht : t ≤ distanceAt (fun t => (X t).1) 1) :
      IntervalIntegrable (cutPair n e u F) volume s t :=
    ((continuous_cutPair hc n e u).mono
      (by rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht)).intervalIntegrable
  rw [hw]
  refine ⟨ip.add iq, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl h1 (h0.trans h2))
      (hi h1 (h0.trans h2) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hi h1 h0 h2) (hi (h1.trans h0) h2 le_rfl),
    ← intervalIntegral.integral_comp_neg, ep, eq]
  refine .trans ?_ (congrArg _ (intervalIntegral.integral_add ip iq).symm)
  abel

/-- For every side `σ` the squared profile `1 - x ^ 2` of the unit sphere is a wing at zero
amplitude, with zero change in the distance and in the velocity. -/
private lemma sphere_wing (σ : ℝ) : Wing σ 0 (fun _ => 0) (fun _ => 0) sphereHeight := by
  have hp {t : ℝ} (ht : u₀ ≤ t) : 0 < t := (by norm_num : 0 < u₀).trans_le ht
  have hd : deriv sphereHeight = fun x => -(2 * x) := by
    unfold sphereHeight; funext x; simp
  constructor
  · unfold distanceAt; fun_prop
  · unfold speedAt
    fun_prop (disch := intro t ht; exact (mul_pos two_pos (Real.sqrt_pos_of_pos (hp ht.1))).ne')
  · exact fun t ht => (Real.hasDerivAt_sqrt (hp ht.1.le).ne').add (hasDerivAt_const t 0)
  · intro t ht
    have := hp ht.1.le
    simp only [speedAt, add_zero]
    positivity
  · exact fun s hs t _ h => by simpa [distanceAt] using Real.sqrt_lt_sqrt (hp hs.1).le h
  · simp [distanceAt]
  · exact ⟨r₀ + 1, lt_add_one _, fun _ _ => rfl⟩
  · intro t ht
    have := hp ht.1
    simp only [distanceAt, sphereHeight, Offset.height, add_zero, Real.sq_sqrt this.le]
    field_simp
    ring
  · unfold sphereHeight; fun_prop
  · unfold sphereHeight; fun_prop
  · intro x _; simp [hd]

namespace Meridian

variable {n : ℕ} (m : Meridian n)

private lemma core_difference (u : ℝ) :
    (∫ x in -r₀..r₀, cutPair n 0 u sphereHeight x) - (∫ x in -r₀..r₀, cutPair n m.e u m.F x) =
      bumpOffset.core n id (u, m.e) := by
  have hs : uIcc (-r₀) r₀ = Icc (-r₀) r₀ := uIcc_of_le (neg_le_self (Real.sqrt_nonneg _))
  have h1 : ContinuousOn sphereHeight (uIcc (-r₀) r₀) := by unfold sphereHeight; fun_prop
  have h2 : ContinuousOn m.F (uIcc (-r₀) r₀) := by
    rw [hs]
    exact m.continuousOn.mono (Icc_subset_Icc (neg_le_neg m.neg.beyond.le) m.pos.beyond.le)
  rw [← intervalIntegral.integral_sub (continuous_cutPair h1 n 0 u).intervalIntegrable
    (continuous_cutPair h2 n m.e u).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [hs] at hx
  have he : cutPair n m.e u m.F x = cutPair n m.e u sphereHeight x := by
    unfold cutPair sphereHeight
    rw [m.on_core hx]
  simp only [he, cutPair_core, zero_mul, add_zero, id_eq]

private lemma extended_moments (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ v in u₀..1, √(u - v) ^ n • bumpOffset.changeKernel n id (u, v, m.e, m.X v, m.V v)) =
      bumpOffset.core n id (u, m.e) := by
  have hzero (v : ℝ) (hv : u ≤ v) :
      √(u - v) ^ n • bumpOffset.changeKernel n id (u, v, m.e, m.X v, m.V v) = 0 := by
    rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hv), zero_pow hn.ne', zero_smul]
  have h01 : u₀ ≤ 1 := by norm_num
  rcases le_total u₀ u with hu'|hu'
  · rw [← m.moments u ⟨hu', hu.2⟩, intervalIntegral.integral_of_le h01,
      intervalIntegral.integral_of_le hu']
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hu.2) fun v hv => hzero v (le_of_not_ge fun h => hv.2 ⟨hv.1.1, h⟩)
  · obtain ⟨hl, hq, hs⟩ := bumpOffset.zero u (by linarith)
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun v hv =>
      hzero v (hu'.trans (uIcc_of_le h01 ▸ hv).1)]
    simp [Offset.core, Offset.coreGap, hl, hq, hs]

private lemma equal_ball (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ x in -m.L..m.R, cutPair n m.e u m.F x) =
      ∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x := by
  obtain ⟨im, hm⟩ := integral_split (n := n) m.pos m.neg hu m.continuousOn (fun _ => m.on_right)
    (fun x hx => by rw [m.on_left (neg_le_neg hx), neg_neg]) fun s hs t ht =>
      (m.factors s hs t ht).imp (by norm_num : 0 < u₀).trans (by norm_num : 0 < u₀).trans
  obtain ⟨is, hs⟩ := integral_split (n := n) (X := 0) (V := 0) (sphere_wing 1) (sphere_wing (-1))
    hu (by unfold sphereHeight; fun_prop) (fun _ _ => rfl) (fun x _ => by simp [sphereHeight]) (by
      intro s hs t ht
      have hs0 := (by norm_num : 0 < u₀).trans_le hs.1
      have ht0 := (by norm_num : 0 < u₀).trans_le ht.1
      constructor <;> simp only [Offset.factor, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, id_eq,
        neg_sq, add_zero, mul_zero, zero_mul, sub_zero, ne_eq, two_ne_zero, not_false_eq_true,
        zero_pow] <;> positivity)
  have he : (∫ v in u₀..1, wingPair n m.e u m.X m.V v) -
      (∫ v in u₀..1, wingPair n 0 u 0 0 v) = bumpOffset.core n id (u, m.e) := by
    rw [← intervalIntegral.integral_sub im is, ← m.extended_moments hn hu]
    simp only [wingPair, Offset.changeKernel, Pi.zero_apply, smul_sub]
  rw [← m.core_difference u] at he
  simp only [distanceAt, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, Real.sqrt_one,
    add_zero] at hs
  rw [hs]
  refine hm.trans ?_
  rw [sub_eq_iff_eq_add.mp he]
  abel

end Meridian

/-- Second axial moment integral of the unit ball after removing the volume factor
of the transverse unit ball. -/
def momentConstant (n : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, t ^ 2 * √(1 - t ^ 2) ^ n

private lemma ball_moments {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x) = (0, √u ^ 3 * momentConstant n) := by
  have hc : ContinuousOn sphereHeight (uIcc (-1 : ℝ) 1) := by unfold sphereHeight; fun_prop
  have hi := (continuous_cutPair hc n 0 u).intervalIntegrable (μ := volume)
  have he (x : ℝ) : cutPair n 0 u sphereHeight x = sectionPair n x (1 - x ^ 2 / u) := by
    rw [cutPair_core]
    simp [Offset.coreGap]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x) = 0
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    let f (x : ℝ) := x * √(1 - x ^ 2 / u) ^ n
    simp_rw [he]
    change (∫ x in (-1 : ℝ)..1, f x) = 0
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
    simp only [f, neg_mul, neg_sq, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  · change (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ x in (-1 : ℝ)..1, cutPair n 0 u sphereHeight x) = _
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    let f (x : ℝ) := x ^ 2 * √(1 - x ^ 2 / u) ^ n
    simp_rw [he]
    change (∫ x in (-1 : ℝ)..1, f x) = √u ^ 3 * momentConstant n
    have hsub : Function.support f ⊆ Ioc (-√u) √u := by
      intro x hx
      have hlt : x ^ 2 < u := by
        by_contra! h
        have h1 := sub_nonpos.mpr ((one_le_div hu.1).mpr h)
        exact hx (by simp [f, Real.sqrt_eq_zero_of_nonpos h1, zero_pow hn.ne'])
      exact ⟨neg_lt.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact hlt)),
        (Real.lt_sqrt_of_sq_lt hlt).le⟩
    have h1 := Real.sqrt_le_one.mpr hu.2
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) f √u
    rw [mul_neg_one, mul_one, intervalIntegral.integral_eq_integral_of_support_subset hsub] at h
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      (hsub.trans (Ioc_subset_Ioc (neg_le_neg h1) h1)), ← h]
    have hs (t : ℝ) : f (√u * t) = √u ^ 2 * (t ^ 2 * √(1 - t ^ 2) ^ n) := by
      unfold f
      rw [mul_pow, Real.sq_sqrt hu.1.le, mul_div_cancel_left₀ (t ^ 2) hu.1.ne']
      ring
    simp_rw [hs]
    rw [intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc, ← pow_succ']
    rfl

/-- For `n > 0` and `s ≥ 0`, integrate `sectionPair` against the axial coordinate `dx`,
without the transverse unit-ball volume or the surface Jacobian. The shifted first moment
is zero and the second is `momentConstant n / √(1 + s ^ 2) ^ 3`. -/
theorem Meridian.section_moments {n : ℕ} (m : Meridian n) (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in -m.L..m.R, sectionPair n (x + deriv (intercept m.e) s)
      (m.F x - (s * x + intercept m.e s) ^ 2)) =
    (0, momentConstant n / (√(1 + s ^ 2)) ^ 3) := by
  have hu : cutParam s ∈ Ioc (0 : ℝ) 1 := by
    unfold cutParam
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg s])⟩
  obtain ⟨hd, hl, hq⟩ := intercept_data m.e hs
  have hv : √(cutParam s) ^ 3 * momentConstant n = momentConstant n / √(1 + s ^ 2) ^ 3 := by
    rw [cutParam, Real.sqrt_inv, inv_pow, div_eq_mul_inv, mul_comm]
  rw [← hv, ← ball_moments hn hu, ← m.equal_ball hn hu, hd.deriv]
  apply intervalIntegral.integral_congr
  intro x _
  have he : bumpOffset.height 1 m.e (cutParam s) x = (s * x + intercept m.e s) ^ 2 := by
    rw [Offset.height, hq, show 1 / cutParam s - 1 = s ^ 2 by simp [cutParam]]
    linear_combination 2 * x * hl
  simp only [cutPair, he]

end MathlibExt.Geometry.UlamWanted.Ulam
