/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Domains.Biology.Neuroscience.QuadraticPulse
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.ScalarLinearForcing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# **Shooting for the quadratic firing threshold**

For subthreshold voltages the loss is $ku(1-u)$, where $k=\varepsilon/\tau$. Extending the
loss by zero outside the unit interval gives a global comparison equation. Its crossings of one
are detected on finite time intervals.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony].
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.QuadraticShooting

open Filter Set Real MeasureTheory
open scoped Topology
open MathlibExt.Analysis.ODE.ScalarLinearForcing
open MathlibExt.Analysis.ODE.MaximalSolutionWanted

private def clip (u : ℝ) : ℝ := min (max u 0) 1

private def loss (u : ℝ) : ℝ := clip u * (1 - clip u)

private theorem clip_mem (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem loss_unit {x : ℝ} (hx : x ∈ Icc 0 1) : loss x = x * (1 - x) := by
  simp [loss, clip, hx.1, hx.2]

private theorem loss_mem (x : ℝ) : loss x ∈ Icc 0 1 := by
  obtain ⟨h0, h1⟩ := clip_mem x
  refine ⟨mul_nonneg h0 (sub_nonneg.mpr h1), ?_⟩
  exact (mul_le_of_le_one_right h0 (sub_le_self 1 h0)).trans h1

private theorem loss_lip (x y : ℝ) : |loss x - loss y| ≤ |x - y| := by
  have hclip : |clip x - clip y| ≤ |x - y| := by
    have hmin := abs_min_sub_min_le_max (max x 0) 1 (max y 0) 1
    exact (by simpa [clip] using hmin : |clip x - clip y| ≤ |max x 0 - max y 0|).trans
      (abs_max_sub_max_le_abs x y 0)
  have hfac : loss x - loss y = (clip x - clip y) * (1 - clip x - clip y) := by unfold loss; ring
  rw [hfac, abs_mul]
  apply le_trans _ hclip
  apply mul_le_of_le_one_right (abs_nonneg _)
  obtain ⟨hx0, hx1⟩ := clip_mem x
  obtain ⟨hy0, hy1⟩ := clip_mem y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def field (I : ℝ → ℝ) (k t x : ℝ) : ℝ := I t - k * loss x

private theorem field_lip (I : ℝ → ℝ) (k t : ℝ) : LipschitzWith ‖k‖₊ (field I k t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, field, sub_sub_sub_cancel_left, ← mul_sub, abs_mul,
    coe_nnNorm, Real.norm_eq_abs]
  simpa only [abs_sub_comm (loss y), abs_sub_comm y] using
    mul_le_mul_of_nonneg_left (loss_lip y x) (abs_nonneg k)

private theorem shoot_exists {I : ℝ → ℝ} (hc : Continuous I) (k : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ ∀ t, HasDerivAt u (field I k t (u t)) t := by
  apply (ode_global_exists_of_global_lipschitz (field I k) 0 0 ‖k‖₊ _ (field_lip I k)).exists
  unfold Function.uncurry field loss clip
  fun_prop

private noncomputable def shoot {I : ℝ → ℝ} (hc : Continuous I) (k : ℝ) : ℝ → ℝ :=
  (shoot_exists hc k).choose

private theorem shoot_zero {I : ℝ → ℝ} (hc : Continuous I) (k : ℝ) : shoot hc k 0 = 0 :=
  (shoot_exists hc k).choose_spec.1

private theorem shoot_deriv {I : ℝ → ℝ} (hc : Continuous I) (k t : ℝ) :
    HasDerivAt (shoot hc k) (field I k t (shoot hc k t)) t := (shoot_exists hc k).choose_spec.2 t

private theorem shoot_cont {I : ℝ → ℝ} (hc : Continuous I) (k : ℝ) : Continuous (shoot hc k) :=
  continuous_iff_continuousAt.mpr fun t => (shoot_deriv hc k t).continuousAt

private theorem shoot_nonneg {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (k : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ shoot hc k t := by
  apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (g := fun _ => 0) (K := 0) ht
    (h := fun s => field I k s (shoot hc k s))
  · exact fun s _ => by simpa only [zero_mul, zero_add] using shoot_deriv hc k s
  · intro s hs hneg
    simpa [field, loss, clip, hneg.le] using hn s hs.1
  · exact fun _ _ _ => le_rfl
  · rw [shoot_zero]

private theorem shoot_compare {I : ℝ → ℝ} (hc : Continuous I) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 ≤ t) : shoot hc b t ≤ shoot hc a t := by
  set w := fun s => shoot hc a s - shoot hc b s
  set d := fun s => field I a s (shoot hc a s) - field I b s (shoot hc b s)
  apply sub_nonneg.mp
  apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (y := w) (g := fun _ => a) (K := a)
    (h := fun s => d s - a * w s) ht
  · intro s _
    convert (shoot_deriv hc a s).sub (shoot_deriv hc b s) using 1
    dsimp [d, w, field]
    ring
  · intro s _ hw
    have hb := loss_lip (shoot hc a s) (shoot hc b s)
    rw [abs_of_neg hw] at hb
    have hle := (le_abs_self _).trans hb
    have ham := mul_le_mul_of_nonneg_left hle ha
    have hp := mul_nonneg (sub_nonneg.mpr hab) (loss_mem (shoot hc b s)).1
    dsimp [d, w, field]
    nlinarith only [ham, hp]
  · exact fun _ _ _ => le_rfl
  · simp [w, shoot_zero]

private theorem shoot_tail {I : ℝ → ℝ} (hc : Continuous I) {k r t : ℝ} (hk : 0 ≤ k)
    (hrt : r ≤ t) : shoot hc k t - shoot hc k r ≤ ∫ s in r..t, I s := by
  apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hrt (shoot_cont hc k).continuousOn
    (fun s _ => (shoot_deriv hc k s).hasDerivWithinAt) (hc.continuousOn.integrableOn_compact
      isCompact_Icc)
  exact fun s _ => sub_le_self _ (mul_nonneg hk (loss_mem (shoot hc k s)).1)

private theorem shoot_param_est {I : ℝ → ℝ} (hc : Continuous I) (a b : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    dist (shoot hc b T) (shoot hc a T) ≤ gronwallBound 0 ‖a‖ |b - a| T := by
  have hest := dist_le_of_approx_trajectories_ODE (v := field I a) (K := ‖a‖₊)
    (εf := |b - a|) (εg := 0) (δ := 0) (field_lip I a) (shoot_cont hc b).continuousOn
    (fun s _ => (shoot_deriv hc b s).hasDerivWithinAt) (g := shoot hc a)
    (a := 0) (b := T) (fun s _ => ?_) (shoot_cont hc a).continuousOn
    (fun s _ => (shoot_deriv hc a s).hasDerivWithinAt) (fun _ _ => (dist_self _).le)
    (by simp [shoot_zero]) T (right_mem_Icc.mpr hT)
  · simpa only [zero_add, add_zero, sub_zero, coe_nnNorm] using hest
  · simp only [field, Real.dist_eq, sub_sub_sub_cancel_left, ← sub_mul, abs_mul]
    rw [abs_sub_comm a b, abs_of_nonneg (loss_mem _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (loss_mem _).2

private theorem shoot_param_cont {I : ℝ → ℝ} (hc : Continuous I) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun k => shoot hc k t) := by
  apply continuous_iff_continuousAt.mpr
  intro k
  rw [Metric.continuousAt_iff]
  intro δ hδ
  have hco := (gronwallBound_continuous_ε 0 ‖k‖ t).comp
    ((continuous_id.sub (continuous_const (y := k))).abs)
  have hlim : Tendsto (fun j : ℝ => gronwallBound 0 ‖k‖ |j - k| t) (𝓝 k) (𝓝 0) := by
    simpa [Function.comp_def, gronwallBound_ε0, gronwallBound_ε0_δ0] using
      hco.continuousAt (x := k) |>.tendsto
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const hδ)
  exact ⟨r, hr, fun j hj => (shoot_param_est hc k j ht).trans_lt (hh hj)⟩

private theorem shoot_stays_high {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    {k r t : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hrt : r ≤ t) (hu : 1 ≤ shoot hc k r) :
    1 ≤ shoot hc k t := by
  apply sub_nonneg.mp
  apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => shoot hc k s - 1)
    (g := fun _ => k) (h := fun s => field I k s (shoot hc k s) - k * (shoot hc k s - 1))
    (K := k) hrt
  · intro s _
    apply ((shoot_deriv hc k s).sub_const _).congr_deriv
    ring
  · intro s hs hneg
    have hs0 := hr.trans hs.1
    have hu0 := shoot_nonneg hc hn k hs0
    have hu1 : shoot hc k s ≤ 1 := by linarith
    rw [field, loss_unit ⟨hu0, hu1⟩]
    nlinarith only [hn s hs0, mul_nonneg hk (sq_nonneg (1 - shoot hc k s))]
  · exact fun _ _ _ => le_rfl
  · exact sub_nonneg.mpr hu

private theorem shoot_lower {I : ℝ → ℝ} (hc : Continuous I) {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    (∫ s in 0..t, I s) - t * k ≤ shoot hc k t := by
  have hb := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ht
    (shoot_cont hc k).continuousOn (fun s _ => (shoot_deriv hc k s).hasDerivWithinAt)
    ((hc.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
    (fun s _ => sub_le_sub_left (mul_le_of_le_one_right hk (loss_mem (shoot hc k s)).2) (I s))
  change (∫ y in 0..t, I y - k) ≤ shoot hc k t - shoot hc k 0 at hb
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const] at hb
  simpa [shoot_zero] using hb

private theorem partial_charge_le {I : ℝ → ℝ} (hc : Continuous I) (hi : IntegrableOn I (Ioi 0))
    (hn : ∀ t ≥ 0, 0 ≤ I t) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∫ s in r..t, I s) ≤ (∫ s in Ioi 0, I s) - ∫ s in 0..r, I s := by
  rw [le_sub_iff_add_le', intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le
    (hr.trans hrt)]
  exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (.of_forall fun s hs => hn s hs.le)) (.of_forall fun _ hs => hs.1)

private def below (y : ℝ → ℝ) : Prop := ∃ d < 1, ∀ t ≥ 0, y t ≤ d

private def overshoots (y : ℝ → ℝ) : Prop := ∃ t ≥ 0, 1 < y t

private theorem below_iff {I : ℝ → ℝ} {hc : Continuous I} (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hi : IntegrableOn I (Ioi 0)) {k : ℝ} (hk : 0 ≤ k) : below (shoot hc k) ↔
      ∃ r ≥ 0, shoot hc k r + ((∫ s in Ioi 0, I s) - ∫ s in 0..r, I s) < 1 := by
  constructor
  · rintro ⟨d, hd, h⟩
    have hpart := intervalIntegral_tendsto_integral_Ioi 0 hi (tendsto_id (α := ℝ))
    have hev := hpart.eventually_const_lt
      (show (∫ s in Ioi 0, I s) - (1 - d) < (∫ s in Ioi 0, I s) by linarith)
    obtain ⟨r, hr, hlim⟩ := ((eventually_ge_atTop 0).and hev).exists
    exact ⟨r, hr, by dsimp at hlim; linarith only [h r hr, hlim]⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr)
      (shoot_cont hc k).continuousOn
    have hq := partial_charge_le hc hi hn hr (le_refl r)
    simp only [intervalIntegral.integral_same] at hq
    have hml : shoot hc k m < 1 := by
      by_contra! hge
      linarith only [shoot_stays_high hc hn hk hm.1 hm.2 hge, hq, h]
    refine ⟨max (shoot hc k m) (shoot hc k r + _), max_lt hml h, fun t ht => ?_⟩
    rcases le_total t r with htr | hrt
    · exact (hmax ⟨ht, htr⟩).trans (le_max_left _ _)
    · apply le_trans _ (le_max_right _ _)
      linarith only [shoot_tail hc hk hrt, partial_charge_le hc hi hn hr hrt]

private theorem marginal_limit {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hi : IntegrableOn I (Ioi 0)) {k : ℝ} (hk : 0 ≤ k) (hlo : ¬ below (shoot hc k))
    (hhi : ¬ overshoots (shoot hc k)) : Tendsto (shoot hc k) atTop (𝓝 1) := by
  have hl (t : ℝ) (ht : 0 ≤ t) : 1 ≤ shoot hc k t + ((∫ s in Ioi 0, I s) - ∫ s in 0..t, I s) :=
    le_of_not_gt (fun h => hlo ((below_iff (hc := hc) hn hi hk).mpr ⟨t, ht, h⟩))
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have hpart := intervalIntegral_tendsto_integral_Ioi 0 hi (tendsto_id (α := ℝ))
    have hev := hpart.eventually_const_lt
      (show (∫ s in Ioi 0, I s) - (1 - z) < (∫ s in Ioi 0, I s) by linarith)
    filter_upwards [hev, eventually_ge_atTop 0] with t hp ht
    dsimp at hp
    linarith only [hl t ht, hp]
  · intro z hz
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (le_of_not_gt (fun h => hhi ⟨t, ht, h⟩)).trans_lt hz

/-- **Uniqueness of a marginal shoot.** With nonnegative continuous integrable current on the
forward axis, two different positive rates $a<b$ cannot both have trajectories from rest with
supremum exactly one and no overshoot for $u'=I-ku(1-u)$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony]. -/
private theorem not_two_marginal {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hi : IntegrableOn I (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hba : ∀ t ≥ 0, shoot hc a t ≤ 1) (hbb : ∀ t ≥ 0, shoot hc b t ≤ 1) :
    ∃ d < 1, ∀ t ≥ 0, shoot hc b t ≤ d := by
  by_contra hlo
  have hb := ha.trans hab
  have hhi : ¬overshoots (shoot hc b) := fun ⟨t, ht, h⟩ => h.not_ge (hbb t ht)
  apply QuadraticPulse.critical_separation (I := I) ha hab (shoot_zero hc b) (shoot_zero hc a) _ _
    (fun s hs => ⟨shoot_nonneg hc hn b hs, hbb s hs⟩)
    (fun s hs => ⟨shoot_nonneg hc hn a hs, hba s hs⟩) (marginal_limit hc hn hi hb.le hlo hhi)
  · intro t ht
    simpa [field, loss_unit ⟨shoot_nonneg hc hn b ht, hbb t ht⟩, mul_assoc] using shoot_deriv hc b t
  · intro t ht
    simpa [field, loss_unit ⟨shoot_nonneg hc hn a ht, hba t ht⟩, mul_assoc] using shoot_deriv hc a t

private theorem below_of_charge {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hi : IntegrableOn I (Ioi 0)) (hq : (∫ t in Ioi 0, I t) ≤ 1) {k : ℝ} (hk : 0 < k) :
    below (shoot hc k) := by
  have hub {j : ℝ} (hj : 0 ≤ j) (t : ℝ) (ht : 0 ≤ t) : shoot hc j t ≤ 1 := by
    have h1 := shoot_tail hc hj ht
    have h2 := partial_charge_le hc hi hn (le_refl 0) ht
    rw [shoot_zero, sub_zero] at h1
    simpa only [intervalIntegral.integral_same, sub_zero] using (h1.trans h2).trans
      (by simpa using hq)
  exact not_two_marginal hc hn hi (half_pos hk) (half_lt_self hk) (hub (half_pos hk).le) (hub hk.le)

/-- **Subunit total charge cannot trigger the quadratic neuron.** For a continuous current
nonnegative on $[0,\infty)$, with finite charge $q\leq1$, the trajectory from rest for
$u'=I-ku(1-u)$ exists for all forward times and has a uniform bound $0\leq u(t)\leq d<1$
for every leak rate $k>0$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony]. -/
theorem subunit_charge_global {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hi : IntegrableOn I (Ioi 0)) (hq : (∫ t in Ioi 0, I t) ≤ 1) {k : ℝ} (hk : 0 < k) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ (∀ t ≥ 0, HasDerivAt u (I t - k * u t * (1 - u t)) t) ∧
      ∃ d < 1, ∀ t ≥ 0, u t ∈ Icc 0 d := by
  obtain ⟨d, hd, hub⟩ := below_of_charge hc hn hi hq hk
  refine ⟨shoot hc k, shoot_zero hc k, ?_, d, hd, fun t ht => ⟨shoot_nonneg hc hn k ht, hub t ht⟩⟩
  intro t ht
  have hm : shoot hc k t ∈ Icc 0 1 := ⟨shoot_nonneg hc hn k ht, (hub t ht).trans hd.le⟩
  simpa [field, loss_unit hm, mul_assoc] using shoot_deriv hc k t

private theorem exists_over {I : ℝ → ℝ} (hc : Continuous I) (hi : IntegrableOn I (Ioi 0))
    (hq : 1 < ∫ t in Ioi 0, I t) : ∃ k > 0, overshoots (shoot hc k) := by
  have hpart := intervalIntegral_tendsto_integral_Ioi 0 hi (tendsto_id (α := ℝ))
  obtain ⟨t, ht, hp⟩ := ((eventually_gt_atTop 0).and (hpart.eventually_const_lt hq)).exists
  change 1 < ∫ s in 0..t, I s at hp
  set k := ((∫ s in 0..t, I s) - 1) / (2 * t) with hdef
  have hk : 0 < k := div_pos (sub_pos.mpr hp) (by positivity)
  refine ⟨k, hk, t, ht.le, ?_⟩
  have hident : k * (2 * t) = (∫ s in 0..t, I s) - 1 :=
    (eq_div_iff (by positivity)).mp hdef
  linarith only [shoot_lower hc hk.le ht.le, hp, hident]

private theorem exists_below {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0)) :
    ∃ k > 0, below (shoot hc k) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hd.eventually_lt_const zero_lt_one)
  obtain ⟨m, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_left 0 T))
    hc.continuousOn
  set C := max 1 (I m)
  have hC := le_max_left (1 : ℝ) (I m)
  have hub (s : ℝ) (hs : 0 ≤ s) : I s ≤ C := by
    by_cases h : s ≤ max 0 T
    · exact (hm ⟨hs, h⟩).trans (le_max_right _ _)
    · exact (hT s ((le_max_right 0 T).trans (le_of_not_ge h))).le.trans hC
  refine ⟨8 * C + 1, by linarith, 1 / 2, by norm_num, fun t ht => ?_⟩
  apply MathlibExt.Analysis.ODE.BandBarrier.le_of_band_deriv_neg ht
    (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (fun s _ => shoot_deriv hc _ s)
  · intro s hs hl hh
    set y := shoot hc (8 * C + 1) s
    have hyl : 1 / 2 < y := hl
    have hyh : y < 3 / 4 := hh
    have hm' : y ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
    change I s - (8 * C + 1) * loss y < 0
    rw [loss_unit hm']
    have hprod : (1 / 8 : ℝ) ≤ y * (1 - y) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ y - 1 / 2) (by linarith : 0 ≤ 1 - y)]
    have hlarge := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 8 * C + 1 by linarith)
    nlinarith only [hlarge, hub s hs.1]
  · rw [shoot_zero]
    norm_num

private theorem threshold_rate {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hd : Tendsto I atTop (𝓝 0)) (hi : IntegrableOn I (Ioi 0)) (hq : 1 < ∫ t in Ioi 0, I t) :
    ∃ k > 0, (¬overshoots (shoot hc k)) ∧ (¬below (shoot hc k)) ∧
      (∀ j ∈ Ioo 0 k, overshoots (shoot hc j)) ∧ ∀ j > k, below (shoot hc j) := by
  set B : Set ℝ := {k | 0 < k ∧ overshoots (shoot hc k)}
  set D : Set ℝ := {k | 0 < k ∧ below (shoot hc k)}
  have hB : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    rintro k ⟨hk, t, ht, hgt⟩
    filter_upwards [lt_mem_nhds hk, (shoot_param_cont hc ht).continuousAt.eventually
      (lt_mem_nhds hgt)] with j hj hy using ⟨hj, t, ht, hy⟩
  have hD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro k ⟨hk, hsub⟩
    obtain ⟨t, ht, hlt⟩ := (below_iff (hc := hc) hn hi hk.le).mp hsub
    have hev := ((shoot_param_cont hc ht).add (continuous_const (y :=
      (∫ s in Ioi 0, I s) - ∫ s in 0..t, I s))).continuousAt.eventually (gt_mem_nhds hlt)
    filter_upwards [lt_mem_nhds hk, hev] with j hj h using
      ⟨hj, (below_iff (hc := hc) hn hi hj.le).mpr ⟨t, ht, h⟩⟩
  have hcrit : ∃ k > 0, ¬ overshoots (shoot hc k) ∧ ¬ below (shoot hc k) := by
    by_contra! h
    obtain ⟨i, hi0, hio⟩ := exists_over hc hi hq
    obtain ⟨j, hj0, hjd⟩ := exists_below hc hd
    have hcover : Ioi (0 : ℝ) ⊆ B ∪ D := fun x hx => by
      by_cases hbo : overshoots (shoot hc x)
      · exact Or.inl ⟨hx, hbo⟩
      · exact Or.inr ⟨hx, h x hx hbo⟩
    obtain ⟨z, _, ⟨_, t, ht, hgt⟩, _, d, hdl, hdu⟩ :=
      isPreconnected_Ioi B D hB hD hcover ⟨i, hi0, hi0, hio⟩ ⟨j, hj0, hj0, hjd⟩
    exact hgt.not_ge ((hdu t ht).trans hdl.le)
  obtain ⟨k, hk, hno, hnd⟩ := hcrit
  have hub (t : ℝ) (ht : 0 ≤ t) : shoot hc k t ≤ 1 := le_of_not_gt fun h => hno ⟨t, ht, h⟩
  refine ⟨k, hk, hno, hnd, ?_, ?_⟩
  · intro j hj
    by_contra hjn
    exact hnd (not_two_marginal hc hn hi hj.1 hj.2
      (fun t ht => le_of_not_gt fun h => hjn ⟨t, ht, h⟩) hub)
  · intro j hj
    exact not_two_marginal hc hn hi hk hj hub
      (fun t ht => (shoot_compare hc hk.le hj.le ht).trans (hub t ht))

private theorem genuine_nonneg {I u : ℝ → ℝ} {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hu0 : u 0 = 0)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (I s - k * u s * (1 - u s)) s) : 0 ≤ u t := by
  apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (g := fun s => k * (u s - 1)) (h := I)
    (K := 0) ht
  · intro s hs
    exact (hu s hs).congr_deriv (by ring)
  · exact fun s hs _ => hn s hs.1
  · exact fun s _ hs => mul_nonpos_of_nonneg_of_nonpos hk (by linarith)
  · exact hu0.ge

private theorem not_global {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t) {k : ℝ}
    (hk : 0 < k) (hover : overshoots (shoot hc k)) {u : ℝ → ℝ} (hu0 : u 0 = 0)
    (hu : ∀ t ≥ 0, HasDerivAt u (I t - k * u t * (1 - u t)) t) : False := by
  have hub (t : ℝ) (ht : 0 ≤ t) : u t ≤ 1 := by
    by_contra! h
    set Δ := log (u t / (u t - 1)) / k
    have hpos : 0 < Δ := div_pos (log_pos ((one_lt_div (sub_pos.mpr h)).mpr (by linarith))) hk
    have hbound := QuadraticPulse.time_after_crossing hk (le_add_of_nonneg_right hpos.le) h
      (fun s hs => hn s (ht.trans hs.1)) (fun s hs => hu s (ht.trans hs.1))
    change 1 < u (t + Δ) ∧ t + Δ - t < Δ at hbound
    linarith only [hbound.2]
  have hlow (t : ℝ) (ht : 0 ≤ t) := genuine_nonneg hk.le ht hn hu0 (fun s hs => hu s hs.1)
  obtain ⟨t, ht, hgt⟩ := hover
  have hf (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt u (field I k s (u s)) (Ici s) s := by
    simpa [field, loss_unit ⟨hlow s hs.1, hub s hs.1⟩, mul_assoc] using
      (hu s hs.1).hasDerivWithinAt (s := Ici s)
  have hmatch := ODE_solution_unique (field_lip I k)
    (a := 0) (b := t) (f := u) (g := shoot hc k)
    (fun s hs => (hu s hs.1).continuousAt.continuousWithinAt) hf (shoot_cont hc k).continuousOn
    (fun s _ => (shoot_deriv hc k s).hasDerivWithinAt) (hu0.trans (shoot_zero hc k).symm)
  exact hgt.not_ge (hmatch (right_mem_Icc.mpr ht) ▸ hub t ht)

private theorem shoot_blowup {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ t ≥ 0, 0 ≤ I t) {k : ℝ}
    (hk : 0 < k) (hover : overshoots (shoot hc k)) : ∃ T > 0, ∃ u : ℝ → ℝ, u 0 = 0 ∧
      (∀ t ∈ Ico 0 T, HasDerivAt u (I t - k * u t * (1 - u t)) t) ∧
      Tendsto u (𝓝[<] T) atTop := by
  set F : ℝ × ℝ → ℝ := fun p => I p.1 - k * p.2 * (1 - p.2)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hlocal (p : ℝ × ℝ) : ∃ C : NNReal, ∃ s ∈ 𝓝 p, ∀ t x y : ℝ,
      (t, x) ∈ s ∩ univ → (t, y) ∈ s ∩ univ → dist (F (t, x)) (F (t, y)) ≤ C * dist x y := by
    set R := |p.2| + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    refine ⟨⟨k * (2 * R + 1), by positivity⟩, {z : ℝ × ℝ | |z.2| < R}, ?_, ?_⟩
    · exact continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by dsimp [R]; linarith))
    · intro t x y hx hy
      have hx' : |x| < R := hx.1
      have hy' : |y| < R := hy.1
      have hxy : |x + y - 1| ≤ 2 * R + 1 := abs_le.mpr
        ⟨by linarith [(abs_lt.mp hx').1, (abs_lt.mp hy').1],
          by linarith [(abs_lt.mp hx').2, (abs_lt.mp hy').2]⟩
      simp only [Real.dist_eq, F]
      rw [show I t - k * x * (1 - x) - (I t - k * y * (1 - y)) =
        k * (x + y - 1) * (x - y) by ring, abs_mul, abs_mul, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hk.le) (abs_nonneg _)
  obtain ⟨J, u, hu0, ho, h0, hord, hsol, hexit⟩ := ode_maximal_solution_exit_compact univ F
    0 0 isOpen_univ trivial hF.continuousOn (fun p _ => hlocal p)
  have hbd : BddAbove J := by
    by_contra h
    apply not_global hc hn hk hover hu0
    intro t ht
    obtain ⟨r, hr, htr⟩ := not_bddAbove_iff.mp h t
    exact (hsol t (hord 0 h0 r hr ⟨ht, htr.le⟩)).2
  set T := sSup J
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.mp ho 0 h0
  have hmid : δ / 2 ∈ J := hδJ (by
    simpa [Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ)
  have hT : 0 < T := (half_pos hδ).trans_le (le_csSup hbd hmid)
  have hin {t : ℝ} (ht : t ∈ Ico 0 T) : t ∈ J := by
    obtain ⟨r, hr, htr⟩ := exists_lt_of_lt_csSup (s := J) ⟨0, h0⟩ ht.2
    exact hord 0 h0 r hr ⟨ht.1, htr.le⟩
  have hlow {t : ℝ} (ht : t ∈ Ico 0 T) : 0 ≤ u t :=
    genuine_nonneg hk.le ht.1 hn hu0 (fun s hs => (hsol s (hin ⟨hs.1, hs.2.trans_lt ht.2⟩)).2)
  refine ⟨T, hT, u, hu0, fun t ht => (hsol t (hin ht)).2, tendsto_atTop.mpr fun m => ?_⟩
  obtain ⟨⟨c, hcJ, hcK⟩, _⟩ := hexit (Icc 0 T ×ˢ Icc 0 m) (isCompact_Icc.prod isCompact_Icc)
    (subset_univ _)
  obtain ⟨r, hr, hcr⟩ := Metric.isOpen_iff.mp ho c hcJ
  have hc' : c + r / 2 ∈ J := hcr (by
    simpa [Real.dist_eq, abs_of_pos hr] using half_lt_self hr)
  have hcT : c < T := lt_of_lt_of_le (by linarith : c < c + r / 2) (le_csSup hbd hc')
  filter_upwards [Ioo_mem_nhdsLT hcT, Ioo_mem_nhdsLT hT] with s hs hs0
  have hst : s ∈ Ico 0 T := ⟨hs0.1.le, hs.2⟩
  exact le_of_not_ge fun h => hcK s (hin hst) hs.1.le ⟨⟨hst.1, hs.2.le⟩, hlow hst, h⟩

/-- **Forward existence interval.** For an endpoint $T\in\mathbb R\cup\{+\infty\}$,
the forward times are the real numbers $t$ with $0\leq t<T$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.2)][borgers2014synchrony]. -/
def forwardTimes (T : WithTop ℝ) : Set ℝ := {t | 0 ≤ t ∧ (t : WithTop ℝ) < T}

/-- **Extended peak voltage.** On the maximal interval $[0,T)$ the peak is
$M=\sup_{0\leq t<T}v(t)$ in the extended reals, so an unbounded trajectory has peak $+\infty$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2)][borgers2014synchrony]. -/
noncomputable def peakVoltage (u : ℝ → ℝ) (T : WithTop ℝ) : EReal :=
  sSup ((fun t => (u t : EReal)) '' forwardTimes T)

/-- **Quadratic trajectory driven by a compressed pulse.** Starting from $v(0)=0$, the voltage
satisfies $v'=-v(1-v)/\tau+I(t/\varepsilon)/\varepsilon$ on $[0,T)$, with right derivative at
zero. The endpoint $T>0$ is maximal: either it is infinite or $v(t)\to+\infty$ as $t\uparrow T$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.2)][borgers2014synchrony]. -/
def IsPulseSolution (I : ℝ → ℝ) (ε τ : ℝ) (u : ℝ → ℝ) (T : WithTop ℝ) : Prop :=
  (0 : WithTop ℝ) < T ∧ u 0 = 0 ∧ (∀ t ∈ forwardTimes T, HasDerivWithinAt u
    (-(u t * (1 - u t)) / τ + ε⁻¹ * I (t / ε)) (forwardTimes T) t) ∧
    ∀ r : ℝ, T = r → Tendsto u (𝓝[<] r) atTop

private theorem infinite_peak {u : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (h : Tendsto u (𝓝[<] T) atTop) :
    peakVoltage u T = ⊤ := by
  by_contra hne
  obtain ⟨y, hy, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
  have hev : ∀ᶠ r in 𝓝[<] T, r ∈ Ioo 0 T := Ioo_mem_nhdsLT hT
  obtain ⟨r, hr, hu⟩ := (hev.and (h.eventually (eventually_ge_atTop y))).exists
  exact hy.not_ge ((EReal.coe_le_coe hu).trans (le_sSup ⟨r, ⟨hr.1.le, WithTop.coe_lt_coe.mpr hr.2⟩,
    rfl⟩))

private theorem global_peak_le {u : ℝ → ℝ} {d : ℝ} (h : ∀ t ≥ 0, u t ≤ d) :
    peakVoltage u ⊤ ≤ (d : EReal) := sSup_le fun _ ⟨t, ht, heq⟩ => heq ▸ EReal.coe_le_coe (h t ht.1)

private theorem change_clock {J u : ℝ → ℝ} {ε τ t : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (h : HasDerivAt u (J (t / ε) - (ε / τ) * u (t / ε) * (1 - u (t / ε))) (t / ε)) :
    HasDerivAt (fun s => u (s / ε)) (-(u (t / ε) * (1 - u (t / ε))) / τ + ε⁻¹ * J (t / ε)) t := by
  apply (h.comp t ((hasDerivAt_id' t).div_const ε)).congr_deriv
  field_simp
  ring

private theorem physical_shot {I J : ℝ → ℝ} (hc : Continuous J) (hn : ∀ s ≥ 0, 0 ≤ J s)
    (hIJ : EqOn J I (Ici 0)) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ u T, IsPulseSolution I ε τ u T ∧ (peakVoltage u T = ⊤ ↔ T ≠ ⊤) ∧
      (overshoots (shoot hc (ε / τ)) → peakVoltage u T = ⊤) ∧
      (below (shoot hc (ε / τ)) → peakVoltage u T < 1) ∧
      (¬overshoots (shoot hc (ε / τ)) → ¬below (shoot hc (ε / τ)) → peakVoltage u T = 1) := by
  set k := ε / τ
  have hk := div_pos hε hτ
  by_cases hb : overshoots (shoot hc k)
  · obtain ⟨S, hS, y, h0, hy, hlim⟩ := shoot_blowup hc hn hk hb
    set u := fun t => y (t / ε)
    have hblow : Tendsto u (𝓝[<] (S * ε)) atTop := by
      apply hlim.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, mem_of_superset self_mem_nhdsWithin (fun t ht => (div_lt_iff₀ hε).mpr ht)⟩
      simpa [hε.ne'] using ((continuous_id.div_const ε).continuousAt (x := S * ε)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hp := infinite_peak (mul_pos hS hε) hblow
    refine ⟨u, ↑(S * ε), ⟨WithTop.coe_lt_coe.mpr (mul_pos hS hε), by simpa [u] using h0, ?_, ?_⟩,
      ⟨fun _ => WithTop.coe_ne_top, fun _ => hp⟩, fun _ => hp, ?_, fun h => (h hb).elim⟩
    · intro t ht
      have ht0 := div_nonneg ht.1 hε.le
      have hlt : t / ε < S := (div_lt_iff₀ hε).mpr (WithTop.coe_lt_coe.mp ht.2)
      rw [← hIJ ht0]
      exact (change_clock hε hτ (hy _ ⟨ht0, hlt⟩)).hasDerivWithinAt
    · intro r heq
      exact WithTop.coe_injective heq ▸ hblow
    · rintro ⟨d, hd, hdu⟩
      obtain ⟨r, hr, hgt⟩ := hb
      exact ((hdu r hr).trans_lt hd).not_gt hgt
        |>.elim
  · have hub (t : ℝ) (ht : 0 ≤ t) : shoot hc k t ≤ 1 := le_of_not_gt fun h => hb ⟨t, ht, h⟩
    set u := fun t => shoot hc k (t / ε)
    have hp : peakVoltage u ⊤ ≤ (1 : ℝ) :=
      global_peak_le (fun t ht => hub _ (div_nonneg ht hε.le))
    refine ⟨u, ⊤, ⟨WithTop.coe_lt_top 0, by simp [u, shoot_zero], ?_, by simp⟩,
      by simp [(hp.trans_lt (EReal.coe_lt_top _)).ne], fun h => (hb h).elim, ?_, ?_⟩
    · intro t ht
      have ht0 := div_nonneg ht.1 hε.le
      have hm : shoot hc k (t / ε) ∈ Icc 0 1 := ⟨shoot_nonneg hc hn k ht0, hub _ ht0⟩
      rw [← hIJ ht0]
      apply HasDerivAt.hasDerivWithinAt
      apply change_clock hε hτ
      simpa [field, loss_unit hm, mul_assoc] using shoot_deriv hc k (t / ε)
    · rintro ⟨d, hd, hh⟩
      exact (global_peak_le (u := u) (fun t ht => hh _ (div_nonneg ht hε.le))).trans_lt
        (EReal.coe_lt_coe hd)
    · intro _ hnd
      apply le_antisymm hp
      by_contra! hlt
      obtain ⟨d, hpd, hd⟩ := EReal.exists_between_coe_real hlt
      apply hnd
      refine ⟨d, EReal.coe_lt_coe_iff.mp hd, fun t ht => EReal.coe_le_coe_iff.mp ?_⟩
      have hsup : (u (t * ε) : EReal) ≤ peakVoltage u ⊤ := le_sSup
        ⟨t * ε, ⟨mul_nonneg ht hε.le, WithTop.coe_lt_top _⟩, rfl⟩
      simpa only [u, mul_div_cancel_right₀ _ hε.ne'] using hsup.trans hpd.le

/-- **Firing threshold for time-compressed quadratic input.** Let $I\geq0$ be continuous on the
forward axis, decay to zero, and have finite positive charge $q$. At fixed $\tau>0$ let
$v_\varepsilon$ solve $v'=-v(1-v)/\tau+I(t/\varepsilon)/\varepsilon$ from rest and write
$M_\varepsilon$ for its extended supremum. For $q>1$ a unique critical compression separates
finite-time blow-up on the faster side, global peak one at criticality, and a global peak
strictly less than one on the slower side. For $q\leq1$ all peaks are strictly subthreshold.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.2, Theorem 2)][borgers2014synchrony]. -/
theorem quadratic_threshold {I : ℝ → ℝ} (hc : ContinuousOn I (Ici 0)) (hn : ∀ t ≥ 0, 0 ≤ I t)
    (hd : Tendsto I atTop (𝓝 0)) (hi : IntegrableOn I (Ioi 0)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ v : ℝ → ℝ → ℝ, ∃ T : ℝ → WithTop ℝ,
      (∀ ε > 0, IsPulseSolution I ε τ (v ε) (T ε) ∧ (peakVoltage (v ε) (T ε) = ⊤ ↔ T ε ≠ ⊤)) ∧
      (1 < (∫ t in Ioi 0, I t) → ∃ ε₀ > 0, peakVoltage (v ε₀) (T ε₀) = 1 ∧
        (∀ ε ∈ Ioo 0 ε₀, peakVoltage (v ε) (T ε) = ⊤) ∧ ∀ ε > ε₀, peakVoltage (v ε) (T ε) < 1) ∧
      ((∫ t in Ioi 0, I t) ≤ 1 → ∀ ε > 0, peakVoltage (v ε) (T ε) < 1) := by
  set J : ℝ → ℝ := fun t => I (max t 0)
  have hJI : EqOn J I (Ici 0) := fun t ht => by simp [J, max_eq_left ht]
  have hjc : Continuous J := hc.comp_continuous (continuous_id.max continuous_const)
    fun t => le_max_right t 0
  have hjn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ J s := by rw [hJI hs]; exact hn s hs
  have hjd := hd.congr' ((eventually_ge_atTop 0).mono fun s hs => (hJI hs).symm)
  have hji : IntegrableOn J (Ioi 0) := hi.congr_fun (fun s hs => (hJI hs.le).symm) measurableSet_Ioi
  have heq : (∫ t in Ioi 0, J t) = ∫ t in Ioi 0, I t :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => hJI hs.le
  choose v T h using fun (ε : ℝ) (hε : 0 < ε) => physical_shot hjc hjn hJI hτ hε
  classical
  refine ⟨fun ε => if hε : 0 < ε then v ε hε else 0,
    fun ε => if hε : 0 < ε then T ε hε else ⊤, ?_, ?_, ?_⟩
  · intro ε hε
    simpa only [dite_eq_left hε] using And.intro (h ε hε).1 (h ε hε).2.1
  · intro hq
    obtain ⟨k, hk, hno, hnd, hlo, hhi⟩ := threshold_rate hjc hjn hjd hji (heq ▸ hq)
    have hε := mul_pos hk hτ
    refine ⟨k * τ, hε, ?_, ?_, ?_⟩
    · simp only [dite_eq_left hε]
      apply (h _ hε).2.2.2.2 <;> simpa [hτ.ne'] using ‹_›
    · intro ε hε'
      simp only [dite_eq_left hε'.1]
      exact (h ε hε'.1).2.2.1 (hlo _ ⟨div_pos hε'.1 hτ, (div_lt_iff₀ hτ).mpr hε'.2⟩)
    · intro ε hlt
      have hpos := hε.trans hlt
      simp only [dite_eq_left hpos]
      exact (h ε hpos).2.2.2.1 (hhi _ ((lt_div_iff₀ hτ).mpr hlt))
  · intro hq ε hε
    simp only [dite_eq_left hε]
    exact (h ε hε).2.2.2.1 (below_of_charge hjc hjn hji (heq ▸ hq) (div_pos hε hτ))

end Domains.Biology.Neuroscience.QuadraticShooting
