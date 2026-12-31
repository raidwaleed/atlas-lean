/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.ODE.ScalarRelaxation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.ODE.LinearRelaxation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# **Time compression of a leaky neuron's input**

At scaled time $x=t/\varepsilon$ the current is fixed and the leak rate is
$k=\varepsilon/\tau$. The voltage is the integral of the current against the kernel
$e^{-k(x-s)}$ for $0\leq s\leq x$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.1)][borgers2014synchrony].
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.LeakyPulse

open Filter MeasureTheory Real Set
open scoped Topology

/-- **Conservation of injected charge.** For $\varepsilon>0$ and an integrable input on
$(0,\infty)$, the compressed current $I(t/\varepsilon)/\varepsilon$ is integrable with
the same total charge $\int_0^\infty I(s)\,ds$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§2.1)][borgers2014synchrony]. -/
theorem compressed_charge {I : ℝ → ℝ} (hI : IntegrableOn I (Ioi 0)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => ε⁻¹ * I (t / ε)) (Ioi 0) ∧
      (∫ t in Ioi 0, ε⁻¹ * I (t / ε)) = ∫ s in Ioi 0, I s := by
  have hi : IntegrableOn (fun t => I (t * ε⁻¹)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_right_iff I 0 (inv_pos.mpr hε)).mpr (by simpa using hI)
  constructor
  · rw [IntegrableOn]
    simpa only [div_eq_mul_inv] using hi.const_mul ε⁻¹
  · simp only [div_eq_mul_inv, integral_const_mul, integral_comp_mul_right_Ioi I 0 (inv_pos.mpr hε),
      zero_mul, smul_eq_mul, inv_inv, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

/-- **Leaky voltage in input time.** For $x\geq 0$, leak rate $k>0$ and current $I$,
$U(k,x)=\int_0^x e^{-k(x-s)} I(s)\,ds$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.1)][borgers2014synchrony]. -/
noncomputable def response (I : ℝ → ℝ) (k x : ℝ) : ℝ :=
  ∫ s in 0..x, exp (-k * (x - s)) * I s

private theorem response_hasDerivAt {I : ℝ → ℝ} (hI : Continuous I) (k t : ℝ) :
    HasDerivAt (response I k) (I t - k * response I k t) t := by
  have heq : response I k = MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation k I 0 := by
    funext s
    delta response MathlibExt.Biology.Dynamics.FeedForwardLoop.relaxation
    simp
  rw [heq]
  exact MathlibExt.Biology.Dynamics.FeedForwardLoop.hasDerivAt_relaxation 0
    (fun a b => hI.intervalIntegrable a b) hI.continuousAt

private theorem response_tendsto {I : ℝ → ℝ} (hI : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    {k : ℝ} (hk : 0 < k) : Tendsto (response I k) atTop (𝓝 0) :=
  LinearRelaxation.tendsto_zero_of_input_tendsto_zero hk hd
    (.of_forall fun t => response_hasDerivAt hI k t)

private theorem exists_max_of_decay {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : Tendsto f atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) (hp : 0 < f s) :
    ∃ x ∈ Ici 0, IsMaxOn f (Ici 0) x := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hd.eventually_lt_const hp)
  have hsb : s ≤ max s b := le_max_left _ _
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hs.trans hsb))
    (hc.mono (Icc_subset_Ici_self : Icc 0 (max s b) ⊆ Ici 0))
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases h : y ≤ max s b
  · exact hm ⟨hy, h⟩
  · exact (hb y ((le_max_right s b).trans (le_of_not_ge h))).le.trans (hm ⟨hs, hsb⟩)

private theorem pulse_some_pos {I : ℝ → ℝ} (hq : 0 < ∫ t in Ioi 0, I t) :
    ∃ s > 0, 0 < I s := by
  by_contra! hn
  exact hq.not_ge (integral_nonpos_of_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
    (.of_forall fun x hx => hn x hx)))

private theorem response_nonneg {I : ℝ → ℝ} (hn : ∀ s ≥ 0, 0 ≤ I s) (k : ℝ) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ response I k x :=
  intervalIntegral.integral_nonneg hx fun s hs => mul_nonneg (exp_pos _).le (hn s hs.1)

private theorem response_some_pos {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ s ≥ 0, 0 ≤ I s)
    (hq : 0 < ∫ t in Ioi 0, I t) (k : ℝ) : ∃ x > 0, 0 < response I k x := by
  obtain ⟨s, hs, hp⟩ := pulse_some_pos hq
  refine ⟨s, hs, ?_⟩
  have hw : Continuous (fun y => exp (-k * (s - y)) * I y) := by fun_prop
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs
    (continuous_const (y := (0 : ℝ))).continuousOn hw.continuousOn
    (fun y hy => mul_nonneg (exp_pos _).le (hn y hy.1.le))
    ⟨s, ⟨hs.le, le_rfl⟩, mul_pos (exp_pos _) hp⟩
  delta response
  simpa using hlt

/-- **Peak voltage.** In input time the peak is $P(k)=\sup_{x\geq 0}U(k,x)$, for positive
leak rate $k$ and nonnegative input of finite charge. It is a real supremum.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.1)][borgers2014synchrony]. -/
noncomputable def peak (I : ℝ → ℝ) (k : ℝ) : ℝ := sSup (response I k '' Ici 0)

private theorem peak_greatest {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hq : 0 < ∫ t in Ioi 0, I t) {k : ℝ} (hk : 0 < k) :
    IsGreatest (response I k '' Ici 0) (peak I k) := by
  obtain ⟨s, hs, hp⟩ := response_some_pos hc hn hq k
  obtain ⟨x, hx, hm⟩ := exists_max_of_decay
    (fun y _ => (response_hasDerivAt hc k y).continuousAt.continuousWithinAt)
    (response_tendsto hc hd hk) hs.le hp
  have hg : IsGreatest (response I k '' Ici 0) (response I k x) :=
    ⟨mem_image_of_mem _ hx, fun y ⟨t, ht, heq⟩ => heq ▸ hm ht⟩
  delta peak
  rw [hg.csSup_eq]
  exact hg

private theorem response_strict {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ s ≥ 0, 0 ≤ I s)
    {a b t : ℝ} (hab : a < b) (ht : 0 ≤ t) (hp : 0 < response I b t) :
    response I b t < response I a t := by
  have hpos : ∃ s ∈ Ioo 0 t, 0 < I s := by
    by_contra! h
    have hz : response I b t = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro s hs
      simp [le_antisymm (h s hs) (hn s hs.1.le)]
    simp [hz] at hp
  obtain ⟨s, hs, hIs⟩ := hpos
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (hs.1.trans hs.2)
  · fun_prop
  · fun_prop
  · intro y hy
    apply mul_le_mul_of_nonneg_right _ (hn y hy.1.le)
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hy.2))
  · exact ⟨s, ⟨hs.1.le, hs.2.le⟩, mul_lt_mul_of_pos_right (exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hs.2))) hIs⟩

/-- **Strictly falling peak with increasing leak.** For continuous nonnegative input on the
forward time axis with positive charge and $I(t)\to 0$, the attained peak $P(k)$ decreases
strictly as the scaled leak $k>0$ increases.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.1, Lemmas 1–4)][borgers2014synchrony]. -/
theorem peak_strictAntiOn {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hq : 0 < ∫ t in Ioi 0, I t) : StrictAntiOn (peak I) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨s, hs, hp⟩ := response_some_pos hc hn hq b
  have hg := peak_greatest hc hd hn hq hb
  obtain ⟨t, ht, heq⟩ := hg.1
  have hbpos := hp.trans_le (hg.2 (mem_image_of_mem _ hs.le))
  rw [← heq] at hbpos ⊢
  exact (response_strict hc hn hab ht hbpos).trans_le
    ((peak_greatest hc hd hn hq ha).2 (mem_image_of_mem _ ht))

private theorem initial_charge_le {I : ℝ → ℝ} (hi : IntegrableOn I (Ioi 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, I s) ≤ ∫ s in Ioi 0, I s := by
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ioi).mpr
    (.of_forall fun x hx => hn x hx.le)) (.of_forall fun _ hx => hx.1)

private theorem response_sandwich {I : ℝ → ℝ} (hc : Continuous I) (hn : ∀ s ≥ 0, 0 ≤ I s)
    {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    exp (-k * t) * (∫ s in 0..t, I s) ≤ response I k t ∧
      response I k t ≤ ∫ s in 0..t, I s := by
  have hw : Continuous (fun s => exp (-k * (t - s)) * I s) := by fun_prop
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht ((hc.const_mul _).intervalIntegrable _ _)
      (hw.intervalIntegrable _ _)
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (hn y hy.1)
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hk hy.1])
  · apply intervalIntegral.integral_mono_on ht (hw.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro y hy
    exact mul_le_of_le_one_left (hn y hy.1) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr hy.2)))

private theorem peak_le_charge {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hi : IntegrableOn I (Ioi 0)) (hq : 0 < ∫ t in Ioi 0, I t)
    {k : ℝ} (hk : 0 < k) : peak I k ≤ ∫ s in Ioi 0, I s := by
  obtain ⟨t, ht, heq⟩ := (peak_greatest hc hd hn hq hk).1
  rw [← heq]
  exact (response_sandwich hc hn hk.le ht).2.trans (initial_charge_le hi hn ht)

/-- **Instantaneous-pulse limit.** For a continuous nonnegative pulse decaying to zero with
finite positive charge $q=\int_0^\infty I(t)\,dt$, the peak $P(k)$ tends to $q$ as $k\to0^+$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.1)][borgers2014synchrony]. -/
theorem peak_tendsto_charge {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hi : IntegrableOn I (Ioi 0)) (hq : 0 < ∫ t in Ioi 0, I t) :
    Tendsto (peak I) (𝓝[>] 0) (𝓝 (∫ s in Ioi 0, I s)) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have hpart := intervalIntegral_tendsto_integral_Ioi 0 hi (tendsto_id (α := ℝ))
    obtain ⟨t, ht, hzt⟩ := ((eventually_ge_atTop 0).and (hpart.eventually_const_lt hz)).exists
    have hlim : Tendsto (fun k : ℝ => exp (-k * t) * ∫ s in 0..t, I s) (𝓝[>] 0)
        (𝓝 (∫ s in 0..t, I s)) := by
      have hc' : Continuous (fun k : ℝ => exp (-k * t) * ∫ s in 0..t, I s) := by fun_prop
      simpa using ((hc'.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin, hlim.eventually_const_lt hzt] with k hk hzk
    exact (hzk.trans_le (response_sandwich hc hn hk.le ht).1).trans_le
      ((peak_greatest hc hd hn hq hk).2 (mem_image_of_mem _ ht))
  · intro z hz
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (peak_le_charge hc hd hn hi hq hk).trans_lt hz

/-- **Slow-pulse limit.** For continuous nonnegative input of positive charge tending to zero
at infinity, the peak satisfies $P(k)\to0$ as $k\to\infty$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.1)][borgers2014synchrony]. -/
theorem peak_tendsto_zero {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hq : 0 < ∫ t in Ioi 0, I t) : Tendsto (peak I) atTop (𝓝 0) := by
  obtain ⟨s, hs, hp⟩ := pulse_some_pos hq
  obtain ⟨m, _, hm⟩ := exists_max_of_decay hc.continuousOn hd hs.le hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun k : ℝ => I m / k) ((tendsto_const_nhds (x := I m)).div_atTop tendsto_id)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact (response_nonneg hn k (le_refl 0)).trans
      ((peak_greatest hc hd hn hq hk).2 (mem_image_of_mem _ (le_refl 0)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hg := peak_greatest hc hd hn hq hk
    obtain ⟨x, hx, heq⟩ := hg.1
    obtain ⟨r, hr, hrp⟩ := response_some_pos hc hn hq k
    have hpx := hrp.trans_le (hg.2 (mem_image_of_mem _ hr.le))
    have hxp : 0 < x := lt_of_le_of_ne hx (fun e => by
      rw [← heq, ← e] at hpx
      delta response at hpx
      simp at hpx)
    have hmax : IsMaxOn (response I k) (Ici 0) x := fun y hy =>
      heq ▸ hg.2 (mem_image_of_mem _ hy)
    have hd0 := (hmax.isLocalMax (Ici_mem_nhds hxp)).hasDerivAt_eq_zero (response_hasDerivAt hc k x)
    rw [heq] at hd0
    exact (le_div_iff₀ hk).mpr (by rw [mul_comm, ← sub_eq_zero.mp hd0]; exact hm hx)

private theorem kernel_change {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    exp (-a * z) - exp (-b * z) ≤ (b - a) / a := by
  have hfac : exp (-b * z) = exp (-a * z) * exp (-((b - a) * z)) := by
    rw [← exp_add]
    congr 1
    ring
  have htan := add_one_le_exp (-((b - a) * z))
  have hmul := mul_le_mul_of_nonneg_left htan (exp_pos (-a * z)).le
  have hmax : a * z * exp (-a * z) ≤ 1 := by
    rw [neg_mul]
    exact (mul_exp_neg_le_exp_neg_one _).trans (exp_le_one_iff.mpr (by norm_num))
  rw [hfac, le_div_iff₀ ha]
  calc
    _ ≤ a * z * exp (-a * z) * (b - a) := by
      have hbound := mul_le_mul_of_nonneg_right hmul ha.le
      nlinarith only [hbound]
    _ ≤ b - a := mul_le_of_le_one_left (sub_nonneg.mpr hab) hmax

private theorem peak_change {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hi : IntegrableOn I (Ioi 0)) (hq : 0 < ∫ t in Ioi 0, I t)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    peak I a - peak I b ≤ (b - a) / a * ∫ s in Ioi 0, I s := by
  obtain ⟨x, hx, heq⟩ := (peak_greatest hc hd hn hq ha).1
  have hgb := (peak_greatest hc hd hn hq (ha.trans_le hab)).2 (mem_image_of_mem (response I b) hx)
  have hw (c : ℝ) : Continuous (fun s => exp (-c * (x - s)) * I s) := by fun_prop
  have hratio := div_nonneg (sub_nonneg.mpr hab) ha.le
  calc
    _ ≤ response I a x - response I b x := by rw [heq]; exact sub_le_sub_left hgb _
    _ ≤ (b - a) / a * ∫ s in 0..x, I s := by
      delta response
      rw [← intervalIntegral.integral_sub ((hw a).intervalIntegrable _ _)
        ((hw b).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hx (((hw a).sub (hw b)).intervalIntegrable _ _)
        ((hc.const_mul _).intervalIntegrable _ _)
      intro y hy
      dsimp
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (kernel_change ha hab) (hn y hy.1)
    _ ≤ _ := mul_le_mul_of_nonneg_left (initial_charge_le hi hn hx) hratio

private theorem peak_continuous {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hi : IntegrableOn I (Ioi 0)) (hq : 0 < ∫ t in Ioi 0, I t) :
    ContinuousOn (peak I) (Ioi 0) := by
  intro k hk
  apply ContinuousAt.continuousWithinAt
  have hk0 : 0 < k := hk
  have halfpos : 0 < k / 2 := half_pos hk0
  have hanti := (peak_strictAntiOn hc hd hn hq).antitoneOn
  have hbound {a b : ℝ} (ha : k / 2 ≤ a) (hab : a ≤ b) :
      peak I a - peak I b ≤ (b - a) * ((∫ s in Ioi 0, I s) / (k / 2)) := by
    calc
      _ ≤ (b - a) / a * ∫ s in Ioi 0, I s := peak_change hc hd hn hi hq (halfpos.trans_le ha) hab
      _ ≤ (b - a) / (k / 2) * ∫ s in Ioi 0, I s := by gcongr
      _ = _ := by ring
  apply Metric.continuousAt_iff.mpr
  intro δ hδ
  have hL := div_pos hq halfpos
  refine ⟨min (k / 2) (δ / ((∫ s in Ioi 0, I s) / (k / 2))), lt_min halfpos (div_pos hδ hL), ?_⟩
  intro y hy
  simp only [Real.dist_eq, lt_min_iff] at hy
  have hyhalf : k / 2 ≤ y := by linarith [(abs_lt.mp hy.1).1]
  have hyp := halfpos.trans_le hyhalf
  have hdist : |peak I y - peak I k| ≤ |y - k| * ((∫ s in Ioi 0, I s) / (k / 2)) := by
    rcases le_total y k with hyk | hky
    · rw [abs_of_nonneg (sub_nonneg.mpr (hanti hyp hk hyk)), abs_of_nonpos (sub_nonpos.mpr hyk),
        neg_sub]
      exact hbound hyhalf hyk
    · rw [abs_of_nonpos (sub_nonpos.mpr (hanti hk hyp hky)), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hky)]
      exact hbound (by linarith) hky
  exact hdist.trans_lt ((lt_div_iff₀ hL).mp hy.2)

private theorem peak_level {I : ℝ → ℝ} (hc : Continuous I) (hd : Tendsto I atTop (𝓝 0))
    (hn : ∀ s ≥ 0, 0 ≤ I s) (hi : IntegrableOn I (Ioi 0)) (hq : 1 < ∫ t in Ioi 0, I t) :
    ∃! k, k ∈ Ioi 0 ∧ peak I k = 1 := by
  have hp := zero_lt_one.trans hq
  have hev := isPreconnected_Ioi.intermediate_value_Ioo (l₂ := 𝓝[>] (0 : ℝ))
    (le_principal_iff.mpr (eventually_gt_atTop (0 : ℝ))) inf_le_right
    (peak_continuous hc hd hn hi hp) (peak_tendsto_zero hc hd hn hp)
    (peak_tendsto_charge hc hd hn hi hp) (show (1 : ℝ) ∈ Ioo 0 (∫ t in Ioi 0, I t) from
      ⟨zero_lt_one, hq⟩)
  obtain ⟨k, hk, heq⟩ := hev
  exact ⟨k, ⟨hk, heq⟩, fun b hb => (peak_strictAntiOn hc hd hn hp).injOn hb.1 hk
    (hb.2.trans heq.symm)⟩

/-- **Compressed voltage from rest.** For $t\geq0$ and $\varepsilon,\tau>0$, the voltage is
$v_\varepsilon(t,\tau)=U(\varepsilon/\tau,t/\varepsilon)$. The current is extended to negative
times by $I(0)$, which does not affect any forward trajectory.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§§2.1, 3.1)][borgers2014synchrony]. -/
noncomputable def voltage (I : ℝ → ℝ) (ε τ t : ℝ) : ℝ :=
  response (fun s => I (max s 0)) (ε / τ) (t / ε)

private theorem extend_continuous {I : ℝ → ℝ} (hc : ContinuousOn I (Ici 0)) :
    Continuous (fun s => I (max s 0)) := by
  exact hc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0

private theorem extend_integral (I : ℝ → ℝ) :
    (∫ t in Ioi 0, I (max t 0)) = ∫ t in Ioi 0, I t :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp [max_eq_left ht.le]

/-- **Leaky pulse equation and time rescaling.** For $\tau,\varepsilon>0$ and continuous
input on $[0,\infty)$, the trajectory starts at zero and solves
$v_\varepsilon'=-v_\varepsilon/\tau+I(t/\varepsilon)/\varepsilon$. At $t=0$ this is a
right derivative. The identity $v_\varepsilon(t,\tau)=v_1(t/\varepsilon,\tau/\varepsilon)$
holds at every nonnegative time.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.1, Lemmas 1–4)][borgers2014synchrony]. -/
theorem voltage_solution {I : ℝ → ℝ} (hc : ContinuousOn I (Ici 0)) {ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) : voltage I ε τ 0 = 0 ∧ ∀ t ≥ 0,
      HasDerivWithinAt (voltage I ε τ) (-(voltage I ε τ t) / τ + ε⁻¹ * I (t / ε)) (Ici 0) t ∧
      voltage I ε τ t = voltage I 1 (τ / ε) (t / ε) := by
  refine ⟨by delta voltage response; simp, ?_⟩
  intro t ht
  constructor
  · apply HasDerivAt.hasDerivWithinAt
    apply ((response_hasDerivAt (extend_continuous hc) (ε / τ) (t / ε)).comp t
      ((hasDerivAt_id t).div_const ε)).congr_deriv
    delta voltage
    simp only [max_eq_left (div_nonneg ht hε.le)]
    field_simp
    ring
  · delta voltage
    simp [div_eq_mul_inv, mul_comm]

private theorem voltage_image (I : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) :
    voltage I ε τ '' Ici 0 = response (fun s => I (max s 0)) (ε / τ) '' Ici 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t / ε, div_nonneg ht hε.le, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * ε, mul_nonneg ht hε.le, by delta voltage; simp [hε.ne']⟩

/-- **Threshold for time-compressed leaky input.** Let $I\geq0$ be continuous on $[0,\infty)$,
with $I(t)\to0$ and finite positive charge $q$. At fixed $\tau>0$, the attained maximum
$M_\varepsilon=\max_{t\geq0}v_\varepsilon(t,\tau)$ falls strictly from $q$ to zero as
$\varepsilon$ runs from zero to infinity. If $q>1$ there is exactly one positive compression
at which $M_\varepsilon=1$; the voltage reaches threshold exactly at or below that compression.
For $q\leq1$, every positive compression has peak strictly below one.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.1, Theorem 1)][borgers2014synchrony]. -/
theorem leaky_threshold {I : ℝ → ℝ} (hc : ContinuousOn I (Ici 0)) (hn : ∀ s ≥ 0, 0 ≤ I s)
    (hd : Tendsto I atTop (𝓝 0)) (hi : IntegrableOn I (Ioi 0)) (hq : 0 < ∫ t in Ioi 0, I t)
    {τ : ℝ} (hτ : 0 < τ) : ∃ M : ℝ → ℝ,
      (∀ ε > 0, IsGreatest (voltage I ε τ '' Ici 0) (M ε)) ∧ StrictAntiOn M (Ioi 0) ∧
      Tendsto M (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, I t)) ∧ Tendsto M atTop (𝓝 0) ∧
      (1 < (∫ t in Ioi 0, I t) → ∃! ε₀, 0 < ε₀ ∧ M ε₀ = 1 ∧ ∀ ε > 0, 1 ≤ M ε ↔ ε ≤ ε₀) ∧
      ((∫ t in Ioi 0, I t) ≤ 1 → ∀ ε > 0, M ε < 1) := by
  set J : ℝ → ℝ := fun t => I (max t 0) with hJ
  have hjc := extend_continuous hc
  have hje : J =ᶠ[atTop] I := (eventually_ge_atTop (0 : ℝ)).mono fun t ht => by simp [hJ, ht]
  have hjd := hd.congr' hje.symm
  have hjn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ J s := by simpa [hJ, hs] using hn s hs
  have hji : IntegrableOn J (Ioi 0) := hi.congr_fun (fun t ht => by simp [hJ, ht.le])
    measurableSet_Ioi
  have hjq : 0 < ∫ t in Ioi 0, J t := by rwa [extend_integral]
  have hanti := peak_strictAntiOn hjc hjd hjn hjq
  have hAntiε : StrictAntiOn (fun ε => peak J (ε / τ)) (Ioi 0) := fun _ ha _ hb hab =>
    hanti (div_pos ha hτ) (div_pos hb hτ) (div_lt_div_of_pos_right hab hτ)
  refine ⟨fun ε => peak J (ε / τ), ?_, hAntiε, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    rw [voltage_image I hε τ]
    exact peak_greatest hjc hjd hjn hjq (div_pos hε hτ)
  · rw [← extend_integral I]
    apply (peak_tendsto_charge hjc hjd hjn hji hjq).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, mem_of_superset self_mem_nhdsWithin (fun x hx => div_pos hx hτ)⟩
    simpa using ((continuous_id.div_const τ).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  · exact (peak_tendsto_zero hjc hjd hjn hjq).comp (tendsto_id.atTop_div_const hτ)
  · intro hgt
    obtain ⟨k, ⟨hk, heq⟩, _⟩ := peak_level hjc hjd hjn hji (by rwa [extend_integral])
    have hpk : peak J ((k * τ) / τ) = 1 := by simpa [hτ.ne'] using heq
    refine ⟨k * τ, ⟨mul_pos hk hτ, hpk, fun ε hε => ?_⟩, ?_⟩
    · rw [← hpk]
      exact hAntiε.le_iff_ge (mul_pos hk hτ) hε
    · intro y hy
      exact hAntiε.injOn hy.1 (mul_pos hk hτ) (hy.2.1.trans hpk.symm)
  · intro hle ε hε
    have hv := hAntiε (half_pos hε) hε (half_lt_self hε)
    have hupper := peak_le_charge hjc hjd hjn hji hjq (div_pos (half_pos hε) hτ)
    rw [extend_integral] at hupper
    exact hv.trans_le (hupper.trans hle)

end Domains.Biology.Neuroscience.LeakyPulse
