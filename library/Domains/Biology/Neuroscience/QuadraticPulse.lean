/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Analysis.ODE.LinearRelaxation
import MathlibExt.Analysis.ODE.ScalarRelaxation
import MathlibExt.Analysis.ODE.ScalarLinearForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# **Separation of quadratic integrate-and-fire trajectories**

In input time the leak rate is $k=\varepsilon/\tau$. Up to unit voltage a larger rate increases
loss. Near unit voltage the gap of two ordered solutions grows rather than contracts.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony].
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.QuadraticPulse

open Filter MeasureTheory Real Set
open scoped Topology
open MathlibExt.Analysis.ODE.ScalarLinearForcing

private theorem gap_deriv {I u v : ℝ → ℝ} {a b t : ℝ}
    (hu : HasDerivAt u (I t - b * u t * (1 - u t)) t)
    (hv : HasDerivAt v (I t - a * v t * (1 - v t)) t) :
    HasDerivAt (fun s => v s - u s)
      (a * (v t + u t - 1) * (v t - u t) + (b - a) * u t * (1 - u t)) t := by
  apply (hv.sub hu).congr_deriv
  ring

private theorem gap_nonneg {I u v : ℝ → ℝ} {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : 0 ≤ t) (h0 : u 0 ≤ v 0)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (I s - b * u s * (1 - u s)) s)
    (hv : ∀ s ∈ Icc 0 t, HasDerivAt v (I s - a * v s * (1 - v s)) s)
    (hur : ∀ s ∈ Icc 0 t, u s ∈ Icc 0 1) : u t ≤ v t := by
  apply sub_nonneg.mp
  apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => v s - u s) (K := a) ht
    (fun s hs => gap_deriv (hu s hs) (hv s hs))
  · intro s hs _
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (hur s hs).1)
      (sub_nonneg.mpr (hur s hs).2)
  · intro s hs hw
    change v s - u s < 0 at hw
    have hcoef : v s + u s - 1 ≤ 1 := by linarith only [hw, (hur s hs).2]
    exact mul_le_of_le_one_right ha.le hcoef
  · exact sub_nonneg.mpr h0

private theorem gap_stays_pos {I u v : ℝ → ℝ} {a b r t : ℝ} (ha : 0 < a) (hab : a < b)
    (hrt : r ≤ t) (hr : u r < v r)
    (hu : ∀ s ∈ Icc r t, HasDerivAt u (I s - b * u s * (1 - u s)) s)
    (hv : ∀ s ∈ Icc r t, HasDerivAt v (I s - a * v s * (1 - v s)) s)
    (hur : ∀ s ∈ Icc r t, u s ∈ Icc 0 1) : u t < v t := by
  apply sub_pos.mp
  apply pos_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => v s - u s) (K := a) hrt
    (fun s hs => gap_deriv (hu s hs) (hv s hs))
  · intro s hs _
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (hur s hs).1)
      (sub_nonneg.mpr (hur s hs).2)
  · intro s hs hw
    change 0 < v s - u s at hw
    have hcoef : -1 ≤ v s + u s - 1 := by linarith only [(hur s hs).1, hw]
    simpa using mul_le_mul_of_nonneg_left hcoef ha.le
  · exact sub_pos.mpr hr

private theorem gap_strict_interior {I u v : ℝ → ℝ} {a b t : ℝ} (hab : a < b) (ht : 0 < t)
    (hcmp : ∀ r ≥ 0, u r ≤ v r) (hut : u t ∈ Ioo 0 1)
    (hu : HasDerivAt u (I t - b * u t * (1 - u t)) t)
    (hv : HasDerivAt v (I t - a * v t * (1 - v t)) t) : u t < v t := by
  apply (hcmp t ht.le).lt_of_ne
  intro heq
  have hmin : IsMinOn (fun s => v s - u s) (Ici 0) t := fun y hy => by
    dsimp
    rw [heq, sub_self]
    exact sub_nonneg.mpr (hcmp y hy)
  have hz := (hmin.isLocalMin (Ici_mem_nhds ht)).hasDerivAt_eq_zero (gap_deriv hu hv)
  have hpos := mul_pos (mul_pos (sub_pos.mpr hab) hut.1) (sub_pos.mpr hut.2)
  rw [heq, sub_self, mul_zero, zero_add] at hz
  exact hpos.ne' (heq ▸ hz)

/-- **Only one leak rate can be critical.** Suppose $0<a<b$ and two trajectories driven by
one continuous-time input solve $u'=I-bu(1-u)$ and $v'=I-av(1-v)$ from zero, taking values in
$[0,1]$ for all forward times. Then $u(t)$ cannot tend to $1$. This includes trajectories
which equal one after a compactly supported input ends.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony]; separation argument derived here. -/
theorem critical_separation {I u v : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : ∀ s ≥ 0, HasDerivAt u (I s - b * u s * (1 - u s)) s)
    (hv : ∀ s ≥ 0, HasDerivAt v (I s - a * v s * (1 - v s)) s)
    (hur : ∀ s ≥ 0, u s ∈ Icc 0 1) (hvr : ∀ s ≥ 0, v s ∈ Icc 0 1) :
    ¬ Tendsto u atTop (𝓝 1) := by
  intro hlim
  have hcmp (t : ℝ) (ht : 0 ≤ t) : u t ≤ v t := gap_nonneg ha hab ht (by simp [hu0, hv0])
    (fun s hs => hu s hs.1) (fun s hs => hv s hs.1) (fun s hs => hur s hs.1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hlim.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num))
  set R := max 0 T
  have hR := le_max_left (0 : ℝ) T
  have hl (s : ℝ) (hs : R ≤ s) := hT s ((le_max_right 0 T).trans hs)
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc hR
    (fun s hs => (hu s hs.1).continuousAt.continuousWithinAt)
    (show (1 / 2 : ℝ) ∈ Icc (u 0) (u R) from ⟨by rw [hu0]; norm_num, (hl R le_rfl).le⟩)
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (fun e => by norm_num [← e, hu0] at heq)
  have hrlt := gap_strict_interior hab hrp hcmp (by rw [heq]; constructor <;> norm_num)
    (hu r hr.1) (hv r hr.1)
  have hRlt := gap_stays_pos ha hab hr.2 hrlt (fun s hs => hu s (hr.1.trans hs.1))
    (fun s hs => hv s (hr.1.trans hs.1)) (fun s hs => hur s (hr.1.trans hs.1))
  have hm : MonotoneOn (fun s => v s - u s) (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun s hs => ((hv s (hR.trans hs)).sub (hu s (hR.trans hs))).continuousAt
        |>.continuousWithinAt
    · intro s hs
      exact ((hv s (hR.trans (interior_subset hs))).sub
        (hu s (hR.trans (interior_subset hs)))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsR : R ≤ s := interior_subset hs
      have hs0 := hR.trans hsR
      rw [(gap_deriv (hu s hs0) (hv s hs0)).deriv]
      exact add_nonneg (mul_nonneg (mul_nonneg ha.le (by linarith [hl s hsR, hcmp s hs0]))
        (sub_nonneg.mpr (hcmp s hs0))) (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le)
        (hur s hs0).1) (sub_nonneg.mpr (hur s hs0).2))
  obtain ⟨s, hs, hclos⟩ := ((eventually_ge_atTop R).and
    (hlim.eventually_const_lt (show 1 - (v R - u R) < 1 by linarith))).exists
  have hgap := hm (le_refl R) hs hs
  dsimp at hgap
  linarith [(hvr s (hR.trans hs)).2]

private theorem above_one {I u : ℝ → ℝ} {k r t : ℝ} (hk : 0 < k) (hrt : r ≤ t)
    (hr : 1 < u r) (hn : ∀ s ∈ Icc r t, 0 ≤ I s)
    (hu : ∀ s ∈ Icc r t, HasDerivAt u (I s - k * u s * (1 - u s)) s) : 1 < u t := by
  apply sub_pos.mp
  apply pos_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => u s - 1)
    (g := fun s => k * u s) (h := I) (K := 0) hrt
  · intro s hs
    apply ((hu s hs).sub_const 1).congr_deriv
    ring
  · exact fun s hs _ => hn s hs
  · intro s _ hp
    change 0 < u s - 1 at hp
    simpa using mul_nonneg hk.le (show 0 ≤ u s by linarith)
  · exact sub_pos.mpr hr

private theorem log_clock_deriv {u : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt u d t) (ht : 1 < u t) :
    HasDerivAt (fun s => log (u s / (u s - 1))) (-d / (u t * (u t - 1))) t := by
  have hd := sub_pos.mpr ht
  have hp := zero_lt_one.trans ht
  apply ((h.div (h.sub_const 1) hd.ne').log (div_pos hp hd).ne').congr_deriv
  change ((d * (u t - 1) - u t * d) / (u t - 1) ^ 2) / (u t / (u t - 1)) = _
  field_simp
  ring

/-- **Finite remaining lifetime above unit voltage.** If $u(r)>1$, $I\geq0$ and
$u'=I+k u(u-1)$ on $[r,t]$ with $k>0$, then $u(t)>1$ and
$t-r<k^{-1}\log(u(r)/(u(r)-1))$. In particular no solution after such a crossing can be global.
Equality for the lifetime bound is possible when the input subsequently vanishes.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony]; explicit comparison bound derived here. -/
theorem time_after_crossing {I u : ℝ → ℝ} {k r t : ℝ} (hk : 0 < k) (hrt : r ≤ t)
    (hr : 1 < u r) (hn : ∀ s ∈ Icc r t, 0 ≤ I s)
    (hu : ∀ s ∈ Icc r t, HasDerivAt u (I s - k * u s * (1 - u s)) s) :
    1 < u t ∧ t - r < log (u r / (u r - 1)) / k := by
  have hp (s : ℝ) (hs : s ∈ Icc r t) : 1 < u s := above_one hk hs.1 hr
    (fun x hx => hn x ⟨hx.1, hx.2.trans hs.2⟩) (fun x hx => hu x ⟨hx.1, hx.2.trans hs.2⟩)
  have hF (s : ℝ) (hs : s ∈ Icc r t) := (log_clock_deriv (hu s hs) (hp s hs)).add
    ((hasDerivAt_id' s).const_mul k)
  have hm : AntitoneOn (fun s => log (u s / (u s - 1)) + k * s) (Icc r t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r t)
    · exact fun s hs => (hF s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hss : s ∈ Icc r t := interior_subset hs
      have hden := mul_pos (zero_lt_one.trans (hp s hss)) (sub_pos.mpr (hp s hss))
      change deriv ((fun s => log (u s / (u s - 1))) + fun s => k * s) s ≤ 0
      rw [(hF s hss).deriv, mul_one, ← le_neg_iff_add_nonpos_right, div_le_iff₀ hden]
      nlinarith only [hn s hss]
  have hub := hm (left_mem_Icc.mpr hrt) (right_mem_Icc.mpr hrt) hrt
  have htp := hp t (right_mem_Icc.mpr hrt)
  have hlog := log_pos ((one_lt_div (sub_pos.mpr htp)).mpr (show u t - 1 < u t by linarith))
  dsimp at hub
  exact ⟨htp, (lt_div_iff₀ hk).mpr (by linarith)⟩

/-- **Finite versus asymptotic critical voltage.** Suppose the quadratic neuron starts at zero,
$u'=I-ku(1-u)$ with $k>0$ and $I\geq0$, and $\sup_{t\geq0}u(t)=1$ with $0\leq u(t)\leq1$.
If $I(t)>0$ for all positive times then $u(t)<1$ at each finite time. If $I$ vanishes from a
time $T\geq0$ onward, then $u(t)=1$ for every $t\geq T$.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony]; attainment distinction derived here. -/
theorem critical_attainment {I u : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hn : ∀ s ≥ 0, 0 ≤ I s)
    (hu0 : u 0 = 0) (hu : ∀ s ≥ 0, HasDerivAt u (I s - k * u s * (1 - u s)) s)
    (hr : ∀ s ≥ 0, u s ∈ Icc 0 1) (hsup : IsLUB (u '' Ici 0) 1) :
    ((∀ s > 0, 0 < I s) → ∀ t ≥ 0, u t < 1) ∧
      ∀ T ≥ 0, (∀ s ≥ T, I s = 0) → ∀ t ≥ T, u t = 1 := by
  constructor
  · intro hp t ht
    rcases ht.eq_or_lt with he | htp
    · simp [← he, hu0]
    · apply (hr t ht).2.lt_of_ne
      intro hhit
      have hm : IsMaxOn u (Ici 0) t := fun s hs => hhit ▸ (hr s hs).2
      have hd := (hm.isLocalMax (Ici_mem_nhds htp)).hasDerivAt_eq_zero (hu t ht)
      simp only [hhit, sub_self, mul_zero, sub_zero] at hd
      exact (hp t htp).ne' hd
  · intro T hT hoff t ht
    have hmono : AntitoneOn u (Ici T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun s hs => (hu s (hT.trans hs)).continuousAt.continuousWithinAt
      · intro s hs
        exact (hu s (hT.trans (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsT : T ≤ s := interior_subset hs
        have hs0 := hT.trans hsT
        rw [(hu s hs0).deriv, hoff s hsT, zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hk.le (hr s hs0).1)
          (sub_nonneg.mpr (hr s hs0).2))
    obtain ⟨r, hrt, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
      (fun s hs => (hu s hs.1).continuousAt.continuousWithinAt)
    have hhit : 1 ≤ u r := hsup.2 fun _ ⟨s, hs, he⟩ => he ▸ (by
      rcases le_total s T with hst | hTs
      · exact hm ⟨hs, hst⟩
      · exact (hmono (le_refl T) hTs hTs).trans (hm (right_mem_Icc.mpr hT)))
    apply le_antisymm (hr t (hT.trans ht)).2
    apply sub_nonneg.mp
    apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => u s - 1)
      (g := fun s => k * u s) (h := I) (K := k) (hrt.2.trans ht)
    · intro s hs
      apply ((hu s (hrt.1.trans hs.1)).sub_const 1).congr_deriv
      ring
    · exact fun s hs _ => hn s (hrt.1.trans hs.1)
    · exact fun s hs _ => mul_le_of_le_one_right hk.le (hr s (hrt.1.trans hs.1)).2
    · exact sub_nonneg.mpr hhit

open MathlibExt.Biology.Dynamics.FeedForwardLoop (relaxation hasDerivAt_relaxation)

private theorem below_decay {I u : ℝ → ℝ} {k d : ℝ} (hc : Continuous I)
    (hd : Tendsto I atTop (𝓝 0)) (hk : 0 < k) (hsub : d < 1) (h0 : u 0 = 0)
    (hu : ∀ s ≥ 0, HasDerivAt u (I s - k * u s * (1 - u s)) s)
    (hr : ∀ s ≥ 0, u s ∈ Icc 0 d) : Tendsto u atTop (𝓝 0) := by
  set c := k * (1 - d)
  have hcp := mul_pos hk (sub_pos.mpr hsub)
  set R := relaxation c I 0
  have hR (s : ℝ) : HasDerivAt R (I s - c * R s) s :=
    hasDerivAt_relaxation 0 (fun a b => hc.intervalIntegrable a b) hc.continuousAt
  have hlim := LinearRelaxation.tendsto_zero_of_input_tendsto_zero hcp hd (.of_forall hR)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact (eventually_ge_atTop 0).mono fun s hs => (hr s hs).1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    apply sub_nonneg.mp
    apply nonneg_of_hasDerivAt_eq_mul_add_of_nonneg (y := fun s => R s - u s)
      (g := fun _ => -c) (K := -c) (h := fun s => k * u s * (d - u s)) ht
    · intro s hs
      apply ((hR s).sub (hu s hs.1)).congr_deriv
      dsimp [c]
      ring
    · exact fun s hs _ => mul_nonneg (mul_nonneg hk.le (hr s hs.1).1)
        (sub_nonneg.mpr (hr s hs.1).2)
    · exact fun _ _ _ => le_rfl
    · rw [h0]
      change 0 ≤ relaxation c I 0 0 - 0
      delta relaxation
      simp

/-- **Strict peak comparison below the quadratic threshold.** For two nonnegative trajectories
from rest at leak rates $0<a<b$, driven by the same continuous pulse tending to zero and positive
at some forward time, suppose the trajectory at $a$ stays at most one and that at $b$ has a
uniform bound $d<1$. Then $\sup_{t\geq0}u_b(t)<\sup_{t\geq0}u_a(t)$. This comparison is not a
strict ordering of infinite peaks on the firing branch.

Source: [Börgers, Li and Kopell, *Approximate, not perfect synchrony*
(§3.2, Theorem 2)][borgers2014synchrony]; strict peak comparison derived here. -/
theorem strict_finite_peaks {I u v : ℝ → ℝ} {a b d : ℝ} (hc : Continuous I)
    (hd : Tendsto I atTop (𝓝 0)) (hp : ∃ s > 0, 0 < I s) (ha : 0 < a) (hab : a < b)
    (hsub : d < 1) (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (hu : ∀ s ≥ 0, HasDerivAt u (I s - b * u s * (1 - u s)) s)
    (hv : ∀ s ≥ 0, HasDerivAt v (I s - a * v s * (1 - v s)) s)
    (hur : ∀ s ≥ 0, u s ∈ Icc 0 d) (hvr : ∀ s ≥ 0, v s ≤ 1) :
    sSup (u '' Ici 0) < sSup (v '' Ici 0) := by
  obtain ⟨s, hs, hIs⟩ := hp
  have hsp : 0 < u s := by
    apply (hur s hs.le).1.lt_of_ne
    intro he
    have hmin : IsMinOn u (Ici 0) s := fun t ht => he ▸ (hur t ht).1
    have hder := (hmin.isLocalMin (Ici_mem_nhds hs)).hasDerivAt_eq_zero (hu s hs.le)
    simp only [← he, mul_zero, zero_mul, sub_zero] at hder
    exact hIs.ne' hder
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((below_decay hc hd (ha.trans hab) hsub hu0 hu hur).eventually_lt_const hsp)
  have hS : s ≤ max s T := le_max_left _ _
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hs.le.trans hS))
    (fun r hr => (hu r hr.1).continuousAt.continuousWithinAt)
  have htp := hsp.trans_le (hm ⟨hs.le, hS⟩)
  have hg : IsGreatest (u '' Ici 0) (u t) := by
    refine ⟨mem_image_of_mem _ ht.1, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    by_cases h : r ≤ max s T
    · exact hm ⟨hr, h⟩
    · exact (hT r ((le_max_right _ _).trans (le_of_not_ge h))).le.trans (hm ⟨hs.le, hS⟩)
  have hcmp (r : ℝ) (hr : 0 ≤ r) : u r ≤ v r := gap_nonneg ha hab hr (by simp [hu0, hv0])
    (fun x hx => hu x hx.1) (fun x hx => hv x hx.1)
    (fun x hx => ⟨(hur x hx.1).1, (hur x hx.1).2.trans hsub.le⟩)
  have hpt : 0 < t := lt_of_le_of_ne ht.1 (fun e => by simp [← e, hu0] at htp)
  rw [hg.csSup_eq]
  exact (gap_strict_interior hab hpt hcmp ⟨htp, (hur t ht.1).2.trans_lt hsub⟩
    (hu t ht.1) (hv t ht.1)).trans_le (le_csSup ⟨1, fun _ ⟨r, hr, he⟩ => he ▸ hvr r hr⟩
      (mem_image_of_mem _ ht.1))

end Domains.Biology.Neuroscience.QuadraticPulse
