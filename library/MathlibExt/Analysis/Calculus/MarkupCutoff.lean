/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markups above a changing productivity cutoff

For a fixed origin and destination, $s$ is the productivity cutoff and $c$ the cost factor.
The real functions extend their open domains arbitrarily. Only their values near the points
of differentiation matter. Productivity is fixed as the shock varies.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MarkupCutoff

private theorem margin_of_mem_nhds {I : Set ℝ} {s : ℝ → ℝ} {z₀ : ℝ} (hI : I ∈ 𝓝 0)
    (hcont : ContinuousAt s 0) (hs : 0 < s 0) (hz : s 0 < z₀) :
    let η := (z₀ - s 0) / 2
    let ε := (z₀ - s 0) / (z₀ + s 0)
    ∃ δ > (0 : ℝ), Ioo (-δ) δ ⊆ I ∧ 0 < η ∧ 0 < ε ∧
      ∀ t ∈ Ioo (-δ) δ, 0 < s t ∧ ∀ z ≥ z₀, η < z - s t ∧ 1 + ε < z / s t := by
  intro η ε
  let m := (z₀ + s 0) / 2
  have hm : s 0 < m := by unfold m; linarith
  have hboth : ∀ᶠ t in 𝓝 0, t ∈ I ∧ 0 < s t ∧ s t < m :=
    (eventually_mem_set.mpr hI).and ((continuousAt_const.eventually_lt hcont hs).and
      (hcont.eventually_lt continuousAt_const hm))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hboth
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hden : 0 < z₀ + s 0 := add_pos (hs.trans hz) hs
  have hε : 0 < ε := div_pos (sub_pos.mpr hz) hden
  refine ⟨δ, hδ, fun t ht => (hball t ht).1, half_pos (sub_pos.mpr hz), hε, ?_⟩
  intro t ht
  obtain ⟨_, hpos, hlt⟩ := hball t ht
  refine ⟨hpos, fun z hz' => ⟨?_, (lt_div_iff₀ hpos).mpr ?_⟩⟩
  · unfold η
    unfold m at hlt
    linarith
  · calc
      (1 + ε) * s t < (1 + ε) * m := mul_lt_mul_of_pos_left hlt (add_pos one_pos hε)
      _ = z₀ := by unfold ε m; field_simp; ring
      _ ≤ z := hz'

/-- Suppose $s$ is positive on an open interval $I$ containing zero and continuous at zero.
For each $z_*>s(0)$ let $\eta=(z_*-s(0))/2$ and $\varepsilon=(z_*-s(0))/(z_*+s(0))$.
Both are positive. Some $\delta>0$ satisfies $(-\delta,\delta)\subseteq I$, and for every
$|t|<\delta$ we have $s(t)>0$ and, simultaneously for all $z\ge z_*$,
$z-s(t)>\eta$ and $z/s(t)>1+\varepsilon$. The interval condition `_hinterval` is retained
although any neighborhood of zero suffices.

Source: The mathlib Community, mathlib4, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
`Mathlib/Topology/Order/OrderClosed.lean`, lines 702–704, for persistence of strict inequalities.
The margin estimates are derived here. -/
theorem uniform_cutoff_margin (I : Set ℝ) (s : ℝ → ℝ) (z₀ : ℝ) (hI : IsOpen I)
    (_hinterval : I.OrdConnected) (h0 : 0 ∈ I) (hs : ∀ t ∈ I, 0 < s t)
    (hcont : ContinuousAt s 0) (hz : s 0 < z₀) :
    let η := (z₀ - s 0) / 2
    let ε := (z₀ - s 0) / (z₀ + s 0)
    ∃ δ > (0 : ℝ), Ioo (-δ) δ ⊆ I ∧ 0 < η ∧ 0 < ε ∧
      ∀ t ∈ Ioo (-δ) δ, 0 < s t ∧ ∀ z ≥ z₀, η < z - s t ∧ 1 + ε < z / s t :=
  margin_of_mem_nhds (hI.mem_nhds h0) hcont (hs 0 h0) hz

private theorem log_price_of_mem_nhds {I : Set ℝ} {s c μ : ℝ → ℝ} {z : ℝ} (hI : I ∈ 𝓝 0)
    (hs : 0 < s 0) (hz : s 0 < z) (hc : 0 < c 0)
    (ds : DifferentiableAt ℝ s 0) (dc : DifferentiableAt ℝ c 0)
    (hμ : 0 < μ (z / s 0)) (dμ : DifferentiableAt ℝ μ (z / s 0)) :
    let v := fun t => z / s t
    let p := fun t => c t / z * μ (v t)
    let ρ := v 0 * deriv μ (v 0) / μ (v 0)
    (∀ᶠ t in 𝓝 0, t ∈ I ∧ 1 < v t ∧ 0 < p t) ∧
      HasDerivAt (fun t => Real.log (p t)) (deriv c 0 / c 0 - ρ * deriv s 0 / s 0) 0 := by
  intro v p ρ
  have hz' := hs.trans hz
  have hp : 0 < p 0 := mul_pos (div_pos hc hz') hμ
  have dv : HasDerivAt v (z * (-deriv s 0 / s 0 ^ 2)) 0 := by
    simpa only [v, div_eq_mul_inv, Pi.inv_apply] using (ds.hasDerivAt.inv hs.ne').const_mul z
  have dp := (dc.hasDerivAt.div_const z).mul (dμ.hasDerivAt.comp 0 dv)
  have hcont : ContinuousAt p 0 := dp.continuousAt
  refine ⟨?_, (dp.log hp.ne').congr_deriv ?_⟩
  · obtain ⟨δ, hδ, hsub, _, hε, hmargin⟩ := margin_of_mem_nhds hI ds.continuousAt hs hz
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hδ) hδ,
      continuousAt_const.eventually_lt hcont hp] with t ht hpt
    exact ⟨hsub ht, (lt_add_of_pos_right 1 hε).trans ((hmargin t ht).2 z le_rfl).2, hpt⟩
  · simp only [Pi.mul_apply, Function.comp_apply, ρ, v]
    field_simp
    ring

/-- Let $I$ be an open interval about zero. Suppose $s$ and $c$ are differentiable at zero,
with $s(0)>0$ and $c(0)>0$. Fix $z>s(0)$ and let $v(t)=z/s(t)$. Suppose $\mu$ is positive on
$(1,\infty)$ and differentiable at $v(0)$. Near zero, $t\in I$, $v(t)>1$, and the price
$p(t)=(c(t)/z)\mu(v(t))$ is positive. With $\rho=v(0)\mu'(v(0))/\mu(v(0))$, the derivative of
$\log p$ at zero is $c'(0)/c(0)-\rho s'(0)/s(0)$. The shape of the interval `_hinterval`
is unnecessary since the claim is local.

Sources: Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
`Mathlib/Analysis/Calculus/Deriv/Inv.lean`, lines 112–115, for the reciprocal rule.
C. Arkolakis, A. Costinot, D. Donaldson, and A. Rodríguez-Clare, *The Elusive Pro-Competitive
Effects of Trade*, authors' version, July 2017, §3.2, pricing rule (14) (not read; unverified).
The pricing rule is assumed and its derivative at fixed productivity is derived here. -/
theorem hasDerivAt_log_price (I : Set ℝ) (s c μ : ℝ → ℝ) (z : ℝ) (hI : IsOpen I)
    (_hinterval : I.OrdConnected) (h0 : 0 ∈ I) (hs : 0 < s 0) (hc : 0 < c 0)
    (ds : DifferentiableAt ℝ s 0) (dc : DifferentiableAt ℝ c 0) (hz : s 0 < z)
    (hμ : MapsTo μ (Ioi 1) (Ioi 0)) (dμ : DifferentiableAt ℝ μ (z / s 0)) :
    let v := fun t => z / s t
    let p := fun t => c t / z * μ (v t)
    let ρ := v 0 * deriv μ (v 0) / μ (v 0)
    (∀ᶠ t in 𝓝 0, t ∈ I ∧ 1 < v t ∧ 0 < p t) ∧
      HasDerivAt (fun t => Real.log (p t)) (deriv c 0 / c 0 - ρ * deriv s 0 / s 0) 0 :=
  log_price_of_mem_nhds (hI.mem_nhds h0) hs hz hc ds dc (hμ ((one_lt_div₀ hs).mpr hz)) dμ

end MarkupCutoff
