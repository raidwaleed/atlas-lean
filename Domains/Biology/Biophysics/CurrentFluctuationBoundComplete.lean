/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Basic.ENNReal.Real
public import Domains.Biology.Biophysics.CurrentFluctuationBoundCurrentRateLe
public import Domains.Biology.Biophysics.CurrentFluctuationBoundPsiLeQuadratic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Dissipation bounds steady-state current fluctuations

This module proves the three main theorems of Gingrich, Horowitz, Perunov, and England
(*Phys. Rev. Lett.* 116 (2016), 120601, Eqs. (4)–(5), (8), and after Eq. (12)):

1. **`meanCurrent_mul_force`**: on every positive-rate edge $(y, z)$ of an ergodic Markov jump
   process in `Setting r π`, the edge entropy production rate satisfies
   $\sigma^\pi(y, z) = j^\pi(y, z) F(y, z) = 2 j^\pi(y, z) \operatorname{arsinh}(j^\pi(y, z) /
   a^\pi(y, z))$.
2. **`generalizedRate_le`**: for every generalized current $j_d = \sum_{y < z} d(y, z) j(y, z)$
   with nonzero steady-state mean $j_d^\pi \ne 0$, the contracted rate function satisfies the
   quadratic bound $I(j_d = x) \le \frac{(x - j_d^\pi)^2 \Sigma^\pi}{4 (j_d^\pi)^2}$.
3. **`uncertainty_relation`**: at $j_d^\pi$, if the real-valued rate function is differentiable
   nearby with second derivative $c = I''(j_d^\pi) > 0$, then
   $\frac{1}{c} \frac{\Sigma^\pi}{(j_d^\pi)^2} \ge 2$.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

open Finset Filter Topology
open scoped ENNReal

variable {N : ℕ}

/-- The total entropy production rate `Σ^π = ∑_{y<z} j^π(y, z) F(y, z)`. -/
noncomputable def entropyRate (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, meanCurrent r π e.1 e.2 * force r π e.1 e.2

/-- The generalized current `j_d = ∑_{y<z} d(y, z) j(y, z)`. -/
noncomputable def generalizedCurrent (r : Fin N → Fin N → ℝ) (d j : Fin N → Fin N → ℝ) : ℝ :=
  ∑ e ∈ edges r, d e.1 e.2 * j e.1 e.2

/-- The rate function of a generalized current, `I(j_d = x) = inf {I(j) | j conservative with
∑_{y<z} d(y, z) j(y, z) = x}`, with values in `[0, ∞]`. On an infeasible value `x`, attained by no
conservative current (for example `d = 0` and `x ≠ 0`), the infimum is over the empty set and the
rate is `+∞`. In the setting `Setting r π`, where `π` is stationary, `j_d^π ≠ 0` makes every real
`x` feasible (scale the stationary current `j^π`, which stationarity makes conservative), and the
rate is then finite by `generalizedRate_le`. A nonzero `j_d^p` for a law `p` that is not
stationary gives neither: with two states, unit rates both ways, `d = 1` and `p = (3/4, 1/4)`,
`j^p ≠ 0`, yet the only conservative current is `0`, so the rate at `x = 1` is `+∞`. -/
noncomputable def generalizedRate (r : Fin N → Fin N → ℝ) (d : Fin N → Fin N → ℝ) (x : ℝ) :
    ℝ≥0∞ :=
  ⨅ (j : Fin N → Fin N → ℝ) (_ : Conservative r j ∧ generalizedCurrent r d j = x), currentRate r j

/-! ### Helper lemmas -/

private lemma log_force_eq (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    Real.log (u / v) = 2 * Real.arsinh ((u - v) / (2 * Real.sqrt (u * v))) := by
  have hs : 0 < Real.sqrt (u * v) := Real.sqrt_pos.mpr (mul_pos hu hv)
  have hss : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_pos hu hv).le
  have hroot : Real.sqrt (1 + ((u - v) / (2 * Real.sqrt (u * v))) ^ 2) =
      (u + v) / (2 * Real.sqrt (u * v)) := by
    rw [show 1 + ((u - v) / (2 * Real.sqrt (u * v))) ^ 2 =
      ((u + v) / (2 * Real.sqrt (u * v))) ^ 2 by
        field_simp
        nlinarith]
    exact Real.sqrt_sq (by positivity)
  apply Real.exp_injective
  rw [Real.exp_log (div_pos hu hv), two_mul, Real.exp_add, Real.exp_arsinh, hroot]
  field_simp
  nlinarith

private lemma conservative_smul_meanCurrent (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ)
    (h : Setting r π) (c : ℝ) :
    Conservative r (fun y z => c * meanCurrent r π y z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y z
    simp only [meanCurrent]
    ring
  · intro y z hryz
    have hrzy : r z y = 0 := by
      by_contra hne
      have hpos : 0 < r z y := lt_of_le_of_ne (h.r_nonneg z y) (Ne.symm hne)
      exact absurd (h.r_symm_pos z y hpos) (by linarith)
    simp [meanCurrent, hryz, hrzy]
  · intro y
    have hsum : ∑ z : Fin N, meanCurrent r π y z = 0 := by
      simp only [meanCurrent, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [h.stationary y]
    rw [← Finset.mul_sum, hsum, mul_zero]

private lemma entropyRate_nonneg (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π) :
    0 ≤ entropyRate r π := by
  apply Finset.sum_nonneg
  intro e he
  have hr : 0 < r e.1 e.2 := (Finset.mem_filter.mp he).2.2
  have hu : 0 < π e.1 * r e.1 e.2 := mul_pos (h.π_pos _) hr
  have hv : 0 < π e.2 * r e.2 e.1 := mul_pos (h.π_pos _) (h.r_symm_pos _ _ hr)
  have ht : traffic r π e.1 e.2 =
      2 * Real.sqrt ((π e.1 * r e.1 e.2) * (π e.2 * r e.2 e.1)) := by
    unfold traffic; congr 2; ring
  have hforce : force r π e.1 e.2 =
      2 * Real.arsinh (meanCurrent r π e.1 e.2 / traffic r π e.1 e.2) := by
    rw [force, meanCurrent, ht]
    exact log_force_eq _ _ hu hv
  have ha : 0 < traffic r π e.1 e.2 := by rw [ht]; positivity
  rw [hforce]
  rcases le_total 0 (meanCurrent r π e.1 e.2) with hj | hj
  · have hars : 0 ≤ Real.arsinh (meanCurrent r π e.1 e.2 / traffic r π e.1 e.2) :=
      Real.arsinh_nonneg_iff.mpr (div_nonneg hj ha.le)
    nlinarith
  · have hars : Real.arsinh (meanCurrent r π e.1 e.2 / traffic r π e.1 e.2) ≤ 0 :=
      Real.arsinh_nonpos_iff.mpr (div_nonpos_of_nonpos_of_nonneg hj ha.le)
    nlinarith

/-! ### Main theorems -/

/-- **Edge entropy production** (Gingrich et al. 2016, after Eq. (12)). In the setting
`Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary current on every
edge of positive rate), on every edge of positive rate, `r(y, z) > 0`, the stationary current and
the force satisfy
`j^π(y, z) F(y, z) = 2 j^π(y, z) arsinh (j^π(y, z) / a^π(y, z))`: the source's
`σ^π = 2 j^π arcsinh (j^π / a^π)` for the steady state. `Setting` gives `r(z, y) > 0`
(`r_symm_pos`) and `π(y), π(z) > 0` (`π_pos`).

Source: Gingrich, Horowitz, Perunov and England (2016), text after Eq. (12), in the setting of
p. 1. -/
theorem meanCurrent_mul_force (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (y z : Fin N) (hyz : 0 < r y z) :
    meanCurrent r π y z * force r π y z =
      2 * meanCurrent r π y z * Real.arsinh (meanCurrent r π y z / traffic r π y z) := by
  have hu : 0 < π y * r y z := mul_pos (h.π_pos y) hyz
  have hv : 0 < π z * r z y := mul_pos (h.π_pos z) (h.r_symm_pos y z hyz)
  have ht : traffic r π y z = 2 * Real.sqrt ((π y * r y z) * (π z * r z y)) := by
    unfold traffic; congr 2; ring
  have hforce : force r π y z = 2 * Real.arsinh (meanCurrent r π y z / traffic r π y z) := by
    rw [force, meanCurrent, ht]
    exact log_force_eq _ _ hu hv
  rw [hforce]
  ring

/-- **Dissipation bounds every generalized current** (Gingrich et al. 2016, Eqs. (4)–(5)). In
the setting `Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary
current on every edge of positive rate, as in `currentRate_le`), for every weight `d` with
`j_d^π = ∑_{y<z} d(y, z) j^π(y, z) ≠ 0` and every real `x`,
`I(j_d = x) ≤ (x - j_d^π)² Σ^π / (4 (j_d^π)²)` in `[0, ∞]` (the right side is a nonnegative real
number; in particular every `x` is feasible and `I(j_d = x)` is finite). Eq. (5) is the case
`d = F`.

Source: Gingrich, Horowitz, Perunov and England (2016), Eqs. (4)–(5). -/
theorem generalizedRate_le (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (d : Fin N → Fin N → ℝ) (hd : generalizedCurrent r d (meanCurrent r π) ≠ 0) (x : ℝ) :
    generalizedRate r d x ≤ ENNReal.ofReal ((x - generalizedCurrent r d (meanCurrent r π)) ^ 2 *
      entropyRate r π / (4 * generalizedCurrent r d (meanCurrent r π) ^ 2)) := by
  set J : ℝ := generalizedCurrent r d (meanCurrent r π) with hJ_def
  let c : ℝ := x / J
  let j : Fin N → Fin N → ℝ := fun y z => c * meanCurrent r π y z
  have hj_cons : Conservative r j := conservative_smul_meanCurrent r π h c
  have hj_eq : generalizedCurrent r d j = x := by
    simp only [generalizedCurrent, j]
    have hpull : (∑ e ∈ edges r, d e.1 e.2 * (c * meanCurrent r π e.1 e.2)) =
        c * ∑ e ∈ edges r, d e.1 e.2 * meanCurrent r π e.1 e.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hpull]
    change c * J = x
    exact div_mul_cancel₀ x hd
  have hsum_eq :
      (∑ e ∈ edges r, (j e.1 e.2 - meanCurrent r π e.1 e.2) ^ 2 *
        (meanCurrent r π e.1 e.2 * force r π e.1 e.2) / (4 * meanCurrent r π e.1 e.2 ^ 2)) =
      (x - J) ^ 2 * entropyRate r π / (4 * J ^ 2) := by
    have hterm : ∀ e ∈ edges r,
        (j e.1 e.2 - meanCurrent r π e.1 e.2) ^ 2 *
          (meanCurrent r π e.1 e.2 * force r π e.1 e.2) / (4 * meanCurrent r π e.1 e.2 ^ 2) =
        ((x - J) ^ 2 / (4 * J ^ 2)) * (meanCurrent r π e.1 e.2 * force r π e.1 e.2) := by
      intro e he
      have hne : meanCurrent r π e.1 e.2 ≠ 0 := h.current_ne_zero e he
      dsimp only [j, c]
      field_simp [hne, hd]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    unfold entropyRate
    ring
  calc
    generalizedRate r d x ≤ currentRate r j :=
      iInf_le_of_le j (iInf_le_of_le ⟨hj_cons, hj_eq⟩ le_rfl)
    _ ≤ ENNReal.ofReal (∑ e ∈ edges r, (j e.1 e.2 - meanCurrent r π e.1 e.2) ^ 2 *
          (meanCurrent r π e.1 e.2 * force r π e.1 e.2) / (4 * meanCurrent r π e.1 e.2 ^ 2)) :=
      currentRate_le r π h j hj_cons
    _ = ENNReal.ofReal ((x - J) ^ 2 * entropyRate r π / (4 * J ^ 2)) := by rw [hsum_eq]

/-- **Thermodynamic uncertainty relation, curvature form** (Gingrich et al. 2016, Eq. (8)). In
the setting `Setting r π` (an ergodic chain, its stationary law `π`, and a nonzero stationary
current on every edge of positive rate), let `d` be a weight with `j_d^π ≠ 0` (so every `x` is
feasible and the rate `I(j_d = x)` is finite; the real-valued rate
function is `x ↦ (I(j_d = x)).toReal`), and suppose
this real rate function is differentiable near `j_d^π` and its derivative has derivative
`c = I''(j_d^π) > 0` at `j_d^π`. Then the reciprocal curvature satisfies
`(1 / I''(j_d^π)) Σ^π / (j_d^π)² ≥ 2`, i.e. `I''(j_d^π) ≤ Σ^π / (2 (j_d^π)²)`. This is a
statement about the large-deviation rate function. The source reads `1 / I''(j_d^π)` as the
asymptotic variance `Var(j_d)` of the time-averaged current (the second-order expansion of the
rate function at its minimum), which gives the stochastic uncertainty relation
`Var(j_d) Σ^π / (j_d^π)² ≥ 2`; that identification, a consequence of the large deviation
principle, is not stated here.

Source: Gingrich, Horowitz, Perunov and England (2016), Eq. (8). -/
theorem uncertainty_relation (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ) (h : Setting r π)
    (d : Fin N → Fin N → ℝ) (hd : generalizedCurrent r d (meanCurrent r π) ≠ 0)
    (hdiff : ∀ᶠ x in 𝓝 (generalizedCurrent r d (meanCurrent r π)),
      DifferentiableAt ℝ (fun y => (generalizedRate r d y).toReal) x)
    (c : ℝ) (hc : 0 < c)
    (h2 : HasDerivAt (deriv fun y => (generalizedRate r d y).toReal) c
      (generalizedCurrent r d (meanCurrent r π))) :
    2 ≤ 1 / c * entropyRate r π / generalizedCurrent r d (meanCurrent r π) ^ 2 := by
  set x₀ : ℝ := generalizedCurrent r d (meanCurrent r π) with hx₀_def
  set f : ℝ → ℝ := fun y => (generalizedRate r d y).toReal
  set K : ℝ := entropyRate r π / (2 * x₀ ^ 2)
  have hEnt : 0 ≤ entropyRate r π := entropyRate_nonneg r π h
  have hf_le : ∀ y : ℝ, f y ≤ (K / 2) * (y - x₀) ^ 2 := by
    intro y
    have hle := generalizedRate_le r π h d hd y
    have hq_eq : (y - x₀) ^ 2 * entropyRate r π / (4 * x₀ ^ 2) = (K / 2) * (y - x₀) ^ 2 := by
      dsimp only [K]
      field_simp [hd]
      ring
    rw [hq_eq] at hle
    have hq_nn : 0 ≤ (K / 2) * (y - x₀) ^ 2 := by
      have hK : 0 ≤ K := div_nonneg hEnt (by positivity)
      positivity
    have hne_top : generalizedRate r d y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    calc
      f y = (generalizedRate r d y).toReal := rfl
      _ ≤ (ENNReal.ofReal ((K / 2) * (y - x₀) ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = (K / 2) * (y - x₀) ^ 2 := ENNReal.toReal_ofReal hq_nn
  have hf_x0 : f x₀ = 0 := by
    have hle : f x₀ ≤ 0 := by simpa using hf_le x₀
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hf_min : IsLocalMin f x₀ :=
    Filter.Eventually.of_forall fun y => by rw [hf_x0]; exact ENNReal.toReal_nonneg
  have hf'_x0 : deriv f x₀ = 0 := hf_min.deriv_eq_zero
  -- Prove `c ≤ K` by contradiction via the Mean Value Theorem on `[x₀, x₀ + δ]`.
  have hc_le_K : c ≤ K := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (c - K) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hslope := hasDerivAt_iff_tendsto_slope.mp h2
    have hnear : ∀ᶠ t in 𝓝[≠] x₀, K + ε < slope (deriv f) x₀ t :=
      hslope.eventually (lt_mem_nhds (by dsimp only [ε]; linarith : K + ε < c))
    have hdiff_nhds : ∀ᶠ t in 𝓝 x₀, DifferentiableAt ℝ f t := hdiff
    obtain ⟨δ₁, hδ₁, hdiff_ball⟩ := Metric.eventually_nhds_iff.mp hdiff_nhds
    obtain ⟨δ₂, hδ₂, hslope_ball⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
    set δ : ℝ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by positivity
    let g : ℝ → ℝ := fun t => f t - ((K + ε) / 2) * (t - x₀) ^ 2
    have hg_deriv : ∀ t ∈ Set.Icc x₀ (x₀ + δ),
        HasDerivAt g (deriv f t - (K + ε) * (t - x₀)) t := by
      intro t ht
      have hdist : dist t x₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have : δ < δ₁ := by
          have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
          dsimp only [δ]
          linarith
        linarith [ht.2]
      have hft : HasDerivAt f (deriv f t) t := (hdiff_ball hdist).hasDerivAt
      have hquad : HasDerivAt (fun s => ((K + ε) / 2) * (s - x₀) ^ 2) ((K + ε) * (t - x₀)) t := by
        have h1 : HasDerivAt (fun s => (s - x₀) ^ 2) (2 * (t - x₀) ^ 1 * 1) t :=
          ((hasDerivAt_id t).sub_const x₀).pow 2
        convert h1.const_mul ((K + ε) / 2) using 1
        ring
      exact hft.sub hquad
    have hg_cont : ContinuousOn g (Set.Icc x₀ (x₀ + δ)) :=
      fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo x₀ (x₀ + δ)) :=
      fun t ht => (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, hmv⟩ := exists_deriv_eq_slope g (by linarith : x₀ < x₀ + δ) hg_cont hg_diff
    have hgt : deriv g t = deriv f t - (K + ε) * (t - x₀) :=
      (hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv
    have ht_dist : dist t x₀ < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      have : δ < δ₂ := by
        have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        dsimp only [δ]
        linarith
      linarith [ht.2]
    have ht_ne : t ≠ x₀ := ne_of_gt ht.1
    have hst : K + ε < slope (deriv f) x₀ t := hslope_ball ht_dist ht_ne
    rw [slope_def_field, hf'_x0, sub_zero] at hst
    have ht_pos : 0 < t - x₀ := sub_pos.mpr ht.1
    have hgt_pos : 0 < deriv g t := by
      rw [hgt]
      have hmul : (K + ε) * (t - x₀) < deriv f t := (lt_div_iff₀ ht_pos).mp hst
      linarith
    have hg_x0 : g x₀ = 0 := by simp [g, hf_x0]
    have hg_end_pos : 0 < g (x₀ + δ) := by
      rw [hg_x0, sub_zero, add_sub_cancel_left] at hmv
      have : 0 < g (x₀ + δ) / δ := hmv ▸ hgt_pos
      exact (div_pos_iff_of_pos_right hδ).mp this
    have hf_end_le : f (x₀ + δ) ≤ (K / 2) * δ ^ 2 := by
      simpa [add_sub_cancel_left] using hf_le (x₀ + δ)
    have hcontra : g (x₀ + δ) ≤ -(ε / 2) * δ ^ 2 := by
      dsimp only [g]
      rw [add_sub_cancel_left]
      linarith
    have hneg : -(ε / 2) * δ ^ 2 < 0 := by nlinarith [sq_pos_of_pos hδ]
    linarith
  -- Convert `c ≤ entropyRate r π / (2 * x₀ ^ 2)` to `2 ≤ 1 / c * entropyRate r π / x₀ ^ 2`.
  have hx0_sq : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hd
  have hmul : 2 * c * x₀ ^ 2 ≤ entropyRate r π := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * x₀ ^ 2)).mp hc_le_K
    linarith
  rw [one_div, div_eq_mul_inv, le_mul_inv_iff₀ hx0_sq]
  have h2 : 2 * x₀ ^ 2 * c ≤ entropyRate r π := by linarith
  have h3 : 2 * x₀ ^ 2 ≤ c⁻¹ * entropyRate r π := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    exact h2
  exact h3

end WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
