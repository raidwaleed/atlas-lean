/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhyslibExt.SpaceSystems.MissionLedger
import Mathlib.Tactic.Ring

/-!
# Space thermal-power ports: radiator box trapping and battery loss heat

## i. Overview

A lumped radiator model `C * T' = Q - Krad * T^4` with heat
capacity `C > 0`, radiation coefficient `Krad > 0`, and constant
heat input `Q`. On a box `[Tmin, Tmax]` with `0 ≤ Tmin ≤ Tmax`
whose ends satisfy the inward sign conditions
`Q - Krad * Tmin^4 ≥ 0 ≥ Q - Krad * Tmax^4`, every solution starting
in the box at time zero stays there for all `t ≥ 0`. Here the
physical equation holds at every `s ≥ 0` with the derivative taken
within `[0, ∞)`. First, a last-exit argument traps the solution of
the globally Lipschitz clipped field. On the box the two rates
agree, so this solution also solves the physical equation for
nonnegative times. Uniqueness on each `[0, t]` then identifies
any forward solution with the trapped one from the same initial
temperature.

A battery on a finite mission schedule is charged with the terminal
power `Pc ≥ 0` or discharged with the terminal power `Pd ≥ 0` on each
interval `k` of length `dt k`, never both (`Pc * Pd = 0`), with
charge and discharge efficiencies `ηc, ηd ∈ (0, 1]`. The electrical
port law is a supplied model input: the stored energy changes by
`dt k * (ηc Pc k - Pd k / ηd)` (`batteryFlow`), so it is a stock of
`MissionLedger` and every prefix of the schedule, start and end
included, is checked by `MissionLedger.PrefixFeasible`; a feasible
terminal stock does not repair a deficit in the middle of an
eclipse. The terminal power `Pc - Pd` is counted positive when
absorbed by the battery and the storage power `ηc Pc - Pd / ηd`
positive when the stored energy grows; the port balance
`Pc - Pd = (ηc Pc - Pd / ηd) + q` defines the dissipated heat
`q = (1 - ηc) Pc + (1 / ηd - 1) Pd` (`batteryLossHeat`), which is
nonnegative. For `ηc = ηd = 4/5`, charging at `100 W` stores `80 W`
and dissipates `20 W`, and discharging `16 W` draws `20 W` from
storage and dissipates `4 W`. The heat of interval `j` is added to
the environmental heat input of mode `j` of the eclipse-mode
gluing; being nonnegative, it keeps the lower inward sign of the
radiator box, while the upper sign has to be checked on the total
heat input. Energies are in joules, powers in watts and durations in
seconds (or watt-hours, watts and hours throughout); efficiencies
are dimensionless. No electrochemical model, efficiency dependence,
degradation, illumination model or qualification claim is made.

## ii. Key results

- `ThermalPowerPorts.clippedRadiatorRate_lipschitzWith`: the
  clipped rate is globally Lipschitz with constant
  `Krad * (4 * Tmax^3) / C`, in `LipschitzWith` form (the
  pointwise form is `clippedRadiatorRate_lipschitz`).
- `ThermalPowerPorts.radiator_solution_trapped`: forward solutions
  with `HasDerivWithinAt` on `Set.Ici 0` starting in the box stay
  in the box for all `t ≥ 0`.
- `ThermalPowerPorts.radiator_solution_exists_trapped`: for every
  initial temperature in the box, the clipped field's global
  solution (global existence for globally Lipschitz fields) stays
  in the box for `t ≥ 0` and there solves the original field.
- `ThermalPowerPorts.terminalPower_eq_storage_add_loss`: the battery
  port balance; `batteryLossHeat_nonneg`: the dissipated heat is
  nonnegative; `battery_port_of_complementary`: with
  complementarity, storage power and heat depend on the terminal
  power only.
- `ThermalPowerPorts.stock_batteryFlow_succ`,
  `ThermalPowerPorts.prefixFeasible_battery`: the stored energy on the
  mission ledger, bounded at every prefix of a feasible schedule.
- `ThermalPowerPorts.batteryLossHeat_lower_sign`,
  `ThermalPowerPorts.batteryHeat_glued`: the battery heat keeps the
  lower inward sign and enters the eclipse-mode gluing as a heat
  input.

## iii. Table of contents

- A. The clipped radiator field and box trapping
- B. Battery loss heat and the mission schedule
  - B.1. Port law and dissipated heat
  - B.2. Stored energy on the mission ledger
  - B.3. Battery heat in the eclipse-mode gluing

## iv. References

- The model is the standard lumped Stefan-Boltzmann radiator
  balance; the statement is self-contained.
- J. R. Wertz and W. J. Larson (eds.), *Space Mission Analysis and
  Design*, 3rd edition, power-subsystem chapter (battery charge and
  discharge efficiencies, eclipse energy balance).
- D. G. Gilmore (ed.), *Spacecraft Thermal Control Handbook*, Vol. I,
  2nd edition (battery dissipation as an internal heat load).
- D. Linden and T. B. Reddy (eds.), *Handbook of Batteries*, 4th
  edition (charge and discharge efficiency and heat generation).
- `PhyslibExt.SpaceSystems.MissionLedger`: the every-prefix stock
  check reused for the stored energy.

## A. The clipped radiator field and box trapping

-/

@[expose] public section

namespace ThermalPowerPorts

/-- Radiator temperature rate for heat capacity `C`, radiation
coefficient `Krad`, and constant heat input `Q`:
`rate(T) = (Q - Krad * T^4) / C`. -/
noncomputable def radiatorRate (C Krad Q T : ℝ) : ℝ :=
  (Q - Krad * T ^ 4) / C

/-- The clipped radiator rate: the rate of the temperature clipped
to the invariant box `[Tmin, Tmax]`. It agrees with the physical
rate on the box and is globally defined. -/
noncomputable def clippedRadiatorRate (C Krad Q Tmin Tmax T : ℝ) : ℝ :=
  radiatorRate C Krad Q (min (max T Tmin) Tmax)

private lemma clip_mem {Tmin Tmax T : ℝ} (hmax : Tmin ≤ Tmax) :
    min (max T Tmin) Tmax ∈ Set.Icc Tmin Tmax := by
  refine ⟨?_, ?_⟩
  · exact le_min (le_max_right T Tmin) hmax
  · exact min_le_right _ _

private lemma abs_clip_sub_clip_le (Tmin Tmax a b : ℝ) :
    |min (max a Tmin) Tmax - min (max b Tmin) Tmax| ≤ |a - b| := by
  refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
  rw [sub_self, abs_zero]
  exact max_le (abs_max_sub_max_le_abs _ _ _) (abs_nonneg _)

private lemma abs_pow4_sub_le (x y Tmin Tmax : ℝ) (hmin : 0 ≤ Tmin)
    (hx : x ∈ Set.Icc Tmin Tmax) (hy : y ∈ Set.Icc Tmin Tmax) :
    |x ^ 4 - y ^ 4| ≤ (4 * Tmax ^ 3) * |x - y| := by
  have hx0 : (0 : ℝ) ≤ x := le_trans hmin hx.1
  have hy0 : (0 : ℝ) ≤ y := le_trans hmin hy.1
  have hmax3 : max |x| |y| ^ 3 ≤ Tmax ^ 3 := by
    apply pow_le_pow_left₀ _ _ 3
    · exact le_max_of_le_left (abs_nonneg _)
    · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]
      exact max_le hx.2 hy.2
  calc |x ^ 4 - y ^ 4|
      ≤ |x - y| * 4 * max |x| |y| ^ 3 := abs_pow_sub_pow_le x y 4
    _ ≤ |x - y| * 4 * Tmax ^ 3 :=
        mul_le_mul_of_nonneg_left hmax3
          (mul_nonneg (abs_nonneg _) (by norm_num))
    _ = (4 * Tmax ^ 3) * |x - y| := by ring

/-- The clipped rate agrees with the physical rate on the box. -/
lemma clippedRadiatorRate_eq_of_mem {C Krad Q Tmin Tmax T : ℝ}
    (h : T ∈ Set.Icc Tmin Tmax) :
    clippedRadiatorRate C Krad Q Tmin Tmax T = radiatorRate C Krad Q T := by
  have ⟨hlo, hhi⟩ := h
  unfold clippedRadiatorRate
  rw [max_eq_left hlo, min_eq_left hhi]

/-- Global Lipschitz bound for the clipped rate: for `0 ≤ Tmin`,
`Tmin ≤ Tmax`, `Krad, C > 0`, with `M = max Tmax |Tmin|` (which is
`Tmax` under these hypotheses),
`|clippedRate a - clippedRate b| ≤ (Krad * (4 * Tmax^3) / C) * |a - b|`
for all real `a, b`. -/
lemma clippedRadiatorRate_lipschitz {C Krad Q Tmin Tmax : ℝ}
    (hC : 0 < C) (hK : 0 < Krad) (hmin : 0 ≤ Tmin) (hmax : Tmin ≤ Tmax)
    (a b : ℝ) :
    |clippedRadiatorRate C Krad Q Tmin Tmax a -
      clippedRadiatorRate C Krad Q Tmin Tmax b| ≤
      (Krad * (4 * Tmax ^ 3) / C) * |a - b| := by
  have hT0 : 0 ≤ Tmax := hmin.trans hmax
  calc
    _ = Krad * |min (max a Tmin) Tmax ^ 4 - min (max b Tmin) Tmax ^ 4| / C := by
      unfold clippedRadiatorRate radiatorRate
      rw [← sub_div, sub_sub_sub_cancel_left, ← mul_sub, abs_div, abs_mul,
        abs_of_pos hK, abs_of_pos hC, abs_sub_comm]
    _ ≤ Krad * ((4 * Tmax ^ 3) * |a - b|) / C := by
      apply div_le_div_of_nonneg_right _ hC.le
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact (abs_pow4_sub_le _ _ _ _ hmin (clip_mem hmax) (clip_mem hmax)).trans
        (mul_le_mul_of_nonneg_left (abs_clip_sub_clip_le _ _ _ _) (by positivity))
    _ = _ := by rw [div_mul_eq_mul_div, mul_assoc Krad]

/-- The clipped rate in Mathlib's bundled `LipschitzWith` form,
with constant `Krad * (4 * Tmax^3) / C`, for direct consumption
by ODE existence/uniqueness APIs. -/
lemma clippedRadiatorRate_lipschitzWith {C Krad Q Tmin Tmax : ℝ}
    (hC : 0 < C) (hK : 0 < Krad) (hmin : 0 ≤ Tmin) (hmax : Tmin ≤ Tmax) :
    LipschitzWith ⟨Krad * (4 * Tmax ^ 3) / C, by
      have hT0 : (0 : ℝ) ≤ Tmax := le_trans hmin hmax
      have h3 : (0 : ℝ) ≤ Tmax ^ 3 := pow_nonneg hT0 3
      have h4 : (0 : ℝ) ≤ 4 * Tmax ^ 3 := by linarith
      exact div_nonneg (mul_nonneg (le_of_lt hK) h4) (le_of_lt hC)⟩
      (clippedRadiatorRate C Krad Q Tmin Tmax) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, Real.dist_eq]
  exact clippedRadiatorRate_lipschitz hC hK hmin hmax a b

/-- Inward sign at the lower box end: `rate(Tmin) ≥ 0` whenever
`Q - Krad * Tmin^4 ≥ 0` and `C > 0`. -/
lemma radiatorRate_nonneg_at_min {C Krad Q Tmin : ℝ} (hC : 0 < C)
    (h : 0 ≤ Q - Krad * Tmin ^ 4) :
    0 ≤ radiatorRate C Krad Q Tmin := by
  unfold radiatorRate
  exact div_nonneg h (le_of_lt hC)

/-- Inward sign at the upper box end: `rate(Tmax) ≤ 0` whenever
`Q - Krad * Tmax^4 ≤ 0` and `C > 0`. -/
lemma radiatorRate_nonpos_at_max {C Krad Q Tmax : ℝ} (hC : 0 < C)
    (h : Q - Krad * Tmax ^ 4 ≤ 0) :
    radiatorRate C Krad Q Tmax ≤ 0 := by
  unfold radiatorRate
  exact div_nonpos_of_nonpos_of_nonneg h (le_of_lt hC)

private lemma exists_last_downcrossing {T : ℝ → ℝ} {B t : ℝ} (ht : 0 ≤ t)
    (h0 : B ≤ T 0) (hlt : T t < B)
    (hcont : ∀ x ∈ Set.Icc 0 t, ContinuousWithinAt T (Set.Ici 0) x) :
    ∃ s ∈ Set.Ico 0 t, T s = B ∧ ∀ u ∈ Set.Icc 0 t, s < u → T u < B := by
  have hc : ContinuousOn T (Set.Icc 0 t) := fun x hx => (hcont x hx).mono Set.Icc_subset_Ici_self
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := B))
  obtain ⟨s, ⟨hs, hB⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed
    Set.inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hst : s < t := hs.2.lt_of_ne (by rintro rfl; exact hlt.not_ge hB)
  obtain ⟨c, hcs, hcB⟩ := intermediate_value_Icc' hst.le
    (hc.mono (Set.Icc_subset_Icc_left hs.1)) ⟨hlt.le, hB⟩
  have hcs' : c = s := (hmax ⟨⟨hs.1.trans hcs.1, hcs.2⟩, hcB.ge⟩).antisymm hcs.1
  exact ⟨s, ⟨hs.1, hst⟩, hcs' ▸ hcB, fun u hu hsu =>
    lt_of_not_ge fun h => hsu.not_ge (hmax ⟨hu, h⟩)⟩

private lemma exists_sub_eq_mul_rate {T rate : ℝ → ℝ} {a b : ℝ}
    (hT : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt T (rate s) (Set.Ici 0) s)
    (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, T b - T a = (b - a) * rate c := by
  have hcont : ContinuousOn T (Set.Ici 0) := fun x hx => (hT x hx).continuousWithinAt
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun _ hx => ha.trans hx.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope T rate hab (hcont.mono hsub)
    (fun x hx => (hT x (ha.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hx.1)))
  refine ⟨c, hc, ?_⟩
  rw [mul_comm, hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]

private lemma exists_neg_rate_below {T rate : ℝ → ℝ} {B t : ℝ}
    (hT : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt T (rate s) (Set.Ici 0) s)
    (ht : 0 ≤ t) (h0 : B ≤ T 0) (hlt : T t < B) :
    ∃ c ∈ Set.Icc 0 t, T c < B ∧ rate c < 0 := by
  obtain ⟨s, hs, heq, hafter⟩ := exists_last_downcrossing ht h0 hlt
    (fun x hx => (hT x hx.1).continuousWithinAt)
  obtain ⟨c, hc, hdiff⟩ := exists_sub_eq_mul_rate hT hs.1 hs.2
  have hc' : c ∈ Set.Icc 0 t := ⟨hs.1.trans hc.1.le, hc.2.le⟩
  have hneg : (t - s) * rate c < 0 := by
    rw [← hdiff, heq]
    exact sub_neg.mpr hlt
  exact ⟨c, hc', hafter c hc' hc.1, neg_of_mul_neg_right hneg (sub_nonneg.mpr hs.2.le)⟩

private lemma exists_pos_rate_above {T rate : ℝ → ℝ} {B t : ℝ}
    (hT : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt T (rate s) (Set.Ici 0) s)
    (ht : 0 ≤ t) (h0 : T 0 ≤ B) (hlt : B < T t) :
    ∃ c ∈ Set.Icc 0 t, B < T c ∧ 0 < rate c := by
  obtain ⟨c, hc, hTc, hneg⟩ := exists_neg_rate_below (T := -T) (rate := -rate)
    (fun s hs => (hT s hs).neg) ht (neg_le_neg h0) (neg_lt_neg hlt)
  exact ⟨c, hc, neg_lt_neg_iff.mp hTc, neg_neg_iff_pos.mp hneg⟩

/-- Box trapping for a solution of the CLIPPED field: if `T` has
within-derivative `clippedRadiatorRate C Krad Q Tmin Tmax (T s)` on
`Set.Ici 0` at every `s ≥ 0`, with the same inward signs, and
`T 0 ∈ [Tmin, Tmax]`, then `T t ∈ [Tmin, Tmax]` for every `t ≥ 0`.
On the box the clipped and physical rates agree, so such a
trajectory also solves the original field there. -/
lemma clippedRadiator_solution_trapped {C Krad Q Tmin Tmax : ℝ}
    (hC : 0 < C) (hmax : Tmin ≤ Tmax)
    (hlo : 0 ≤ Q - Krad * Tmin ^ 4) (hhi : Q - Krad * Tmax ^ 4 ≤ 0)
    {T : ℝ → ℝ}
    (hT : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt T (clippedRadiatorRate C Krad Q Tmin Tmax (T s)) (Set.Ici 0) s)
    (h0 : T 0 ∈ Set.Icc Tmin Tmax) {t : ℝ} (ht : 0 ≤ t) :
    T t ∈ Set.Icc Tmin Tmax := by
  constructor <;> by_contra! htt
  · obtain ⟨c, -, hTc, hneg⟩ := exists_neg_rate_below hT ht h0.1 htt
    rw [clippedRadiatorRate, max_eq_right hTc.le, min_eq_left hmax] at hneg
    exact hneg.not_ge (radiatorRate_nonneg_at_min hC hlo)
  · obtain ⟨c, -, hTc, hpos⟩ := exists_pos_rate_above hT ht h0.2 htt
    rw [clippedRadiatorRate, max_eq_left (hmax.trans hTc.le), min_eq_right hTc.le] at hpos
    exact hpos.not_ge (radiatorRate_nonpos_at_max hC hhi)

/-- On the box, a clipped-field solution has the physical rate as
its within-derivative: the trapped trajectory solves the original
field. -/
lemma clippedRadiator_hasDerivWithinAt {C Krad Q Tmin Tmax : ℝ}
    {T : ℝ → ℝ} {s : ℝ}
    (hT : HasDerivWithinAt T (clippedRadiatorRate C Krad Q Tmin Tmax (T s)) (Set.Ici 0) s)
    (hmem : T s ∈ Set.Icc Tmin Tmax) :
    HasDerivWithinAt T (radiatorRate C Krad Q (T s)) (Set.Ici 0) s := by
  rw [clippedRadiatorRate_eq_of_mem hmem] at hT
  exact hT

private lemma ode_global_exists_of_global_lipschitz
    (v : ℝ → ℝ) (K : NNReal) (hlip : LipschitzWith K v) (x0 : ℝ) :
    ∃ T : ℝ → ℝ, T 0 = x0 ∧ ∀ t : ℝ, HasDerivAt T (v (T t)) t := by
  obtain ⟨T, hT, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ x => v x) 0 x0 K
      (hlip.continuous.comp continuous_snd) (fun _ => hlip)
  exact ⟨T, hT.1, hT.2⟩

/-- Existence of the trapped physical solution: for every
`T0 ∈ [Tmin, Tmax]` there is a global trajectory `T` with
`T 0 = T0`, solving the clipped field everywhere
(`HasDerivAt T (clippedRadiatorRate ... (T t)) t` for all `t`),
staying in the box for all `t ≥ 0`, and there solving the
original field (`HasDerivAt T (radiatorRate ... (T t)) t`).
Existence uses the global existence theorem for globally
Lipschitz fields (`ode_global_exists_of_global_lipschitz`) with
the Lipschitz constant from `clippedRadiatorRate_lipschitz`. -/
lemma radiator_solution_exists_trapped {C Krad Q Tmin Tmax T0 : ℝ}
    (hC : 0 < C) (hK : 0 < Krad) (hmin : 0 ≤ Tmin) (hmax : Tmin ≤ Tmax)
    (hlo : 0 ≤ Q - Krad * Tmin ^ 4) (hhi : Q - Krad * Tmax ^ 4 ≤ 0)
    (h0 : T0 ∈ Set.Icc Tmin Tmax) :
    ∃ T : ℝ → ℝ, T 0 = T0 ∧
      (∀ t : ℝ, HasDerivAt T (clippedRadiatorRate C Krad Q Tmin Tmax (T t)) t) ∧
      (∀ t : ℝ, 0 ≤ t → T t ∈ Set.Icc Tmin Tmax ∧
        HasDerivAt T (radiatorRate C Krad Q (T t)) t) := by
  have hlip := clippedRadiatorRate_lipschitzWith hC hK hmin hmax
    (Q := Q)
  obtain ⟨T, hT0, hT⟩ :=
    ode_global_exists_of_global_lipschitz _ _ hlip T0
  refine ⟨T, hT0, hT, fun t ht => ?_⟩
  have hmem := clippedRadiator_solution_trapped hC hmax hlo hhi
    (fun s _ => (hT s).hasDerivWithinAt) (hT0 ▸ h0) ht
  exact ⟨hmem, clippedRadiatorRate_eq_of_mem hmem ▸ hT t⟩

/-- Box trapping for an actual forward solution: if `T` has
within-derivative `radiatorRate C Krad Q (T s)` on `Set.Ici 0` at
every `s ≥ 0`, with `0 ≤ Tmin ≤ Tmax`, the inward signs above, and
`T 0 ∈ [Tmin, Tmax]`, then `T t ∈ [Tmin, Tmax]` for every `t ≥ 0`:
on the box the trajectory solves the original (unclipped) field. -/
theorem radiator_solution_trapped {C Krad Q Tmin Tmax : ℝ}
    (hC : 0 < C) (hK : 0 < Krad) (hmin : 0 ≤ Tmin) (hmax : Tmin ≤ Tmax)
    (hlo : 0 ≤ Q - Krad * Tmin ^ 4) (hhi : Q - Krad * Tmax ^ 4 ≤ 0)
    {T : ℝ → ℝ}
    (hT : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt T (radiatorRate C Krad Q (T s)) (Set.Ici 0) s)
    (h0 : T 0 ∈ Set.Icc Tmin Tmax) {t : ℝ} (ht : 0 ≤ t) :
    T t ∈ Set.Icc Tmin Tmax := by
  obtain ⟨S, hS0, -, hS⟩ := radiator_solution_exists_trapped hC hK hmin hmax hlo hhi h0
  have hcont : ContinuousOn T (Set.Icc 0 t) := fun x hx =>
    (hT x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hsmooth : ContDiff ℝ 1 (radiatorRate C Krad Q) := by
    unfold radiatorRate
    fun_prop
  have hcompact : IsCompact (T '' Set.Icc 0 t ∪ Set.Icc Tmin Tmax) :=
    (isCompact_Icc.image_of_continuousOn hcont).union isCompact_Icc
  obtain ⟨K, hlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact
    hsmooth.locallyLipschitz.locallyLipschitzOn
  have heq : Set.EqOn T S (Set.Icc 0 t) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => radiatorRate C Krad Q)
      (fun _ _ => hlip) hcont
      (fun x hx => (hT x hx.1).mono (Set.Ici_subset_Ici.2 hx.1))
      (fun x hx => .inl (Set.mem_image_of_mem T (Set.Ico_subset_Icc_self hx)))
      (fun x hx => (hS x hx.1).2.continuousAt.continuousWithinAt)
      (fun x hx => (hS x hx.1).2.hasDerivWithinAt)
      (fun x hx => .inr (hS x hx.1).1) hS0.symm
  rw [heq (Set.right_mem_Icc.2 ht)]
  exact (hS t ht).1

/-- Gluing across a finite eclipse partition: given switch times
`τ 0 < τ 1 < ... < τ m` (`StrictMono τ`), per-mode forcings
`Q j`, a temperature `T` continuous on every closed piece
`[τ j, τ (j+1)]` and solving the mode-`j` radiator ODE on every
open piece, `T` is continuous on the whole horizon
`[τ 0, τ m]`. No classical derivative at the switches is
claimed. -/
theorem glued_continuous {C Krad : ℝ} {m : ℕ} {τ : ℕ → ℝ}
    (hτ : StrictMono τ) {Q : ℕ → ℝ} {T : ℝ → ℝ}
    (hcont : ∀ j : ℕ, j < m →
      ContinuousOn T (Set.Icc (τ j) (τ (j + 1))))
    (hode : ∀ j : ℕ, j < m → ∀ t : ℝ, t ∈ Set.Ioo (τ j) (τ (j + 1)) →
      HasDerivAt T (radiatorRate C Krad (Q j) (T t)) t) :
    ContinuousOn T (Set.Icc (τ 0) (τ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprefix := ih (fun j hj => hcont j (hj.trans m.lt_succ_self))
      (fun j hj => hode j (hj.trans m.lt_succ_self))
    rw [← Set.Icc_union_Icc_eq_Icc (hτ.monotone m.zero_le) (hτ.monotone m.le_succ)]
    exact hprefix.union_of_isClosed (hcont m m.lt_succ_self) isClosed_Icc isClosed_Icc

/-- Integral form on each piece: for `j < m` and
`t ∈ [τ j, τ (j+1)]`,
`T t - T (τ j) = ∫ s in τ j..t, radiatorRate C Krad (Q j) (T s)`,
the fundamental theorem of calculus applied to the piecewise
solution. -/
theorem glued_integral_on_piece {C Krad : ℝ} (hC : 0 < C) {m : ℕ}
    {τ : ℕ → ℝ} {Q : ℕ → ℝ} {T : ℝ → ℝ}
    (hcont : ∀ j : ℕ, j < m →
      ContinuousOn T (Set.Icc (τ j) (τ (j + 1))))
    (hode : ∀ j : ℕ, j < m → ∀ t : ℝ, t ∈ Set.Ioo (τ j) (τ (j + 1)) →
      HasDerivAt T (radiatorRate C Krad (Q j) (T t)) t)
    {j : ℕ} (hj : j < m) {t : ℝ} (ht : t ∈ Set.Icc (τ j) (τ (j + 1))) :
    T t - T (τ j) =
      ∫ s in τ j..t, radiatorRate C Krad (Q j) (T s) := by
  have hT : ContinuousOn T (Set.Icc (τ j) t) := (hcont j hj).mono (Set.Icc_subset_Icc_right ht.2)
  have hrate : ContinuousOn (fun s => radiatorRate C Krad (Q j) (T s)) (Set.Icc (τ j) t) :=
    (continuousOn_const.sub (continuousOn_const.mul (hT.pow 4))).div continuousOn_const
      (fun _ _ => hC.ne')
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hT
    (fun s hs => hode j hj s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (hrate.intervalIntegrable_of_Icc ht.1)).symm

/-- Box trapping across the switches: if every mode satisfies
the inward endpoint signs and the initial temperature is in the
box, and if every single-mode piece solution starting in the box
stays in the box on its piece (the single-mode trapping
principle, supplied as data), then the glued solution stays in
the box on the whole horizon. -/
theorem glued_trapped {C Krad Tmin Tmax : ℝ} {m : ℕ} {τ : ℕ → ℝ}
    (hτ : StrictMono τ) {Q : ℕ → ℝ} {T : ℝ → ℝ}
    (hcont : ∀ j : ℕ, j < m →
      ContinuousOn T (Set.Icc (τ j) (τ (j + 1))))
    (hode : ∀ j : ℕ, j < m → ∀ t : ℝ, t ∈ Set.Ioo (τ j) (τ (j + 1)) →
      HasDerivAt T (radiatorRate C Krad (Q j) (T t)) t)
    (htrap : ∀ j : ℕ, j < m → T (τ j) ∈ Set.Icc Tmin Tmax →
      ∀ t : ℝ, t ∈ Set.Icc (τ j) (τ (j + 1)) → T t ∈ Set.Icc Tmin Tmax)
    (h0 : T (τ 0) ∈ Set.Icc Tmin Tmax)
    {t : ℝ} (ht : t ∈ Set.Icc (τ 0) (τ m)) :
    T t ∈ Set.Icc Tmin Tmax := by
  induction m generalizing t with
  | zero => rwa [le_antisymm ht.2 ht.1]
  | succ m ih =>
    have hprefix {s : ℝ} (hs : s ∈ Set.Icc (τ 0) (τ m)) : T s ∈ Set.Icc Tmin Tmax :=
      ih (fun j hj => hcont j (hj.trans m.lt_succ_self))
        (fun j hj => hode j (hj.trans m.lt_succ_self))
        (fun j hj => htrap j (hj.trans m.lt_succ_self)) hs
    rcases le_total t (τ m) with hle | hge
    · exact hprefix ⟨ht.1, hle⟩
    · exact htrap m m.lt_succ_self (hprefix ⟨hτ.monotone m.zero_le, le_rfl⟩) t ⟨hge, ht.2⟩

/-! ## B. Battery loss heat and the mission schedule -/

/-! ### B.1. Port law and dissipated heat -/

/-- Heat dissipated in the battery (W) when it is charged with the terminal power `Pc` and
discharged with the terminal power `Pd`, with charge and discharge efficiencies `ηc` and `ηd`:
`(1 - ηc) Pc + (1 / ηd - 1) Pd`. -/
noncomputable def batteryLossHeat (ηc ηd Pc Pd : ℝ) : ℝ :=
  (1 - ηc) * Pc + (1 / ηd - 1) * Pd

/-- Port balance: the terminal power `Pc - Pd` absorbed by the battery is the storage power
`ηc Pc - Pd / ηd` plus the dissipated heat. -/
lemma terminalPower_eq_storage_add_loss (ηc ηd Pc Pd : ℝ) :
    Pc - Pd = (ηc * Pc - Pd / ηd) + batteryLossHeat ηc ηd Pc Pd := by
  unfold batteryLossHeat
  ring

/-- The dissipated heat is nonnegative for nonnegative charge and discharge powers and
efficiencies `ηc, ηd ∈ (0, 1]`. -/
lemma batteryLossHeat_nonneg {ηc ηd Pc Pd : ℝ} (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hηc : ηc ∈ Set.Ioc 0 1) (hηd : ηd ∈ Set.Ioc 0 1) :
    0 ≤ batteryLossHeat ηc ηd Pc Pd := by
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hηc.2) hPc)
    (mul_nonneg (sub_nonneg.2 ((one_le_div hηd.1).2 hηd.2)) hPd)

/-- With complementarity, `Pc * Pd = 0`, the charge and discharge powers are the positive and
negative parts of the terminal power `Pc - Pd`, so the storage power and the heat depend on the
terminal power only. -/
lemma battery_port_of_complementary {ηc ηd Pc Pd : ℝ} (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hcd : Pc * Pd = 0) :
    ηc * Pc - Pd / ηd = ηc * max (Pc - Pd) 0 - max (-(Pc - Pd)) 0 / ηd ∧
      batteryLossHeat ηc ηd Pc Pd =
        (1 - ηc) * max (Pc - Pd) 0 + (1 / ηd - 1) * max (-(Pc - Pd)) 0 := by
  rcases mul_eq_zero.1 hcd with rfl | rfl <;> simp [batteryLossHeat, hPc, hPd]

/-! ### B.2. Stored energy on the mission ledger -/

/-- Stored-energy flow of schedule interval `k` (J): `dt k * (ηc Pc k - Pd k / ηd)`. -/
noncomputable def batteryFlow (ηc ηd : ℝ) (dt Pc Pd : ℕ → ℝ) (k : ℕ) : ℝ :=
  dt k * (ηc * Pc k - Pd k / ηd)

/-- The stored energy is the resource `e` of the mission ledger whose flow is the battery flow:
on every schedule interval `k` it changes by `dt k * (ηc Pc k - Pd k / ηd)`. -/
lemma stock_batteryFlow_succ {ι : Type*} {s₀ : ι → ℝ} {flow : ι → ℕ → ℝ} {e : ι} {ηc ηd : ℝ}
    {dt Pc Pd : ℕ → ℝ} (hflow : flow e = batteryFlow ηc ηd dt Pc Pd) (k : ℕ) :
    MissionLedger.stock s₀ flow e (k + 1) =
      MissionLedger.stock s₀ flow e k + dt k * (ηc * Pc k - Pd k / ηd) := by
  rw [MissionLedger.stock_succ, hflow]
  rfl

/-- Every electrical-stock prefix is checked: in a prefix-feasible ledger whose resource `e` has
the battery flow, the stored energy after every prefix `t ≤ N` of the schedule lies between the
floor raised by the reserve and the capacity. -/
lemma prefixFeasible_battery {ι : Type*} {lo hi s₀ : ι → ℝ} {r : ι → NNReal}
    {flow : ι → ℕ → ℝ} {N : ℕ} {e : ι} {ηc ηd : ℝ} {dt Pc Pd : ℕ → ℝ}
    (hflow : flow e = batteryFlow ηc ηd dt Pc Pd)
    (h : MissionLedger.PrefixFeasible lo hi r s₀ flow N) {t : ℕ} (ht : t ≤ N) :
    lo e + r e ≤ s₀ e + ∑ k ∈ Finset.range t, dt k * (ηc * Pc k - Pd k / ηd) ∧
      s₀ e + ∑ k ∈ Finset.range t, dt k * (ηc * Pc k - Pd k / ηd) ≤ hi e := by
  have h2 := h e t ht
  simp only [MissionLedger.stock, hflow, batteryFlow] at h2
  exact h2

/-! ### B.3. Battery heat in the eclipse-mode gluing -/

/-- The battery heat keeps the lower inward sign of the radiator box: if the environmental heat
input satisfies `0 ≤ Qenv - Krad * Tmin ^ 4`, so does the total heat input with the battery heat
added. -/
lemma batteryLossHeat_lower_sign {ηc ηd Pc Pd Qenv Krad Tmin : ℝ} (hPc : 0 ≤ Pc) (hPd : 0 ≤ Pd)
    (hηc : ηc ∈ Set.Ioc 0 1) (hηd : ηd ∈ Set.Ioc 0 1) (h : 0 ≤ Qenv - Krad * Tmin ^ 4) :
    0 ≤ Qenv + batteryLossHeat ηc ηd Pc Pd - Krad * Tmin ^ 4 := by
  have hq := batteryLossHeat_nonneg hPc hPd hηc hηd
  have heq : Qenv + batteryLossHeat ηc ηd Pc Pd - Krad * Tmin ^ 4 =
      (Qenv - Krad * Tmin ^ 4) + batteryLossHeat ηc ηd Pc Pd := by ring
  rw [heq]
  exact add_nonneg h hq

/-- The battery heat as a heat input of the eclipse-mode gluing: if on every piece
`[τ j, τ (j + 1)]` of a strict partition the temperature is continuous and solves the radiator
equation with the heat input `Qenv j + batteryLossHeat ηc ηd (Pc j) (Pd j)` on the open piece,
then it is continuous on the whole horizon and satisfies the integral form of that equation on
every piece. -/
lemma batteryHeat_glued {C Krad ηc ηd : ℝ} (hC : 0 < C) {m : ℕ} {τ : ℕ → ℝ} (hτ : StrictMono τ)
    {Qenv Pc Pd : ℕ → ℝ} {T : ℝ → ℝ}
    (hcont : ∀ j : ℕ, j < m → ContinuousOn T (Set.Icc (τ j) (τ (j + 1))))
    (hode : ∀ j : ℕ, j < m → ∀ t : ℝ, t ∈ Set.Ioo (τ j) (τ (j + 1)) →
      HasDerivAt T (radiatorRate C Krad (Qenv j + batteryLossHeat ηc ηd (Pc j) (Pd j)) (T t)) t) :
    ContinuousOn T (Set.Icc (τ 0) (τ m)) ∧
      ∀ j : ℕ, j < m → ∀ t : ℝ, t ∈ Set.Icc (τ j) (τ (j + 1)) →
        T t - T (τ j) = ∫ s in τ j..t,
          radiatorRate C Krad (Qenv j + batteryLossHeat ηc ηd (Pc j) (Pd j)) (T s) := by
  constructor
  · exact glued_continuous hτ hcont hode
  · intro j hj t ht
    exact glued_integral_on_piece hC hcont hode hj ht

end ThermalPowerPorts
