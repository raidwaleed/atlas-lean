/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.SteadyCableTransfer
import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds

/-!
# Heat exchangers: the parallel-flow and counterflow solutions and their effectiveness

## i. Overview

Two streams exchange heat along a parallel-flow exchanger of length `L > 0`. The hot and cold
streams have constant heat-capacity rates `Ch, Cc > 0` (mass flow times specific heat, so a
stream's energy port changes by `C ΔT`), the exchanger has constant overall conductance `UA ≥ 0`,
and `K = UA / L` is the conductance per unit length. With both inlets at `x = 0` (inlet
temperatures `Thi`, `Tci`), no phase change and no axial conduction, the stream temperatures
satisfy
`Ch Th' = -K (Th - Tc)` and `Cc Tc' = K (Th - Tc)`,
with derivatives taken within `[0, L]` (one-sided at the ends), so a solution is constrained only
on the exchanger. The difference `Th - Tc` obeys the scalar linear equation `D' = -r D` with
`r = K (1 / Ch + 1 / Cc)`, so it is `(Thi - Tci) exp (-r x)` (the scalar exponential solution
`MetaMathlibExt.scalar_exp_solution`), and `Ch Th + Cc Tc` is constant. The solution is unique
on `[0, L]`. At the outlet `r L = UA (1 / Ch + 1 / Cc)`. The heat lost by the hot stream equals
the heat gained by the cold one, and it equals `UA` times the logarithmic mean temperature
difference of the end differences, where the mean takes its equal-difference branch when the end
differences coincide (`UA = 0` or equal inlets): there is no division by `log 1`. For a hot
inlet above the cold one the cold stream never rises above its hot partner, and with `UA > 0`
the outlets are strictly ordered `Tci < Tc(L) < Th(L) < Thi`.

In a counterflow exchanger of the same length, with `x` measured along the hot flow, the hot stream
enters at `x = 0` with temperature `Thi` and the cold stream enters at the opposite end `x = L`
with temperature `Tci` and flows toward `x = 0`. The temperatures satisfy
`Ch Th' = -K (Th - Tc)` and `Cc Tc' = -K (Th - Tc)`,
with derivatives taken within `[0, L]`; the cold equation carries the hot equation's sign because
`x` runs against the cold flow. The data sit at opposite ends, `Th(0) = Thi` and `Tc(L) = Tci`, so
this is a boundary-value problem. The difference `D = Th - Tc` obeys `D' = -s D` with
`s = K (1 / Ch - 1 / Cc)`, so `D(x) = D(0) exp (-s x)`; each temperature is its value at `x = 0`
minus a multiple of `∫₀ˣ exp (-s y) dy`, and the cold inlet condition fixes the boundary constant
`D(0) = (Thi - Tci) / (1 + K / Cc * ∫₀ᴸ exp (-s y) dy)`. The integral is written with its `s = 0`
branch `x`, so the formulas stay nonsingular when `Ch = Cc`. For `K ≥ 0` the solution exists and is
unique on `[0, L]`; uniqueness uses that `(Th - Tc) exp (s x)` has derivative zero. For
`Thi > Tci` the hot stream stays strictly above the cold one, `Tci ≤ Tc(x) ≤ Tc(0) < Thi` and
`Tci < Th(L) ≤ Th(x) ≤ Thi`. No order between the outlets `Th(L)` and `Tc(0)` is imposed: a
temperature cross `Tc(0) > Th(L)` is allowed. The heat lost by the hot stream between `0` and `x`
equals the heat gained by the cold stream over the same stretch,
`Ch (Thi - Th(x)) = Cc (Tc(0) - Tc(x))`; with the parallel-flow sign for the cold equation this
accounting fails whenever the hot temperature changes. With equal capacity rates `Ch = Cc = C` the
difference is the constant `(Thi - Tci) / (1 + UA / C)` and the duty is
`UA (Thi - Tci) / (1 + UA / C)`.

The effectiveness-NTU form follows from the two solutions. With `Cmin = min Ch Cc`,
`Cmax = max Ch Cc`, the capacity-rate ratio `Cr = Cmin / Cmax` and the number of transfer units
`NTU = UA / Cmin`, finite positive rates give `0 < Cr ≤ 1`, with `Cr = 1` exactly for equal rates;
`Cr = 0` would be a reservoir stream, not a finite exchanger. The heat lost by the hot stream, and
gained by the cold one, is `Q = ε Cmin (Thi - Tci)`, with
`ε_p = (1 - exp (-NTU (1 + Cr))) / (1 + Cr)` in parallel flow and
`ε_c = (1 - exp (-NTU (1 - Cr))) / (1 - Cr exp (-NTU (1 - Cr)))` in counterflow for `Cr < 1`; at
`Cr = 1` that formula is `0 / 0`, and `ε_c` takes its equal-capacity value `NTU / (1 + NTU)`
instead of Lean's junk value `0`. Both effectivenesses lie in `[0, 1]`, and `ε_p ≤ ε_c` at equal
`NTU` and `Cr`: after clearing the positive denominators, `ε_c - ε_p` has the sign of
`Cr sinh NTU - sinh (Cr NTU)` (of `NTU cosh NTU - sinh NTU` at `Cr = 1`), which is nonnegative
because `cosh` increases on `[0, ∞)`.

Model inputs: constant capacity rates and `UA`, no phase change or axial conduction; the
exchanger equations are hypotheses of the solution predicate, not derived. Each result assumes
only the hypotheses its proof uses.

## ii. Key results

- `HeatTransfer.HeatExchangers.isParallelFlowSolution_closedForm` and
  `HeatTransfer.HeatExchangers.IsParallelFlowSolution.eq_closedForm`: existence and uniqueness
  of the parallel-flow solution with both inlets at `x = 0`.
- `HeatTransfer.HeatExchangers.IsParallelFlowSolution.outlet`: the outlet temperatures in terms of
  `UA`.
- `HeatTransfer.HeatExchangers.IsParallelFlowSolution.heat_balance` and
  `HeatTransfer.HeatExchangers.IsParallelFlowSolution.heat_eq_UA_mul_logMean`: equal and opposite
  stream heats and `Q = UA ΔT_lm`.
- `HeatTransfer.HeatExchangers.IsParallelFlowSolution.bounds` and
  `HeatTransfer.HeatExchangers.IsParallelFlowSolution.outlet_order`: `Tci ≤ Tc(x)`,
  `Th(x) ≤ Thi`, and the strict outlet order for `UA > 0`.
- `HeatTransfer.HeatExchangers.isCounterflowSolution_closedForm` and
  `HeatTransfer.HeatExchangers.IsCounterflowSolution.eq_closedForm`: existence and uniqueness of
  the counterflow solution with the hot inlet at `x = 0` and the cold inlet at `x = L`.
- `HeatTransfer.HeatExchangers.counterflowHotTemp_sub_counterflowColdTemp` and
  `HeatTransfer.HeatExchangers.counterflowInletDiff_eq_of_ne`: the exponential difference and the
  boundary constant for unequal capacity rates.
- `HeatTransfer.HeatExchangers.IsCounterflowSolution.cold_lt_hot`,
  `HeatTransfer.HeatExchangers.IsCounterflowSolution.cold_bounds` and
  `HeatTransfer.HeatExchangers.IsCounterflowSolution.hot_bounds`: the hot stream stays above the
  cold one, and the two streamwise bounds, with no outlet order.
- `HeatTransfer.HeatExchangers.IsCounterflowSolution.heat_balance` and
  `HeatTransfer.HeatExchangers.parallelSign_violates_counterflow_balance`: counterflow energy
  accounting, and its failure under the parallel-flow sign.
- `HeatTransfer.HeatExchangers.IsCounterflowSolution.equalCapacity_sub_const` and
  `HeatTransfer.HeatExchangers.IsCounterflowSolution.equalCapacity_heat`: constant difference and
  `Q = UA (Thi - Tci) / (1 + UA / C)` for equal capacity rates.
- `HeatTransfer.HeatExchangers.capacityRatio`, `HeatTransfer.HeatExchangers.transferUnits` and
  `HeatTransfer.HeatExchangers.capacityRatio_domain`: `Cr`, `NTU`, `0 < Cr ≤ 1` and `NTU ≥ 0`.
- `HeatTransfer.HeatExchangers.parallelEffectiveness`,
  `HeatTransfer.HeatExchangers.counterflowEffectiveness`,
  `HeatTransfer.HeatExchangers.IsParallelFlowSolution.heat_eq_effectiveness` and
  `HeatTransfer.HeatExchangers.IsCounterflowSolution.heat_eq_effectiveness`: the effectiveness of
  each arrangement and `Q = ε Cmin (Thi - Tci)` from the solutions.
- `HeatTransfer.HeatExchangers.parallelEffectiveness_bounds`,
  `HeatTransfer.HeatExchangers.counterflowEffectiveness_bounds` and
  `HeatTransfer.HeatExchangers.parallelEffectiveness_le_counterflowEffectiveness`: `0 ≤ ε ≤ 1`
  and `ε_p ≤ ε_c`.
- `HeatTransfer.HeatExchangers.counterflowEffectiveness_one_substitution`: at `Cr = 1` the general
  counterflow formula is Lean's `0 / 0 = 0`, not the effectiveness.

## iii. Table of contents

- A. The parallel-flow solution
- B. Outlets, heat duty and the logarithmic mean
- C. The counterflow solution
- D. Counterflow bounds, heat balance and equal capacity rates
- E. Capacity-rate ratio, transfer units and effectiveness
- F. Effectiveness from the two solutions
- G. Bounds and the flow-arrangement comparison
- H. The equal-capacity boundary

## iv. References

- F. P. Incropera, D. P. DeWitt, T. L. Bergman and A. S. Lavine, *Fundamentals of Heat and Mass
  Transfer*, 6th ed., Wiley (2007), Section 11.3: the parallel-flow exchanger, its energy
  balances `q = Ch (Thi - Tho) = Cc (Tco - Tci)` and `q = UA ΔT_lm` with
  `ΔT_lm = (ΔT₁ - ΔT₂) / ln (ΔT₁ / ΔT₂)`, `ΔT₁ = Thi - Tci`, `ΔT₂ = Tho - Tco`; the counterflow
  exchanger, whose cold outlet may exceed the hot outlet, and its equal-capacity case with
  constant `ΔT`.
- F. P. Incropera, D. P. DeWitt, T. L. Bergman and A. S. Lavine, *Fundamentals of Heat and Mass
  Transfer*, 6th ed., Wiley (2007), Section 11.4: the effectiveness-NTU method, `Cmin`, `Cmax`,
  `Cr = Cmin / Cmax`, `NTU = UA / Cmin`, `q = ε Cmin (Th,i - Tc,i)` and the parallel-flow and
  counterflow effectiveness relations, including `ε = NTU / (1 + NTU)` for counterflow at
  `Cr = 1`.
- W. M. Kays and A. L. London, *Compact Heat Exchangers*, 3rd ed., McGraw-Hill (1984), chapter 2:
  counterflow effectiveness exceeds parallel-flow effectiveness at equal `NTU` and `Cr`.
-/

@[expose] public section

namespace HeatTransfer.HeatExchangers

/-! ## A. The parallel-flow solution -/

/-- Decay rate `r = K (1 / Ch + 1 / Cc)` of the stream temperature difference in parallel flow,
for the conductance per unit length `K` and the capacity rates `Ch`, `Cc`. -/
noncomputable def parallelDecayRate (Ch Cc K : ℝ) : ℝ := K * (1 / Ch + 1 / Cc)

/-- Hot-stream temperature of the parallel-flow solution with inlets `Thi`, `Tci` at `x = 0`:
`Th(x) = Thi - Cc / (Ch + Cc) * (Thi - Tci) * (1 - exp (-r x))`. Intended for `Ch, Cc > 0`. -/
noncomputable def parallelHotTemp (Ch Cc K Thi Tci x : ℝ) : ℝ :=
  Thi - Cc / (Ch + Cc) * (Thi - Tci) * (1 - Real.exp (-(parallelDecayRate Ch Cc K * x)))

/-- Cold-stream temperature of the parallel-flow solution with inlets `Thi`, `Tci` at `x = 0`:
`Tc(x) = Tci + Ch / (Ch + Cc) * (Thi - Tci) * (1 - exp (-r x))`. Intended for `Ch, Cc > 0`. -/
noncomputable def parallelColdTemp (Ch Cc K Thi Tci x : ℝ) : ℝ :=
  Tci + Ch / (Ch + Cc) * (Thi - Tci) * (1 - Real.exp (-(parallelDecayRate Ch Cc K * x)))

/-- `(Th, Tc)` solves the parallel-flow exchanger equations on `[0, L]` with both inlets at
`x = 0`: `Th 0 = Thi`, `Tc 0 = Tci`, and at every `x ∈ [0, L]` the stream enthalpy flows
`Ch * Th` and `Cc * Tc` have the derivatives `-K * (Th x - Tc x)` and `K * (Th x - Tc x)` within
`[0, L]` (one-sided at the ends), that is `Ch * Th' = -K * (Th - Tc)` and
`Cc * Tc' = K * (Th - Tc)`. For `0 ≤ L` the predicate depends only on the values of `Th` and `Tc`
on `[0, L]`. -/
def IsParallelFlowSolution (Ch Cc K L Thi Tci : ℝ) (Th Tc : ℝ → ℝ) : Prop :=
  Th 0 = Thi ∧ Tc 0 = Tci ∧ ∀ x ∈ Set.Icc 0 L,
    HasDerivWithinAt (fun y => Ch * Th y) (-K * (Th x - Tc x)) (Set.Icc 0 L) x ∧
      HasDerivWithinAt (fun y => Cc * Tc y) (K * (Th x - Tc x)) (Set.Icc 0 L) x

/-- The stream temperature difference of the closed form is the scalar exponential
`(Thi - Tci) * exp (-r x)`. -/
lemma parallelHotTemp_sub_parallelColdTemp {Ch Cc : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc)
    (K Thi Tci x : ℝ) :
    parallelHotTemp Ch Cc K Thi Tci x - parallelColdTemp Ch Cc K Thi Tci x =
      (Thi - Tci) * Real.exp (-(parallelDecayRate Ch Cc K * x)) := by
  have hCC : Ch + Cc ≠ 0 := ne_of_gt (add_pos hCh hCc)
  unfold parallelHotTemp
  unfold parallelColdTemp
  field_simp
  ring

/-- **Existence.** The closed form solves the parallel-flow equations on `[0, L]` with both
inlets at `x = 0`, for every conductance per unit length `K` and length `L`. -/
lemma isParallelFlowSolution_closedForm {Ch Cc : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc)
    (K L Thi Tci : ℝ) :
    IsParallelFlowSolution Ch Cc K L Thi Tci (parallelHotTemp Ch Cc K Thi Tci)
      (parallelColdTemp Ch Cc K Thi Tci) := by
  have hE : ∀ t, HasDerivAt (fun t => Real.exp (-(parallelDecayRate Ch Cc K * t)))
      (-(parallelDecayRate Ch Cc K) * Real.exp (-(parallelDecayRate Ch Cc K * t))) t :=
    (MetaMathlibExt.scalar_exp_solution
      (x := fun t => Real.exp (-(parallelDecayRate Ch Cc K * t)))
      (a := -(parallelDecayRate Ch Cc K)) (x₀ := 1)
      (fun t => by rw [neg_mul, one_mul])).2
  refine ⟨by simp [parallelHotTemp], by simp [parallelColdTemp], fun x _ => ?_⟩
  have hd := (hE x).const_sub 1
  rw [parallelHotTemp_sub_parallelColdTemp hCh hCc]
  constructor
  · refine (((hd.const_mul _).const_sub Thi).const_mul Ch).hasDerivWithinAt.congr_deriv ?_
    rw [parallelDecayRate]
    field_simp
    ring
  · refine (((hd.const_mul _).const_add Tci).const_mul Cc).hasDerivWithinAt.congr_deriv ?_
    rw [parallelDecayRate]
    field_simp
    ring

/-- Dividing out a constant factor: if `C ≠ 0` and `fun y => C * F y` has derivative `d` within
`s` at `x`, then `F` has derivative `C⁻¹ * d` within `s` at `x`. -/
private lemma hasDerivWithinAt_of_const_mul {C : ℝ} (hC : C ≠ 0) {F : ℝ → ℝ} {d : ℝ}
    {s : Set ℝ} {x : ℝ} (h : HasDerivWithinAt (fun y => C * F y) d s x) :
    HasDerivWithinAt F (C⁻¹ * d) s x := by
  have h1 := h.const_mul C⁻¹
  have hfun : (fun y => C⁻¹ * (C * F y)) = F := by
    funext y
    rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  rwa [hfun] at h1

/-- **Linear scalar decay on `[0, L]`.** If at every `t ∈ [0, L]` the function `D` has derivative
`-r * D t` within `[0, L]` (one-sided at the ends), then `D t = D 0 * exp (-(r * t))` on
`[0, L]`. -/
private lemma eq_exp_of_hasDerivWithinAt_linear {D : ℝ → ℝ} {r L : ℝ}
    (hD : ∀ t ∈ Set.Icc 0 L, HasDerivWithinAt D (-r * D t) (Set.Icc 0 L) t) :
    ∀ t ∈ Set.Icc 0 L, D t = D 0 * Real.exp (-(r * t)) := by
  intro t ht
  have h := MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
    (fun s hs => ((hD s hs).mul (hasDerivAt_const_mul r).exp.hasDerivWithinAt).congr_deriv
      (by ring)) t ht
  simp only [Pi.mul_apply, mul_zero, Real.exp_zero, mul_one] at h
  rw [← h, Real.exp_neg, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]

/-- **Uniqueness.** Every solution of the parallel-flow equations on `[0, L]` with inlets
`Thi`, `Tci` at `x = 0` is the closed form on `[0, L]`. -/
lemma IsParallelFlowSolution.eq_closedForm {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (h : IsParallelFlowSolution Ch Cc K L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L,
      Th x = parallelHotTemp Ch Cc K Thi Tci x ∧ Tc x = parallelColdTemp Ch Cc K Thi Tci x := by
  obtain ⟨rfl, rfl, hsol⟩ := h
  intro x hx
  have hD := eq_exp_of_hasDerivWithinAt_linear (D := fun x => Th x - Tc x)
    (r := parallelDecayRate Ch Cc K) (fun x hx =>
      ((hasDerivWithinAt_of_const_mul hCh.ne' (hsol x hx).1).sub
        (hasDerivWithinAt_of_const_mul hCc.ne' (hsol x hx).2)).congr_deriv (by
          rw [parallelDecayRate]
          ring)) x hx
  have hS : Ch * Th x + Cc * Tc x = Ch * Th 0 + Cc * Tc 0 :=
    MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
      (fun x hx => ((hsol x hx).1.add (hsol x hx).2).congr_deriv (by ring)) x hx
  rw [parallelHotTemp, parallelColdTemp]
  constructor <;> field_simp
  · linear_combination hS + Cc * hD
  · linear_combination hS - Ch * hD

/-! ## B. Outlets, heat duty and the logarithmic mean -/

/-- Logarithmic mean of the end temperature differences `Δ₁`, `Δ₂`:
`(Δ₁ - Δ₂) / log (Δ₁ / Δ₂)` when `Δ₁ ≠ Δ₂`, and the equal-difference branch `Δ₁` when
`Δ₁ = Δ₂`, its limit, so that no value divides by `log 1 = 0`. Intended for `Δ₁`, `Δ₂` of one
strict sign. -/
noncomputable def logMeanTempDiff (Δ₁ Δ₂ : ℝ) : ℝ :=
  if Δ₁ = Δ₂ then Δ₁ else (Δ₁ - Δ₂) / Real.log (Δ₁ / Δ₂)

/-- **Outlet temperatures.** For `K = UA / L` with `L > 0`, every solution has the outlet values
`Th(L) = Thi - Cc / (Ch + Cc) * (Thi - Tci) * (1 - exp (-UA (1 / Ch + 1 / Cc)))` and
`Tc(L) = Tci + Ch / (Ch + Cc) * (Thi - Tci) * (1 - exp (-UA (1 / Ch + 1 / Cc)))`. -/
lemma IsParallelFlowSolution.outlet {Ch Cc UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ} (hCh : 0 < Ch)
    (hCc : 0 < Cc) (hL : 0 < L) (h : IsParallelFlowSolution Ch Cc (UA / L) L Thi Tci Th Tc) :
    Th L = Thi - Cc / (Ch + Cc) * (Thi - Tci) * (1 - Real.exp (-(UA * (1 / Ch + 1 / Cc)))) ∧
      Tc L = Tci + Ch / (Ch + Cc) * (Thi - Tci) * (1 - Real.exp (-(UA * (1 / Ch + 1 / Cc)))) := by
  obtain ⟨hTh, hTc⟩ := h.eq_closedForm hCh hCc L ⟨hL.le, le_rfl⟩
  have hr : parallelDecayRate Ch Cc (UA / L) * L = UA * (1 / Ch + 1 / Cc) := by
    rw [parallelDecayRate, mul_right_comm, div_mul_cancel₀ _ hL.ne']
  rw [hTh, hTc, parallelHotTemp, parallelColdTemp, hr]
  exact ⟨rfl, rfl⟩

/-- **Equal and opposite heat.** Along a solution the heat lost by the hot stream up to `x`
equals the heat gained by the cold stream: `Ch * (Thi - Th x) = Cc * (Tc x - Tci)`. -/
lemma IsParallelFlowSolution.heat_balance {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (h : IsParallelFlowSolution Ch Cc K L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L, Ch * (Thi - Th x) = Cc * (Tc x - Tci) := by
  have hCC : Ch + Cc ≠ 0 := ne_of_gt (add_pos hCh hCc)
  intro x hx
  obtain ⟨hTh, hTc⟩ := h.eq_closedForm hCh hCc x hx
  rw [hTh, hTc]
  unfold parallelHotTemp
  unfold parallelColdTemp
  field_simp
  ring

private lemma IsParallelFlowSolution.outlet_sub {Ch Cc UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hL : 0 < L)
    (h : IsParallelFlowSolution Ch Cc (UA / L) L Thi Tci Th Tc) :
    Th L - Tc L = (Thi - Tci) * Real.exp (-(UA * (1 / Ch + 1 / Cc))) := by
  obtain ⟨hTh, hTc⟩ := h.eq_closedForm hCh hCc L (Set.right_mem_Icc.2 hL.le)
  rw [hTh, hTc, parallelHotTemp_sub_parallelColdTemp hCh hCc, parallelDecayRate,
    mul_right_comm (UA / L), div_mul_cancel₀ _ hL.ne']

/-- **Logarithmic-mean relation.** For `K = UA / L` with `L > 0`, the heat duty is `UA` times the
logarithmic mean of the end differences `Thi - Tci` and `Th(L) - Tc(L)`, including the
equal-difference branch (`UA = 0` or equal inlets). -/
lemma IsParallelFlowSolution.heat_eq_UA_mul_logMean {Ch Cc UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hL : 0 < L)
    (h : IsParallelFlowSolution Ch Cc (UA / L) L Thi Tci Th Tc) :
    Ch * (Thi - Th L) = UA * logMeanTempDiff (Thi - Tci) (Th L - Tc L) := by
  have hsum : (1 / Ch + 1 / Cc) ≠ 0 := by positivity
  have hΔ := h.outlet_sub hCh hCc hL
  have hQ : (Thi - Tci) - (Th L - Tc L) = Ch * (Thi - Th L) * (1 / Ch + 1 / Cc) := by
    field_simp
    linear_combination -h.heat_balance hCh hCc L (Set.right_mem_Icc.2 hL.le)
  unfold logMeanTempDiff
  split_ifs with heq
  · rw [heq, sub_self, zero_eq_mul, or_iff_left hsum] at hQ
    rw [hQ]
    rcases mul_right_eq_self₀.1 (heq.trans hΔ).symm with h1 | h1
    · rw [Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero, or_iff_left hsum] at h1
      rw [h1, zero_mul]
    · rw [h1, mul_zero]
  · have hΔ1 : Thi - Tci ≠ 0 := fun h => heq (by rw [hΔ, h, zero_mul])
    have hUA : UA ≠ 0 := fun h => heq (by simp [hΔ, h])
    have hlog : Real.log ((Thi - Tci) / (Th L - Tc L)) = UA * (1 / Ch + 1 / Cc) := by
      rw [hΔ, div_mul_cancel_left₀ hΔ1, Real.log_inv, Real.log_exp, neg_neg]
    rw [hlog, hQ]
    field_simp

/-- **Temperature bounds.** With `K ≥ 0` and the hot inlet no colder than the cold one, every
solution satisfies `Tci ≤ Tc x` and `Th x ≤ Thi` on `[0, L]`. -/
lemma IsParallelFlowSolution.bounds {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ} (hCh : 0 < Ch)
    (hCc : 0 < Cc) (hK : 0 ≤ K) (hin : Tci ≤ Thi)
    (h : IsParallelFlowSolution Ch Cc K L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L, Tci ≤ Tc x ∧ Th x ≤ Thi := by
  intro x hx
  obtain ⟨hTh, hTc⟩ := h.eq_closedForm hCh hCc x hx
  have hr : 0 ≤ parallelDecayRate Ch Cc K * x :=
    mul_nonneg (mul_nonneg hK (by positivity)) hx.1
  have hterm := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hr))
  have hDT := sub_nonneg.2 hin
  rw [hTh, hTc]
  exact ⟨le_add_of_nonneg_right (by positivity), sub_le_self _ (by positivity)⟩

/-- **Parallel-flow outlet order.** For `K = UA / L` with `L > 0`, `UA > 0` and `Thi > Tci`, the
outlets satisfy `Tci < Tc(L) < Th(L) < Thi`: the cold outlet stays strictly below the hot
outlet. -/
lemma IsParallelFlowSolution.outlet_order {Ch Cc UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hL : 0 < L) (hUA : 0 < UA) (hin : Tci < Thi)
    (h : IsParallelFlowSolution Ch Cc (UA / L) L Thi Tci Th Tc) :
    Tci < Tc L ∧ Tc L < Th L ∧ Th L < Thi := by
  have hΔ1 := sub_pos.2 hin
  have h1E := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2
    (by positivity : 0 < UA * (1 / Ch + 1 / Cc))))
  obtain ⟨hTh, hTc⟩ := h.outlet hCh hCc hL
  refine ⟨?_, ?_, ?_⟩
  · rw [hTc]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [← sub_pos, h.outlet_sub hCh hCc hL]
    exact mul_pos hΔ1 (Real.exp_pos _)
  · rw [hTh]
    exact sub_lt_self _ (by positivity)

/-! ## C. The counterflow solution -/

/-- Decay rate `s = K (1 / Ch - 1 / Cc)` of the stream temperature difference in counterflow,
for the conductance per unit length `K` and the capacity rates `Ch`, `Cc`. It vanishes for equal
capacity rates and is negative when `Ch > Cc` and `K > 0`. -/
noncomputable def counterflowRate (Ch Cc K : ℝ) : ℝ := K * (1 / Ch - 1 / Cc)

/-- The integral `∫₀ˣ exp (-s y) dy` in closed form: `(1 - exp (-s x)) / s` for `s ≠ 0` and its
limit `x` for `s = 0`, so that no value divides by zero. -/
noncomputable def expDecayIntegral (s x : ℝ) : ℝ :=
  if s = 0 then x else (1 - Real.exp (-(s * x))) / s

/-- Boundary constant of the counterflow solution: the temperature difference
`Th(0) - Tc(0) = (Thi - Tci) / (1 + K / Cc * ∫₀ᴸ exp (-s y) dy)` at the hot inlet, fixed by the
cold inlet condition `Tc(L) = Tci`, with `s = counterflowRate Ch Cc K`. The denominator is at
least `1` for `K, L ≥ 0` and `Cc > 0`. -/
noncomputable def counterflowInletDiff (Ch Cc K L Thi Tci : ℝ) : ℝ :=
  (Thi - Tci) / (1 + K / Cc * expDecayIntegral (counterflowRate Ch Cc K) L)

/-- Hot-stream temperature of the counterflow solution with the hot inlet `Thi` at `x = 0` and the
cold inlet `Tci` at `x = L`: `Th(x) = Thi - K / Ch * D₀ * ∫₀ˣ exp (-s y) dy`, where
`D₀ = counterflowInletDiff Ch Cc K L Thi Tci`. Intended for `Ch, Cc > 0`. -/
noncomputable def counterflowHotTemp (Ch Cc K L Thi Tci x : ℝ) : ℝ :=
  Thi - K / Ch * counterflowInletDiff Ch Cc K L Thi Tci *
    expDecayIntegral (counterflowRate Ch Cc K) x

/-- Cold-stream temperature of the counterflow solution:
`Tc(x) = Thi - D₀ - K / Cc * D₀ * ∫₀ˣ exp (-s y) dy`, so `Tc(0) = Thi - D₀` is the cold outlet.
Intended for `Ch, Cc > 0`. -/
noncomputable def counterflowColdTemp (Ch Cc K L Thi Tci x : ℝ) : ℝ :=
  Thi - counterflowInletDiff Ch Cc K L Thi Tci -
    K / Cc * counterflowInletDiff Ch Cc K L Thi Tci * expDecayIntegral (counterflowRate Ch Cc K) x

/-- `(Th, Tc)` solves the counterflow exchanger equations on `[0, L]`, with `x` along the hot flow:
the hot inlet value `Th 0 = Thi` at `x = 0`, the cold inlet value `Tc L = Tci` at `x = L`, and at
every `x ∈ [0, L]` the stream enthalpy flows `Ch * Th` and `Cc * Tc` both have the derivative
`-K * (Th x - Tc x)` within `[0, L]` (one-sided at the ends), that is `Ch * Th' = -K * (Th - Tc)`
and `Cc * Tc' = -K * (Th - Tc)`. The cold equation has the hot equation's sign because `x` runs
against the cold flow. For `0 ≤ L` the predicate depends only on the values of `Th` and `Tc` on
`[0, L]`. -/
def IsCounterflowSolution (Ch Cc K L Thi Tci : ℝ) (Th Tc : ℝ → ℝ) : Prop :=
  Th 0 = Thi ∧ Tc L = Tci ∧ ∀ x ∈ Set.Icc 0 L,
    HasDerivWithinAt (fun y => Ch * Th y) (-K * (Th x - Tc x)) (Set.Icc 0 L) x ∧
      HasDerivWithinAt (fun y => Cc * Tc y) (-K * (Th x - Tc x)) (Set.Icc 0 L) x

private lemma expDecayIntegral_zero (s : ℝ) : expDecayIntegral s 0 = 0 := by
  unfold expDecayIntegral
  by_cases hs : s = 0 <;> simp [hs]

private lemma mul_expDecayIntegral (s x : ℝ) :
    s * expDecayIntegral s x = 1 - Real.exp (-(s * x)) := by
  unfold expDecayIntegral
  split_ifs with hs
  · simp [hs]
  · exact mul_div_cancel₀ _ hs

private lemma expDecayIntegral_nonneg {s L : ℝ} (hL : 0 ≤ L) :
    0 ≤ expDecayIntegral s L := by
  unfold expDecayIntegral
  by_cases hs : s = 0
  · simp [hs, hL]
  · simp only [ite_eq_right hs]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · apply div_nonneg_of_nonpos _ hneg.le
      have h : 0 ≤ -(s * L) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le hL)
      have hE := Real.one_le_exp h
      linarith
    · apply div_nonneg _ hpos.le
      have h : -(s * L) ≤ 0 := neg_nonpos.mpr (mul_nonneg hpos.le hL)
      have hE := Real.exp_le_one_iff.mpr h
      linarith

private lemma counterflowDenom_pos {Ch Cc K L : ℝ} (hCc : 0 < Cc) (hK : 0 ≤ K)
    (hL : 0 ≤ L) :
    0 < 1 + K / Cc * expDecayIntegral (counterflowRate Ch Cc K) L := by
  have h : 0 ≤ K / Cc * expDecayIntegral (counterflowRate Ch Cc K) L :=
    mul_nonneg (div_nonneg hK hCc.le) (expDecayIntegral_nonneg hL)
  linarith

private lemma hasDerivAt_expDecayIntegral (s x : ℝ) :
    HasDerivAt (fun y => expDecayIntegral s y) (Real.exp (-(s * x))) x := by
  unfold expDecayIntegral
  split_ifs with hs
  · simpa [hs] using hasDerivAt_id' x
  · refine (((hasDerivAt_const_mul s).fun_neg.exp.const_sub 1).div_const s).congr_deriv ?_
    field_simp

private lemma mul_expDecayIntegral_counterflowRate {Ch Cc : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc)
    (K x : ℝ) :
    K * (Cc - Ch) * expDecayIntegral (counterflowRate Ch Cc K) x =
      Ch * Cc * (1 - Real.exp (-(counterflowRate Ch Cc K * x))) := by
  rw [← mul_expDecayIntegral, counterflowRate]
  field_simp

private lemma counterflowBranchDenom_eq {Ch Cc : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc) (K L : ℝ) :
    Cc - Ch * Real.exp (-(counterflowRate Ch Cc K * L)) =
      (Cc - Ch) * (1 + K / Cc * expDecayIntegral (counterflowRate Ch Cc K) L) := by
  field_simp
  linear_combination -mul_expDecayIntegral_counterflowRate hCh hCc K L

private lemma counterflowBranchDenom_ne_zero {Ch Cc K L : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hne : Ch ≠ Cc) :
    Cc - Ch * Real.exp (-(counterflowRate Ch Cc K * L)) ≠ 0 := by
  rw [counterflowBranchDenom_eq hCh hCc]
  exact mul_ne_zero (sub_ne_zero.2 hne.symm) (counterflowDenom_pos hCc hK hL).ne'

private lemma counterflowInletDiff_eq_of_equalCap {C UA L Thi Tci : ℝ} (hC : 0 < C)
    (hL : 0 < L) :
    counterflowInletDiff C C (UA / L) L Thi Tci = (Thi - Tci) / (1 + UA / C) := by
  have hs0 : counterflowRate C C (UA / L) = 0 := by simp [counterflowRate]
  have hφ : expDecayIntegral (counterflowRate C C (UA / L)) L = L := by
    simp [expDecayIntegral, hs0]
  unfold counterflowInletDiff
  rw [hφ]
  congr 1
  field_simp [hC.ne', hL.ne']

/-- The stream temperature difference of the closed form is the scalar exponential
`D₀ * exp (-s x)`. -/
lemma counterflowHotTemp_sub_counterflowColdTemp (Ch Cc K L Thi Tci x : ℝ) :
    counterflowHotTemp Ch Cc K L Thi Tci x - counterflowColdTemp Ch Cc K L Thi Tci x =
      counterflowInletDiff Ch Cc K L Thi Tci * Real.exp (-(counterflowRate Ch Cc K * x)) := by
  have hφ := mul_expDecayIntegral (counterflowRate Ch Cc K) x
  rw [counterflowHotTemp, counterflowColdTemp]
  rw [counterflowRate] at hφ ⊢
  linear_combination -counterflowInletDiff Ch Cc K L Thi Tci * hφ

/-- **Boundary constant for unequal capacity rates.** For `Ch ≠ Cc`, `K, L ≥ 0`, the inlet-end
difference is `(Cc - Ch) (Thi - Tci) / (Cc - Ch exp (-s L))`, the textbook form, whose
denominator does not vanish. -/
lemma counterflowInletDiff_eq_of_ne {Ch Cc K L : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hne : Ch ≠ Cc) (Thi Tci : ℝ) :
    counterflowInletDiff Ch Cc K L Thi Tci =
      (Cc - Ch) * (Thi - Tci) / (Cc - Ch * Real.exp (-(counterflowRate Ch Cc K * L))) := by
  rw [eq_div_iff (counterflowBranchDenom_ne_zero hCh hCc hK hL hne),
    counterflowBranchDenom_eq hCh hCc, mul_left_comm, counterflowInletDiff,
    div_mul_cancel₀ _ (counterflowDenom_pos hCc hK hL).ne']

/-- **Existence.** For `K ≥ 0` and `L ≥ 0` the closed form solves the counterflow equations on
`[0, L]` with the hot inlet at `x = 0` and the cold inlet at `x = L`. -/
lemma isCounterflowSolution_closedForm {Ch Cc K L : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (Thi Tci : ℝ) :
    IsCounterflowSolution Ch Cc K L Thi Tci (counterflowHotTemp Ch Cc K L Thi Tci)
      (counterflowColdTemp Ch Cc K L Thi Tci) := by
  refine ⟨by simp [counterflowHotTemp, expDecayIntegral_zero], ?_, fun x _ => ?_⟩
  · have hcancel : counterflowInletDiff Ch Cc K L Thi Tci *
        (1 + K / Cc * expDecayIntegral (counterflowRate Ch Cc K) L) = Thi - Tci :=
      div_mul_cancel₀ _ (counterflowDenom_pos hCc hK hL).ne'
    rw [counterflowColdTemp]
    linear_combination -hcancel
  · have hE := hasDerivAt_expDecayIntegral (counterflowRate Ch Cc K) x
    rw [counterflowHotTemp_sub_counterflowColdTemp]
    constructor
    · refine (((hE.const_mul _).const_sub _).const_mul Ch).hasDerivWithinAt.congr_deriv ?_
      field_simp
    · refine (((hE.const_mul _).const_sub _).const_mul Cc).hasDerivWithinAt.congr_deriv ?_
      field_simp

/-- **Uniqueness.** For `K ≥ 0`, every solution of the counterflow equations on `[0, L]` with the
hot inlet `Thi` at `x = 0` and the cold inlet `Tci` at `x = L` is the closed form on `[0, L]`. -/
lemma IsCounterflowSolution.eq_closedForm {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hK : 0 ≤ K)
    (h : IsCounterflowSolution Ch Cc K L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L,
      Th x = counterflowHotTemp Ch Cc K L Thi Tci x ∧
        Tc x = counterflowColdTemp Ch Cc K L Thi Tci x := by
  obtain ⟨rfl, rfl, hsol⟩ := h
  intro x hx
  have hL : L ∈ Set.Icc 0 L := ⟨hx.1.trans hx.2, le_rfl⟩
  have hD := eq_exp_of_hasDerivWithinAt_linear (D := fun y => Th y - Tc y)
    (r := counterflowRate Ch Cc K) fun t ht =>
      ((hasDerivWithinAt_of_const_mul hCh.ne' (hsol t ht).1).sub
        (hasDerivWithinAt_of_const_mul hCc.ne' (hsol t ht).2)).congr_deriv (by
          rw [counterflowRate]
          ring)
  -- Integrate either stream equation without dividing by the decay rate.
  have hIntegral {C : ℝ} {F : ℝ → ℝ} (hF : ∀ t ∈ Set.Icc 0 L,
      HasDerivWithinAt (fun y => C * F y) (-K * (Th t - Tc t)) (Set.Icc 0 L) t) :
      ∀ t ∈ Set.Icc 0 L, C * F t +
        K * (Th 0 - Tc 0) * expDecayIntegral (counterflowRate Ch Cc K) t = C * F 0 := by
    intro t ht
    have hzero : ∀ y ∈ Set.Icc 0 L, HasDerivWithinAt
        (fun z => C * F z + K * (Th 0 - Tc 0) * expDecayIntegral (counterflowRate Ch Cc K) z)
        0 (Set.Icc 0 L) y := by
      intro y hy
      have hφ := hasDerivAt_expDecayIntegral (counterflowRate Ch Cc K) y
      refine ((hF y hy).add (hφ.const_mul _).hasDerivWithinAt).congr_deriv ?_
      linear_combination -K * hD y hy
    simpa [expDecayIntegral_zero] using
      MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero hzero t ht
  have hTh := hIntegral fun t ht => (hsol t ht).1
  have hTc := hIntegral fun t ht => (hsol t ht).2
  have hD0 : counterflowInletDiff Ch Cc K L (Th 0) (Tc L) = Th 0 - Tc 0 := by
    rw [counterflowInletDiff, div_eq_iff (counterflowDenom_pos hCc hK hL.1).ne']
    field_simp
    linear_combination -hTc L hL
  rw [counterflowHotTemp, counterflowColdTemp, hD0]
  constructor <;> field_simp
  · linear_combination hTh x hx
  · linear_combination hTc x hx

/-! ## D. Counterflow bounds, heat balance and equal capacity rates -/

/-- **The hot stream stays above the cold one.** For `K ≥ 0` and `Thi > Tci`, every solution has
`Tc x < Th x` on `[0, L]`. -/
lemma IsCounterflowSolution.cold_lt_hot {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ} (hCh : 0 < Ch)
    (hCc : 0 < Cc) (hK : 0 ≤ K) (hin : Tci < Thi)
    (h : IsCounterflowSolution Ch Cc K L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L, Tc x < Th x := by
  intro x hx
  have hL : 0 ≤ L := le_trans hx.1 hx.2
  obtain ⟨hTh, hTc⟩ := IsCounterflowSolution.eq_closedForm hCh hCc hK h x hx
  have hsub := counterflowHotTemp_sub_counterflowColdTemp Ch Cc K L Thi Tci x
  have hD0 : 0 < counterflowInletDiff Ch Cc K L Thi Tci := by
    unfold counterflowInletDiff
    exact div_pos (sub_pos.mpr hin) (counterflowDenom_pos hCc hK hL)
  have hpos : 0 < Th x - Tc x := by
    rw [hTh, hTc, hsub]
    exact mul_pos hD0 (Real.exp_pos _)
  exact sub_pos.mp hpos

private lemma antitoneOn_of_flow {C K L : ℝ} {F D : ℝ → ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hD : ∀ x ∈ Set.Icc 0 L, 0 ≤ D x)
    (hF : ∀ x ∈ Set.Icc 0 L, HasDerivWithinAt (fun y => C * F y) (-K * D x) (Set.Icc 0 L) x) :
    AntitoneOn F (Set.Icc 0 L) := by
  have h' := fun x hx => hasDerivWithinAt_of_const_mul hC.ne' (hF x hx)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L)
    (fun x hx => (h' x hx).continuousWithinAt)
    (fun x hx => (h' x (interior_subset hx)).mono interior_subset) fun x hx => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hC).le
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hK) (hD x (interior_subset hx)))

/-- **Cold-stream bounds.** For `K ≥ 0`, `L ≥ 0` and `Thi > Tci`, the cold outlet
`Tc_out = Tc 0` lies below the hot inlet, and `Tci ≤ Tc x ≤ Tc_out` on `[0, L]`. -/
lemma IsCounterflowSolution.cold_bounds {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hK : 0 ≤ K) (hL : 0 ≤ L) (hin : Tci < Thi)
    (h : IsCounterflowSolution Ch Cc K L Thi Tci Th Tc) :
    Tc 0 < Thi ∧ ∀ x ∈ Set.Icc 0 L, Tci ≤ Tc x ∧ Tc x ≤ Tc 0 := by
  have hlt := h.cold_lt_hot hCh hCc hK hin
  have hanti := antitoneOn_of_flow hCc hK (fun x hx => sub_nonneg.2 (hlt x hx).le)
    fun x hx => (h.2.2 x hx).2
  have h0 := Set.left_mem_Icc.2 hL
  exact ⟨h.1 ▸ hlt 0 h0, fun x hx =>
    ⟨h.2.1 ▸ hanti hx (Set.right_mem_Icc.2 hL) hx.2, hanti h0 hx hx.1⟩⟩

/-- **Hot-stream bounds.** For `K ≥ 0`, `L ≥ 0` and `Thi > Tci`, the hot outlet `Th_out = Th L`
lies above the cold inlet, and `Th_out ≤ Th x ≤ Thi` on `[0, L]`. No order between `Th_out` and
`Tc_out` is asserted. -/
lemma IsCounterflowSolution.hot_bounds {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hK : 0 ≤ K) (hL : 0 ≤ L) (hin : Tci < Thi)
    (h : IsCounterflowSolution Ch Cc K L Thi Tci Th Tc) :
    Tci < Th L ∧ ∀ x ∈ Set.Icc 0 L, Th L ≤ Th x ∧ Th x ≤ Thi := by
  have hlt := h.cold_lt_hot hCh hCc hK hin
  have hanti := antitoneOn_of_flow hCh hK (fun x hx => sub_nonneg.2 (hlt x hx).le)
    fun x hx => (h.2.2 x hx).1
  have hL' := Set.right_mem_Icc.2 hL
  exact ⟨h.2.1 ▸ hlt L hL', fun x hx =>
    ⟨hanti hx hL' hx.2, h.1 ▸ hanti (Set.left_mem_Icc.2 hL) hx hx.1⟩⟩

/-- **Counterflow heat balance.** Along a solution the heat lost by the hot stream between `0` and
`x` equals the heat gained by the cold stream over the same stretch:
`Ch * (Thi - Th x) = Cc * (Tc 0 - Tc x)`. At `x = L` this is the port balance
`Ch (Thi - Th_out) = Cc (Tc_out - Tci)`. -/
lemma IsCounterflowSolution.heat_balance {Ch Cc K L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (h : IsCounterflowSolution Ch Cc K L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L, Ch * (Thi - Th x) = Cc * (Tc 0 - Tc x) := by
  intro x hx
  have hconst : Ch * Th x - Cc * Tc x = Ch * Th 0 - Cc * Tc 0 :=
    MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
      (fun x hx => ((h.2.2 x hx).1.sub (h.2.2 x hx).2).congr_deriv (sub_self _)) x hx
  rw [h.1] at hconst
  linear_combination -hconst

/-- **The parallel-flow sign breaks counterflow accounting.** If the cold equation is given the
parallel-flow sign `Cc * Tc' = K * (Th - Tc)` while the cold stream still enters at `x = L`, then
`Ch * Th + Cc * Tc` is conserved, and whenever the hot temperature changes between the ends the
port balance `Ch (Th 0 - Th L) = Cc (Tc 0 - Tc L)` of counterflow fails. -/
lemma parallelSign_violates_counterflow_balance {Ch Cc K L : ℝ} {Th Tc : ℝ → ℝ} (hCh : 0 < Ch)
    (hL : 0 ≤ L)
    (hpar : ∀ x ∈ Set.Icc 0 L,
      HasDerivWithinAt (fun y => Ch * Th y) (-K * (Th x - Tc x)) (Set.Icc 0 L) x ∧
        HasDerivWithinAt (fun y => Cc * Tc y) (K * (Th x - Tc x)) (Set.Icc 0 L) x)
    (hQ : Th L ≠ Th 0) :
    Ch * (Th 0 - Th L) ≠ Cc * (Tc 0 - Tc L) := by
  have hconst : Ch * Th L + Cc * Tc L = Ch * Th 0 + Cc * Tc 0 :=
    MathlibExt.Biology.Biophysics.MembraneCable.eq_of_hasDerivWithinAt_zero
      (fun x hx => ((hpar x hx).1.add (hpar x hx).2).congr_deriv (by ring)) L
      (Set.right_mem_Icc.2 hL)
  exact fun heq => hQ (mul_left_cancel₀ hCh.ne' (by linarith))

/-- **Equal capacity rates: constant difference.** For `Ch = Cc = C > 0`, `K = UA / L` with
`L > 0` and `UA ≥ 0`, the temperature difference is the same at every `x ∈ [0, L]`:
`Th x - Tc x = (Thi - Tci) / (1 + UA / C)`. -/
lemma IsCounterflowSolution.equalCapacity_sub_const {C UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hC : 0 < C) (hUA : 0 ≤ UA) (hL : 0 < L)
    (h : IsCounterflowSolution C C (UA / L) L Thi Tci Th Tc) :
    ∀ x ∈ Set.Icc 0 L, Th x - Tc x = (Thi - Tci) / (1 + UA / C) := by
  have hK : 0 ≤ UA / L := div_nonneg hUA hL.le
  have hs0 : counterflowRate C C (UA / L) = 0 := by simp [counterflowRate]
  intro x hx
  obtain ⟨hTh, hTc⟩ := IsCounterflowSolution.eq_closedForm hC hC hK h x hx
  have hsub := counterflowHotTemp_sub_counterflowColdTemp C C (UA / L) L Thi Tci x
  rw [hs0] at hsub
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hsub
  rw [hTh, hTc, hsub]
  exact counterflowInletDiff_eq_of_equalCap hC hL

/-- **Equal capacity rates: heat duty.** Under the same hypotheses the heat lost by the hot stream
and the heat gained by the cold stream are both `Q = UA * (Thi - Tci) / (1 + UA / C)`. -/
lemma IsCounterflowSolution.equalCapacity_heat {C UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hC : 0 < C) (hUA : 0 ≤ UA) (hL : 0 < L)
    (h : IsCounterflowSolution C C (UA / L) L Thi Tci Th Tc) :
    C * (Thi - Th L) = UA * (Thi - Tci) / (1 + UA / C) ∧
      C * (Tc 0 - Tci) = UA * (Thi - Tci) / (1 + UA / C) := by
  have hLmem : L ∈ Set.Icc 0 L := Set.right_mem_Icc.2 hL.le
  have hleft : C * (Thi - Th L) = UA * (Thi - Tci) / (1 + UA / C) := by
    rw [(h.eq_closedForm hC hC (div_nonneg hUA hL.le) L hLmem).1, counterflowHotTemp,
      counterflowInletDiff_eq_of_equalCap hC hL]
    simp only [counterflowRate, sub_self, mul_zero, expDecayIntegral, ite_true]
    field_simp
    ring
  exact ⟨hleft, by rw [← hleft, h.heat_balance L hLmem, h.2.1]⟩

/-! ## E. Capacity-rate ratio, transfer units and effectiveness -/

/-- The capacity-rate ratio `Cr = Cmin / Cmax`, with `Cmin = min Ch Cc` and `Cmax = max Ch Cc`, of
an exchanger with stream capacity rates `Ch`, `Cc`. For finite positive rates `0 < Cr ≤ 1`. -/
noncomputable def capacityRatio (Ch Cc : ℝ) : ℝ := min Ch Cc / max Ch Cc

/-- The number of transfer units `NTU = UA / Cmin` of an exchanger with overall conductance `UA`
and stream capacity rates `Ch`, `Cc`. -/
noncomputable def transferUnits (UA Ch Cc : ℝ) : ℝ := UA / min Ch Cc

/-- Parallel-flow effectiveness `ε_p = (1 - exp (-NTU (1 + Cr))) / (1 + Cr)`. Domain `NTU ≥ 0`,
`0 < Cr ≤ 1`, where the denominator is at least `1`. -/
noncomputable def parallelEffectiveness (NTU Cr : ℝ) : ℝ :=
  (1 - Real.exp (-(NTU * (1 + Cr)))) / (1 + Cr)

/-- Counterflow effectiveness: `(1 - exp (-NTU (1 - Cr))) / (1 - Cr exp (-NTU (1 - Cr)))` for
`Cr ≠ 1`, and the equal-capacity branch `NTU / (1 + NTU)` at `Cr = 1`, where the general formula
is `0 / 0`. Domain `NTU ≥ 0`, `0 < Cr ≤ 1`; for `Cr < 1` the denominator is at least `1 - Cr`. -/
noncomputable def counterflowEffectiveness (NTU Cr : ℝ) : ℝ :=
  if Cr = 1 then NTU / (1 + NTU)
  else (1 - Real.exp (-(NTU * (1 - Cr)))) / (1 - Cr * Real.exp (-(NTU * (1 - Cr))))

/-- **The stream data give the effectiveness domain.** For finite positive capacity rates
`0 < Cr ≤ 1`, with `Cr = 1` exactly for equal rates, and `UA ≥ 0` gives `NTU ≥ 0`. -/
lemma capacityRatio_domain {Ch Cc UA : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc) (hUA : 0 ≤ UA) :
    0 < capacityRatio Ch Cc ∧ capacityRatio Ch Cc ≤ 1 ∧ (capacityRatio Ch Cc = 1 ↔ Ch = Cc) ∧
      0 ≤ transferUnits UA Ch Cc := by
  unfold capacityRatio transferUnits
  rcases le_total Ch Cc with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, div_eq_one_iff_eq hCc.ne']
    exact ⟨div_pos hCh hCc, (div_le_one hCc).mpr hle, Iff.rfl, div_nonneg hUA hCh.le⟩
  · rw [min_eq_right hle, max_eq_left hle, div_eq_one_iff_eq hCh.ne']
    exact ⟨div_pos hCc hCh, (div_le_one hCh).mpr hle, eq_comm, div_nonneg hUA hCc.le⟩

/-! ## F. Effectiveness from the two solutions -/

/-- **Parallel-flow effectiveness.** For `K = UA / L` with `L > 0`, every parallel-flow solution
loses `Q = ε_p(NTU, Cr) Cmin (Thi - Tci)` from the hot stream and passes the same `Q` to the cold
stream. -/
lemma IsParallelFlowSolution.heat_eq_effectiveness {Ch Cc UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hL : 0 < L)
    (h : IsParallelFlowSolution Ch Cc (UA / L) L Thi Tci Th Tc) :
    Ch * (Thi - Th L) = parallelEffectiveness (transferUnits UA Ch Cc) (capacityRatio Ch Cc) *
        min Ch Cc * (Thi - Tci) ∧
      Cc * (Tc L - Tci) = parallelEffectiveness (transferUnits UA Ch Cc) (capacityRatio Ch Cc) *
        min Ch Cc * (Thi - Tci) := by
  have key : Ch * (Thi - Th L) =
      parallelEffectiveness (transferUnits UA Ch Cc) (capacityRatio Ch Cc) * min Ch Cc *
        (Thi - Tci) := by
    rw [(h.outlet hCh hCc hL).1, parallelEffectiveness, transferUnits, capacityRatio]
    rcases le_total Ch Cc with hle | hle
    · rw [min_eq_left hle, max_eq_right hle,
        show UA / Ch * (1 + Ch / Cc) = UA * (1 / Ch + 1 / Cc) by field_simp]
      field_simp
      ring
    · rw [min_eq_right hle, max_eq_left hle,
        show UA / Cc * (1 + Cc / Ch) = UA * (1 / Ch + 1 / Cc) by field_simp; ring]
      field_simp
      ring
  exact ⟨key, (h.heat_balance hCh hCc L ⟨hL.le, le_rfl⟩).symm.trans key⟩

private lemma counterflow_duty_of_ne {Ch Cc UA L Thi Tci : ℝ} (hCh : 0 < Ch) (hCc : 0 < Cc)
    (hUA : 0 ≤ UA) (hL : 0 < L) (hne : Ch ≠ Cc) :
    Ch * (Thi - counterflowHotTemp Ch Cc (UA / L) L Thi Tci L) =
      Ch * Cc * (Thi - Tci) * (1 - Real.exp (-(UA * (1 / Ch - 1 / Cc)))) /
        (Cc - Ch * Real.exp (-(UA * (1 / Ch - 1 / Cc)))) := by
  have hK := div_nonneg hUA hL.le
  have hsL : counterflowRate Ch Cc (UA / L) * L = UA * (1 / Ch - 1 / Cc) := by
    rw [counterflowRate, mul_right_comm, div_mul_cancel₀ _ hL.ne']
  have hφ := mul_expDecayIntegral_counterflowRate hCh hCc (UA / L) L
  have hden := counterflowBranchDenom_ne_zero hCh hCc hK hL.le hne
  rw [counterflowHotTemp, counterflowInletDiff_eq_of_ne hCh hCc hK hL.le hne]
  rw [hsL] at hφ hden ⊢
  calc
    _ = UA / L * (Cc - Ch) * expDecayIntegral (counterflowRate Ch Cc (UA / L)) L * (Thi - Tci) /
        (Cc - Ch * Real.exp (-(UA * (1 / Ch - 1 / Cc)))) := by
      field_simp
      ring
    _ = _ := by
      rw [hφ]
      ring

private lemma counterflowEffectiveness_mul_min_of_ne {Ch Cc UA : ℝ} (hCh : 0 < Ch)
    (hCc : 0 < Cc) (hUA : 0 ≤ UA) (hne : Ch ≠ Cc) :
    counterflowEffectiveness (transferUnits UA Ch Cc) (capacityRatio Ch Cc) * min Ch Cc =
      Ch * Cc * (1 - Real.exp (-(UA * (1 / Ch - 1 / Cc)))) /
        (Cc - Ch * Real.exp (-(UA * (1 / Ch - 1 / Cc)))) := by
  have hden : Cc - Ch * Real.exp (-(UA * (1 / Ch - 1 / Cc))) ≠ 0 := by
    simpa [counterflowRate] using
      counterflowBranchDenom_ne_zero hCh hCc hUA (zero_le_one (α := ℝ)) hne
  have hE := Real.exp_ne_zero (-(UA * (1 / Ch - 1 / Cc)))
  have hCr : capacityRatio Ch Cc ≠ 1 := mt (capacityRatio_domain hCh hCc hUA).2.2.1.mp hne
  rw [counterflowEffectiveness, ite_eq_right hCr, transferUnits, capacityRatio]
  rcases le_total Ch Cc with hle | hle
  · rw [min_eq_left hle, max_eq_right hle,
      show UA / Ch * (1 - Ch / Cc) = UA * (1 / Ch - 1 / Cc) by field_simp]
    generalize Real.exp _ = E at hden
    rw [show 1 - Ch / Cc * E = (Cc - Ch * E) / Cc by field_simp]
    field_simp
  · rw [min_eq_right hle, max_eq_left hle,
      show UA / Cc * (1 - Cc / Ch) = -(UA * (1 / Ch - 1 / Cc)) by field_simp; ring,
      Real.exp_neg (-_)]
    generalize Real.exp _ = E at hden hE
    rw [show 1 - Cc / Ch * E⁻¹ = -(Cc - Ch * E) / (Ch * E) by field_simp; ring]
    field_simp
    ring

/-- **Counterflow effectiveness.** For `K = UA / L` with `L > 0` and `UA ≥ 0`, every counterflow
solution loses `Q = ε_c(NTU, Cr) Cmin (Thi - Tci)` from the hot stream and passes the same `Q` to
the cold stream, whose outlet is at `x = 0`; at equal capacity rates `ε_c` takes its `Cr = 1`
branch. -/
lemma IsCounterflowSolution.heat_eq_effectiveness {Ch Cc UA L Thi Tci : ℝ} {Th Tc : ℝ → ℝ}
    (hCh : 0 < Ch) (hCc : 0 < Cc) (hUA : 0 ≤ UA) (hL : 0 < L)
    (h : IsCounterflowSolution Ch Cc (UA / L) L Thi Tci Th Tc) :
    Ch * (Thi - Th L) = counterflowEffectiveness (transferUnits UA Ch Cc) (capacityRatio Ch Cc) *
        min Ch Cc * (Thi - Tci) ∧
      Cc * (Tc 0 - Tci) = counterflowEffectiveness (transferUnits UA Ch Cc)
        (capacityRatio Ch Cc) * min Ch Cc * (Thi - Tci) := by
  have hLmem : L ∈ Set.Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
  have hbal := h.heat_balance L hLmem
  rw [h.2.1] at hbal
  have key : Ch * (Thi - Th L) = counterflowEffectiveness (transferUnits UA Ch Cc)
      (capacityRatio Ch Cc) * min Ch Cc * (Thi - Tci) := by
    by_cases hne : Ch = Cc
    · subst hne
      rw [(h.equalCapacity_heat hCh hUA hL).1]
      have hCr : capacityRatio Ch Ch = 1 := by
        unfold capacityRatio
        rw [min_self, max_self, div_self hCh.ne']
      rw [hCr]
      unfold counterflowEffectiveness transferUnits
      rw [ite_eq_left rfl, min_self]
      have hUC : 0 ≤ UA / Ch := div_nonneg hUA hCh.le
      have h1 : 1 + UA / Ch ≠ 0 := by linarith
      field_simp
    · have hK : 0 ≤ UA / L := div_nonneg hUA hL.le
      rw [(h.eq_closedForm hCh hCc hK L hLmem).1, counterflow_duty_of_ne hCh hCc hUA hL hne,
        counterflowEffectiveness_mul_min_of_ne hCh hCc hUA hne]
      ring
  exact ⟨key, hbal.symm.trans key⟩

/-! ## G. Bounds and the flow-arrangement comparison -/

/-- **Parallel-flow bounds.** For `NTU ≥ 0` and `Cr ≥ 0`, `0 ≤ ε_p ≤ 1`. -/
lemma parallelEffectiveness_bounds {NTU Cr : ℝ} (hN : 0 ≤ NTU) (hCr : 0 ≤ Cr) :
    0 ≤ parallelEffectiveness NTU Cr ∧ parallelEffectiveness NTU Cr ≤ 1 := by
  unfold parallelEffectiveness
  have hE : Real.exp (-(NTU * (1 + Cr))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hEpos := Real.exp_pos (-(NTU * (1 + Cr)))
  have hd : 0 < 1 + Cr := by linarith
  exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩

/-- **Counterflow bounds.** For `NTU ≥ 0` and `Cr ≤ 1`, `0 ≤ ε_c ≤ 1`, on both branches. -/
lemma counterflowEffectiveness_bounds {NTU Cr : ℝ} (hN : 0 ≤ NTU) (hCr : Cr ≤ 1) :
    0 ≤ counterflowEffectiveness NTU Cr ∧ counterflowEffectiveness NTU Cr ≤ 1 := by
  unfold counterflowEffectiveness
  split_ifs with h1
  · have hd : 0 < 1 + NTU := by linarith
    exact ⟨div_nonneg hN hd.le, (div_le_one hd).mpr (by linarith)⟩
  · have hlt : Cr < 1 := lt_of_le_of_ne hCr h1
    have hE1 : Real.exp (-(NTU * (1 - Cr))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hE0 := Real.exp_pos (-(NTU * (1 - Cr)))
    have hm := mul_pos hE0 (sub_pos.mpr hlt)
    have hd : 0 < 1 - Cr * Real.exp (-(NTU * (1 - Cr))) := by nlinarith
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by nlinarith)⟩

private lemma sinh_mul_le_mul_sinh {c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ht : 0 ≤ t) :
    Real.sinh (c * t) ≤ c * Real.sinh t := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => c * Real.sinh s - Real.sinh (c * s))
      (c * Real.cosh s - Real.cosh (c * s) * c) s := by
    intro s
    have h1 := (Real.hasDerivAt_sinh s).const_mul c
    have h2 : HasDerivAt (fun s => Real.sinh (c * s)) (Real.cosh (c * s) * c) s := by
      have h3 := ((hasDerivAt_id' s).const_mul c).sinh
      simpa using h3
    exact h1.sub h2
  have hmono : MonotoneOn (fun s => c * Real.sinh s - Real.sinh (c * s)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun s _ => (hd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := le_of_lt hs
      rw [(hd s).deriv]
      have hcs : Real.cosh (c * s) ≤ Real.cosh s := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hc0 hs0), abs_of_nonneg hs0]
        nlinarith
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hcs)]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [Real.sinh_zero, mul_zero, sub_zero] at h
  linarith

/-- **Counterflow is at least as effective as parallel flow.** For `NTU ≥ 0` and `0 ≤ Cr ≤ 1`,
`ε_p(NTU, Cr) ≤ ε_c(NTU, Cr)`. -/
lemma parallelEffectiveness_le_counterflowEffectiveness {NTU Cr : ℝ} (hN : 0 ≤ NTU)
    (hCr0 : 0 ≤ Cr) (hCr1 : Cr ≤ 1) :
    parallelEffectiveness NTU Cr ≤ counterflowEffectiveness NTU Cr := by
  have hu : 0 < Real.exp (-NTU) := Real.exp_pos _
  have huN : Real.exp NTU * Real.exp (-NTU) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold parallelEffectiveness counterflowEffectiveness
  by_cases h1 : Cr = 1
  · subst h1
    rw [ite_eq_left rfl]
    have hE2 : Real.exp (-(NTU * (1 + 1))) = Real.exp (-NTU) * Real.exp (-NTU) := by
      rw [← Real.exp_add]
      ring_nf
    have key : Real.sinh NTU ≤ NTU * Real.cosh NTU := by
      have h := (le_abs_self _).trans (Real.abs_tanh_le_abs NTU)
      rwa [abs_of_nonneg hN, Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)] at h
    rw [Real.sinh_eq, Real.cosh_eq] at key
    rw [hE2, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left key hu.le]
  · rw [ite_eq_right h1]
    have hlt : Cr < 1 := lt_of_le_of_ne hCr1 h1
    have hE1 : Real.exp (-(NTU * (1 - Cr))) = Real.exp (-NTU) * Real.exp (Cr * NTU) := by
      rw [← Real.exp_add]
      ring_nf
    have hE2 : Real.exp (-(NTU * (1 + Cr))) = Real.exp (-NTU) * Real.exp (-(Cr * NTU)) := by
      rw [← Real.exp_add]
      ring_nf
    have hvw : Real.exp (Cr * NTU) * Real.exp (-(Cr * NTU)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have key := sinh_mul_le_mul_sinh hCr0 hCr1 hN
    rw [Real.sinh_eq, Real.sinh_eq] at key
    have hE1le : Real.exp (-(NTU * (1 - Cr))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hE10 := Real.exp_pos (-(NTU * (1 - Cr)))
    have hm := mul_pos hE10 (sub_pos.mpr hlt)
    have hden : 0 < 1 - Cr * Real.exp (-(NTU * (1 - Cr))) := by nlinarith
    rw [div_le_div_iff₀ (by linarith) hden]
    have hdiff : (1 - Real.exp (-(NTU * (1 - Cr)))) * (1 + Cr) -
        (1 - Real.exp (-(NTU * (1 + Cr)))) * (1 - Cr * Real.exp (-(NTU * (1 - Cr)))) =
        Real.exp (-NTU) * (Cr * (Real.exp NTU - Real.exp (-NTU)) -
          (Real.exp (Cr * NTU) - Real.exp (-(Cr * NTU)))) := by
      rw [hE1, hE2]
      linear_combination (-Cr * Real.exp (-NTU) ^ 2) * hvw - Cr * huN
    have hnn : 0 ≤ Real.exp (-NTU) * (Cr * (Real.exp NTU - Real.exp (-NTU)) -
        (Real.exp (Cr * NTU) - Real.exp (-(Cr * NTU)))) :=
      mul_nonneg hu.le (by linarith [key])
    linarith

/-! ## H. The equal-capacity boundary -/

/-- **No substitution of `Cr = 1` into the general formula.** At `Cr = 1` the general counterflow
formula is `0 / 0`, which Lean evaluates to the junk value `0`; for `NTU > 0` the effectiveness is
the positive branch value `NTU / (1 + NTU)`. -/
lemma counterflowEffectiveness_one_substitution {NTU : ℝ} (hN : 0 < NTU) :
    (1 - Real.exp (-(NTU * (1 - 1)))) / (1 - 1 * Real.exp (-(NTU * (1 - 1)))) = 0 ∧
      counterflowEffectiveness NTU 1 = NTU / (1 + NTU) ∧ 0 < counterflowEffectiveness NTU 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · unfold counterflowEffectiveness
    rw [ite_eq_left rfl]
  · unfold counterflowEffectiveness
    rw [ite_eq_left rfl]
    exact div_pos hN (by linarith)

end HeatTransfer.HeatExchangers
