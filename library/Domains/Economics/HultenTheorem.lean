/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.EfficientProductionEconomy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Hulten's theorem

In an efficient production economy with Hicks-neutral productivity
(`WantedExt.Economics.efficientProductionEconomy`), let `A` be a technology vector admitting a
competitive equilibrium. Extend the selected equilibrium output `Y`, gross outputs and final
consumptions by `0` to the technology vectors that admit no equilibrium. Suppose that `Y(A)` is
positive, that the extended `Y` is differentiable at `A`, that nominal GDP `∑ j, p_j c_j` of the
selected equilibrium at `A` is positive, and that the extended gross outputs and final consumptions
are continuous at `A`. (Then every technology vector near `A` admits an equilibrium.) Then, for
every producer `i`, `∂ log Y / ∂ log A_i = λ_i`, the selected equilibrium's sales share of `i` in
GDP.

## Main results

* `WantedExt.Economics.hulten`: Hulten's theorem under these hypotheses.

## Implementation notes

The proof is the direct supporting-hyperplane argument. Constant returns and profit maximisation
give zero profits, so income equals the value of factor supplies. Summing the firms' optimality
conditions at the prices of `A` bounds the final expenditure of every allocation feasible at a
technology vector `A'` by income plus the value of the technology change. Continuity of the selected
consumption makes its expenditure at the prices of `A` positive for `A'` close to `A`; household
optimality and constant returns of final demand then bound `Y(A')`. Along the path that changes only
`A_i`, this gives `Y(A') - Y(A) ≤ (A'_i - A_i) φ(A'_i)` for `A'_i` close to `A_i`, where `φ` is
continuous at `A_i` by continuity of the selected gross output of `i`, with
`φ(A_i) = Y(A) λ_i / A_i`. The difference quotients of `Y` along the path are therefore at most `φ`
to the right of `A_i` and at least `φ` to its left, close to `A_i`, and differentiability of `Y`
squeezes the derivative to `φ(A_i)`. The chain rule through `exp` and `log` gives the logarithmic
form. The selected allocations' efficiency, the positivity of factor supplies and the steady state
are not used.

## Why continuity of the gross outputs cannot be dropped

This remark is not part of the statement. Take two goods and one factor in unit supply: good 0
is made from labour, `F_0(l, x) = l_0`; good 1 is made only from itself, `F_1(l, x) = x_1`; final
demand is `D(c) = c_0`. At every positive technology vector, select prices `(1, 0)`, wage `A_0`,
all labour in good 0 and no intermediate inputs; at the steady state `(1, 1)` instead select
prices `(1, 1)`, wage `1` and one unit of good 1 used as its own input, so that `y_1 = 1`. This is
an efficient production economy, `Y(A) = A_0` near `(1, 1)` is positive and differentiable, and
nominal GDP there is `1`, but `∂ log Y / ∂ log A_1 = 0` while the selected sales share of good 1
is `1`. At productivity one the gross output of a good produced only from itself is not
determined by technology; the selected gross output of good 1 is not continuous at `(1, 1)`.

## References

* [D. R. Baqaee and E. Farhi, *The macroeconomic impact of microeconomic shocks: beyond Hulten's
  theorem*, Econometrica 87(4):1155–1203, 2019][baqaee2019macroeconomic] (not read; unverified):
  Section 2, Theorem 1, after Hulten (1978) (not read; unverified). The page's locators are to
  NBER Working Paper 23145, revised September 2018, pp. 7–8.
-/

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Economics

open scoped NNReal BigOperators

variable {N F : ℕ}

-- Zero profits: constant returns and profit maximisation force every profit to vanish.
private theorem profit_eq_zero (e : ProductionEconomyPrimitives N F)
    (hcrs : ∀ (i : Fin N) (t : ℝ≥0) (l : Fin F → ℝ≥0) (x : Fin N → ℝ≥0),
      e.production i (fun f => t * l f) (fun j => t * x j) = t * e.production i l x)
    {A : Fin N → ℝ} {q : ProductionEconomyAllocation N F}
    (hq : CompetitiveProductionEquilibrium e A q) (i : Fin N) : q.profit i = 0 := by
  have hscale : ∀ (t : ℝ≥0) (z : (Fin F → ℝ≥0) × (Fin N → ℝ≥0)),
      productionProfit e A q.price q.wage i (fun f => t * z.1 f, fun j => t * z.2 j) =
        t * productionProfit e A q.price q.wage i z := by
    intro t z
    simp only [productionProfit, hcrs, NNReal.coe_mul]
    ring_nf
    simp only [Finset.mul_sum]
    ring_nf
  have hval : q.profit i =
      productionProfit e A q.price q.wage i (q.factor i, q.intermediate i) := by
    rw [hq.profit_eq i, hq.production_eq i]
    rfl
  have h0 := hq.firm_max i (Set.mem_univ ((fun f => (0 : ℝ≥0) * (q.factor i) f),
    fun j => (0 : ℝ≥0) * (q.intermediate i) j))
  have h2 := hq.firm_max i (Set.mem_univ ((fun f => (2 : ℝ≥0) * (q.factor i) f),
    fun j => (2 : ℝ≥0) * (q.intermediate i) j))
  have e0 := hscale 0 (q.factor i, q.intermediate i)
  have e2 := hscale 2 (q.factor i, q.intermediate i)
  dsimp only at e0 e2
  simp only [Set.mem_ofPred_eq] at h0 h2
  rw [e0] at h0
  rw [e2] at h2
  push_cast at h0 h2
  rw [hval]
  linarith

-- Supporting hyperplane: at the equilibrium prices of `A`, every allocation feasible at `A'`
-- has final expenditure at most income plus the value of the technology change.
private theorem expenditure_le (e : ProductionEconomyPrimitives N F)
    (hcrs : ∀ (i : Fin N) (t : ℝ≥0) (l : Fin F → ℝ≥0) (x : Fin N → ℝ≥0),
      e.production i (fun f => t * l f) (fun j => t * x j) = t * e.production i l x)
    {A : Fin N → ℝ} {q : ProductionEconomyAllocation N F}
    (hq : CompetitiveProductionEquilibrium e A q) (A' : Fin N → ℝ)
    (l : Fin N → Fin F → ℝ≥0) (x : Fin N → Fin N → ℝ≥0) (c : Fin N → ℝ≥0)
    (hprod : ∀ k, A' k * (e.production k (l k) (x k) : ℝ) = (((∑ j, x j k) + c k : ℝ≥0) : ℝ))
    (hfac : ∀ f, e.supply f = ∑ k, l k f) :
    ∑ k, q.price k * (c k : ℝ) ≤ ∑ k, q.price k * (q.consumption k : ℝ) +
      ∑ k, q.price k * (A' k - A k) * (e.production k (l k) (x k) : ℝ) := by
  have hmax : ∀ k, productionProfit e A q.price q.wage k (l k, x k) ≤ 0 := by
    intro k
    have h := hq.firm_max k (Set.mem_univ (l k, x k))
    have hv : productionProfit e A q.price q.wage k (q.factor k, q.intermediate k) =
        q.profit k := by
      rw [hq.profit_eq k, hq.production_eq k]; rfl
    rw [hv, profit_eq_zero e hcrs hq k] at h
    exact h
  have hinc : ∑ k, q.price k * (q.consumption k : ℝ) = ∑ f, q.wage f * (e.supply f : ℝ) := by
    rw [hq.budget_eq]; simp [profit_eq_zero e hcrs hq]
  have hc : ∀ k, (c k : ℝ) = A' k * (e.production k (l k) (x k) : ℝ) - ∑ j, (x j k : ℝ) := by
    intro k; rw [hprod k]; push_cast; ring
  have hsum := Finset.sum_nonpos (s := Finset.univ) (fun k _ => hmax k)
  simp only [productionProfit, Finset.sum_sub_distrib] at hsum
  have hL : ∑ k, ∑ f, q.wage f * (l k f : ℝ) = ∑ f, q.wage f * (e.supply f : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hfac f]; push_cast; rw [Finset.mul_sum]
  have hX : ∑ k, ∑ j, q.price j * (x k j : ℝ) = ∑ k, q.price k * ∑ j, (x j k : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have hpc : ∑ k, q.price k * (c k : ℝ) = ∑ k, q.price k * (A' k * (e.production k (l k) (x k) : ℝ))
      - ∑ k, q.price k * ∑ j, (x j k : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc k]; ring
  rw [hpc, hinc]
  have e1 : ∑ k, q.price k * (A' k * (e.production k (l k) (x k) : ℝ)) =
      ∑ k, q.price k * (A k * (e.production k (l k) (x k) : ℝ)) +
      ∑ k, q.price k * (A' k - A k) * (e.production k (l k) (x k) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hL, hX] at hsum
  rw [e1]
  linarith

-- Household optimality with constant returns: any bundle with positive value at the
-- equilibrium prices yields at most that value, divided by income, times equilibrium output.
private theorem demand_le (e : ProductionEconomyPrimitives N F)
    (hcrsD : ∀ (t : ℝ≥0) (c : Fin N → ℝ≥0), e.demand (fun i => t * c i) = t * e.demand c)
    {A : Fin N → ℝ} {q : ProductionEconomyAllocation N F}
    (hq : CompetitiveProductionEquilibrium e A q)
    (hI : 0 < ∑ k, q.price k * (q.consumption k : ℝ)) (c : Fin N → ℝ≥0)
    (hc : 0 < ∑ k, q.price k * (c k : ℝ)) :
    (e.demand c : ℝ) * ∑ k, q.price k * (q.consumption k : ℝ) ≤
      (∑ k, q.price k * (c k : ℝ)) * (e.demand q.consumption : ℝ) := by
  set I := ∑ k, q.price k * (q.consumption k : ℝ)
  set V := ∑ k, q.price k * (c k : ℝ)
  set t : ℝ≥0 := ⟨I / V, (div_pos hI hc).le⟩
  have hbud : (fun k => t * c k) ∈ {c' : Fin N → ℝ≥0 | (∑ i, q.price i * (c' i : ℝ)) =
      (∑ f, q.wage f * (e.supply f : ℝ)) + ∑ i, q.profit i} := by
    simp only [Set.mem_ofPred_eq]
    rw [← hq.budget_eq]
    change ∑ k, q.price k * ((I / V) * (c k : ℝ)) = I
    have : ∑ k, q.price k * ((I / V) * (c k : ℝ)) = (I / V) * V := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this]; field_simp
  have h := hq.household_max hbud
  simp only [Set.mem_ofPred_eq] at h
  rw [hcrsD] at h
  have h' : (I / V) * (e.demand c : ℝ) ≤ (e.demand q.consumption : ℝ) := by
    have := NNReal.coe_le_coe.mpr h
    push_cast at this
    exact this
  have hV : 0 < V := hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hV] at h'
  linarith



open Classical Filter Topology in
/-- **Hulten's theorem.** Let `E` be an efficient production economy with Hicks-neutral
productivity, with `N` goods and `F` factors, and `A` a technology vector admitting a competitive
equilibrium (`hA`). Write `Y` for the selected equilibrium output `E.1.output` and `q` for the
selected equilibrium `E.1.equilibrium ⟨A, hA⟩`, with prices `p`, gross outputs `y` and final
consumption `c`. Assume:

* `hY`: `Y(A) > 0`;
* `hdiff`: `Y`, extended by `0` as described below, is differentiable at `A`;
* `hGDP`: nominal GDP `∑ j, p_j c_j` of `q` is positive;
* `hy`, `hc`: the selected equilibrium's gross outputs and final consumptions, extended by `0` as
  described below, are continuous in the technology vector at `A`.

Then for every producer `i`, the derivative of `s ↦ log Y(A with A_i replaced by exp s)` at
`s = log A_i` is the Domar weight of `i` in `q`, `λ_i = p_i y_i / ∑ j, p_j c_j`; that is,
`∂ log Y / ∂ log A_i = λ_i`.

`Y`, the gross outputs and the consumptions are defined only on the technology vectors admitting an
equilibrium; the statement extends them by `0` elsewhere. This changes nothing near `A`: since
`Y(A) > 0` and the extended `Y` is continuous at `A`, every technology vector near `A` admits an
equilibrium, so differentiability and continuity at `A` are those of the selected quantities
themselves. By the same positivity, `log Y` is the genuine logarithm near `A`, the function is
differentiable at `log A_i` (shown in the proof; the statement records the value of `deriv`), and
the Domar weight is a genuine fraction of nominal GDP. With `N = 0` there is no producer and the
statement is vacuous. The efficiency of the selected allocations is not used. -/
theorem hulten (E : (efficientProductionEconomy N F).1) (A : Fin N → ℝ)
    (hA : A ∈ equilibriumTechnologies E.1.primitives)
    (hY : 0 < E.1.output ⟨A, hA⟩)
    (hdiff : DifferentiableAt ℝ (fun A' => if h : A' ∈ equilibriumTechnologies E.1.primitives
      then E.1.output ⟨A', h⟩ else 0) A)
    (hGDP : 0 < ∑ j, (E.1.equilibrium ⟨A, hA⟩).price j *
      ((E.1.equilibrium ⟨A, hA⟩).consumption j : ℝ))
    (hy : ContinuousAt (fun A' => if h : A' ∈ equilibriumTechnologies E.1.primitives
      then (fun j => ((E.1.equilibrium ⟨A', h⟩).grossOutput j : ℝ)) else 0) A)
    (hc : ContinuousAt (fun A' => if h : A' ∈ equilibriumTechnologies E.1.primitives
      then (fun j => ((E.1.equilibrium ⟨A', h⟩).consumption j : ℝ)) else 0) A)
    (i : Fin N) :
    deriv (fun s => Real.log ((fun A' => if h : A' ∈ equilibriumTechnologies E.1.primitives
      then E.1.output ⟨A', h⟩ else 0) (Function.update A i (Real.exp s)))) (Real.log (A i)) =
      (E.1.equilibrium ⟨A, hA⟩).domarWeight i := by
  classical
  obtain ⟨-, hcrs, hcrsD, heq, -, hout, -, -⟩ := E.2
  set P := E.1.primitives with hP
  set Yh : (Fin N → ℝ) → ℝ := fun A' => if h : A' ∈ equilibriumTechnologies P
    then E.1.output ⟨A', h⟩ else 0 with hYh
  set Gy : (Fin N → ℝ) → (Fin N → ℝ) := fun A' => if h : A' ∈ equilibriumTechnologies P
    then (fun j => ((E.1.equilibrium ⟨A', h⟩).grossOutput j : ℝ)) else 0 with hGy
  set Cx : (Fin N → ℝ) → (Fin N → ℝ) := fun A' => if h : A' ∈ equilibriumTechnologies P
    then (fun j => ((E.1.equilibrium ⟨A', h⟩).consumption j : ℝ)) else 0 with hCx
  set q := E.1.equilibrium ⟨A, hA⟩ with hq
  set I := ∑ j, q.price j * (q.consumption j : ℝ) with hI
  set Y0 := E.1.output ⟨A, hA⟩ with hY0def
  have hqeq : CompetitiveProductionEquilibrium P A q := heq ⟨A, hA⟩
  have hY0 : Y0 = (P.demand q.consumption : ℝ) := by
    rw [hY0def, hout, hqeq.aggregateOutput_eq]
  have hYA : Yh A = Y0 := by simp only [hYh, dite_eq_left hA]; rfl
  have hAi : 0 < A i := hqeq.technology_pos i
  set γ : ℝ → (Fin N → ℝ) := fun u => Function.update A i u with hγ
  have hγA : γ (A i) = A := Function.update_eq_self i A
  have hγc : ContinuousAt γ (A i) := (hasDerivAt_update A i (A i)).continuousAt
  have hγt : Tendsto γ (𝓝 (A i)) (𝓝 A) := by
    have := hγc.tendsto; rwa [hγA] at this
  -- technologies near `A` admit an equilibrium
  have hdom : ∀ᶠ A' in 𝓝 A, A' ∈ equilibriumTechnologies P := by
    have := hdiff.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < Yh A by rw [hYA]; exact hY))
    filter_upwards [this] with A' hA'
    by_contra hn
    have h0 : Yh A' = 0 := by simp only [hYh, dite_eq_right hn]
    change 0 < Yh A' at hA'
    rw [h0] at hA'
    exact lt_irrefl _ hA'
  -- positive expenditure at `A`'s prices near `A`
  have hL : Continuous (fun v : Fin N → ℝ => ∑ j, q.price j * v j) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hexp : ∀ᶠ A' in 𝓝 A, 0 < ∑ j, q.price j * Cx A' j := by
    have hCA : (∑ j, q.price j * Cx A j) = I := by simp only [hCx, dite_eq_left hA]; rfl
    have := (hL.continuousAt.comp hc).eventually (lt_mem_nhds
      (show (0 : ℝ) < (fun v : Fin N → ℝ => ∑ j, q.price j * v j) (Cx A) by
        simp only; rw [hCA]; exact hGDP))
    exact this
  -- the envelope bound along the path
  set φ : ℝ → ℝ := fun u => Y0 * q.price i * Gy (γ u) i / (u * I) with hφ
  have hbound : ∀ᶠ u in 𝓝 (A i), Yh (γ u) - Y0 ≤ (u - A i) * φ u := by
    filter_upwards [hγt.eventually hdom, hγt.eventually hexp] with u hu hpos
    set A' := γ u
    set q' := E.1.equilibrium ⟨A', hu⟩
    have hq' : CompetitiveProductionEquilibrium P A' q' := heq ⟨A', hu⟩
    have hu0 : 0 < u := by
      have := hq'.technology_pos i
      simpa [A', hγ] using this
    have hprod : ∀ k, A' k * (P.production k (q'.factor k) (q'.intermediate k) : ℝ) =
        (((∑ j, q'.intermediate j k) + q'.consumption k : ℝ≥0) : ℝ) := by
      intro k; rw [← hq'.production_eq k, hq'.goods_clear k]
    have h1 := expenditure_le P hcrs hqeq A' _ _ _ hprod hq'.factors_clear
    have hCx' : Cx A' = fun j => ((q'.consumption j : ℝ≥0) : ℝ) := by
      simp only [hCx, dite_eq_left hu]; rfl
    have hGy' : Gy A' i = (q'.grossOutput i : ℝ) := by simp only [hGy, dite_eq_left hu]; rfl
    rw [hCx'] at hpos
    have h2 := demand_le P hcrsD hqeq hGDP q'.consumption hpos
    have hYA' : Yh A' = (P.demand q'.consumption : ℝ) := by
      simp only [hYh, dite_eq_left hu]
      rw [hout, (heq ⟨A', hu⟩).aggregateOutput_eq]
    have hsum : ∑ k, q.price k * (A' k - A k) *
        (P.production k (q'.factor k) (q'.intermediate k) : ℝ) =
        q.price i * (u - A i) * ((q'.grossOutput i : ℝ) / u) := by
      rw [Finset.sum_eq_single i]
      · have hy' := hq'.production_eq i
        have hA'i : A' i = u := by simp [A', hγ]
        rw [hA'i] at hy' ⊢
        rw [hy']; field_simp
      · intro k _ hk
        have : A' k = A k := by simp [A', hγ, hk]
        rw [this]; ring
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum] at h1
    rw [hYA', ← hY0] at *
    have hI0 : 0 < I := hGDP
    have hφu : φ u = Y0 * q.price i * (q'.grossOutput i : ℝ) / (u * I) := by rw [← hGy']
    rw [hφu, show (u - A i) * (Y0 * q.price i * (q'.grossOutput i : ℝ) / (u * I)) =
      (q.price i * (u - A i) * ((q'.grossOutput i : ℝ) / u)) * Y0 / I by
        field_simp]
    rw [le_div_iff₀ hI0]
    nlinarith [h1, h2, hY]
  -- derivative of output along the path
  set d := fderiv ℝ Yh A (Pi.single i 1) with hd
  have hd0 : HasFDerivAt Yh (fderiv ℝ Yh A) (γ (A i)) := by rw [hγA]; exact hdiff.hasFDerivAt
  have hder : HasDerivAt (Yh ∘ γ) d (A i) := hd0.comp_hasDerivAt (A i) (hasDerivAt_update A i (A i))
  have hφc : ContinuousAt φ (A i) := by
    have hg : ContinuousAt (fun u => Gy (γ u) i) (A i) := by
      have : ContinuousAt (fun u => Gy (γ u)) (A i) := by
        apply ContinuousAt.comp (g := Gy) _ hγc
        rw [hγA]; exact hy
      exact (continuous_apply i).continuousAt.comp this
    exact ((continuousAt_const.mul hg).div (continuousAt_id.mul continuousAt_const)
      (mul_pos hAi hGDP).ne')
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hYγ : (Yh ∘ γ) (A i) = Y0 := by simp only [Function.comp, hγA, hYA]
  have hle : d ≤ φ (A i) := by
    have ht := hslope.mono_left
      (nhdsWithin_mono _ (show Set.Ioi (A i) ⊆ {A i}ᶜ from fun u hu => ne_of_gt hu))
    refine le_of_tendsto_of_tendsto ht (hφc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field, hYγ, div_le_iff₀ (sub_pos.mpr hu')]
    simp only [Function.comp] at hu ⊢
    linarith
  have hge : φ (A i) ≤ d := by
    have ht := hslope.mono_left
      (nhdsWithin_mono _ (show Set.Iio (A i) ⊆ {A i}ᶜ from fun u hu => ne_of_lt hu))
    refine le_of_tendsto_of_tendsto (hφc.tendsto.mono_left nhdsWithin_le_nhds) ht ?_
    filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field, hYγ, le_div_iff_of_neg (sub_neg.mpr hu')]
    simp only [Function.comp] at hu ⊢
    linarith
  have hdφ : d = φ (A i) := le_antisymm hle hge
  -- the log-derivative
  have hexpA : Real.exp (Real.log (A i)) = A i := Real.exp_log hAi
  have hder' : HasDerivAt (Yh ∘ γ) d (Real.exp (Real.log (A i))) := by rw [hexpA]; exact hder
  have hcomp := (hder'.comp (Real.log (A i)) (Real.hasDerivAt_exp (Real.log (A i)))).log
    (by simp only [Function.comp, hexpA]; rw [hγA, hYA]; exact hY.ne')
  have key : deriv (fun s => Real.log (Yh (Function.update A i (Real.exp s)))) (Real.log (A i)) =
      d * Real.exp (Real.log (A i)) / (Yh ∘ γ) (Real.exp (Real.log (A i))) := hcomp.deriv
  change deriv (fun s => Real.log (Yh (Function.update A i (Real.exp s)))) (Real.log (A i)) = _
  rw [key, hexpA, hYγ, hdφ, hqeq.domarWeight_eq i]
  have hGyA : Gy (γ (A i)) i = (q.grossOutput i : ℝ) := by
    rw [hγA]; simp only [hGy, dite_eq_left hA]; rfl
  simp only [hφ, hGyA]
  field_simp
  exact (mul_div_cancel_right₀ _ hGDP.ne').symm


end WantedExt.Economics
