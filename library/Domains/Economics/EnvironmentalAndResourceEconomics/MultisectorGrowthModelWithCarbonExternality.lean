/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Multisector growth model with a carbon externality

In the multisector growth model of Golosov, Hassler, Krusell and Tsyvinski, time is discrete and a
representative household maximizes `𝔼_0 ∑_{t ≥ 0} β^t U(C_t)` with `β ∈ (0, 1)`. Final output is
`Y_t = F_{0t}(K_{0t}, N_{0t}, E_{0t}, S_t)`, where `S_t` is the atmospheric carbon stock, and
`C_t + K_{t+1} = Y_t + (1 - δ) K_t`. Energy of type `i` is produced by
`E_{it} = F_{it}(K_{it}, N_{it}, E^in_{it}, R_{it}) ≥ 0` from an exhaustible stock
`R_{i,t+1} = R_{it} - E_{it} ≥ 0`, and capital, labour and each energy type are allocated across
the sectors. Sectors `1, …, I_g - 1` are dirty: one unit of their energy emits one unit of carbon,
so fossil emissions are `E^f_t = ∑_{i < I_g} E_{it}`. The marginal externality damage of emissions
of a dirty source `i` at date `t`, along a solution of the planner's problem, is

`Λ^s_t = -𝔼_t ∑_{j ≥ 0} β^j (U'(C_{t+j}) / U'(C_t)) (∂F_{0,t+j}/∂S_{t+j}) (∂S_{t+j}/∂E_{it})`.

It is the same for all dirty sources. Under logarithmic utility, exponential damages
`F_{0t} = e^{-γ_t (S - S̄)} F̃_{0t}(K, N, E)` and the linear carbon cycle
`S_t - S̄ = ∑_{s=0}^{t+T} (1 - d_s) E^f_{t-s}`, the carbon sensitivity is `1 - d_j` and the damage
becomes `𝔼_t ∑_j β^j (C_t / C_{t+j}) γ_{t+j} Y_{t+j} (1 - d_j)`.

## Main definitions

* `MultisectorCarbonEconomy`: the primitives of the model.
* `Allocation`, `IsFeasible`: an allocation and the model's constraints.
* `IsPlannerSolution`: a solution of the planner's problem.
* `perturbedCarbonStock`, `carbonSensitivity`: the carbon stock after an extra unit of energy, and
  the partial derivative `∂S_{t+j}/∂E_{it}`.
* `IsMarginalExternalityDamage`: `Λ` is the marginal externality damage, the series and the
  expectation being well defined.
* `linearCarbonCycle`: the linear carbon cycle.

## Main statement

* `marginalExternalityDamage_dirty_source`: along a solution of the planner's problem, the carbon
  sensitivity and the marginal externality damage are the same for all dirty sources, for every
  carbon cycle driven by fossil emissions; under assumptions 1–3, the carbon sensitivity is
  `1 - d_j` and the damage has the specialized form.

## Implementation notes

Energy types are indexed by `Fin I`, the type `i : Fin I` being type `i + 1` of the source, so it
is dirty when `i + 1 < I_g`; `E_in i j` is the energy of type `j` used in sector `i`. The carbon
cycle maps the path `(E^f_0, E^f_1, …)` of fossil emissions to the carbon stock at each date, the
emissions before date `0` being part of the cycle. The linear cycle takes them as `past k`, the
fossil emissions at date `-(k + 1)`. Quantities of capital, labour and energy are nonnegative,
and consumption is positive, the domain of the logarithmic utility. A planner's
solution is feasible, adapted to the information, has a well-defined expected discounted utility,
and its conditional expected utility given date-`0` information is at least that of every feasible
allocation with a well-defined expected discounted utility. The marginal externality damage asks
that the derivatives exist, `U'(C_t) ≠ 0`, the series converge almost surely, and its sum be
integrable, so that no junk value of `deriv`, `tsum` or the conditional expectation enters.

## References

* M. Golosov, J. Hassler, P. Krusell and A. Tsyvinski, *Optimal taxes on fossil fuel in general
  equilibrium*, Econometrica 82(1):41–88, 2014; NBER Working Paper 17348 (2011), Sections 2.1–2.3.
-/

@[expose] public section

open MeasureTheory

namespace Domains.Economics.EnvironmentalAndResourceEconomics

/-- **Multisector growth model with a carbon externality.** The primitives of the model of
Golosov, Hassler, Krusell and Tsyvinski (NBER WP 17348, Sections 2.1–2.3), with `I` energy types
and states of the world `Ω`: a probability law `μ` with the information `ℱ` available at each date;
a representative household that maximizes `𝔼_0 ∑_{t ≥ 0} β^t U(C_t)` with `β ∈ (0, 1)`; final
output `Y_t = F_{0t}(K_{0t}, N_{0t}, E_{0t}, S_t)`, with `C_t + K_{t+1} = Y_t + (1 - δ) K_t`;
energy `E_{it} = F_{it}(K_{it}, N_{it}, E^in_{it}, R_{it})` of type `i` from an exhaustible stock
starting at `R_{i0}`; the labour endowment `N_t` and the initial capital `K_0`; the dirty types
`i < I_g`, one unit of whose energy emits one unit of carbon, so that fossil emissions are
`E^f_t = ∑_{i < I_g} E_{it}`; and the carbon cycle, which maps fossil emissions to the carbon stock
`S_t`, causally: `S_t` depends only on the emissions through date `t`.

`IsFeasible` states the constraints: choices use the information of their date, the capital
`K_{t+1}` saved at date `t` included,
`R_{i,t+1} = R_{it} - E_{it}` with `E_{it} ≥ 0` and `R_{i,t+1} ≥ 0`, capital, labour and each
energy type are allocated across the sectors, quantities are nonnegative and consumption is
positive. `IsPlannerSolution` is the planner's problem, and `IsMarginalExternalityDamage` the
marginal externality damage of a dirty source `i` at date `t`,
`Λ^s_t = -𝔼_t ∑_{j ≥ 0} β^j (U'(C_{t+j}) / U'(C_t)) (∂F_{0,t+j}/∂S_{t+j}) (∂S_{t+j}/∂E_{it})`,
counted positive when carbon lowers output. The specialized assumptions are `U = log`, exponential
damages `F_{0t}(K, N, E, S) = e^{-γ_t (S - S̄)} F̃_{0t}(K, N, E)` with `γ_t` possibly time- and
state-dependent, and the linear carbon cycle `linearCarbonCycle`. -/
structure MultisectorCarbonEconomy (Ω : Type*) [m : MeasurableSpace Ω] (I : ℕ) where
  /-- The probability law of the states of the world. -/
  μ : Measure Ω
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The information available at each date. -/
  ℱ : Filtration ℕ m
  /-- The discount factor. -/
  β : ℝ
  discount_mem : β ∈ Set.Ioo 0 1
  /-- The period utility of consumption. -/
  U : ℝ → ℝ
  /-- The depreciation rate of capital. -/
  δ : ℝ
  /-- The final-good technology `F_{0t}(K, N, E, S)` in each state. -/
  F0 : ℕ → Ω → ℝ → ℝ → (Fin I → ℝ) → ℝ → ℝ
  /-- The technology `F_{it}(K, N, E^in, R)` of energy type `i` in each state. -/
  F : ℕ → Ω → Fin I → ℝ → ℝ → (Fin I → ℝ) → ℝ → ℝ
  /-- The labour endowment `N_t`. -/
  N : ℕ → Ω → ℝ
  /-- The initial capital stock `K_0`. -/
  K₀ : ℝ
  /-- The initial exhaustible stocks `R_{i0}`. -/
  R₀ : Fin I → ℝ
  /-- The dirty types are the `i : Fin I` with `i + 1 < I_g`. -/
  Ig : ℕ
  /-- The carbon cycle: the carbon stock at each date generated by a fossil-emission path. -/
  carbon : (ℕ → ℝ) → ℕ → ℝ
  /-- The carbon stock at date `t` depends only on the fossil emissions through date `t`. -/
  carbon_causal : ∀ (e₁ e₂ : ℕ → ℝ) (t : ℕ), (∀ s ≤ t, e₁ s = e₂ s) →
    carbon e₁ t = carbon e₂ t

/- An allocation: consumption, capital, and the inputs and outputs of every sector, at each date
and in each state. -/
structure Allocation (Ω : Type*) (I : ℕ) where
  /-- Consumption `C_t`. -/
  C : ℕ → Ω → ℝ
  /-- The capital stock `K_t`. -/
  K : ℕ → Ω → ℝ
  /-- Capital `K_{0t}` of the final-good sector. -/
  K0 : ℕ → Ω → ℝ
  /-- Labour `N_{0t}` of the final-good sector. -/
  N0 : ℕ → Ω → ℝ
  /-- Energy inputs `E_{0jt}` of the final-good sector. -/
  E0 : ℕ → Ω → Fin I → ℝ
  /-- Capital `K_{it}` of energy sector `i`. -/
  Ks : ℕ → Ω → Fin I → ℝ
  /-- Labour `N_{it}` of energy sector `i`. -/
  Ns : ℕ → Ω → Fin I → ℝ
  /-- Energy `E_{ijt}` of type `j` used in energy sector `i`. -/
  Ein : ℕ → Ω → Fin I → Fin I → ℝ
  /-- Energy `E_{it}` of type `i` produced. -/
  E : ℕ → Ω → Fin I → ℝ
  /-- The remaining exhaustible stock `R_{it}`. -/
  R : ℕ → Ω → Fin I → ℝ

/- Fossil emissions `E^f_τ = ∑_{i < I_g} E_{iτ}` of an energy path `e`. -/
def fossilEmissions {I : ℕ} (Ig : ℕ) (e : ℕ → Fin I → ℝ) (τ : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin I => (i : ℕ) + 1 < Ig), e τ i

variable {Ω : Type*} [MeasurableSpace Ω] {I : ℕ}

/- The carbon stock `S_t` of an allocation in state `ω`. -/
def carbonStock (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I) (t : ℕ) (ω : Ω) : ℝ :=
  M.carbon (fossilEmissions M.Ig fun τ => a.E τ ω) t

/- Final output `Y_t = F_{0t}(K_{0t}, N_{0t}, E_{0t}, S_t)` of an allocation in state `ω`. -/
def output (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I) (t : ℕ) (ω : Ω) : ℝ :=
  M.F0 t ω (a.K0 t ω) (a.N0 t ω) (a.E0 t ω) (carbonStock M a t ω)

/- The constraints of the model: choices at date `t`, the capital `K_{t+1}` saved then included,
use date-`t` information; the initial stocks, the budget, the energy technologies, the exhaustible
stocks, market clearing for capital, labour and each energy type, and nonnegative quantities with
positive consumption. -/
structure IsFeasible (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I) : Prop where
  adapted : ∀ t, Measurable[M.ℱ t] (a.C t) ∧ Measurable[M.ℱ t] (a.K t) ∧
    Measurable[M.ℱ t] (a.K0 t) ∧ Measurable[M.ℱ t] (a.N0 t) ∧ Measurable[M.ℱ t] (a.E0 t) ∧
    Measurable[M.ℱ t] (a.Ks t) ∧ Measurable[M.ℱ t] (a.Ns t) ∧ Measurable[M.ℱ t] (a.Ein t) ∧
    Measurable[M.ℱ t] (a.E t) ∧ Measurable[M.ℱ t] (a.R t)
  saving_adapted : ∀ t, Measurable[M.ℱ t] (a.K (t + 1))
  capital_zero : ∀ ω, a.K 0 ω = M.K₀
  stock_zero : ∀ ω, a.R 0 ω = M.R₀
  budget : ∀ t ω, a.C t ω + a.K (t + 1) ω = output M a t ω + (1 - M.δ) * a.K t ω
  energy : ∀ t ω i, a.E t ω i = M.F t ω i (a.Ks t ω i) (a.Ns t ω i) (a.Ein t ω i) (a.R t ω i)
  energy_nonneg : ∀ t ω i, 0 ≤ a.E t ω i
  stock_succ : ∀ t ω i, a.R (t + 1) ω i = a.R t ω i - a.E t ω i
  stock_nonneg : ∀ t ω i, 0 ≤ a.R (t + 1) ω i
  capital_clear : ∀ t ω, a.K0 t ω + ∑ i, a.Ks t ω i = a.K t ω
  labour_clear : ∀ t ω, a.N0 t ω + ∑ i, a.Ns t ω i = M.N t ω
  energy_clear : ∀ t ω j, a.E t ω j = a.E0 t ω j + ∑ i, a.Ein t ω i j
  consumption_pos : ∀ t ω, 0 < a.C t ω
  inputs_nonneg : ∀ t ω, 0 ≤ a.K0 t ω ∧ 0 ≤ a.N0 t ω ∧ (∀ j, 0 ≤ a.E0 t ω j) ∧
    ∀ i, 0 ≤ a.Ks t ω i ∧ 0 ≤ a.Ns t ω i ∧ ∀ j, 0 ≤ a.Ein t ω i j

/- The discounted utility `∑_{t ≥ 0} β^t U(C_t)` of an allocation in state `ω`. -/
noncomputable def discountedUtility (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I)
    (ω : Ω) : ℝ :=
  ∑' t, M.β ^ t * M.U (a.C t ω)

/- A solution of the planner's problem: a feasible allocation whose expected discounted utility
is well defined and maximizes `𝔼_0 ∑_{t ≥ 0} β^t U(C_t)` among feasible allocations with a
well-defined expected discounted utility. -/
structure IsPlannerSolution (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I) : Prop where
  feasible : IsFeasible M a
  summable : ∀ᵐ ω ∂M.μ, Summable fun t => M.β ^ t * M.U (a.C t ω)
  integrable : Integrable (discountedUtility M a) M.μ
  optimal : ∀ b : Allocation Ω I, IsFeasible M b →
    (∀ᵐ ω ∂M.μ, Summable fun t => M.β ^ t * M.U (b.C t ω)) →
    Integrable (discountedUtility M b) M.μ →
    condExp (M.ℱ 0) M.μ (discountedUtility M b) ≤ᵐ[M.μ]
      condExp (M.ℱ 0) M.μ (discountedUtility M a)

/- The carbon stock at date `t + j` in state `ω` when `h` more units of energy of type `i` are
produced at date `t`. -/
def perturbedCarbonStock (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I) (i : Fin I)
    (t j : ℕ) (ω : Ω) (h : ℝ) : ℝ :=
  M.carbon (fossilEmissions M.Ig fun τ k => a.E τ ω k + if τ = t ∧ k = i then h else 0) (t + j)

/- The carbon sensitivity `∂S_{t+j}/∂E_{it}` in state `ω`. -/
noncomputable def carbonSensitivity (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I)
    (i : Fin I) (t j : ℕ) (ω : Ω) : ℝ :=
  deriv (perturbedCarbonStock M a i t j ω) 0

/- The `j`-th term `β^j (U'(C_{t+j}) / U'(C_t)) (∂F_{0,t+j}/∂S_{t+j}) (∂S_{t+j}/∂E_{it})` of the
marginal externality damage of source `i` at date `t` in state `ω`. -/
noncomputable def externalityTerm (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I)
    (i : Fin I) (t j : ℕ) (ω : Ω) : ℝ :=
  M.β ^ j * (deriv M.U (a.C (t + j) ω) / deriv M.U (a.C t ω)) *
    deriv (M.F0 (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω))
      (carbonStock M a (t + j) ω) *
    carbonSensitivity M a i t j ω

/- `Λ` is the marginal externality damage
`Λ^s_t = -𝔼_t ∑_{j ≥ 0} β^j (U'(C_{t+j}) / U'(C_t)) (∂F_{0,t+j}/∂S_{t+j}) (∂S_{t+j}/∂E_{it})`
of source `i` at date `t`: the derivatives exist with `U'(C_t) ≠ 0`, the series converges almost
surely, its sum is integrable, and `Λ` is minus its conditional expectation given date-`t`
information. -/
def IsMarginalExternalityDamage (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I) (i : Fin I)
    (t : ℕ) (Λ : Ω → ℝ) : Prop :=
  (∀ j, ∀ᵐ ω ∂M.μ, DifferentiableAt ℝ M.U (a.C (t + j) ω) ∧ deriv M.U (a.C t ω) ≠ 0 ∧
    DifferentiableAt ℝ (M.F0 (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω))
      (carbonStock M a (t + j) ω) ∧
    DifferentiableAt ℝ (perturbedCarbonStock M a i t j ω) 0) ∧
  (∀ᵐ ω ∂M.μ, Summable fun j => externalityTerm M a i t j ω) ∧
  Integrable (fun ω => ∑' j, externalityTerm M a i t j ω) M.μ ∧
  Λ =ᵐ[M.μ] -condExp (M.ℱ t) M.μ (fun ω => ∑' j, externalityTerm M a i t j ω)

/- The linear carbon cycle `S_t = S̄ + ∑_{s=0}^{t+T} (1 - d_s) E^f_{t-s}`, with emissions counted
from industrialization at date `-T` and `past k` the fossil emissions at date `-(k + 1)`. -/
def linearCarbonCycle (Sbar : ℝ) (d : ℕ → ℝ) (T : ℕ) (past : ℕ → ℝ) (Ef : ℕ → ℝ) (t : ℕ) :
    ℝ :=
  Sbar + ∑ s ∈ Finset.range (t + T + 1),
    (1 - d s) * if s ≤ t then Ef (t - s) else past (s - t - 1)

/-- Producing `h` more units of a dirty type at date `t` adds `h` to fossil emissions at date
`t` and leaves the other dates alone. -/
private lemma fossilEmissions_add (Ig : ℕ) (e : ℕ → Fin I → ℝ) (i : Fin I)
    (hi : (i : ℕ) + 1 < Ig) (t : ℕ) (h : ℝ) :
    fossilEmissions Ig (fun τ k => e τ k + if τ = t ∧ k = i then h else 0) =
      fun τ => fossilEmissions Ig e τ + if τ = t then h else 0 := by
  funext τ
  simp only [fossilEmissions, Finset.sum_add_distrib]
  congr 1
  by_cases hτ : τ = t
  · simp [hτ, hi]
  · simp [hτ]

/-- The perturbed carbon stock of a dirty source does not depend on the source. -/
private lemma perturbedCarbonStock_dirty (M : MultisectorCarbonEconomy Ω I) (a : Allocation Ω I)
    {i i' : Fin I} (hi : (i : ℕ) + 1 < M.Ig) (hi' : (i' : ℕ) + 1 < M.Ig) :
    perturbedCarbonStock M a i = perturbedCarbonStock M a i' := by
  funext t j ω h
  simp only [perturbedCarbonStock]
  rw [fossilEmissions_add M.Ig _ i hi, fossilEmissions_add M.Ig _ i' hi']

/-- Under the linear carbon cycle, `h` more units of a dirty type at date `t` raise the carbon
stock at date `t + j` by `(1 - d_j) h`. -/
private lemma linearCarbonCycle_add (Ig : ℕ) (Sbar : ℝ) (d : ℕ → ℝ) (T : ℕ) (past : ℕ → ℝ)
    (e : ℕ → Fin I → ℝ) (i : Fin I) (hi : (i : ℕ) + 1 < Ig) (t j : ℕ) (h : ℝ) :
    linearCarbonCycle Sbar d T past
        (fossilEmissions Ig fun τ k => e τ k + if τ = t ∧ k = i then h else 0) (t + j) =
      linearCarbonCycle Sbar d T past (fossilEmissions Ig e) (t + j) + (1 - d j) * h := by
  rw [fossilEmissions_add Ig e i hi t h]
  simp only [linearCarbonCycle]
  rw [add_assoc Sbar, add_right_inj, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (by omega))]
  · have h1 : j ≤ t + j := by omega
    have h2 : t + j - j = t := by omega
    simp only [h1, h2, ↓reduceIte]
    ring
  · intro s _ hs
    by_cases hst : s ≤ t + j
    · have h3 : t + j - s ≠ t := by omega
      simp [hst, h3]
    · simp [hst]

/-- **The marginal externality damage of carbon is the same for all dirty sources.** In the
multisector growth model of Golosov, Hassler, Krusell and Tsyvinski (NBER WP 17348,
Sections 2.1–2.3), let `a` solve the planner's problem. For any two dirty sources `i` and `i'`
(types `i + 1, i' + 1 < I_g`) and every carbon cycle driven by fossil emissions, the carbon
sensitivity `∂S_{t+j}/∂E_{it}` exists exactly when `∂S_{t+j}/∂E_{i't}` does, with the same value,
and `Λ` is the marginal externality damage of `i` at date `t` exactly when it is that of `i'`: one
unit of each dirty energy emits one unit of carbon.

Under the specialized assumptions — logarithmic utility `U = log`, exponential damages
`F_{0t}(K, N, E, S) = e^{-γ_t (S - S̄)} F̃_{0t}(K, N, E)` with `γ_t` time- and state-dependent, and
the linear carbon cycle `S_t - S̄ = ∑_{s=0}^{t+T} (1 - d_s) E^f_{t-s}` with `d_s ∈ [0, 1]` — the
carbon sensitivity `∂S_{t+j}/∂E_{it}` of every dirty source exists and is `1 - d_j`, and `Λ` is its
marginal externality damage
at date `t` exactly when the series `∑_j β^j (C_t / C_{t+j}) γ_{t+j} Y_{t+j} (1 - d_j)` converges
almost surely, its sum is integrable, and almost surely
`Λ = 𝔼_t ∑_j β^j (C_t / C_{t+j}) γ_{t+j} Y_{t+j} (1 - d_j)`. -/
public theorem marginalExternalityDamage_dirty_source (M : MultisectorCarbonEconomy Ω I)
    (a : Allocation Ω I) (ha : IsPlannerSolution M a) :
    (∀ i i' : Fin I, (i : ℕ) + 1 < M.Ig → (i' : ℕ) + 1 < M.Ig →
      (∀ t j ω s, HasDerivAt (perturbedCarbonStock M a i t j ω) s 0 ↔
        HasDerivAt (perturbedCarbonStock M a i' t j ω) s 0) ∧
      ∀ t (Λ : Ω → ℝ),
        IsMarginalExternalityDamage M a i t Λ ↔ IsMarginalExternalityDamage M a i' t Λ) ∧
    ∀ (γ : ℕ → Ω → ℝ) (Sbar : ℝ) (Ftilde : ℕ → Ω → ℝ → ℝ → (Fin I → ℝ) → ℝ) (d : ℕ → ℝ)
      (T : ℕ) (past : ℕ → ℝ), (∀ s, d s ∈ Set.Icc 0 1) → M.U = Real.log →
      (∀ t ω K N E S, M.F0 t ω K N E S = Real.exp (-γ t ω * (S - Sbar)) * Ftilde t ω K N E) →
      M.carbon = linearCarbonCycle Sbar d T past →
      ∀ i : Fin I, (i : ℕ) + 1 < M.Ig →
        (∀ t j ω, HasDerivAt (perturbedCarbonStock M a i t j ω) (1 - d j) 0) ∧
        ∀ t (Λ : Ω → ℝ), IsMarginalExternalityDamage M a i t Λ ↔
          (∀ᵐ ω ∂M.μ, Summable fun j => M.β ^ j * (a.C t ω / a.C (t + j) ω) * γ (t + j) ω *
            output M a (t + j) ω * (1 - d j)) ∧
          Integrable (fun ω => ∑' j, M.β ^ j * (a.C t ω / a.C (t + j) ω) * γ (t + j) ω *
            output M a (t + j) ω * (1 - d j)) M.μ ∧
          Λ =ᵐ[M.μ] condExp (M.ℱ t) M.μ (fun ω => ∑' j, M.β ^ j * (a.C t ω / a.C (t + j) ω) *
            γ (t + j) ω * output M a (t + j) ω * (1 - d j)) := by
  refine ⟨fun i i' hi hi' => ?_, fun γ Sbar Ftilde d T past _ hU hF0 hcarbon i hi => ?_⟩
  · have hp := perturbedCarbonStock_dirty M a hi hi'
    refine ⟨fun t j ω s => by rw [hp], fun t Λ => ?_⟩
    simp only [IsMarginalExternalityDamage, externalityTerm, carbonSensitivity, hp]
  -- The perturbed carbon stock is affine with slope `1 - d_j`.
  have hpert : ∀ t j ω, perturbedCarbonStock M a i t j ω =
      fun h => carbonStock M a (t + j) ω + (1 - d j) * h := by
    intro t j ω
    funext h
    simp only [perturbedCarbonStock, carbonStock, hcarbon]
    exact linearCarbonCycle_add M.Ig Sbar d T past _ i hi t j h
  have hpertD : ∀ t j ω, HasDerivAt (perturbedCarbonStock M a i t j ω) (1 - d j) 0 := by
    intro t j ω
    rw [hpert]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - d j)).const_add
      (carbonStock M a (t + j) ω)
  have hcs : ∀ t j ω, carbonSensitivity M a i t j ω = 1 - d j :=
    fun t j ω => (hpertD t j ω).deriv
  refine ⟨hpertD, fun t Λ => ?_⟩
  -- The damage derivative `∂F_{0,t+j}/∂S_{t+j} = -γ_{t+j} Y_{t+j}`.
  have hF0D : ∀ j ω, HasDerivAt
      (M.F0 (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω))
      (-γ (t + j) ω * output M a (t + j) ω) (carbonStock M a (t + j) ω) := by
    intro j ω
    have hfun : M.F0 (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω) =
        fun S => Real.exp (-γ (t + j) ω * (S - Sbar)) *
          Ftilde (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω) := by
      funext S
      exact hF0 _ _ _ _ _ _
    have hout : output M a (t + j) ω =
        Real.exp (-γ (t + j) ω * (carbonStock M a (t + j) ω - Sbar)) *
          Ftilde (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω) :=
      hF0 _ _ _ _ _ _
    rw [hfun, hout]
    have := ((((hasDerivAt_id' (carbonStock M a (t + j) ω)).sub_const Sbar).const_mul
      (-γ (t + j) ω)).exp).mul_const
        (Ftilde (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω))
    convert this using 1
    ring
  set g : ℕ → Ω → ℝ := fun j ω => M.β ^ j * (a.C t ω / a.C (t + j) ω) * γ (t + j) ω *
    output M a (t + j) ω * (1 - d j) with hg
  have hterm : ∀ j ω, externalityTerm M a i t j ω = -g j ω := by
    intro j ω
    simp only [externalityTerm, hcs, (hF0D j ω).deriv, hU, Real.deriv_log, hg]
    rw [inv_div_inv]
    ring
  have hD : ∀ j, ∀ᵐ ω ∂M.μ, DifferentiableAt ℝ M.U (a.C (t + j) ω) ∧
      deriv M.U (a.C t ω) ≠ 0 ∧
      DifferentiableAt ℝ (M.F0 (t + j) ω (a.K0 (t + j) ω) (a.N0 (t + j) ω) (a.E0 (t + j) ω))
        (carbonStock M a (t + j) ω) ∧
      DifferentiableAt ℝ (perturbedCarbonStock M a i t j ω) 0 := by
    intro j
    refine Filter.Eventually.of_forall fun ω => ⟨?_, ?_, (hF0D j ω).differentiableAt,
      (hpertD t j ω).differentiableAt⟩
    · rw [hU]
      exact Real.differentiableAt_log (ha.feasible.consumption_pos _ _).ne'
    · rw [hU, Real.deriv_log]
      exact inv_ne_zero (ha.feasible.consumption_pos _ _).ne'
  have hsumm : ∀ ω, (Summable fun j => externalityTerm M a i t j ω) ↔
      Summable fun j => g j ω := fun ω => by
    simp only [hterm]
    exact summable_neg_iff
  have hsum : (fun ω => ∑' j, externalityTerm M a i t j ω) = -fun ω => ∑' j, g j ω := by
    funext ω
    simp only [hterm, tsum_neg, Pi.neg_apply]
  have hce : -condExp (M.ℱ t) M.μ (-fun ω => ∑' j, g j ω) =ᵐ[M.μ]
      condExp (M.ℱ t) M.μ (fun ω => ∑' j, g j ω) := by
    filter_upwards [condExp_neg (μ := M.μ) (fun ω => ∑' j, g j ω) (M.ℱ t)] with ω hω
    simp [hω]
  simp only [IsMarginalExternalityDamage, hsum, integrable_neg_iff, hsumm]
  constructor
  · rintro ⟨_, hs, hi, hΛ⟩
    exact ⟨hs, hi, hΛ.trans hce⟩
  · rintro ⟨hs, hi, hΛ⟩
    exact ⟨hD, hs, hi, hΛ.trans hce.symm⟩

end Domains.Economics.EnvironmentalAndResourceEconomics
