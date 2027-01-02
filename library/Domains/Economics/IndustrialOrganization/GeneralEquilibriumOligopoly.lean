/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# General equilibrium oligopoly with shareholder representation

A finite number of firms hire workers and sell one consumer good. Their owners hold shares of the
firms, and each firm maximizes its own real profit plus, with a weight that depends on how
diversified the owners are, the real profits of the other firms. The firms take into account how
their labor demands change the wage and the price in general equilibrium.

## Main definition

* `Economy.IsCournotWalrasEquilibrium`: the Cournot–Walras equilibria with shareholder
  representation.

## Implementation notes

The mass of workers is the unit interval with Lebesgue measure. All owners of a group have the same
wealth and so the same consumption, which is given by one number for each group. The auxiliary
definitions have no docstrings: the docstring of `Economy.IsCournotWalrasEquilibrium` describes
them.

## References

* J. Azar and X. Vives, *General equilibrium oligopoly and ownership structure*, Econometrica 89(3)
  (2021), 999–1048, Section 3 (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.GeneralEquilibriumOligopoly

open MeasureTheory Set unitInterval

-- The data of an economy with `J` firms: the hours `T` of a worker, the workers' utility `U C L` of
-- the consumption `C` and the labor supply `L`, the production function `F` and the diversification
-- parameter `φ`.
structure Economy (J : ℕ) where
  T : ℝ
  U : ℝ → ℝ → ℝ
  F : ℝ → ℝ
  φ : ℝ
  J_pos : 0 < J
  T_pos : 0 < T
  continuousOn_U : ContinuousOn (Function.uncurry U) (Ici 0 ×ˢ Icc 0 T)
  contDiffOn_U : ContDiffOn ℝ 2 (Function.uncurry U) (Ioi 0 ×ˢ Ioo 0 T)
  U_C_pos : ∀ C ∈ Ioi (0 : ℝ), ∀ L ∈ Ioo 0 T, 0 < deriv (fun x => U x L) C
  U_L_neg : ∀ C ∈ Ioi (0 : ℝ), ∀ L ∈ Ioo 0 T, deriv (U C) L < 0
  U_CC_neg : ∀ C ∈ Ioi (0 : ℝ), ∀ L ∈ Ioo 0 T, deriv (fun x => deriv (fun x' => U x' L) x) C < 0
  U_LL_neg : ∀ C ∈ Ioi (0 : ℝ), ∀ L ∈ Ioo 0 T, deriv (fun y => deriv (U C) y) L < 0
  U_CL_nonpos : ∀ C ∈ Ioi (0 : ℝ), ∀ L ∈ Ioo 0 T, deriv (fun y => deriv (fun x => U x y) C) L ≤ 0
  contDiffOn_F : ContDiffOn ℝ 2 F (Ici 0)
  F_deriv_pos : ∀ L ∈ Ici (0 : ℝ), 0 < derivWithin F (Ici 0) L
  F_zero_nonneg : 0 ≤ F 0
  φ_mem : φ ∈ Icc (0 : ℝ) 1

namespace Economy

variable {J : ℕ} (E : Economy J)

-- The profit of a firm that hires `l` at the wage `w` and the price `p`.
def profit (w p l : ℝ) : ℝ := p * E.F l - w * l

-- The financial wealth of an owner of group `j` when the firms hire `L`.
noncomputable def wealth (w p : ℝ) (L : Fin J → ℝ) (j : Fin J) : ℝ :=
  J * (1 - E.φ + E.φ / J) * E.profit w p (L j) +
    ∑ k ∈ Finset.univ.erase j, E.φ * E.profit w p (L k)

-- The plan vectors that the workers' hours allow.
def plans : Set (Fin J → ℝ) := {L | (∀ j, 0 ≤ L j) ∧ ∑ j, L j ≤ E.T}

-- The consumption `c` and the labor supply `l` are an optimal choice of a worker.
def IsWorkerOptimal (w p c l : ℝ) : Prop :=
  (0 ≤ c ∧ l ∈ Icc 0 E.T ∧ p * c ≤ w * l) ∧
    ∀ c' l', 0 ≤ c' → l' ∈ Icc 0 E.T → p * c' ≤ w * l' → E.U c' l' ≤ E.U c l

-- An allocation: the workers' consumption and labor supply, and the consumption of the owners of
-- each group.
structure Allocation (J : ℕ) where
  workerConsumption : I → ℝ
  labor : I → ℝ
  ownerConsumption : Fin J → ℝ

-- The conditions of a competitive equilibrium for the labor demands `L`.
def IsCompetitiveEquilibrium (L : Fin J → ℝ) (w p : ℝ) (a : Allocation J) : Prop :=
  0 ≤ w ∧ 0 < p ∧
    (∀ i, E.IsWorkerOptimal w p (a.workerConsumption i) (a.labor i)) ∧
    (∀ j, a.ownerConsumption j = E.wealth w p L j / p) ∧
    Integrable a.labor ∧ Integrable a.workerConsumption ∧
    ∫ i, a.labor i = ∑ j, L j ∧
    (∫ i, a.workerConsumption i) + (1 / J : ℝ) * ∑ j, a.ownerConsumption j = ∑ j, E.F (L j)

-- Prices for every plan vector that form a competitive equilibrium with some allocation.
def IsPriceFunction (W P : (Fin J → ℝ) → ℝ) : Prop :=
  ∀ L ∈ E.plans, ∃ a, E.IsCompetitiveEquilibrium L (W L) (P L) a

-- The weight of the other firms' profits.
noncomputable def lam : ℝ :=
  (2 - E.φ) * E.φ / ((1 - E.φ) ^ 2 * J + (2 - E.φ) * E.φ)

-- The objective of firm `j`.
noncomputable def objective (W P : (Fin J → ℝ) → ℝ) (L : Fin J → ℝ) (j : Fin J) : ℝ :=
  E.profit (W L) (P L) (L j) / P L +
    E.lam * ∑ k ∈ Finset.univ.erase j, E.profit (W L) (P L) (L k) / P L

/-- **General equilibrium oligopoly with shareholder representation.** There are a unit mass of
workers, a unit mass of owners, $J \ge 1$ firms, a consumer good with price $p$, and leisure with
price $w$. Each worker has $T > 0$ hours, no other assets, and the utility $U(C, L)$ of the
consumption $C \ge 0$ and the labor supply $L \in [0, T]$. The function $U$ is continuous there,
and for $C > 0$ and $0 < L < T$ it is twice continuously differentiable with $U_C > 0$, $U_L < 0$,
$U_{CC} < 0$, $U_{LL} < 0$ and $U_{CL} \le 0$. The owners are divided uniformly into $J$ groups.
With the diversification parameter $\phi \in [0, 1]$, the owners of group $j$ hold the share $1 -
\phi + \phi / J$ of firm $j$ and the share $\phi / J$ of each other firm, and value only
consumption. A firm that hires $L$ produces $F(L)$, where $F$ is twice continuously differentiable
on $[0, \infty)$, one-sided at $0$, with $F' > 0$ and $F(0) \ge 0$. Firm $j$ hires $L_j$ and earns
$\pi_j = p F(L_j) - w L_j$, and an owner of group $j$ has the wealth

$$W_j = J \Bigl(1 - \phi + \frac{\phi}{J}\Bigr) \pi_j + \sum_{k \ne j} \phi\, \pi_k.$$

A plan vector is a vector $(L_1, \dots, L_J)$ with $L_j \ge 0$ and $\sum_j L_j \le T$. A competitive
equilibrium relative to it consists of prices $w \ge 0$ and $p > 0$ and an allocation such that the
consumption $C_i$ and the labor supply $L_i$ of each worker $i$ maximize $U$ subject to $C_i \ge 0$,
$p C_i \le w L_i$ and $L_i \in [0, T]$, each owner of group $j$ consumes $W_j / p$, the workers'
consumption and labor supply are integrable, total labor supply equals $\sum_j L_j$, and the total
consumption of workers and owners equals $\sum_j F(L_j)$. A price function $(W(\cdot), P(\cdot))$
assigns to every plan vector $L$ prices that, with some allocation, form a competitive equilibrium
relative to $L$.

A Cournot–Walras equilibrium with shareholder representation is a price function, an allocation and
a plan vector $L^*$ such that the prices $W(L^*)$ and $P(L^*)$ and the allocation are a competitive
equilibrium relative to $L^*$, and no firm $j$ gains by another labor demand $L_j$ for which
$(L_j, L^*_{-j})$ is a plan vector, where firm $j$ receives at the plan vector $L$

$$\frac{\pi_j}{p} + \lambda \sum_{k \ne j} \frac{\pi_k}{p}, \qquad
\lambda = \frac{(2 - \phi) \phi}{(1 - \phi)^2 J + (2 - \phi) \phi},$$

with $p = P(L)$, $w = W(L)$ and $\pi_k = p F(L_k) - w L_k$.

Source: [J. Azar and X. Vives, *General equilibrium oligopoly and ownership structure* (Section 3.1,
and Section 3.2 with Definitions 1 and 2)](https://doi.org/10.3982/ECTA17906) (not read;
unverified). -/
def IsCournotWalrasEquilibrium (W P : (Fin J → ℝ) → ℝ) (a : Allocation J) (L : Fin J → ℝ) :
    Prop :=
  E.IsPriceFunction W P ∧ L ∈ E.plans ∧ E.IsCompetitiveEquilibrium L (W L) (P L) a ∧
    ∀ j, ∀ l : ℝ, Function.update L j l ∈ E.plans →
      E.objective W P (Function.update L j l) j ≤ E.objective W P L j

end Economy

end Domains.Economics.GeneralEquilibriumOligopoly
