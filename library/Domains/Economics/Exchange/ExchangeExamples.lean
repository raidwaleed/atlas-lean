/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FirstWelfare
import Domains.Economics.Consumer.BudgetSetCompact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two inefficient exchange equilibria

The agents are A and B, indexed by `0` and `1`. We use `ExchangeEconomy` and its
Walrasian equilibrium predicate from `Domains.Economics.FirstWelfare`. In the first
example an agent's demand is evaluated with the other bundle fixed, but the Pareto
comparison evaluates each allocation with its own externality. The second example has
own-bundle preferences and violates local nonsatiation.
-/

open MathlibExt.Economics

noncomputable section

namespace Domains.Economics.ExchangeExamples

local notation "Bundle" => Fin 2 → ℝ

/-- The endowments are `(1,0)` and `(0,1)`. For unilateral choices at allocation `x`,
A values the sum of the two goods, and B values the sum less three times A's consumption
of the second good. Thus `(externalEconomy x).utility i z` evaluates the deviation in
which agent `i` takes `z` and the other agent keeps their bundle in `x`. -/
@[expose] public def externalEconomy (x : Fin 2 → Bundle) : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![1, 0], ![0, 1]]
  utility := ![fun z => z 0 + z 1, fun z => z 0 + z 1 - 3 * x 0 1]

private theorem swapped_equilibrium :
    let x : Fin 2 → Bundle := ![![0, 1], ![1, 0]]
    (externalEconomy x).IsWalrasianEquilibrium ![1, 1] x ∧
      (∑ i, x i) = ∑ i, (externalEconomy x).endowment i := by
  intro x
  have hclear : ∑ i, x i = ∑ i, (externalEconomy x).endowment i := by
    simp only [x, externalEconomy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact add_comm _ _
  have hx (i) : 0 ≤ x i := by
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [x]
  refine ⟨⟨?_, ?_, ⟨hx, hclear.le⟩, fun j _ => congrFun hclear j, ?_⟩, hclear⟩
  · intro j
    fin_cases j <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this
  · intro i
    refine ⟨⟨hx i, ?_⟩, ?_⟩
    · fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, externalEconomy, x]
    · intro z hz
      have h := hz.2
      fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, externalEconomy, x] at h ⊢ <;>
        exact h

/-- **A consumption externality can make a competitive equilibrium Pareto inefficient.**
At prices `(1,1)` the agents swap their endowments `(1,0)` and `(0,1)`. Both markets
clear, and both agents spend their full wealth of one on an optimal bundle with the
other bundle held fixed. A values the sum of both goods, while B values their own sum
less three times A's second quantity. B strictly prefers A consuming nothing to A consuming
`(0,1)` when B keeps `(1,0)`. Returning to the feasible endowment allocation changes utilities
from `(1,−2)` to `(1,1)`, leaving A indifferent and strictly improving B's utility.

Source: derived here. The ATLAS page *A consumption externality can make a competitive
equilibrium Pareto inefficient* credits *Examples where a competitive equilibrium is not
Pareto optimal* (revision `752a224cc55d`, line 3) for the economy and conventions. -/
public theorem externality_inefficient :
    let p : Bundle := ![1, 1]
    let x : Fin 2 → Bundle := ![![0, 1], ![1, 0]]
    let y : Fin 2 → Bundle := ![![1, 0], ![0, 1]]
    let E := externalEconomy x
    let u := fun (z : Fin 2 → Bundle) (i : Fin 2) => (externalEconomy z).utility i (z i)
    E.IsWalrasianEquilibrium p x ∧ (∑ i, x i) = ∑ i, E.endowment i ∧
    (∀ i, p ⬝ᵥ x i = 1 ∧ p ⬝ᵥ E.endowment i = 1) ∧
    u x 1 < u ![0, x 1] 1 ∧ (u x 0, u x 1) = (1, -2) ∧
    E.IsFeasible y ∧ (u y 0, u y 1) = (1, 1) ∧ u x 0 ≤ u y 0 ∧ u x 1 < u y 1 := by
  intro p x y E u
  refine ⟨swapped_equilibrium.1, swapped_equilibrium.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, p, E, externalEconomy, x]
  · norm_num [u, x, externalEconomy]
  · norm_num [u, x, externalEconomy]
  · refine ⟨?_, le_rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [y]
  · norm_num [u, y, externalEconomy]
  · norm_num [u, x, y, externalEconomy]
  · norm_num [u, x, y, externalEconomy]

/-- A owns `(2,2)` and values each good only up to the first unit. B owns nothing
and values the sum of the quantities. -/
@[expose] public def satiatedEconomy : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![2, 2], 0]
  utility := ![fun z => min (z 0) 1 + min (z 1) 1, fun z => z 0 + z 1]

private theorem cap (z : Bundle) : satiatedEconomy.utility 0 z ≤ 2 := by
  change min (z 0) 1 + min (z 1) 1 ≤ 2
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq one_add_one_eq_two

private theorem satiation (z : Bundle) (h₀ : 1 ≤ z 0) (h₁ : 1 ≤ z 1) :
    satiatedEconomy.utility 0 z = 2 := by
  change min (z 0) 1 + min (z 1) 1 = 2
  rw [min_eq_right h₀, min_eq_right h₁, one_add_one_eq_two]

private theorem endowment_equilibrium (p : Bundle) (hp : ∀ j, 0 < p j) :
    satiatedEconomy.IsWalrasianEquilibrium p satiatedEconomy.endowment := by
  have hx (i) : 0 ≤ satiatedEconomy.endowment i := by
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [satiatedEconomy]
  refine ⟨fun j => (hp j).le, fun h => (hp 0).ne' (congrFun h 0), ⟨hx, le_rfl⟩,
    fun _ _ => rfl, fun i => ⟨⟨hx i, le_rfl⟩, ?_⟩⟩
  intro z hz
  fin_cases i
  · exact (cap z).trans_eq (satiation _ one_le_two one_le_two).symm
  · have hbudget : z ∈ Consumer.nonnegBudgetSet p 0 := by
      have h : p ⬝ᵥ z ≤ p ⬝ᵥ (0 : Bundle) := hz.2
      rw [dotProduct_zero] at h
      exact ⟨hz.1, h⟩
    have hbound := Consumer.nonnegBudgetSet_subset_Icc hp hbudget
    have he : z = 0 := le_antisymm (fun j => by simpa using hbound.2 j) hbound.1
    subst z
    exact le_rfl

/-- **Satiation can make a Walrasian equilibrium Pareto inefficient.** Agent A owns `(2,2)`
and values a bundle `z` at `min(z₁,1) + min(z₂,1)`. Agent B owns `(0,0)` and values the
sum of the two goods. A attains the global maximum of two at every bundle at least `(1,1)`
coordinatewise, so A's utility is not locally nonsatiated on the nonnegative orthant.
For every pair of strictly positive prices, the endowment allocation clears both markets
and is a Walrasian equilibrium. Splitting each good equally is feasible and raises the
utility pair from `(2,0)` to `(2,2)`, so the equilibrium is not Pareto efficient. The
hypothesis `_hz` restricts the cap to consumption bundles, although each minimum is bounded
by one even for negative quantities.

Source: derived here. The ATLAS page *Satiation can make a Walrasian equilibrium Pareto
inefficient* credits *Examples where a competitive equilibrium is not Pareto optimal*
(revision `752a224cc55d`, line 5) for the economy and conventions. -/
public theorem satiated_inefficient :
    let E := satiatedEconomy
    let x := E.endowment
    let y : Fin 2 → Bundle := fun _ => ![1, 1]
    (∀ (z : Bundle) (_hz : 0 ≤ z), E.utility 0 z ≤ 2) ∧
    (∀ z : Bundle, 1 ≤ z 0 → 1 ≤ z 1 → E.utility 0 z = 2) ∧
    ¬ Consumer.LocallyNonsatiated (E.utility 0) {z | 0 ≤ z} ∧
    (∀ p : Bundle, 0 < p 0 → 0 < p 1 → E.IsWalrasianEquilibrium p x) ∧
    (E.utility 0 (x 0), E.utility 1 (x 1)) = (2, 0) ∧
    E.IsFeasible y ∧ (∑ i, y i) = ∑ i, E.endowment i ∧
    (E.utility 0 (y 0), E.utility 1 (y 1)) = (2, 2) ∧
    E.utility 0 (x 0) ≤ E.utility 0 (y 0) ∧ E.utility 1 (x 1) < E.utility 1 (y 1) ∧
    ¬ E.IsParetoEfficient x := by
  intro E x y
  have hy (i) : 0 ≤ y i := by
    intro j
    fin_cases j <;> norm_num [y]
  have hclear : ∑ i, y i = ∑ i, E.endowment i := by
    ext j
    fin_cases j <;> norm_num [Fin.sum_univ_two, y, E, satiatedEconomy]
  have hfeas : E.IsFeasible y := ⟨hy, hclear.le⟩
  have hx : (E.utility 0 (x 0), E.utility 1 (x 1)) = (2, 0) := by
    norm_num [E, x, satiatedEconomy]
  have hu : (E.utility 0 (y 0), E.utility 1 (y 1)) = (2, 2) := by
    norm_num [E, y, satiatedEconomy]
  have hA : E.utility 0 (x 0) ≤ E.utility 0 (y 0) :=
    ((Prod.mk.inj hx).1.trans (Prod.mk.inj hu).1.symm).le
  have hB : E.utility 1 (x 1) < E.utility 1 (y 1) := by
    rw [(Prod.mk.inj hx).2, (Prod.mk.inj hu).2]
    norm_num
  refine ⟨fun z _ => cap z, satiation, ?_, ?_, hx, hfeas, hclear, hu, hA, hB, ?_⟩
  · intro h
    obtain ⟨z, _, _, hz⟩ := h (y 0) (hy 0) 1 zero_lt_one
    exact (cap z).not_gt (by rw [← (Prod.mk.inj hu).1]; exact hz)
  · intro p hp hq
    exact endowment_equilibrium p (by intro j; fin_cases j <;> assumption)
  · intro h
    refine h.2 ⟨y, hfeas, ?_, 1, hB⟩
    intro i
    fin_cases i
    · exact hA
    · exact hB.le

end Domains.Economics.ExchangeExamples
