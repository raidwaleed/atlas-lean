/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.HultenTheorem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith

/-!
# Tests for Hulten's theorem

* One good and one factor. The production primitive is $F(l, x) = l$, so gross output at technology
  $A$ is $A l$; final demand is `D(c) = c`, the factor supply is one, and the selection takes price
  `1`, wage `A`, no intermediate input and consumption `A` at each admitted technology `A`. This is
  an efficient production economy. At the technology vector `A = 1` its selected output `Y(A) = A`
  is positive and differentiable, nominal GDP is `1`, and the selected gross output and consumption,
  both `A`, are continuous, so every hypothesis of `WantedExt.Economics.hulten` holds. The example
  applies `hulten` and computes the selected Domar weight to obtain
  $\partial \log Y / \partial \log A_0 = 1$.
-/

namespace DomainsTest.Economics.HultenTheorem

open WantedExt.Economics
open scoped NNReal Topology

-- The production primitive is `F(l, x) = l`, so gross output at technology `A` is `A * l`; final
-- demand is consumption, and the factor supply is one.
private def linearPrimitives : ProductionEconomyPrimitives 1 1 where
  supply _ := 1
  production _ l _ := l 0
  demand c := c 0

-- The selected allocation at technology `A`: price `1`, wage `A`, labor `1`, no intermediate
-- input, output and consumption `A`.
private noncomputable def linearAllocation (A : Fin 1 → ℝ) : ProductionEconomyAllocation 1 1 where
  price _ := 1
  wage _ := A 0
  factor _ _ := 1
  intermediate _ _ := 0
  grossOutput _ := (A 0).toNNReal
  consumption _ := (A 0).toNNReal
  profit _ := 0
  aggregateOutput := ((A 0).toNNReal : ℝ)
  domarWeight _ := 1 * ((A 0).toNNReal : ℝ) / ∑ _j : Fin 1, 1 * ((A 0).toNNReal : ℝ)

private theorem linearEquilibrium (A : Fin 1 → ℝ) (hA : 0 < A 0) :
    CompetitiveProductionEquilibrium linearPrimitives A (linearAllocation A) where
  technology_pos i := by rw [Subsingleton.elim i 0]; exact hA
  production_eq i := by
    rw [Subsingleton.elim i 0]
    simp [linearAllocation, linearPrimitives, Real.coe_toNNReal _ hA.le]
  profit_eq i := by simp [linearAllocation, Real.coe_toNNReal _ hA.le]
  firm_max i := by
    rintro ⟨l, x⟩ -
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [Set.mem_ofPred_eq, productionProfit, linearAllocation, linearPrimitives,
      Fin.sum_univ_one, NNReal.coe_one, NNReal.coe_zero]
    have hx : (0 : ℝ) ≤ (x 0 : ℝ) := (x 0).2
    linarith
  budget_eq := by simp [linearAllocation, linearPrimitives, Real.coe_toNNReal _ hA.le]
  household_max := by
    intro c hc
    simp only [Set.mem_ofPred_eq, linearAllocation, linearPrimitives, Fin.sum_univ_one, one_mul,
      NNReal.coe_one, mul_one, add_zero] at hc
    change c 0 ≤ (A 0).toNNReal
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hA.le, hc]
  goods_clear i := by simp [linearAllocation]
  factors_clear f := by simp [linearAllocation, linearPrimitives]
  aggregateOutput_eq := rfl
  domarWeight_eq i := rfl

-- An admitted technology vector is positive.
private theorem pos_of_mem {A : Fin 1 → ℝ} (hA : A ∈ equilibriumTechnologies linearPrimitives) :
    0 < A 0 :=
  let ⟨_, h⟩ := hA
  h.technology_pos 0

-- The economy: the selection above, with output its aggregate output and steady state `1`.
private noncomputable def linearEconomy : (efficientProductionEconomy 1 1).1 :=
  ⟨{ primitives := linearPrimitives
     equilibrium := fun A => linearAllocation A.val
     output := fun A => (linearAllocation A.val).aggregateOutput
     steadyState := fun _ => 1 },
    fun _ => by simp [linearPrimitives], fun _ _ _ _ => rfl, fun _ _ => rfl,
    fun A => linearEquilibrium A.val (pos_of_mem A.2),
    fun A l x c hprod hfac => by
      have ha := pos_of_mem A.2
      have h1 := hprod 0
      have h2 := hfac 0
      simp only [linearPrimitives, Fin.sum_univ_one] at h1 h2
      change c 0 ≤ (A.val 0).toNNReal
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha.le]
      rw [← h2, NNReal.coe_one, mul_one, NNReal.coe_add] at h1
      have hx : (0 : ℝ) ≤ (x 0 0 : ℝ) := (x 0 0).2
      linarith,
    fun _ => rfl, ⟨linearAllocation _, linearEquilibrium _ one_pos⟩, rfl⟩

private theorem mem_of_pos {A : Fin 1 → ℝ} (hA : 0 < A 0) :
    A ∈ equilibriumTechnologies linearEconomy.1.primitives :=
  ⟨linearAllocation A, linearEquilibrium A hA⟩

private theorem one_mem : (fun _ : Fin 1 => (1 : ℝ)) ∈
    equilibriumTechnologies linearEconomy.1.primitives :=
  mem_of_pos one_pos

-- Near `1`, every technology vector is positive.
private theorem eventually_pos : ∀ᶠ A' in 𝓝 (fun _ : Fin 1 => (1 : ℝ)), 0 < A' 0 :=
  (continuous_apply 0).continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < 1 from one_pos))

open Classical in
example : deriv (fun s => Real.log ((fun A' =>
      if h : A' ∈ equilibriumTechnologies linearEconomy.1.primitives
      then linearEconomy.1.output ⟨A', h⟩ else 0)
      (Function.update (fun _ : Fin 1 => (1 : ℝ)) 0 (Real.exp s)))) (Real.log 1) = 1 := by
  have hcoord : ∀ A' : Fin 1 → ℝ, 0 < A' 0 → ((A' 0).toNNReal : ℝ) = A' 0 :=
    fun A' h => Real.coe_toNNReal _ h.le
  have hout : (fun A' => if h : A' ∈ equilibriumTechnologies linearEconomy.1.primitives
      then linearEconomy.1.output ⟨A', h⟩ else 0) =ᶠ[𝓝 (fun _ : Fin 1 => (1 : ℝ))]
      fun A' => A' 0 := by
    filter_upwards [eventually_pos] with A' hA'
    rw [dite_eq_left (mem_of_pos hA')]
    exact hcoord A' hA'
  have hvec : ∀ A' : Fin 1 → ℝ, 0 < A' 0 → (fun _ : Fin 1 => ((A' 0).toNNReal : ℝ)) =
      fun _ => A' 0 := fun A' h => funext fun _ => hcoord A' h
  have hy : ContinuousAt (fun A' => if h : A' ∈ equilibriumTechnologies linearEconomy.1.primitives
      then (fun j => ((linearEconomy.1.equilibrium ⟨A', h⟩).grossOutput j : ℝ)) else 0)
      (fun _ => 1) := by
    refine ContinuousAt.congr (f := fun A' : Fin 1 → ℝ => fun _ : Fin 1 => A' 0)
      (continuous_pi fun _ => continuous_apply 0).continuousAt ?_
    filter_upwards [eventually_pos] with A' hA'
    rw [dite_eq_left (mem_of_pos hA')]
    exact (hvec A' hA').symm
  have hc : ContinuousAt (fun A' => if h : A' ∈ equilibriumTechnologies linearEconomy.1.primitives
      then (fun j => ((linearEconomy.1.equilibrium ⟨A', h⟩).consumption j : ℝ)) else 0)
      (fun _ => 1) := by
    refine ContinuousAt.congr (f := fun A' : Fin 1 → ℝ => fun _ : Fin 1 => A' 0)
      (continuous_pi fun _ => continuous_apply 0).continuousAt ?_
    filter_upwards [eventually_pos] with A' hA'
    rw [dite_eq_left (mem_of_pos hA')]
    exact (hvec A' hA').symm
  have hdiff := (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 1) (fun _ : Fin 1 => (1 : ℝ))
    ).congr_of_eventuallyEq hout
  have hY : 0 < linearEconomy.1.output ⟨fun _ => 1, one_mem⟩ := by
    change 0 < (((1 : ℝ)).toNNReal : ℝ)
    simp
  have hGDP : 0 < ∑ j, (linearEconomy.1.equilibrium ⟨fun _ => 1, one_mem⟩).price j *
      ((linearEconomy.1.equilibrium ⟨fun _ => 1, one_mem⟩).consumption j : ℝ) := by
    change 0 < ∑ _j : Fin 1, (1 : ℝ) * (((1 : ℝ)).toNNReal : ℝ)
    simp
  have h := hulten linearEconomy (fun _ => 1) one_mem hY hdiff hGDP hy hc 0
  refine h.trans ?_
  change 1 * (((1 : ℝ)).toNNReal : ℝ) / ∑ _j : Fin 1, 1 * (((1 : ℝ)).toNNReal : ℝ) = 1
  simp

end DomainsTest.Economics.HultenTheorem
