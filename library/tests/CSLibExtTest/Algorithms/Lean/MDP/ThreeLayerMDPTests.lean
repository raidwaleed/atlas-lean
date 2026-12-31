/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ThreeLayerMDP
import Mathlib.Tactic

/-!
# Three-layer decision processes with self-loops: tests

* With one first-layer state and two actions there are $5$ states and $6$ available pairs.
* With the discount $\gamma = 1/2$ and self-loop probability $1/2$ at every pair, the optimal value
  of each second-layer state is $4/3$ and the optimal action value of each first-layer pair is
  $2/3$.
* With the discount $\gamma = 1/2$, $p = 1/2$ and $\varepsilon = 1/32$, the perturbation
  $\alpha = 2 (1 - \gamma p)^2 \varepsilon / \gamma^2$ is $9/64$; with the common self-loop
  probabilities $p = 1/2$ and $p + \alpha = 41/64$, the optimal action values $2/3$ and $64/87$ of a
  first-layer pair differ by $2/29$, more than $2\varepsilon = 1/16$.

Every hypothesis of these examples is proved.
-/

open Cslib.Algorithms.Lean.MarkovDecision CSLibExt.Algorithms.Lean.MDP.ThreeLayerMDP
  ThreeLayerState

example : Fintype.card (ThreeLayerState 1 2) = 5 := by
  rw [card_threeLayerState]

example : (pairs 1 2).card = 6 := by
  rw [card_pairs]

-- The parameter one half.
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- The parameter 41/64.
private noncomputable def raised : unitInterval := ⟨41 / 64, by norm_num, by norm_num⟩

example (z : Fin 1 × Fin 2) :
    optimalValue (threeLayerMDP fun _ : Fin 1 × Fin 2 => half) (1 / 2) (stochastic _)
      (by norm_num) (by norm_num) (layerTwo z) = 4 / 3 := by
  rw [optimalValue_layerTwo]
  simp only [half]
  norm_num

example (x : Fin 1) (a : Fin 2) :
    qValue (threeLayerMDP fun _ : Fin 1 × Fin 2 => half) (1 / 2)
      (optimalValue (threeLayerMDP fun _ => half) (1 / 2) (stochastic _) (by norm_num)
        (by norm_num)) (layerOne x) a = 2 / 3 := by
  rw [(qValue_optimalValue_layerOne _ _ _ x a).2]
  simp only [half]
  norm_num

example (x : Fin 1) (a : Fin 2) :
    2 * (1 / 32 : ℝ) <
      qValue (threeLayerMDP fun _ : Fin 1 × Fin 2 => raised) (1 / 2)
          (optimalValue (threeLayerMDP fun _ => raised) (1 / 2) (stochastic _) (by norm_num)
            (by norm_num)) (layerOne x) a -
        qValue (threeLayerMDP fun _ : Fin 1 × Fin 2 => half) (1 / 2)
          (optimalValue (threeLayerMDP fun _ => half) (1 / 2) (stochastic _) (by norm_num)
            (by norm_num)) (layerOne x) a :=
  two_mul_lt_qValue_sub (by norm_num) (by norm_num) (p := 1 / 2) (by norm_num) rfl
    (by simp only [raised]; norm_num)

example (x : Fin 1) (a : Fin 2) :
    qValue (threeLayerMDP fun _ : Fin 1 × Fin 2 => raised) (1 / 2)
        (optimalValue (threeLayerMDP fun _ => raised) (1 / 2) (stochastic _) (by norm_num)
          (by norm_num)) (layerOne x) a -
      qValue (threeLayerMDP fun _ : Fin 1 × Fin 2 => half) (1 / 2)
        (optimalValue (threeLayerMDP fun _ => half) (1 / 2) (stochastic _) (by norm_num)
          (by norm_num)) (layerOne x) a = 2 / 29 := by
  rw [(qValue_optimalValue_layerOne _ _ _ x a).2, (qValue_optimalValue_layerOne _ _ _ x a).2]
  simp only [half, raised]
  norm_num
