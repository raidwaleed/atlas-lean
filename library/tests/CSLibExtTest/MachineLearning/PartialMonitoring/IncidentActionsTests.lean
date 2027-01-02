/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.IncidentActions

/-!
# Tests for the loss rows of actions incident to a neighbouring pair

The examples hold for every game with $k$ actions, $d$ outcomes and a signal alphabet. The first
one holds for every pair of actions, the other two for every pair of neighbours $a, b$ and every
action $c$ incident to the pair whose loss row differs from both $\ell_a$ and $\ell_b$:

* two actions have the same expected loss at every point of the common part of their cells;
* $\ell_c = \alpha \ell_a + (1 - \alpha) \ell_b$ for some $0 < \alpha < 1$, so at every outcome the
  loss of $c$ lies between those of $a$ and $b$;
* the cell of $c$ is $C_a \cap C_b$, and it has affine dimension $d - 2$.
-/

namespace Cslib.MachineLearning.PartialMonitoring.IncidentActionsTest

open Cslib.MachineLearning.PartialMonitoring Matrix

variable {k d : ℕ} {Sig : Type}

/-- In a game, two actions $a, b$ have the same expected loss at every point $u$ of the common part
of their cells: $\langle \ell_a, u \rangle = \langle \ell_b, u \rangle$. -/
example (G : Game k d Sig) (a b : Fin k) (u : Fin d → ℝ) (hu : u ∈ G.cell a ∩ G.cell b) :
    G.loss a ⬝ᵥ u = G.loss b ⬝ᵥ u := by
  have h := G.loss_sub_dotProduct_eq_zero hu
  rw [sub_dotProduct] at h
  linarith

/-- In a game, for neighbours $a, b$ and an action $c$ incident to the pair with
$\ell_c \ne \ell_a$ and $\ell_c \ne \ell_b$, the loss of $c$ at every outcome $i$ lies between
those of $a$ and $b$: $\min(L_{a i}, L_{b i}) \le L_{c i} \le \max(L_{a i}, L_{b i})$. -/
example (G : Game k d Sig) (a b c : Fin k) (hab : G.AreNeighbours a b)
    (hc : c ∈ G.incident a b) (hca : G.loss c ≠ G.loss a) (hcb : G.loss c ≠ G.loss b)
    (i : Fin d) :
    min (G.loss a i) (G.loss b i) ≤ G.loss c i ∧ G.loss c i ≤ max (G.loss a i) (G.loss b i) := by
  obtain ⟨α, hα0, hα1, hl⟩ := G.exists_loss_eq_of_mem_incident hab hc hca hcb
  have h : G.loss c i = α * G.loss a i + (1 - α) * G.loss b i := by
    rw [hl]
    simp
  constructor
  · rw [h]
    rcases le_total (G.loss a i) (G.loss b i) with hle | hle
    · rw [min_eq_left hle]
      nlinarith
    · rw [min_eq_right hle]
      nlinarith
  · rw [h]
    rcases le_total (G.loss a i) (G.loss b i) with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      nlinarith

/-- In a game with $d$ outcomes, for neighbours $a, b$ and an action $c$ incident to the pair with
$\ell_c \ne \ell_a$ and $\ell_c \ne \ell_b$, the cell of $c$ is $C_a \cap C_b$ and has affine
dimension $d - 2$. -/
example (G : Game k d Sig) (a b c : Fin k) (hab : G.AreNeighbours a b)
    (hc : c ∈ G.incident a b) (hca : G.loss c ≠ G.loss a) (hcb : G.loss c ≠ G.loss b) :
    G.cell c = G.cell a ∩ G.cell b ∧
      (Module.finrank ℝ (vectorSpan ℝ (G.cell c)) : ℤ) = d - 2 :=
  ⟨G.cell_eq_inter_of_mem_incident hab hc hca hcb,
    G.finrank_vectorSpan_cell_of_mem_incident hab hc hca hcb⟩

end Cslib.MachineLearning.PartialMonitoring.IncidentActionsTest
