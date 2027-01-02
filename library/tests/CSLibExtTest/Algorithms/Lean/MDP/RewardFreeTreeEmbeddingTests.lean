/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.RewardFreeTreeEmbedding

/-!
# Tests for the binary-tree embedding for reward-free exploration

* In the tree of depth $1$ with two actions: from the root the first action leads surely to the
  left leaf and the second to the right leaf; a leaf leads to the common absorbing states with its
  transition probabilities; the absorbing states stay in place.
* In the tree of depth $2$: from the inner vertex $(1, 1)$ the two actions lead to $(2, 2)$ and
  $(2, 3)$.
* The reward of the leaf $x = 1$ in depth $1$: $1$ at that leaf, $0$ at the other leaf and at the
  root, $\nu_s$ at the absorbing state $s$.
* The decision process has at every stage the transitions and the reward above.
* At depth $1$ and horizon $3$ the family condition is $\lvert q_x(s, a) - 1/4 \rvert \le 1/48$; at
  horizon $0$ it asks for the uniform law; with no action it always holds.
* With one action every move at the root goes left; at depth $0$ the root is a leaf.

The examples assume nothing beyond their transition probabilities and rewards.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.RewardFreeTreeEmbeddingTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.RewardFreeSingleState
open Cslib.Algorithms.Lean.MarkovDecision.RewardFreeTreeEmbedding

/-- The root, a leaf and an absorbing state at depth $1$. -/
example (q : Fin (2 ^ 1) → Fin 2 → PMF (Fin (2 * 2 ^ 1))) (x : Fin (2 ^ 1)) (a : Fin 2)
    (s : Fin (2 * 2 ^ 1)) :
    treeTrans q (.inl ⟨0, 0⟩) 0 = PMF.pure (.inl ⟨1, 0⟩) ∧
      treeTrans q (.inl ⟨0, 0⟩) 1 = PMF.pure (.inl ⟨1, 1⟩) ∧
      treeTrans q (.inl ⟨1, x⟩) a = (q x a).map Sum.inr ∧
      treeTrans q (.inr s) a = PMF.pure (.inr s) := by
  refine ⟨by simp [treeTrans], by simp [treeTrans], by simp [treeTrans], rfl⟩

/-- An inner vertex at depth $2$. -/
example (q : Fin (2 ^ 2) → Fin 2 → PMF (Fin (2 * 2 ^ 2))) :
    treeTrans q (.inl ⟨1, 1⟩) 0 = PMF.pure (.inl ⟨2, 2⟩) ∧
      treeTrans q (.inl ⟨1, 1⟩) 1 = PMF.pure (.inl ⟨2, 3⟩) := by
  constructor <;> simp [treeTrans]

/-- The four cases of the reward. -/
example (ν : Fin (2 * 2 ^ 1) → ℝ) (a : Fin 2) (s : Fin (2 * 2 ^ 1)) :
    treeReward (A := 2) (1 : Fin (2 ^ 1)) ν (.inl ⟨1, 1⟩) a = 1 ∧
      treeReward (A := 2) (1 : Fin (2 ^ 1)) ν (.inl ⟨1, 0⟩) a = 0 ∧
      treeReward (A := 2) (1 : Fin (2 ^ 1)) ν (.inl ⟨0, 0⟩) a = 0 ∧
      treeReward (A := 2) (1 : Fin (2 ^ 1)) ν (.inr s) a = ν s := by
  refine ⟨by simp [treeReward], by simp [treeReward], by simp [treeReward], rfl⟩

/-- The two projections of the decision process. -/
example {d H A : ℕ} (q : Fin (2 ^ d) → Fin A → PMF (Fin (2 * 2 ^ d))) (x : Fin (2 ^ d))
    (ν : Fin (2 * 2 ^ d) → ℝ) (hν : ∀ s, ν s ∈ Set.Icc (0 : ℝ) 1) (h : Fin H) :
    (treeMDP d H q x ν hν).reward h = treeReward x ν ∧
      (treeMDP d H q x ν hν).trans h = treeTrans q :=
  ⟨rfl, rfl⟩

/-- Depth $1$ and horizon $3$. -/
example {A : ℕ} (q : Fin (2 ^ 1) → Fin A → PMF (Fin (2 * 2 ^ 1))) :
    IsTreeHardFamily 1 3 q ↔ ∀ x s a, |(q x a s).toReal - 1 / 4| ≤ 1 / 48 := by
  simp only [IsTreeHardFamily, IsHardFamily]
  norm_num

/-- Horizon $0$ asks for the uniform law. -/
example {d A : ℕ} (q : Fin (2 ^ d) → Fin A → PMF (Fin (2 * 2 ^ d))) :
    IsTreeHardFamily d 0 q ↔ ∀ x s a, (q x a s).toReal = 1 / (2 * 2 ^ d) := by
  simp [IsTreeHardFamily, IsHardFamily, sub_eq_zero]

/-- With no action the condition always holds. -/
example {d H : ℕ} (q : Fin (2 ^ d) → Fin 0 → PMF (Fin (2 * 2 ^ d))) : IsTreeHardFamily d H q :=
  fun _ _ a ↦ a.elim0

/-- With one action the root moves left; at depth $0$ the root is a leaf. -/
example (q : Fin (2 ^ 1) → Fin 1 → PMF (Fin (2 * 2 ^ 1)))
    (q₀ : Fin (2 ^ 0) → Fin 2 → PMF (Fin (2 * 2 ^ 0))) (a : Fin 2) :
    treeTrans q (.inl ⟨0, 0⟩) 0 = PMF.pure (.inl ⟨1, 0⟩) ∧
      treeTrans q₀ (.inl ⟨0, 0⟩) a = (q₀ 0 a).map Sum.inr := by
  constructor <;> simp [treeTrans]

end CSLibExtTest.Algorithms.Lean.MDP.RewardFreeTreeEmbeddingTests
