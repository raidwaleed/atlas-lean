/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ShortestPathActionSets

/-!
# Tests for stochastic shortest paths with state-dependent action sets

* An available action is its own copy, and an unavailable one is copied to $a_0(s)$. The example
  assumes nothing.
* With the single available action true at every state, the Bellman operator of the extension
  by copies is the backup of that action. The example assumes a finite set of states and
  transition probabilities of true that are nonnegative with row sums at most $1$.
* For nonempty finite action sets, the extension by copies has the rewards of the copied model.
  The example assumes nothing.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.ShortestPathActionSets

open Cslib.Algorithms.Lean.MarkovDecision

/-- An available action is its own copy, and an unavailable one is copied to $a_0(s)$. -/
example {S : Type} (s : S) :
    copyAction (fun _ : S ↦ ({true} : Finset Bool)) (fun _ ↦ true) s true = true ∧
      copyAction (fun _ : S ↦ ({true} : Finset Bool)) (fun _ ↦ true) s false = true := by
  simp [copyAction]

/-- With the single available action true, the Bellman operator of the extension by copies is
the backup of that action. -/
example {S : Type} [Fintype S] [DecidableEq S] {M : MDP S Bool ℝ}
    (hp0 : ∀ s s', 0 ≤ M.prob s true s') (hp1 : ∀ s, ∑ s', M.prob s true s' ≤ 1)
    (V : S → ℝ) (s : S) :
    bellman (M.extendByCopies (fun _ ↦ {true}) (fun _ ↦ true)) 1 V s = qValue M 1 V s true := by
  have h := (extendByCopies_spec (M := M) (U := fun _ ↦ {true}) (a₀ := fun _ ↦ true)
    (fun _ ↦ Finset.mem_singleton_self _) (fun s a s' ha ↦ by
      rw [Finset.mem_singleton.1 ha]; exact hp0 s s')
    (fun s a ha ↦ by rw [Finset.mem_singleton.1 ha]; exact hp1 s)).2.2.2.1
    (fun _ ↦ Finset.singleton_nonempty _) V s
  rw [h]
  simp

/-- For nonempty finite action sets, the extension by copies has the rewards of the copied
model. -/
example {S A : Type} [DecidableEq A] (M : MDP S A ℝ) (P : UCT.Menu S A) (a₀ : S → A) (s : S)
    (a : A) : (M.extendByCopies P.actions a₀).reward s a = (withCopies M P a₀).reward s a := by
  rw [extendByCopies_eq_withCopies]

end CSLibExtTest.Algorithms.Lean.MDP.ShortestPathActionSets
