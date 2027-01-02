/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.KarpBaxInclusionExclusion

/-!
# Tests for the Karp–Bax inclusion–exclusion formula

* For every directed graph on a finite vertex type with decidable adjacency, the number of
  Hamiltonian paths is the signed sum of `1ᵀ A_S^(n-1) 1` over all vertex sets `S`.
* For every directed graph on a finite vertex type with decidable adjacency and every finite set
  `S` of vertices, `walkCountTimed` returns the number of walks of `n` vertices in `S` and is
  charged at most `2 n³` operations.
* The directed path `0 → 1 → 2` on `Fin 3` has exactly one Hamiltonian path.
* Every Hamiltonian path of the directed path `0 → 1 → 2` on `Fin 3` starts at `0` and ends at
  `2`, so its reversal `(2, 1, 0)` is not one: edge directions matter.
* For the directed path `0 → 1 → 2` on `Fin 3`, the signed sum of walk counts is `1`.
* On `Fin 1` with a loop, there is exactly one Hamiltonian path: the loop adds none.
* On `Fin 0` (every pair adjacent, vacuously) there is no Hamiltonian path, since a path has at
  least one vertex.
* On `Fin 0` there is no walk of `0` vertices in the empty set, since a walk has at least one
  vertex.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.KarpBax

open Finset Matrix

-- The inclusion–exclusion and matrix formulas together, for an arbitrary finite directed graph.
example {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    ((hamiltonianPaths G).card : ℤ) =
      ∑ S : Finset V, (-1 : ℤ) ^ (Fintype.card V - S.card) *
        ((1 ⬝ᵥ (adjMatrixOn G S ^ (Fintype.card V - 1) *ᵥ 1) : ℕ) : ℤ) := by
  rw [card_hamiltonianPaths_eq_sum]
  simp_rw [card_walks_eq_dotProduct]

example {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (walkCountTimed G S).ret = (walks G S (Fintype.card V)).card ∧
      (walkCountTimed G S).time ≤ 2 * Fintype.card V ^ 3 :=
  ⟨walkCountTimed_ret G S, walkCountTimed_time_le G S⟩

/-- The directed path `0 → 1 → 2` on three vertices. -/
private def path3 : Digraph (Fin 3) where
  Adj i j := j.val = i.val + 1

private instance instDecidableRelPath3Adj : DecidableRel path3.Adj := fun i j =>
  inferInstanceAs (Decidable (j.val = i.val + 1))

-- It has exactly one Hamiltonian path, `(0, 1, 2)`.
example : (hamiltonianPaths path3).card = 1 := by decide

-- Every Hamiltonian path starts at `0` and ends at `2`, so the reversal `(2, 1, 0)` is not
-- one: edges are directed.
example : ∀ f, IsHamiltonianPath path3 f →
    f ⟨0, by decide⟩ = 0 ∧ f ⟨2, by decide⟩ = 2 := by
  decide

-- The signed sum of walk counts is therefore `1`.
example : ∑ S : Finset (Fin 3), (-1 : ℤ) ^ (Fintype.card (Fin 3) - S.card) *
    ((walks path3 S (Fintype.card (Fin 3))).card : ℤ) = 1 := by
  rw [← card_hamiltonianPaths_eq_sum]
  decide

/-- One vertex with a loop. -/
private def loop1 : Digraph (Fin 1) := ⊤

private instance instDecidableRelLoop1Adj : DecidableRel loop1.Adj := fun _ _ =>
  inferInstanceAs (Decidable True)

-- The loop does not create extra Hamiltonian paths.
example : (hamiltonianPaths loop1).card = 1 := by decide

/-- The directed graph on no vertices. -/
private def empty0 : Digraph (Fin 0) := ⊤

private instance instDecidableRelEmpty0Adj : DecidableRel empty0.Adj := fun _ _ =>
  inferInstanceAs (Decidable True)

-- On no vertices there is no Hamiltonian path.
example : (hamiltonianPaths empty0).card = 0 := by decide

-- There is no walk of `0` vertices in the empty set.
example : (walks empty0 ∅ 0).card = 0 := by decide

end Cslib.Algorithms.Lean.KarpBax
