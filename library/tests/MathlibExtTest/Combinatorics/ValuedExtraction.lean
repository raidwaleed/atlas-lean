/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ValuedExtraction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open ValuedExtraction

-- Putting B in the first period cannot be repaired by assigning A that same period.
example (p : Plan) (hB : p 1 = some 0) : ¬ Ordered p := by
  rw [plans_values_and_obstruction.2.1 p]
  simp [hB]

-- A and C can share the first period while B uses the second.
example (d : Data) (hAC : d.tonnage 0 + d.tonnage 2 ≤ d.capacity 0)
    (hB : d.tonnage 1 ≤ d.capacity 1) :
    Valid d (fun _ => True) (fun i => if i = 1 then some 1 else some 0) := by
  refine ⟨trivial, (plans_values_and_obstruction.2.1 _).mpr (.inr ⟨rfl, rfl⟩), ?_⟩
  intro t
  fin_cases t
  · simpa [Fin.sum_univ_three] using hAC
  · simpa [Fin.sum_univ_three] using hB

-- C can be selected by itself, but even this ordered plan can exceed capacity.
example (d : Data) (h : d.capacity 0 = 0) :
    precedence.IsAcyclic ∧ ∃ p : Plan, Ordered p ∧ ¬ Valid d (fun _ => True) p := by
  let p : Plan := fun i => if i = 2 then some 0 else none
  obtain ⟨acyclic, order, data⟩ := plans_values_and_obstruction
  refine ⟨acyclic, p, (order p).mpr (.inl rfl), fun hp => ?_⟩
  exact (data d).2.2 _ p hp 2 0 rfl |>.ne h.symm

-- A supplied constraint can reject the empty plan despite unused capacity.
example (d : Data) : ¬ Valid d (fun p => p 0 ≠ none) (fun _ => none) := by
  rw [(plans_values_and_obstruction.2.2 d).2.1]
  simp
