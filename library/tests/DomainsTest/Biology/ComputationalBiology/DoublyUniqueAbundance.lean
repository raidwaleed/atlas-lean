/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.DoublyUniqueAbundance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Checks for unique and doubly-unique substrings and the uniform-coverage program

Three genomes `abc`, `abd` and `x`: the word `a` is doubly unique to the first genome with
partner the second, so `ab` is doubly unique but not shortest; `c` is a shortest unique word of
the first genome. With these two words indexed, all counts zero and every genome absent, the
zero abundances are optimal, so the optimality predicate is satisfiable.
-/

open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (IsUniqueTo)
open Domains.Biology.ComputationalBiology.DoublyUniqueAbundance

namespace DomainsTest.Biology.ComputationalBiology.DoublyUniqueAbundance

/-- Three reference genomes over letters: `abc`, `abd` and `x`. -/
private def threeGenomes : Fin 3 → List Char := ![['a', 'b', 'c'], ['a', 'b', 'd'], ['x']]

example : IsDoublyUniqueTo threeGenomes ['a'] 0 1 := by decide

example : IsDoublyUniqueTo threeGenomes ['a', 'b'] 0 1 := by decide

example : ¬ IsDoublyUniqueTo threeGenomes ['a', 'b', 'c'] 0 1 := by decide

-- `ab` is doubly unique, but its proper infix `a` is too, so `ab` is not shortest.
example : ¬ IsShortestWith (fun v => IsDoublyUniqueTo threeGenomes v 0 1) ['a', 'b'] :=
  fun h => h.2 ['a'] (by decide) (by decide) (by decide)

-- The only proper infix of a one-letter word is the empty word.
private theorem eq_nil_of_infix_singleton {v : List Char} {x : Char} (h : v <:+: [x])
    (hne : v ≠ [x]) : v = [] :=
  ((List.infix_singleton_iff v x).mp h).resolve_right hne

private theorem shortest_c :
    IsShortestWith (fun v => IsUniqueTo threeGenomes v 0) ['c'] := by
  refine ⟨by decide, fun v hv hne => ?_⟩
  rw [eq_nil_of_infix_singleton hv hne]
  decide

private theorem shortest_a :
    IsShortestWith (fun v => IsDoublyUniqueTo threeGenomes v 0 1) ['a'] := by
  refine ⟨by decide, fun v hv hne => ?_⟩
  rw [eq_nil_of_infix_singleton hv hne]
  decide

/-- The index keeping `c` as a unique and `a` (partner `abd`) as a doubly-unique word of `abc`. -/
private noncomputable def smallIndex : SubstringIndex threeGenomes where
  uniq i := if i = 0 then {['c']} else ∅
  doubly i := if i = 0 then {(['a'], 1)} else ∅
  uniq_shortest i u hu := by
    split_ifs at hu with h
    · subst h; rw [Finset.mem_singleton.mp hu]; exact shortest_c
    · simp at hu
  doubly_shortest i d hd := by
    split_ifs at hd with h
    · subst h; rw [Finset.mem_singleton.mp hd]; exact shortest_a
    · simp at hd

-- A window of 80 of 100 placements, abundance 2 and no errors give the expected count 8/5.
example : expectedCount 100 21 2 0 = 8 / 5 := by norm_num [expectedCount]

-- With read length 0 the division gives 0, so every expected count vanishes.
example : expectedCount 0 5 3 (1 / 10) = 0 := by simp [expectedCount]

-- All counts zero and every genome absent: the zero abundances are optimal.
example : IsOptimalAbundance 100 10 smallIndex (fun _ => 0) (1 / 100) 1 1 (fun _ => 0)
    (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨fun i => ⟨Or.inl rfl, le_rfl, by simp, fun _ => rfl, fun h => absurd h zero_ne_one⟩,
    by simp⟩, fun δ' p' _ => ?_⟩
  have h0 : coverageObjective 100 smallIndex (fun _ => 0) (1 / 100) (fun _ => 0) = 0 := by
    simp [coverageObjective, expectedCount]
  rw [h0]
  unfold coverageObjective
  positivity

end DomainsTest.Biology.ComputationalBiology.DoublyUniqueAbundance
