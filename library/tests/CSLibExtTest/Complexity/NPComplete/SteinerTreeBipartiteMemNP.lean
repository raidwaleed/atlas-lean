/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SteinerTreeBipartiteMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode

/-!
# Tests for the bipartite unit-weight Steiner tree verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeBipartiteMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite

example : steinerTreeBipartiteDec ∈ Cslib.Complexity.NP := steinerTreeBipartite_mem_NP

open Cslib.Complexity.PolynomialEncoding (bitDecode_prod_of_undelimit)

-- Exercise the paired decoder and failure default used by `mem_NP_of_polyRaw`.
private def checkBits (x w : List Bool) : Bool :=
  (bitDecode (α := SteinerTreeInstance × Certificate) (delimit x ++ w)).elim false
    fun z => check z.1 z.2

private theorem accepts {x : List Bool} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : SteinerTreeFeasible i) :
    ∃ c, (bitEncode c).length ≤ 213 * (x.length + 1) ^ 2 ∧
      check i c = true ∧ checkBits x (bitEncode c) = true := by
  obtain ⟨c, h, len⟩ := complete hx hw hf
  exact ⟨c, len, h, by simp [checkBits, bitDecode_prod_of_undelimit (undelimit_delimit x _), hx, h]⟩

-- Vertex 1 is a nonterminal joining the terminals. Vertex 3 is isolated.
private abbrev path : SteinerTreeInstance := (4, [(0, 1, 1), (2, 1, 1)], [0, 2], 2)

private def witness : Certificate :=
  ([(0, 1), (2, 1)], [(0, 1), (0, 1)], [(2, 1), (0, 1)], [(0, 0), (1, 1), (2, 2)])

example : check path witness = true := by decide

example : ∃ c, (bitEncode c).length ≤ 213 * ((bitEncode path).length + 1) ^ 2 ∧
    check path c = true ∧ checkBits (bitEncode path) (bitEncode c) = true := by
  apply accepts (bitDecode_bitEncode path)
  · refine ⟨by simp [SteinerTree.WellFormed], by decide, ?_, by decide, by decide⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val = 1 then 1 else 0) ?_⟩
    rintro v w ⟨-, h | h⟩ <;> simp [path] at h <;>
      rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩ <;> simp [hv, hw]
  · refine ⟨path.2.1, .refl _, by decide, by decide, ?_⟩
    have left : (SteinerTree.Graph path path.2.1).Adj 0 1 := ⟨by decide, .inl (by decide)⟩
    have right : (SteinerTree.Graph path path.2.1).Adj 2 1 := ⟨by decide, .inl (by decide)⟩
    intro a ha ha' b hb hb'
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact .refl _
    · exact left.reachable.trans right.symm.reachable
    · exact right.reachable.trans left.symm.reachable
    · exact .refl _

-- A singleton component works even without terminals, but the budget must be positive.
example : ∃ c, check (1, [], [], 1) c = true := by
  have hw : WellFormed (1, [], [], 1) := by
    refine ⟨by simp [SteinerTree.WellFormed], by simp, ?_, by decide, by decide⟩
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    rintro v w ⟨-, h | h⟩ <;> simp at h
  obtain ⟨c, h, -⟩ := complete (bitDecode_bitEncode _) hw ⟨[], .refl _, by decide, by simp⟩
  exact ⟨c, h⟩

example : check (1, [], [], 0) ([], [], [], [(0, 0)]) = false := by decide
example : check (0, [], [], 1) ([], [], [], []) = false := by decide

-- Too few edges in the budget, a repeated terminal, or a non-unit weight.
example : check (4, path.2.1, [0, 2], 1) witness = false := by decide
example : check (4, path.2.1, [0, 0], 2) witness = false := by decide
example : check (4, [(0, 1, 2), (2, 1, 1)], [0, 2], 2) witness = false := by decide

-- No possible root has a descending step from every other vertex with this missing edge.
example : check path (witness.1, witness.2.1, [(0, 1)], witness.2.2.2) = false := by
  decide

-- An invented shortcut and inconsistent colours at the shared vertex.
example : check path (witness.1, witness.2.1, [(0, 2)], [(0, 0), (2, 1)]) = false := by decide
example : check path (witness.1, [(0, 1), (1, 0)], witness.2.2) = false := by decide

-- The colours must work on the whole input, not just on the selected edges.
example : check (3, [(0, 1, 1), (1, 2, 1), (2, 0, 1)], [0], 1)
    ([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 0), (0, 1)], [], [(0, 0)]) = false := by decide

-- The decoder accepts a noncanonical binary vertex count of two.
private def noncanonical :=
  delimit [false] ++ bitEncode (([], [1], 1) : List (ℕ × ℕ × ℕ) × List ℕ × ℕ)

example : ∃ c, (bitEncode c).length ≤ 213 * (noncanonical.length + 1) ^ 2 ∧
    check (2, [], [1], 1) c = true ∧ checkBits noncanonical (bitEncode c) = true := by
  apply accepts (i := (2, [], [1], 1)) rfl
  · refine ⟨by simp [SteinerTree.WellFormed], by simp, ?_, by decide, by decide⟩
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    rintro v w ⟨-, h | h⟩ <;> simp at h
  · exact ⟨[], .refl _, by decide, by simp⟩

-- Truncated input or certificate frames cannot be ignored.
example : checkBits [true] (bitEncode witness) = false := by
  have hx : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [checkBits, bitDecode_prod_of_undelimit (undelimit_delimit [true] _), hx]

example : checkBits (bitEncode path) [true] = false := by
  have hw : bitDecode (α := Certificate) [true] = none := rfl
  simp [checkBits, bitDecode_prod_of_undelimit (undelimit_delimit _ [true]), hw]

end CSLibExtTest.Complexity.NPComplete.SteinerTreeBipartiteMemNP
