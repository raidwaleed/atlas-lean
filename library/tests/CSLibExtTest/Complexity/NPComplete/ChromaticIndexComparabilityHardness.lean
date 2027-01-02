/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexComparabilityHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to CHROMATIC INDEX for comparability graphs

One reduction is run on a satisfiable formula, an unsatisfiable one and an input that encodes no
formula. The path with two edges needs two colors. The graph without vertices is rejected with zero
colors. The cycle on five vertices has an edge coloring with three colors, but it is rejected
because it is no comparability graph.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexComparability
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

-- `(x₀ ∨ x₁) ∧ ¬x₀` is satisfiable, `x₀ ∧ ¬x₀` is not, and `[true]` is a truncated encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chromaticIndexComparabilityDec (f (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = true ∧
    chromaticIndexComparabilityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    chromaticIndexComparabilityDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chromaticIndexComparability
  refine ⟨f, hf, ?_⟩
  simp only [← h, satDec_encodeCNF, Bool.eq_false_iff (b := satDec (encodeCNF _)), ne_eq]
  exact ⟨⟨fun i => decide (i = 1), by simp⟩, fun ⟨v, hv⟩ => by simp at hv,
    satDec_of_decodeCNF_eq_none (by decide)⟩

private abbrev path (K : ℕ) : EdgeColoringInstance := (3, [(0, 1), (1, 2)], K)

-- The vertex in the middle is above both ends.
example : chromaticIndexComparabilityDec (bitEncode (path 2)) = true := by
  simp only [chromaticIndexComparabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold EdgeColoring.WellFormed; decide, ⟨fun u v => u ≠ 1 ∧ v = 1, ?_, ?_⟩,
    two_pos⟩, [0, 1], rfl, by decide, by decide⟩
  · exact { irrefl := fun u h => h.1 h.2, trans := fun u v w h h' => (h'.1 h.2).elim }
  · simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide

example : chromaticIndexComparabilityDec (bitEncode (path 1)) = false := by
  simp only [chromaticIndexComparabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, c, hl, hc, h⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  have := h 0 two_pos 1 one_lt_two zero_ne_one (by decide)
  simp_all

example : chromaticIndexComparabilityDec (bitEncode ((0, [], 0) : EdgeColoringInstance)) =
    false := by
  simp [chromaticIndexComparabilityDec, WellFormed]

private abbrev cycle : EdgeColoringInstance := (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3)

example : EdgeColoring.WellFormed cycle ∧ EdgeColoringFeasible cycle ∧
    chromaticIndexComparabilityDec (bitEncode cycle) = false := by
  classical
  refine ⟨by unfold EdgeColoring.WellFormed; decide,
    ⟨[0, 1, 0, 1, 2], rfl, by decide, by decide⟩, ?_⟩
  simp only [chromaticIndexComparabilityDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, ⟨r, hr, hadj⟩, -⟩, -⟩
  have hadj' : ∀ u v : Fin 5, (v = u + 1 ∨ u = v + 1) ↔ r u v ∨ r v u := by
    simp only [← hadj, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  -- Some two consecutive edges of the cycle both go up or both go down, so their other ends are
  -- comparable.
  obtain ⟨i, hi⟩ := (by decide : ∀ o : Fin 5 → Bool, ∃ i, o i = o (i + 1))
    fun i => decide (r i (i + 1))
  have hn : ∀ i : Fin 5, ¬ (i + 1 + 1 = i + 1 ∨ i = i + 1 + 1 + 1) := by decide
  have h₁ := (hadj' i (i + 1)).mp (.inl rfl)
  have h₂ := (hadj' (i + 1) (i + 1 + 1)).mp (.inl rfl)
  have h₃ := (hadj' i (i + 1 + 1)).not.mp (hn i)
  have h₄ := hr.trans i (i + 1) (i + 1 + 1)
  have h₅ := hr.trans (i + 1 + 1) (i + 1) i
  have h₆ := decide_eq_decide.mp hi
  tauto
