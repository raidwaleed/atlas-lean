/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexPerfectHardness
import CSLibExt.Complexity.NPComplete.Internal.TriangleReplacement
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Tests for SAT to CHROMATIC INDEX for perfect graphs

The empty conjunction must give a yes-instance, and both a conjunction with an empty clause and a
truncated input must give no-instances. The complete graph on four vertices becomes the graph of the
truncated tetrahedron. The edges of a triangle can be colored with three colors but not with two.
The cycle on five vertices is not perfect, so it is not an instance.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open Cslib.Complexity.Karp (edgeGraph)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)
open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect

private theorem satDec_values : satDec (encodeCNF []) = true ∧ satDec (encodeCNF [[]]) = false ∧
    satDec [true] = false := by
  refine ⟨(satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩, ?_,
    satDec_of_decodeCNF_eq_none (by decide)⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
  exact List.not_mem_nil hm

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chromaticIndexPerfectDec (f (encodeCNF [])) = true ∧
    chromaticIndexPerfectDec (f (encodeCNF [[]])) = false ∧
    chromaticIndexPerfectDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chromaticIndexPerfect
  exact ⟨f, hf, by simpa only [← h] using satDec_values⟩

example : Internal.TriangleReplacement.expand
    (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) =
      (12, [(0, 1), (0, 2), (0, 6), (1, 2), (1, 7), (2, 8), (3, 4), (3, 6), (3, 9), (4, 6), (4, 10),
        (5, 7), (5, 9), (5, 11), (7, 9), (8, 10), (8, 11), (10, 11)], 3) := by
  decide

private abbrev triangle (K : ℕ) : EdgeColoring.EdgeColoringInstance :=
  (3, [(0, 1), (0, 2), (1, 2)], K)

private theorem isPerfect_triangle (K : ℕ) : IsPerfect (edgeGraph 3 (triangle K).2.1) := by
  have h : edgeGraph 3 (triangle K).2.1 = ⊤ := by
    ext u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    revert u v
    decide
  intro s
  classical
  rw [h, SimpleGraph.induce_top, SimpleGraph.chromaticNumber_top, SimpleGraph.cliqueNum_top,
    Nat.card_eq_fintype_card]

example : chromaticIndexPerfectDec (bitEncode (triangle 3)) = true := by
  simp only [chromaticIndexPerfectDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨⟨by decide, by decide⟩, isPerfect_triangle 3, by decide⟩, [0, 1, 2], by decide⟩

example : chromaticIndexPerfectDec (bitEncode (triangle 2)) = false := by
  simp only [chromaticIndexPerfectDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, c, hl, hb, hc⟩
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
  have h₁ := hc 0 (by decide) 1 (by decide) (by decide) (by decide)
  have h₂ := hc 0 (by decide) 2 (by decide) (by decide) (by decide)
  have h₃ := hc 1 (by decide) 2 (by decide) (by decide) (by decide)
  simp at hb h₁ h₂ h₃
  omega

example : chromaticIndexPerfectDec (bitEncode
    ((5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 3) : EdgeColoring.EdgeColoringInstance)) =
      false := by
  simp only [chromaticIndexPerfectDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, h, -⟩, -⟩
  have hG : edgeGraph 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] = SimpleGraph.cycleGraph 5 := by
    ext u v
    simp only [edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.cycleGraph_adj]
    revert u v
    decide
  have hfree : (SimpleGraph.cycleGraph 5).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    simp only [SimpleGraph.cycleGraph_adj] at hab hac hbc
    revert a b c
    decide
  obtain ⟨s, hs⟩ := (SimpleGraph.cycleGraph 5).exists_isNClique_cliqueNum
  refine hfree.mono ?_ s hs
  have hc := h Set.univ
  dsimp only at hc
  rw [hG, SimpleGraph.chromaticNumber_congr (SimpleGraph.induceUnivIso _),
    SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at hc
  exact (Nat.cast_injective hc).trans_le (SimpleGraph.cliqueNum_induce_le _)
