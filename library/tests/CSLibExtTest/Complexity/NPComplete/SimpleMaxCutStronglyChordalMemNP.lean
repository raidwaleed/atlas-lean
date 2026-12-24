/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SimpleMaxCutStronglyChordalMemNP
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.IntervalCases

/-!
# Tests for SIMPLE MAX CUT on strongly chordal graphs

Accepted and rejected instances, proved from the definition of the problem, and the verifier that
membership in NP gives.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutStronglyChordalMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete SimpleMaxCutStronglyChordal
open StronglyChordalSplitHamiltonianPath (IsStronglyChordal)
open Cslib.Complexity.Karp (edgeGraph)
open SimpleGraph (cycleGraph)

example : simpleMaxCutStronglyChordalDec ∈ Cslib.Complexity.NP := simpleMaxCutStronglyChordal_mem_NP

private instance instDecidableRelAdj (n : ℕ) (E : List (ℕ × ℕ)) :
    DecidableRel (edgeGraph n E).Adj := by
  unfold edgeGraph; infer_instance

private theorem yes {i : MaxCut.MaxCutInstance} (h : WellFormed i) (hc : MaxCut.MaxCutFeasible i) :
    simpleMaxCutStronglyChordalDec (bitEncode i) = true := by
  simpa [simpleMaxCutStronglyChordalDec] using And.intro h hc

private theorem no {i : MaxCut.MaxCutInstance} (h : WellFormed i → ¬MaxCut.MaxCutFeasible i) :
    simpleMaxCutStronglyChordalDec (bitEncode i) = false := by
  simpa [simpleMaxCutStronglyChordalDec] using h

-- A graph whose edges all contain one vertex has no cycle, so it is strongly chordal.
private theorem star {V : Type*} {G : SimpleGraph V} {a : V}
    (h : ∀ x y, G.Adj x y → x = a ∨ y = a) : IsStronglyChordal G := by
  classical
  have base (v : V) (c : G.Walk v v) (hc : c.IsCycle) : v = a := by
    by_contra hv
    exact hc.snd_ne_penultimate (((h _ _ (c.adj_snd hc.not_nil)).resolve_left hv).trans
      ((h _ _ (c.adj_penultimate hc.not_nil)).resolve_right hv).symm)
  have hG : G.IsAcyclic := fun v c hc => (c.adj_snd hc.not_nil).ne
    ((base v c hc).trans (base _ _ (hc.rotate (c.getVert_mem_support 1))).symm)
  exact ⟨fun k hk hf => SimpleGraph.isAcyclic_iff_free_cycleGraph.mp hG k (by omega) hf.isContained,
    fun _ c hc => (hG c hc).elim⟩

-- A path with a reversed edge, among isolated vertices.
private def path (k : ℕ) : MaxCut.MaxCutInstance := (1000, [(1, 2), (3, 2)], k)

private theorem path_wellFormed {k : ℕ} (hk : 0 < k) : WellFormed (path k) := by
  refine ⟨⟨by dsimp only [path]; decide, by dsimp only [path]; decide⟩, ?_, hk⟩
  change IsStronglyChordal (edgeGraph 1000 [(1, 2), (3, 2)])
  refine star (a := ⟨2, by decide⟩) fun x y h => ?_
  simp only [edgeGraph, SimpleGraph.fromRel_adj, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at h
  simp only [Fin.ext_iff]
  omega

private theorem path_two : simpleMaxCutStronglyChordalDec (bitEncode (path 2)) = true :=
  yes (path_wellFormed (by decide))
    ⟨{2}, by decide, [(1, 2), (3, 2)], List.Sublist.refl _, le_rfl, by decide⟩

example : simpleMaxCutStronglyChordalDec (bitEncode (path 2)) = true := path_two

-- The graph has only two edges, so no cut has three. The bound zero is malformed.
example : WellFormed (path 3) ∧ simpleMaxCutStronglyChordalDec (bitEncode (path 3)) = false :=
  ⟨path_wellFormed (by decide), no fun _ ⟨_, _, _, hs, hl, _⟩ =>
    absurd (hl.trans hs.length_le) (by simp [path])⟩

example : simpleMaxCutStronglyChordalDec (bitEncode (path 0)) = false :=
  no fun h => absurd h.2.2 (by decide)

-- An edge listed in both directions is malformed.
example : simpleMaxCutStronglyChordalDec (bitEncode ((2, [(0, 1), (1, 0)], 1) :
    MaxCut.MaxCutInstance)) = false :=
  no fun h => absurd (h.1.2 (0, 1) (by simp)).2.2.2 (by simp)

-- The square of a path has an even cycle through all six vertices, with an odd chord.
private def square : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 2), (1, 3), (2, 4), (3, 5)]

private theorem square_stronglyChordal : IsStronglyChordal (edgeGraph 6 square) := by
  constructor
  · -- The later neighbours of a vertex are adjacent, so on a cycle of length at least four the two
    -- neighbours of the first vertex are joined by a chord.
    rintro k hk ⟨f⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hn : n + 4 ≤ 6 := by simpa using Fintype.card_le_of_embedding f.toEmbedding
    have later : ∀ a b c, a ≤ b → a ≤ c → (edgeGraph 6 square).Adj a b →
        (edgeGraph 6 square).Adj a c → b ≠ c → (edgeGraph 6 square).Adj b c := by decide
    have cyc : ∀ i : Fin (n + 4), (cycleGraph (n + 4)).Adj i (i + 1) ∧
        (cycleGraph (n + 4)).Adj i (i - 1) ∧ i + 1 ≠ i - 1 ∧
          ¬(cycleGraph (n + 4)).Adj (i + 1) (i - 1) := by
      clear hk f
      have : n ≤ 2 := by omega
      interval_cases n <;> decide
    obtain ⟨i, hi⟩ := Finite.exists_min f
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cyc i
    exact h₄ (f.map_adj_iff.mp (later _ _ _ (hi _) (hi _) (f.map_adj_iff.mpr h₁)
      (f.map_adj_iff.mpr h₂) (f.injective.ne h₃)))
  · intro v c hc _ hl
    have hl : c.length = 6 := le_antisymm (by simpa using hc.length_le_natCard) hl
    have adj (i : ℕ) (hi : i < 6) := c.adj_getVert_succ (i := i) (by omega)
    have ne (i : ℕ) (hi : i < 3) : c.getVert i ≠ c.getVert (i + 3) := fun he => by
      have := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) he
      omega
    have last : c.getVert 6 = c.getVert 0 := by
      have h := c.getVert_length
      rw [hl] at h
      exact h.trans c.getVert_zero.symm
    have chord : ∀ a b, (edgeGraph 6 square).Adj a b → ∀ c, (edgeGraph 6 square).Adj b c →
        ∀ d, (edgeGraph 6 square).Adj c d → a ≠ d → ∀ e, (edgeGraph 6 square).Adj d e → b ≠ e →
        ∀ z, (edgeGraph 6 square).Adj e z → c ≠ z → (edgeGraph 6 square).Adj z a →
          (edgeGraph 6 square).Adj a d ∨ (edgeGraph 6 square).Adj b e ∨
            (edgeGraph 6 square).Adj c z := by
      decide +kernel
    rcases chord _ _ (adj 0 (by omega)) _ (adj 1 (by omega)) _ (adj 2 (by omega))
      (ne 0 (by omega)) _ (adj 3 (by omega)) (ne 1 (by omega)) _ (adj 4 (by omega))
      (ne 2 (by omega)) (last ▸ adj 5 (by omega)) with h | h | h
    · exact ⟨0, 3, by omega, by omega, by decide, by omega, by omega, h⟩
    · exact ⟨1, 4, by omega, by omega, by decide, by omega, by omega, h⟩
    · exact ⟨2, 5, by omega, by omega, by decide, by omega, by omega, h⟩

private theorem square_wellFormed {k : ℕ} (hk : 0 < k) : WellFormed (6, square, k) :=
  ⟨⟨by dsimp only; decide, by dsimp only; decide⟩, square_stronglyChordal, hk⟩

-- The largest cut has seven of the nine edges: a cut misses an edge of each of two disjoint
-- triangles.
example : simpleMaxCutStronglyChordalDec (bitEncode ((6, square, 7) : MaxCut.MaxCutInstance)) =
    true :=
  yes (square_wellFormed (by decide)) ⟨{1, 2, 5}, by decide,
    [(0, 1), (2, 3), (4, 5), (0, 2), (1, 3), (2, 4), (3, 5)], by decide, le_rfl, by decide⟩

example : WellFormed (6, square, 8) ∧ simpleMaxCutStronglyChordalDec
    (bitEncode ((6, square, 8) : MaxCut.MaxCutInstance)) = false := by
  refine ⟨square_wellFormed (by decide), no fun _ ⟨S, _, cut, hs, hl, hc⟩ => ?_⟩
  have h : cut.length ≤ square.countP fun e => decide (e.1 ∈ S) != decide (e.2 ∈ S) := by
    refine le_trans (le_of_eq (List.countP_eq_length.mpr fun e he => ?_).symm) hs.countP_le
    rcases hc e he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  refine absurd (hl.trans h) ?_
  simp only [square, List.countP_cons, List.countP_nil]
  generalize decide (0 ∈ S) = a, decide (1 ∈ S) = b, decide (2 ∈ S) = c, decide (3 ∈ S) = d,
    decide (4 ∈ S) = e, decide (5 ∈ S) = z
  revert a b c d e z
  decide

-- The four-cycle is not chordal.
example : simpleMaxCutStronglyChordalDec (bitEncode
    ((4, [(0, 1), (1, 2), (2, 3), (3, 0)], 4) : MaxCut.MaxCutInstance)) = false :=
  no fun h => absurd ⟨⟨Function.Embedding.refl _, by decide⟩⟩ (h.2.1.1 4 le_rfl)

-- A triangle with a further triangle on each side is chordal. Its boundary is a cycle of length
-- six without an odd chord, so the graph is not strongly chordal.
private def sun : MaxCut.MaxCutInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0)], 1)

private theorem sun_rejected : simpleMaxCutStronglyChordalDec (bitEncode sun) = false := by
  refine no fun h _ => ?_
  have hG : IsStronglyChordal (edgeGraph 6 sun.2.1) := h.2.1
  let c : (edgeGraph 6 sun.2.1).Walk 0 0 :=
    .cons (v := 3) (by decide) <| .cons (v := 1) (by decide) <| .cons (v := 4) (by decide) <|
    .cons (v := 2) (by decide) <| .cons (v := 5) (by decide) <| .cons (by decide) .nil
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    exact ⟨by decide, nofun, by decide⟩
  obtain ⟨i, j, hij, hj, -, h₃, h₃', ha⟩ := hG.2 0 c hc (by decide) (by decide)
  have h₃' : j - i + 3 ≤ 6 := h₃'
  obtain rfl : j = i + 3 := by omega
  have hi : i < 3 := by have : i + 3 < 6 := hj; omega
  revert ha
  interval_cases i <;> decide

example : simpleMaxCutStronglyChordalDec (bitEncode sun) = false := sun_rejected

-- The verifier that membership in NP gives accepts a short certificate for the path, and no short
-- one for the triangles.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path 2)).length ∧
        v (bitEncode (path 2), w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode sun).length →
        v (bitEncode sun, w) = false := by
  obtain ⟨p, v, hv, hs⟩ := simpleMaxCutStronglyChordal_mem_NP
  refine ⟨p, v, hv, (hs _).mp path_two, fun w hw => ?_⟩
  rw [Bool.eq_false_iff]
  exact fun h => absurd ((hs _).mpr ⟨w, hw, h⟩) (by simp [sun_rejected])

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutStronglyChordalMemNP
