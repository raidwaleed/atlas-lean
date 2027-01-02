/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK33FreePartitionIntoCliquesK33FreeMemNP
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum

/-!
# Tests: PARTITION INTO CLIQUES for K₃,₃-free graphs belongs to NP

The examples exercise both yes- and no-instances of the decision problem. `K₃,₃` with bound `3` is
a yes-instance of the unrestricted problem but rejected here as not `K₃,₃`-free. `K₃,₃` minus one
edge is accepted at bound `3` and rejected at bound `2`. `K₅` with bound `1` is accepted (context:
nonplanar yet `K₃,₃`-free). An undecodable string is rejected, and the last example applies the
theorem to obtain a polynomial-time verifier distinguishing these instances.
-/

namespace CSLibExtTest.Complexity.NPComplete

namespace PartitionIntoCliquesK33FreePartitionIntoCliquesK33FreeMemNP

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.DominatingSetK33Free (HasK33Subdivision)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques (PartitionIntoCliquesInstance Graph
  PartitionIntoCliquesFeasible)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free

private theorem dec_eq (i : PartitionIntoCliquesInstance) :
    partitionIntoCliquesK33FreeDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoCliquesFeasible i := by
  simp [partitionIntoCliquesK33FreeDec]

/-! ### `K₃,₃`: feasible, but not allowed -/

private abbrev k33 : PartitionIntoCliquesInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], 3)

private theorem k33_adj (i j : Fin 3) : (Graph k33).Adj (![0, 1, 2] i) (![3, 4, 5] j) := by
  revert i j
  simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]
  decide

private theorem k33_subdivision : HasK33Subdivision (Graph k33) :=
  ⟨![0, 1, 2], ![3, 4, 5], fun i j => (k33_adj i j).toWalk, by decide,
    fun i j => by simp [(k33_adj i j).ne], by simp⟩

private theorem k33_feasible : PartitionIntoCliquesFeasible k33 := by
  refine ⟨3, le_rfl, ![0, 1, 2, 0, 1, 2], ?_⟩
  simp only [SimpleGraph.isClique_iff, Set.Pairwise, Set.mem_ofPred_eq, Graph, edgeGraph,
    SimpleGraph.fromRel_adj]
  decide

example : PartitionIntoCliques.partitionIntoCliquesDec (bitEncode k33) = true := by
  have hw : PartitionIntoCliques.WellFormed k33 := by
    unfold PartitionIntoCliques.WellFormed
    decide
  simp [PartitionIntoCliques.partitionIntoCliquesDec, hw, k33_feasible]

private theorem k33_rejected : partitionIntoCliquesK33FreeDec (bitEncode k33) = false :=
  Bool.eq_false_iff.mpr fun h => ((dec_eq _).mp h).1.2 k33_subdivision

/-! ### `K₃,₃` without the edge `{0, 3}`: allowed, with three cliques but not two -/

private abbrev eightEdges : List (ℕ × ℕ) :=
  [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

private abbrev k33e (K : ℕ) : PartitionIntoCliquesInstance := (6, eightEdges, K)

-- All six vertices would be branch vertices, so the paths would be edges, but the vertex `0` has
-- only two neighbours.
private theorem k33e_no_subdivision (K : ℕ) : ¬ HasK33Subdivision (Graph (k33e K)) := by
  rintro ⟨a, b, P, hinj, -, hd⟩
  have hsurj : ∀ v, (∃ i, a i = v) ∨ ∃ j, b j = v := fun v => by
    obtain ⟨i | j, h⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2 v
    exacts [.inl ⟨i, h⟩, .inr ⟨j, h⟩]
  have hab : ∀ i j, a i ≠ b j := fun i j h => by
    simpa using hinj (a₁ := .inl i) (a₂ := .inr j) h
  have ha : ∀ i j, a i = a j → i = j := fun i j h => by
    simpa using hinj (a₁ := .inl i) (a₂ := .inl j) h
  have hb : ∀ i j, b i = b j → i = j := fun i j h => by
    simpa using hinj (a₁ := .inr i) (a₂ := .inr j) h
  have hadj : ∀ i j, (Graph (k33e K)).Adj (a i) (b j) := fun i j => by
    obtain ⟨c, hc, hcP⟩ : ∃ c, (Graph (k33e K)).Adj (a i) c ∧ c ∈ (P i j).support := by
      generalize P i j = p
      generalize hj : b j = e at p
      cases p with
      | nil => exact absurd hj.symm (hab i j)
      | cons h q => exact ⟨_, h, by simp⟩
    rcases hsurj c with ⟨k, rfl⟩ | ⟨l, rfl⟩
    · have hik : i ≠ k := fun h => hc.ne (by rw [h])
      rcases hd i j k j (by simp [hik]) _ hcP (P k j).start_mem_support with h | h
      exacts [absurd (ha _ _ h).symm hik, absurd h (hab k j)]
    · by_cases hjl : j = l
      · exact hjl ▸ hc
      · rcases hd i j i l (by simp [hjl]) _ hcP (P i l).end_mem_support with h | h
        exacts [absurd h.symm (hab i l), absurd (hb _ _ h).symm hjl]
  have h45 : ∀ x, (edgeGraph 6 eightEdges).Adj 0 x → x = 4 ∨ x = 5 := by
    simp only [edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have h0 : ∀ x y z, (edgeGraph 6 eightEdges).Adj 0 x → (edgeGraph 6 eightEdges).Adj 0 y →
      (edgeGraph 6 eightEdges).Adj 0 z → x = y ∨ x = z ∨ y = z := fun x y z hx hy hz => by
    rcases h45 x hx with rfl | rfl <;> rcases h45 y hy with rfl | rfl <;>
      rcases h45 z hz with rfl | rfl <;> simp
  rcases hsurj 0 with ⟨i, hi⟩ | ⟨j, hj⟩
  · have h := fun j => hi ▸ hadj i j
    rcases h0 _ _ _ (h 0) (h 1) (h 2) with h | h | h <;> exact absurd (hb _ _ h) (by decide)
  · have h := fun i => hj ▸ (hadj i j).symm
    rcases h0 _ _ _ (h 0) (h 1) (h 2) with h | h | h <;> exact absurd (ha _ _ h) (by decide)

private theorem k33e_three_accepted :
    partitionIntoCliquesK33FreeDec (bitEncode (k33e 3)) = true := by
  refine (dec_eq _).mpr ⟨⟨?_, k33e_no_subdivision 3⟩, 3, le_rfl, ![0, 1, 2, 1, 0, 2], ?_⟩
  · unfold PartitionIntoCliques.WellFormed
    decide
  · simp only [SimpleGraph.isClique_iff, Set.Pairwise, Set.mem_ofPred_eq, Graph, edgeGraph,
      SimpleGraph.fromRel_adj]
    decide

-- Two of the pairwise nonadjacent vertices `0, 1, 2` would lie in the same clique.
private theorem k33e_two_rejected :
    partitionIntoCliquesK33FreeDec (bitEncode (k33e 2)) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨-, k, hk, c, hc⟩ := (dec_eq _).mp h
  have hsame : ∀ x y, x ≠ y → c x = c y → (Graph (k33e 2)).Adj x y := fun x y hxy h =>
    hc (c y) h rfl hxy
  have hno : ¬ (Graph (k33e 2)).Adj 0 1 ∧ ¬ (Graph (k33e 2)).Adj 0 2 ∧
      ¬ (Graph (k33e 2)).Adj 1 2 := by
    simp only [Graph, edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have hpig : c 0 = c 1 ∨ c 0 = c 2 ∨ c 1 = c 2 := by
    have h₀ := (c 0).isLt
    have h₁ := (c 1).isLt
    have h₂ := (c 2).isLt
    have hk : k ≤ 2 := hk
    simp only [Fin.ext_iff]
    omega
  rcases hpig with h | h | h
  exacts [hno.1 (hsame _ _ (by decide) h), hno.2.1 (hsame _ _ (by decide) h),
    hno.2.2 (hsame _ _ (by decide) h)]

/-! ### `K₅`: allowed, although it is not planar -/

private abbrev k5 : PartitionIntoCliquesInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)], 1)

private theorem k5_accepted : partitionIntoCliquesK33FreeDec (bitEncode k5) = true := by
  refine (dec_eq _).mpr ⟨⟨?_, fun ⟨_, _, _, h, _⟩ => ?_⟩, 1, le_rfl, fun _ => 0, ?_⟩
  · unfold PartitionIntoCliques.WellFormed
    decide
  · simpa using Fintype.card_le_of_injective _ h
  · simp only [SimpleGraph.isClique_iff, Set.Pairwise, Set.mem_ofPred_eq, Graph, edgeGraph,
      SimpleGraph.fromRel_adj]
    decide

/-! ### A string that encodes no instance -/

private theorem undecodable_rejected : partitionIntoCliquesK33FreeDec [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [partitionIntoCliquesK33FreeDec, h]

/-! ### The theorem -/

example : partitionIntoCliquesK33FreeDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesK33Free_mem_NP

-- A single polynomial-time verifier with polynomially bounded certificates accepts some certificate
-- for the two yes-instances and none for the three other strings.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∀ x ∈ [bitEncode (k33e 3), bitEncode k5], ∃ w, w.length ≤ p.eval x.length ∧ R (x, w)) ∧
      ∀ x ∈ [bitEncode k33, bitEncode (k33e 2), [true]], ∀ w, w.length ≤ p.eval x.length →
        R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := partitionIntoCliquesK33Free_mem_NP
  have hno : ∀ x, partitionIntoCliquesK33FreeDec x = false → ∀ w, w.length ≤ p.eval x.length →
      R (x, w) = false := fun x hx w hw =>
    Bool.eq_false_iff.mpr fun hRw => Bool.eq_false_iff.mp hx ((h x).mpr ⟨w, hw, hRw⟩)
  refine ⟨p, R, hR, fun x hx => (h x).mp ?_, fun x hx => hno x ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [k33e_three_accepted, k5_accepted]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [k33_rejected, k33e_two_rejected, undecodable_rejected]

end PartitionIntoCliquesK33FreePartitionIntoCliquesK33FreeMemNP

end CSLibExtTest.Complexity.NPComplete
