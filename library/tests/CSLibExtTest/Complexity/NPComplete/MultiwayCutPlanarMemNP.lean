/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarMemNP
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Verifier
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum

/-!
# Tests for the membership of MULTIWAY CUT ON PLANAR GRAPHS in NP

Without terminals no edge has to be cut, so MULTIWAY CUT accepts every well-formed instance. A
single edge with a positive bound then has a short certificate, on any number of vertices. There
is none for the bound `0`, for the complete graph on six vertices, which is not planar, or for a
bit string that encodes no instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiwayCutPlanarMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MultiwayCutPlanar
open MultiwayCut (MultiwayCutInstance MultiwayCutFeasible multiwayCutDec)

private theorem feasible (n : ℕ) (es : List (ℕ × ℕ)) (K : ℕ) :
    MultiwayCutFeasible ((n, es, [], K) : MultiwayCutInstance) := by
  have h (v : ℕ) : (List.replicate n 0).getD v 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  refine ⟨List.replicate n 0, List.length_replicate, fun v _ => ?_, fun t ht => ?_, ?_⟩
  · rw [h]
    exact lt_max_of_lt_right one_pos
  · exact absurd ht (Nat.not_lt_zero t)
  · rintro ⟨_ | ⟨e, cut⟩, -, hlen, hcut⟩
    · exact absurd hlen (Nat.succ_ne_zero K).symm
    · exact hcut e List.mem_cons_self (by rw [h, h])

/-- One edge on `n + 2` vertices, without terminals. -/
private abbrev edge (n K : ℕ) : MultiwayCutInstance := (n + 2, [(0, 1)], [], K)

private theorem edge_isPlanar (n : ℕ) :
    (Cslib.Complexity.Karp.edgeGraph (n + 2) [(0, 1)]).IsPlanar := by
  open PlanarKernelDegreeBounded in
  exact Covers.planar (i := (n + 2, [(0, 1)])) (w := [(0, 0, 0, false), (1, 1, 0, false)])
    (by simp [Covers, labels]) (by simp [Kernel.WellFormed]) (by simp [Position]) (by simp [Apart])

/-- The complete graph on six vertices, without terminals. -/
private abbrev complete : MultiwayCutInstance :=
  (6, (List.range 6 ×ˢ List.range 6).filter fun e => e.1 < e.2, [], 1)

private theorem complete_not_isPlanar :
    ¬(Cslib.Complexity.Karp.edgeGraph complete.1 complete.2.1).IsPlanar := by
  have h : Cslib.Complexity.Karp.edgeGraph complete.1 complete.2.1 = ⊤ :=
    top_unique fun u v huv => (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv, by revert u v; decide⟩
  rw [h]
  intro h
  simpa using (SimpleGraph.IsPlanar.degree_sum_bounds _ h (by simp)).1

-- MULTIWAY CUT accepts the bound `0` and the complete graph.
example (n : ℕ) : multiwayCutDec (bitEncode (edge n 0)) = true := by
  simp [multiwayCutDec, bitDecode_bitEncode, MultiwayCut.WellFormed, feasible]

example : multiwayCutDec (bitEncode complete) = true := by
  simp only [multiwayCutDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold MultiwayCut.WellFormed; decide, feasible _ _ _⟩

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ n K, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (edge n (K + 1))).length ∧
      V (bitEncode (edge n (K + 1)), w) = true) ∧
    ∀ x : List Bool, (∃ n, x = bitEncode (edge n 0)) ∨ x = bitEncode complete ∨ x = [true] →
      ∀ w : List Bool, w.length ≤ p.eval x.length → V (x, w) = false := by
  obtain ⟨p, V, hV, hv⟩ := multiwayCutPlanar_mem_NP
  refine ⟨p, V, hV, fun n K => (hv _).mp ?_, fun x hx w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  · simp only [multiwayCutPlanarDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨⟨by simp [MultiwayCut.WellFormed], edge_isPlanar n, K.succ_pos⟩, feasible _ _ _⟩
  · have h : multiwayCutPlanarDec x = true := (hv x).mpr ⟨w, hw, h⟩
    obtain ⟨n, rfl⟩ | rfl | rfl := hx
    · simp [multiwayCutPlanarDec, bitDecode_bitEncode, WellFormed] at h
    · simp only [multiwayCutPlanarDec, bitDecode_bitEncode, decide_eq_true_eq] at h
      exact complete_not_isPlanar h.1.2.1
    · have hd : bitDecode (α := MultiwayCutInstance) [true] = none := rfl
      simp [multiwayCutPlanarDec, hd] at h

end CSLibExtTest.Complexity.NPComplete.MultiwayCutPlanarMemNP
