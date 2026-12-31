/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.GraphThicknessMemNP
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the certificates of GRAPH THICKNESS

The complete graph on five vertices has a certificate for a layer per edge, whatever the numbers of
further vertices and layers, and none for one layer.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphThicknessMemNP

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphThickness
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-! ### Lists of layers -/

private abbrev triangle : GraphThicknessInstance := (3, [(0, 1), (1, 2), (0, 2)], 2)

-- In layer `1` the vertices `1` and `2` become `4` and `5`.
example : union triangle [0, 1, 0] = (6, [(0, 1), (4, 5), (0, 2)]) := by decide

example : check (triangle, [0, 1, 0]) = true := by decide

-- One edge has no layer.
example : check (triangle, [0, 1]) = false := by decide

-- There is no layer `2`.
example : check (triangle, [0, 1, 2]) = false := by decide

-- The edge list must be simple and its vertices in range, and there must be at least one layer.
example : check ((3, [(0, 1), (1, 0)], 2), [0, 1]) = false ∧ check ((3, [(1, 1)], 2), [0]) = false ∧
    check ((3, [(0, 3)], 2), [0]) = false ∧ check ((3, [], 0), []) = false := by decide

/-! ### The complete graph on five vertices -/

private def k5 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

private theorem mem_edgeClass {i : GraphThicknessInstance} {f : Fin i.2.1.length → Fin i.2.2}
    {c : Fin i.2.2} {e : ℕ × ℕ} : e ∈ edgeClass i f c ↔ ∃ j, f j = c ∧ i.2.1.get j = e := by
  simp [edgeClass]

-- Different edges go to different layers.
private theorem feasible (n m : ℕ) : GraphThicknessFeasible (n + 5, k5, m + 10) := by
  let f : Fin k5.length → Fin (m + 10) := Fin.castLE (Nat.le_add_left 10 m)
  let g (v : Fin (n + 5)) : ℝ × ℝ := (v, 0)
  have hg : Function.Injective g := fun u v h => Fin.ext (Nat.cast_injective (congrArg Prod.fst h))
  have edge {c u v} (h : (edgeGraph (n + 5) (edgeClass (n + 5, k5, m + 10) f c)).Adj u v) :
      ∃ j, f j = c ∧ (k5.get j = (u.val, v.val) ∨ k5.get j = (v.val, u.val)) := by
    rcases h.2 with h | h <;> obtain ⟨j, hj, he⟩ := mem_edgeClass.mp h
    exacts [⟨j, hj, .inl he⟩, ⟨j, hj, .inr he⟩]
  refine ⟨f, fun c => .inr ⟨g, hg, fun u v h => hg.ne h.ne, fun u v x y h h' hne => (hne ?_).elim⟩⟩
  obtain ⟨j, rfl, e⟩ := edge h
  obtain ⟨j', hj, e'⟩ := edge h'
  obtain rfl := Fin.castLE_injective _ hj
  rcases e with e | e <;> rcases e' with e' | e' <;>
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (e.symm.trans e') <;>
    simp [Fin.ext h₁, Fin.ext h₂, Set.pair_comm]

private theorem not_feasible : ¬GraphThicknessFeasible (5, k5, 1) := by
  rintro ⟨f, hf⟩
  obtain rfl : f = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  have h : edgeGraph 5 (edgeClass (5, k5, 1) (fun _ => 0) 0) = ⊤ :=
    top_unique fun u v huv => ⟨huv, by revert u v; decide⟩
  have := (SimpleGraph.IsPlanar.degree_sum_bounds ⊤ (h ▸ hf 0) (by simp)).1
  simp at this

private theorem wellFormed (n : ℕ) {K : ℕ} (hK : 0 < K) : WellFormed (n + 5, k5, K) := by
  simp [WellFormed, k5, hK]

private theorem dec_k5 (n m : ℕ) :
    graphThicknessDec (bitEncode ((n + 5, k5, m + 10) : GraphThicknessInstance)) = true := by
  simp only [graphThicknessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨wellFormed n (Nat.succ_pos _), feasible n m⟩

-- One verifier has short certificates for all numbers of vertices and layers. It has none for five
-- vertices and one layer, and none for a bit string that encodes no instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    let accepts := fun x : List Bool => ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
    (∀ n m, accepts (bitEncode ((n + 5, k5, m + 10) : GraphThicknessInstance))) ∧
    ¬accepts (bitEncode ((5, k5, 1) : GraphThicknessInstance)) ∧ ¬accepts [true] := by
  obtain ⟨p, R, hR, h⟩ := graphThickness_mem_NP
  refine ⟨p, R, hR, fun n m => (h _).mp (dec_k5 n m), fun hw => ?_, fun hw => ?_⟩
  · simpa [graphThicknessDec, not_feasible] using (h _).mpr hw
  · have hd : bitDecode (α := GraphThicknessInstance) [true] = none := rfl
    simpa [graphThicknessDec, hd] using (h _).mpr hw

end CSLibExtTest.Complexity.NPComplete.GraphThicknessMemNP
