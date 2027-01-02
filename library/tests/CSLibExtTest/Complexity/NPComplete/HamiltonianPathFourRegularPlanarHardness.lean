/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanarHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-! # SAT reduces to HAMILTONIAN PATH on 4-regular planar graphs: tests -/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitEncode)
open Internal (Simple root)

-- The complete graph on the vertices `k, …, k + 3`.
private abbrev complete (k : ℕ) : List (ℕ × ℕ) :=
  [(k, k + 1), (k, k + 2), (k, k + 3), (k + 1, k + 2), (k + 1, k + 3), (k + 2, k + 3)]

private instance instDecidableRelAdj (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (edgeGraph n es).Adj :=
  fun _ _ => decidable_of_iff _ (SimpleGraph.fromRel_adj _ _ _).symm

-- Six old edges, all but one of the twelve edges of the triangles, and the nineteen new edges.
example : (root (complete 0)).length = 36 := by decide

-- The degrees can be computed, whichever instance their definition uses.
private theorem regular {n : ℕ} {es : List (ℕ × ℕ)} {i : (edgeGraph n es).LocallyFinite}
    (h : ∀ v, (Finset.univ.filter fun u => (edgeGraph n es).Adj v u).card = 3) :
    @SimpleGraph.IsRegularOfDegree _ (edgeGraph n es) i 3 := fun v => by
  rw [← h v, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

-- The complete graph on four vertices is planar and Hamiltonian.
example : hamiltonianPathFourRegularPlanarDec (bitEncode (toInstance (4, complete 0))) = true := by
  have hw : Simple 4 (complete 0) := by unfold Simple GraphColoring.WellFormed; decide
  have hd : ∀ v, (Finset.univ.filter fun u => (edgeGraph 4 (complete 0)).Adj v u).card = 3 := by
    decide +kernel
  have hp : (edgeGraph 4 (complete 0)).VisibleOrder ![0, 2, 1, 3] Fin.val := by
    refine ⟨by decide, Fin.val_injective, fun a b c d => ?_⟩
    revert a b c d
    decide +kernel
  exact (dec_iff hw (by decide) (regular hd) hp.planar).2
    (.of_cyclic_list _ [0, 1, 2, 3, 0] (by decide) rfl (by decide +kernel) (by decide) (by decide)
      (by decide))

-- Two disjoint copies of this graph have no Hamiltonian circuit.
example : hamiltonianPathFourRegularPlanarDec
    (bitEncode (toInstance (8, complete 0 ++ complete 4))) = false := by
  have hw : Simple 8 (complete 0 ++ complete 4) := by
    unfold Simple GraphColoring.WellFormed; decide
  have hd : ∀ v, (Finset.univ.filter fun u =>
      (edgeGraph 8 (complete 0 ++ complete 4)).Adj v u).card = 3 := by decide +kernel
  have hp : (edgeGraph 8 (complete 0 ++ complete 4)).VisibleOrder
      ![0, 2, 1, 3, 4, 6, 5, 7] Fin.val := by
    refine ⟨by decide, Fin.val_injective, fun a b c d => ?_⟩
    revert a b c d
    decide +kernel
  rw [Bool.eq_false_iff, ne_eq, dec_iff hw (by decide) (regular hd) hp.planar]
  intro h
  have side : ∀ u v : Fin 8, (edgeGraph 8 (complete 0 ++ complete 4)).Adj u v →
      (u < 4 ↔ v < 4) := by decide +kernel
  have sides {u v : Fin 8} (p : (edgeGraph 8 (complete 0 ++ complete 4)).Walk u v) :
      u < 4 ↔ v < 4 := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (side _ _ h).trans ih
  obtain ⟨p⟩ := h.connected.preconnected 0 4
  exact absurd (sides p) (by decide)

-- The problem is NP-complete.
example : Cslib.Complexity.NPComplete hamiltonianPathFourRegularPlanarDec :=
  ⟨hamiltonianPathFourRegularPlanar_mem_NP,
    .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_hamiltonianPathFourRegularPlanar⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathFourRegularPlanar
