/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumSnpRemovalNP

/-!
# Tests for minimum SNP removal

An empty matrix of width `2^100` is accepted without removing any columns. Undecodable inputs
and malformed matrices are rejected. A three-row conflict triangle is rejected at budget zero
and accepted at budget one.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumSnpRemovalNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MinimumFragmentRemoval (fragmentConflictGraph)
open MinimumSnpRemoval

example : minimumSnpRemovalDec ∈ Cslib.Complexity.NP := minimumSnpRemoval_mem_NP

-- The empty matrix needs no removals, even with a large binary width.
example : minimumSnpRemovalDec (bitEncode ((2 ^ 100, [], 0) : MinimumErrorCorrectionInstance)) =
    true := by
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, MinimumFragmentRemoval.WellFormed,
    MinimumErrorCorrection.WellFormed], ∅, by decide, ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩⟩
  intro a
  exact Fin.elim0 a

-- An unframed input and two distinct violations of well-formedness.
example : minimumSnpRemovalDec [] = false := rfl

example : minimumSnpRemovalDec (bitEncode ((2, [[0]], 9) : MinimumErrorCorrectionInstance)) =
    false := by
  simp [minimumSnpRemovalDec, WellFormed, MinimumFragmentRemoval.WellFormed,
    MinimumErrorCorrection.WellFormed]

example : minimumSnpRemovalDec (bitEncode ((1, [[3]], 9) : MinimumErrorCorrectionInstance)) =
    false := by
  simp [minimumSnpRemovalDec, WellFormed, MinimumFragmentRemoval.WellFormed,
    MinimumErrorCorrection.WellFormed]

private def triangle (budget : ℕ) : MinimumErrorCorrectionInstance :=
  (2, [[0, 0], [1, 0], [0, 1]], budget)

-- Removing the first column leaves only the edges to the third row.
example : minimumSnpRemovalDec (bitEncode (triangle 1)) = true := by
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [triangle, WellFormed, MinimumFragmentRemoval.WellFormed,
    MinimumErrorCorrection.WellFormed], {(0 : Fin 2)}, by decide,
    ⟨SimpleGraph.Coloring.mk (fun r => if r.val = 2 then 1 else 0) ?_⟩⟩
  change ∀ {a b : Fin 3}, _ → _
  dsimp [fragmentConflictGraph, SimpleGraph.fromRel, MinimumFragmentRemoval.ConflictAt,
    removeColumns, triangle]
  decide

-- Without a removal, every pair of rows conflicts, so two colors cannot suffice.
example : minimumSnpRemovalDec (bitEncode (triangle 0)) = false := by
  simp only [minimumSnpRemovalDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, C, hk, hb⟩
  have hC : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
  subst C
  obtain ⟨color⟩ := hb
  have edge {a b : Fin 3} (h : a ≠ b) :
      (fragmentConflictGraph (removeColumns (triangle 0) ∅)).Adj a b := by
    revert a b
    dsimp [fragmentConflictGraph, SimpleGraph.fromRel, MinimumFragmentRemoval.ConflictAt,
      removeColumns, triangle]
    decide
  have ab := color.valid (v := (0 : Fin 3)) (w := (1 : Fin 3)) (edge (by decide))
  have bc := color.valid (v := (1 : Fin 3)) (w := (2 : Fin 3)) (edge (by decide))
  have ca := color.valid (v := (2 : Fin 3)) (w := (0 : Fin 3)) (edge (by decide))
  omega

end CSLibExtTest.Complexity.NPComplete.MinimumSnpRemovalNP
