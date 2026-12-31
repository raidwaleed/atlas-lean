/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.EnsembleComputation.Hardness
import CSLibExt.Complexity.NPComplete.EnsembleComputationNPComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-!
# Tests for VERTEX COVER reduces to ENSEMBLE COMPUTATION

A single polynomial-time many-one reduction from VERTEX COVER to ENSEMBLE COMPUTATION has the
following outcomes. `encodeKG k n b` is the bit string of `k` ones, a zero, `n` ones, a zero and
the bits `b`. For `n = 2` and one bit `b`, it asks whether the graph on two vertices whose single
pair has the bit `b` (an edge when `b` is true) has a vertex cover of exactly `k` vertices.

* `encodeKG 1 2 [true]` (one edge, `k = 1`) goes to a bit string that ENSEMBLE COMPUTATION
  accepts.
* `encodeKG 0 2 [true]` (one edge, `k = 0`) goes to a bit string that it rejects.
* `encodeKG 2 2 [true]` (one edge, `k = n = 2`) goes to a bit string that it accepts.
* `encodeKG 3 2 [true]` (one edge, `k = 3 > n = 2`) goes to a bit string that it rejects.
* `encodeKG 0 2 [false]` (no edge, `k = 0`) goes to a bit string that it accepts.
* `encodeKG 1 2 []` (`n = 2` with no pair bit) goes to a bit string that it rejects.
* `[true]` (a bit string with no zero) goes to a bit string that it rejects.

The last example states that ENSEMBLE COMPUTATION is NP-complete.
-/

open MetaMathlibExt.Complexity.NPComplete.EnsembleComputation
open Cslib.Complexity.Karp

-- VERTEX COVER accepts `encodeKG k 2 [b]` exactly when the graph on two vertices with pair bit `b`
-- has a vertex cover of exactly `k` vertices.
private theorem cover_two (k : ℕ) (b : Bool) :
    vertexCoverDec (encodeKG k 2 [b]) = true ↔
      ∃ s : Finset (Fin 2), s.card = k ∧ (toGraph 2 [b]).IsVertexCover (s : Set (Fin 2)) := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true]
  exact and_iff_right rfl

-- A single polynomial-time many-one reduction from VERTEX COVER to ENSEMBLE COMPUTATION has the
-- seven outcomes listed in the overview, in that order.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, vertexCoverDec x = ensembleComputationDec (f x)) ∧
    ensembleComputationDec (f (encodeKG 1 2 [true])) = true ∧
    ensembleComputationDec (f (encodeKG 0 2 [true])) = false ∧
    ensembleComputationDec (f (encodeKG 2 2 [true])) = true ∧
    ensembleComputationDec (f (encodeKG 3 2 [true])) = false ∧
    ensembleComputationDec (f (encodeKG 0 2 [false])) = true ∧
    ensembleComputationDec (f (encodeKG 1 2 [])) = false ∧
    ensembleComputationDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := vertexCoverDec_polyManyOneRed_ensembleComputation
  refine ⟨f, hf, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← h]
  · have key : ∀ v w : Fin 2, v ≠ w ∧ adjBits 2 [true] v w = true →
        v ∈ ({0} : Finset (Fin 2)) ∨ w ∈ ({0} : Finset (Fin 2)) := by decide
    exact (cover_two 1 true).mpr ⟨{0}, rfl, fun v w hvw => key v w hvw⟩
  · rw [Bool.eq_false_iff, ne_eq, cover_two]
    rintro ⟨s, hs, hcov⟩
    rw [Finset.card_eq_zero] at hs
    subst hs
    simpa using hcov (v := 0) (w := 1) ⟨by decide, by decide⟩
  · exact (cover_two 2 true).mpr ⟨Finset.univ, rfl, fun _ _ _ => Or.inl (by simp)⟩
  · rw [Bool.eq_false_iff, ne_eq, cover_two]
    rintro ⟨s, hs, -⟩
    have := s.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  · have key : ∀ v w : Fin 2, ¬ (v ≠ w ∧ adjBits 2 [false] v w = true) := by decide
    exact (cover_two 0 false).mpr ⟨∅, rfl, fun v w hvw => absurd hvw (key v w)⟩
  · rw [Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact fun h => absurd h.1 (by decide)
  · exact kgDec_of_decodeKG_eq_none rfl

-- ENSEMBLE COMPUTATION is NP-complete.
example : Cslib.Complexity.NPComplete ensembleComputationDec := ensembleComputation_npComplete
