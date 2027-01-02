/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.LTLPSPACEComplete

/-! Tests for the three LTL decision problems on small instances, and consequences of their
PSPACE-completeness. -/

namespace CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
open Cslib.LTL Cslib.LTL.Word MetaMathlibExt.BitstringEncoding

private abbrev holds (s : Set ℕ) (a : ℕ) : Prop := a ∈ s

-- An atom is satisfiable but not valid.
example : ltlSatDec (bitEncode (Formula.atom 0).tokens) = true := by
  have h : Satisfiable holds (.atom 0) := ⟨⟨fun _ => {0}⟩, rfl⟩
  simp [ltlSatDec, Formula.decodeList_tokens, h]

example : ltlValidDec (bitEncode (Formula.atom 0).tokens) = false := by
  have h : ¬ Valid holds (.atom 0) := fun h => h ⟨fun _ => ∅⟩
  simp [ltlValidDec, Formula.decodeList_tokens, h]

-- A contradiction is not satisfiable, and its negation is valid.
private def contradiction : Formula ℕ := .and (.atom 0) (.not (.atom 0))

example : ltlSatDec (bitEncode contradiction.tokens) = false := by
  have h : ¬ Satisfiable holds contradiction := fun ⟨_, h⟩ => h.2 h.1
  simp [ltlSatDec, Formula.decodeList_tokens, h]

example : ltlValidDec (bitEncode (Formula.not contradiction).tokens) = true := by
  have h : Valid holds (.not contradiction) := fun _ h => h.2 h.1
  simp [ltlValidDec, Formula.decodeList_tokens, h]

-- Lists which are not the tokens of a formula are rejected: an invalid token, a negation with no
-- argument, a token too many and the empty list.
example (l : List ℕ)
    (h : l ∈ [[Nat.pair 1 1], [Nat.pair 2 0], [Nat.pair 1 0, Nat.pair 1 0], []]) :
    ltlSatDec (bitEncode l) = false ∧ ltlValidDec (bitEncode l) = false := by
  have hn : Formula.decodeList l = none := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [Formula.decodeList, Formula.parseFuel, Nat.unpair_pair]
  simp [ltlSatDec, ltlValidDec, hn]

private abbrev Instance := ℕ × List (ℕ × ℕ) × List (List ℕ) × ℕ × List ℕ

-- One world with a loop: its only path repeats this world.
private theorem models_loop (vals : List (List ℕ)) (φ : Formula ℕ)
    (h : Satisfies (fun w a => a ∈ vals.getD w []) ⟨fun _ => 0⟩ φ) :
    ltlModelCheckDec (bitEncode ((1, [(0, 0)], vals, 0, φ.tokens) : Instance)) = true := by
  simp only [ltlModelCheckDec, bitDecode_bitEncode, Formula.decodeList_tokens]
  refine ite_eq_left ⟨by simp, by simp, by simp, fun w hw => ?_⟩
  rw [ModelChecking.isRun_iff] at hw
  have : w = ⟨fun _ => 0⟩ := by
    refine Cslib.ωSequence.ext fun n => ?_
    obtain ⟨_, hn⟩ := hw.2 n
    simp only [kripkeLTS, List.mem_singleton, Prod.mk.injEq] at hn
    exact hn.1
  rwa [this]

example : ltlModelCheckDec
    (bitEncode ((1, [(0, 0)], [[0]], 0, (Formula.atom 0).tokens) : Instance)) = true :=
  models_loop _ _ (by simp [Satisfies])

-- A world without a row has no true atom.
example : ltlModelCheckDec
    (bitEncode ((1, [(0, 0)], [], 0, (Formula.not (.atom 0)).tokens) : Instance)) = true :=
  models_loop _ _ (by simp [Satisfies])

-- The loop violates an atom which is false at its world.
example : ltlModelCheckDec
    (bitEncode ((1, [(0, 0)], [[1]], 0, (Formula.atom 0).tokens) : Instance)) = false := by
  simp only [ltlModelCheckDec, bitDecode_bitEncode, Formula.decodeList_tokens]
  refine ite_eq_right fun h => ?_
  have := h.2.2.2 ⟨fun _ => 0⟩ ((ModelChecking.isRun_iff _ _ _).mpr
    ⟨rfl, fun _ => ⟨(), List.mem_singleton_self _⟩⟩)
  simp [Satisfies] at this

-- A structure with a deadlock, with an edge to a world outside or with such a start world is
-- rejected, whatever the formula.
example (φ : Formula ℕ) (E : List (ℕ × ℕ)) (s : ℕ)
    (h : (E, s) ∈ [([], 0), ([(0, 0), (0, 1)], 0), ([(0, 0)], 1)]) :
    ltlModelCheckDec (bitEncode ((1, E, [[0]], s, φ.tokens) : Instance)) = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [ltlModelCheckDec, Formula.decodeList_tokens]

-- The three problems reduce to one another.
example : Cslib.CookLevin.PolyManyOneRed ltlSatDec ltlValidDec :=
  ltl_pspace_complete.2.1.2 _ ltl_pspace_complete.1.1

example : Cslib.CookLevin.PolyManyOneRed ltlModelCheckDec ltlSatDec :=
  ltl_pspace_complete.1.2 _ ltl_pspace_complete.2.2.1

end CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete
