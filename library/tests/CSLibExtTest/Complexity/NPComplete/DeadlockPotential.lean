/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlockPotential

/-! # Tests for the reduction of SAT to DEADLOCK POTENTIAL -/

namespace CSLibExtTest.Complexity.NPComplete.DeadlockPotential

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DeadlockPotential
open Cslib.CookLevin

private theorem sat_encode_iff (φ : CNF) : satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  constructor
  · intro ht
    have hmem : encodeCNF φ ∈ SATLang := by
      by_contra h
      simp only [satDec, ite_eq_right h] at ht
      cases ht
    obtain ⟨ψ, he, hs⟩ := hmem
    exact encodeCNF_injective he ▸ hs
  · intro hs
    have hmem : encodeCNF φ ∈ SATLang := ⟨φ, rfl, hs⟩
    simp only [satDec, ite_eq_left hmem]

private theorem sat_yes : satDec (encodeCNF [[(0, true), (1, true)], [(0, false)]]) = true := by
  rw [sat_encode_iff]
  exact ⟨fun j => decide (j = 1), by simp⟩

private theorem sat_no : satDec (encodeCNF [[(0, true)], [(0, false)]]) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨v, hv⟩ := (sat_encode_iff _).mp h
  have h₁ := hv [(0, true)] (by simp)
  have h₂ := hv [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
  obtain ⟨_, _, ⟨rfl, rfl⟩, h₁⟩ := h₁
  obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := h₂
  cases h₁.symm.trans h₂

private theorem sat_malformed : satDec [true] = false := by
  rw [Bool.eq_false_iff]
  intro h
  have hx : [true] ∈ SATLang := by
    by_contra hm
    simp only [satDec, ite_eq_right hm] at h
    cases h
  obtain ⟨φ, he, _⟩ := hx
  have hd := congrArg decodeCNF he
  have hbad : decodeCNF [true] = none := rfl
  rw [decodeCNF_encodeCNF, hbad] at hd
  cases hd

/-- An accepted bit string encodes a well-formed instance with a deadlocked extension. -/
private theorem exists_instance {x : List Bool} (h : deadlockPotentialDec x = true) :
    ∃ i : DeadlockPotentialInstance, bitDecode x = some i ∧ WellFormed i ∧
      ∃ T, IsDeadlocked i (i.2.2 ++ T) := by
  classical
  unfold deadlockPotentialDec at h
  split at h
  · rename_i i hi
    exact ⟨i, hi, of_decide_eq_true h⟩
  · cases h

-- One polynomial-time function sends a satisfiable formula to a well-formed instance that can
-- deadlock, and sends a contradiction and a truncated formula to no-instances.
example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    (∃ i : DeadlockPotentialInstance,
      bitDecode (reduce (encodeCNF [[(0, true), (1, true)], [(0, false)]])) = some i ∧
        WellFormed i ∧ ∃ T, IsDeadlocked i (i.2.2 ++ T)) ∧
    deadlockPotentialDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    deadlockPotentialDec (reduce [true]) = false := by
  obtain ⟨reduce, hp, hc⟩ := satDec_polyManyOneRed_deadlockPotential
  exact ⟨reduce, hp, exists_instance ((hc _).symm.trans sat_yes), (hc _).symm.trans sat_no,
    (hc _).symm.trans sat_malformed⟩

end CSLibExtTest.Complexity.NPComplete.DeadlockPotential
