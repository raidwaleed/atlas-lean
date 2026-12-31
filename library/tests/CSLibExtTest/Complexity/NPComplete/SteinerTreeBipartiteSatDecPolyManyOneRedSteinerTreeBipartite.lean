/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SteinerTreeBipartiteSatDecPolyManyOneRedSteinerTreeBipartite

/-!
# Decision preservation for the bipartite Steiner tree reduction
-/

namespace CSLibExtTest.Complexity.NPComplete.SteinerTreeBipartite

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.SteinerTreeBipartite

private def satisfiable : CNF := [[(0, true), (1, false)], [(1, true)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

private lemma sat_yes : satDec (encodeCNF satisfiable) = true := by
  have h : encodeCNF satisfiable ∈ SATLang := by
    refine ⟨satisfiable, rfl, fun _ => true, ?_⟩
    intro C hC
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, rfl⟩
    · exact ⟨1, true, by simp, rfl⟩
  simp [satDec, h]

private lemma sat_no : satDec (encodeCNF contradictory) = false := by
  have h : ¬ IsSATEncoded (encodeCNF contradictory) := by
    rintro ⟨φ, hφ, hs⟩
    obtain rfl := encodeCNF_injective hφ
    obtain ⟨v, hv⟩ := hs
    have h₁ := hv [(0, true)] (by simp [contradictory])
    have h₂ := hv [(0, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at h₁ h₂
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₁⟩ := h₁
    obtain ⟨_, _, ⟨rfl, rfl⟩, h₂⟩ := h₂
    simp [h₁] at h₂
  simp [satDec, SATLang, h]

private lemma sat_malformed : satDec [] = false := by
  have h : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, h]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    steinerTreeBipartiteDec (f (encodeCNF satisfiable)) = true ∧
    steinerTreeBipartiteDec (f (encodeCNF contradictory)) = false ∧
    steinerTreeBipartiteDec (f []) = false := by
  obtain ⟨f, hf, hc⟩ := satDec_polyManyOneRed_steinerTreeBipartite
  exact ⟨f, hf, (hc _).symm.trans sat_yes, (hc _).symm.trans sat_no,
    (hc _).symm.trans sat_malformed⟩

end CSLibExtTest.Complexity.NPComplete.SteinerTreeBipartite
