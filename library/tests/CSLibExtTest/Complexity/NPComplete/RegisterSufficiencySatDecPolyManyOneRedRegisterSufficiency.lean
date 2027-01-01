/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RegisterSufficiencySatDecPolyManyOneRedRegisterSufficiency
import CSLibExt.Complexity.NPComplete.RegisterSufficiencyNPComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for REGISTER SUFFICIENCY

A single polynomial-time many-one reduction from SAT sends the empty conjunction to a
yes-instance, a formula consisting of one empty clause to a no-instance and the malformed
string `[true]` to a no-instance.

The second example checks NP-completeness of the encoded REGISTER SUFFICIENCY problem.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiency

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ x, satDec x = registerSufficiencyDec (f x)) ∧
    registerSufficiencyDec (f (encodeCNF [])) = true ∧
    registerSufficiencyDec (f (encodeCNF [[]])) = false ∧
    registerSufficiencyDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_registerSufficiency
  refine ⟨f, hf, h, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    have hempty := hv [] (by simp)
    simp at hempty
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

example : Cslib.Complexity.NPComplete registerSufficiencyDec :=
  registerSufficiency_npComplete
