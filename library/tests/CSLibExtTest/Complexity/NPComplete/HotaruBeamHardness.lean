/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HotaruBeamHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases of the reduction to Hotaru Beam

One map must distinguish the empty conjunction from a conjunction containing an empty
clause, and it must reject an input with no valid SAT encoding.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.HotaruBeam

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    hotaruBeamDec (f (encodeCNF [])) = true ∧
    hotaruBeamDec (f (encodeCNF [[]])) = false ∧ hotaruBeamDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_hotaruBeam
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨a, ha⟩
    simpa using ha [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
