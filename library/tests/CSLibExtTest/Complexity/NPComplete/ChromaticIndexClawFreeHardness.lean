/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChromaticIndexClawFreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT to CHROMATIC INDEX for claw-free graphs
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ChromaticIndexClawFree

-- One polynomial-time map sends a satisfiable formula to a yes-instance, and both an unsatisfiable
-- formula and the empty input, which encodes no formula, to no-instances.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chromaticIndexClawFreeDec (f (encodeCNF [[(0, true)]])) = true ∧
    chromaticIndexClawFreeDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    chromaticIndexClawFreeDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chromaticIndexClawFree
  refine ⟨f, hf, ?_⟩
  simp only [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  exact ⟨⟨fun _ => true, by simp⟩, by simp [Cslib.Logic.LegacyPL.CNFSat],
    by simp [satDec_of_decodeCNF_eq_none (x := []) (by decide)]⟩
