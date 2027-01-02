/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.BPPComplement
import CSLibExt.Computability.Complexity.PSubsetBPP
import CSLibExt.Computability.Complexity.PolyTimeCore

/-!
# Tests for the closure of BPP under complement
-/

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

-- The complement accepts exactly the strings that the problem rejects.
example (L : DecisionProblem) (x : List Bool) : Lᶜ x = true ↔ L x = false := by
  simp

-- The complement of a problem in P is in BPP.
example {L : DecisionProblem} (h : L ∈ P) : Lᶜ ∈ BPP :=
  (bpp_closed_under_compl.1 L).1 (p_subset_bpp h)

-- The problem that rejects every string is in BPP, and so is its complement.
example : (fun _ ↦ false : DecisionProblem) ∈ BPP ∧ (fun _ ↦ false : DecisionProblem)ᶜ ∈ BPP := by
  have h : (fun _ ↦ false : DecisionProblem) ∈ BPP :=
    p_subset_bpp (Cslib.Complexity.PolyTimeCore.isPolyTime_const false)
  exact ⟨h, (bpp_closed_under_compl.1 _).1 h⟩
