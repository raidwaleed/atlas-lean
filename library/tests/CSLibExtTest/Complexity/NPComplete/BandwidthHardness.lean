/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BandwidthHardness

/-! # Tests for the reduction from SAT to BANDWIDTH -/

open Cslib.CookLevin MetaMathlibExt.Complexity.NPComplete.Bandwidth

-- One reduction accepts the empty conjunction and rejects the malformed empty bit string.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    bandwidthDec (f (encodeCNF [])) = true ∧ bandwidthDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bandwidth
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, satDec]
    exact ite_eq_left (show encodeCNF [] ∈ SATLang from
      ⟨[], rfl, fun _ => false, by simp⟩)
  · rw [← h, satDec]
    apply ite_eq_right
    rintro ⟨φ, hφ, -⟩
    have hz := encodeCNF_length φ
    rw [hφ, List.length_nil] at hz
    omega
