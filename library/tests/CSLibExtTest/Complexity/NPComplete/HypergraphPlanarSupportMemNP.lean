/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HypergraphPlanarSupportMemNP

namespace CSLibExtTest.Complexity.NPComplete.HypergraphPlanarSupport

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HypergraphPlanarSupport

-- A repeated label makes a singleton, even when the vertex count is exponentially
-- larger than its encoding. An empty row, in contrast, must be rejected.
private def singletonRow (n : ℕ) : HypergraphPlanarSupportInstance := (n + 1, [[n, n]])

private lemma singleton_yes (n : ℕ) :
    hypergraphPlanarSupportDec (bitEncode (singletonRow n)) = true := by
  simp only [hypergraphPlanarSupportDec, bitDecode_bitEncode, decide_eq_true_eq, singletonRow]
  refine ⟨by simp [WellFormed], ⊥, Or.inr ⟨fun v => ((v.val : ℝ), 0), ?_, ?_, ?_⟩, ?_⟩
  · intro a b he
    exact Fin.ext (by simpa using congrArg Prod.fst he)
  · simp
  · simp
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let r : hyperedgeSet (n + 1) [n, n] := ⟨⟨n, Nat.lt_succ_self n⟩, by simp [hyperedgeSet]⟩
    refine ⟨r, fun v => ?_⟩
    have e : v = r := Subtype.ext (Fin.ext (by simpa [hyperedgeSet] using v.property))
    rw [e]

example : ∃ (P : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ n : ℕ,
      (∃ w : List Bool, w.length ≤ P.eval (bitEncode (singletonRow n)).length ∧
        R (bitEncode (singletonRow n), w) = true) ∧
      ¬∃ w : List Bool,
        w.length ≤ P.eval (bitEncode ((n, [[]]) : HypergraphPlanarSupportInstance)).length ∧
        R (bitEncode ((n, [[]]) : HypergraphPlanarSupportInstance), w) = true := by
  obtain ⟨P, R, hR, h⟩ := hypergraphPlanarSupport_mem_NP
  refine ⟨P, R, hR, fun n => ⟨(h _).mp (singleton_yes n), ?_⟩⟩
  rw [← h]
  simp [hypergraphPlanarSupportDec, WellFormed]

end CSLibExtTest.Complexity.NPComplete.HypergraphPlanarSupport
