/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.LTLPSPACE.PositionTableau

/-! Tests for truth annotations of token lists. -/

namespace CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete

open MetaMathlibExt.Complexity.KeyTheorems.LTLPSPACEComplete
open Cslib.LTL Cslib.LTL.Word

-- `⊤ U p` has the tokens `30, 2, 1`: its second argument is at position `2`.
private def eventually : Formula ℕ := .until .top (.atom 1)

private theorem tokens_eventually : eventually.tokens = [30, 2, 1] := by
  simp [eventually, Formula.tokens, Nat.pair]

example : second eventually.tokens 0 = 2 := by
  have h : eventually.tokens.drop 1 = (Formula.top : Formula ℕ).tokens ++ [1] := by
    rw [tokens_eventually]; rfl
  rw [second, h, firstLength_tokens]; rfl

-- An until formula is true if its second argument is, or its first one and itself afterwards.
example (l : List ℕ) (A b b' : ℕ → Bool) (i : ℕ) :
    required l A b b' 30 i = (b (second l i) || (b (i + 1) && b' i)) := rfl

-- On a word on which `p` never holds, the annotation of `⊤ U p` is false at its root.
example : truthAt (fun (s : Set ℕ) a => a ∈ s) ⟨fun _ => ∅⟩ eventually.tokens 0 0 = false := by
  rw [Bool.eq_false_iff, Ne, truthAt_zero]
  rintro ⟨k, hk, -⟩
  exact hk

end CSLibExtTest.Complexity.KeyTheorems.LTLPSPACEComplete
