/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.RichnessLemma

/-!
# Tests for the deterministic richness lemma

* For `X = Y = Bool`, the function `f x y = x` and the protocol in which Alice sends `x`
  (a `[1, 0]`-protocol), the richness lemma with `u = 1` and `v = 2` gives a `1`-rectangle
  `A × B` with `1 ≤ |A| * 2` and `2 ≤ |B| * 2`.
* For `X = Y = Unit`, the constant-`true` function and the output leaf `true` (a
  `[0, 0]`-protocol), the function is `(2, 0)`-rich, and no `1`-rectangle `A × B` has
  `2 ≤ |A| * 2 ^ 0`. These are the hypotheses of the richness lemma for `u = 2`, `v = 0` and
  `a = b = 0` other than `0 < v`, and its conclusion fails.
-/

open MathlibExt.Computability.CommunicationComplexity
open MathlibExt.TheoryOfComputation.RichnessLemmaWanted

/-- For `X = Y = Bool`, `f x y = x` and the protocol in which Alice sends `x`, with `u = 1`,
`v = 2`, `a = 1` and `b = 0`, there is a `1`-rectangle `A × B` with `1 ≤ |A| * 2` and
`2 ≤ |B| * 2`. -/
example : ∃ (A : Set Bool) (B : Set Bool),
    IsOneRectangle (fun x _ => x) A B ∧ 1 ≤ A.ncard * 2 ^ 1 ∧ 2 ≤ B.ncard * 2 ^ (1 + 0) := by
  refine richness_lemma_wanted (fun x _ => x) 1 2 1 0 (by norm_num) ?_
    (.alice (fun x => x) (.output false) (.output true)) ?_ ?_
  · simp [IsRich]
  · intro x y
    cases x <;> rfl
  · intro x y
    cases x <;> simp [Protocol.bitsSent]

/-- For `X = Y = Unit`, the constant-`true` function is `(2, 0)`-rich, the output leaf `true`
computes it and is a `[0, 0]`-protocol, and no `1`-rectangle `A × B` has `2 ≤ |A| * 2 ^ 0`. -/
example : IsRich (fun (_ : Unit) (_ : Unit) => true) 2 0 ∧
    (Protocol.output true : Protocol Unit Unit).Computes (fun _ _ => true) ∧
    (Protocol.output true : Protocol Unit Unit).IsABProtocol 0 0 ∧
    ¬ ∃ (A : Set Unit) (B : Set Unit),
      IsOneRectangle (fun _ _ => true) A B ∧ 2 ≤ A.ncard * 2 ^ 0 ∧ 0 ≤ B.ncard * 2 ^ (0 + 0) := by
  refine ⟨Nat.zero_le _, fun _ _ => rfl, fun _ _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  rintro ⟨A, B, -, h, -⟩
  have := Set.ncard_le_card A
  simp only [Nat.card_unique] at this
  omega
