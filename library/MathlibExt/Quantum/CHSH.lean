/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Classical CHSH bound

In the CHSH game, Alice and Bob receive bits `x, y` and
output bits; deterministic strategies win the pair `(x, y)`
when `A x XOR B y = x AND y`. At most three of the four
input pairs can win. The quantum violation is not included
here.
-/

@[expose] public section

/-- CHSH win predicate (classical core of QCI-05): Alice and
Bob output bits `A x`, `B y` on inputs `x y`; they win when
`A x XOR B y = x AND y`. -/
def chshWin (A B : Fin 2 → Bool) (x y : Fin 2) : Bool :=
  (A x != B y) == (x == 1 && y == 1)

/-- Classical CHSH bound: for any deterministic strategies,
at most 3 of the 4 input pairs win. -/
theorem chsh_le_three (A B : Fin 2 → Bool) :
    (Finset.univ.filter (fun p : Fin 2 × Fin 2 => chshWin A B p.1 p.2)).card
      ≤ 3 := by
  revert A B
  decide

/-- In particular no deterministic strategy wins all four. -/
theorem chsh_not_all (A B : Fin 2 → Bool) :
    ¬ ∀ x y : Fin 2, chshWin A B x y = true := by
  intro h
  have hle := chsh_le_three A B
  simp [h] at hle

end
