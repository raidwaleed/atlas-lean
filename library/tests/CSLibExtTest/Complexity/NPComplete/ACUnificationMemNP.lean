/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ACUnificationMemNP

/-! # Tests for the AC-UNIFICATION certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.ACUnification

private instance instDecidableBelow (ac : List ℕ) (D : List Value) (k : ℕ) :
    Decidable (Below ac D k) := by
  unfold Below
  infer_instance

private instance instDecidableNode (ar ac : List ℕ) (D : List Value) (k : ℕ) (ks : List ℕ) :
    Decidable (Node ar ac D k ks) := by
  unfold Node
  infer_instance

private instance instDecidableLocal (i : Input) (c : Cert) (r : Row) : Decidable (Local i c r) := by
  unfold Local
  infer_instance

private instance instDecidableValid (i : Input) (c : Cert) : Decidable (Valid i c) := by
  unfold Valid
  infer_instance

-- Symbols f (AC), g (unary) and a (constant).
private def symbols : List ℕ := [2, 1, 0]
private def f (l r : Entry) (k : ℕ) : Entry := ((1, 0) :: (l.1 ++ r.1), k)
private def g (e : Entry) (k : ℕ) : Entry := ((1, 1) :: e.1, k)
private def a (k : ℕ) : Entry := ([(1, 2)], k)
private def x (k : ℕ) : Entry := ([(0, 0)], k)
private def y (k : ℕ) : Entry := ([(0, 1)], k)

/-! ### Repeated factors

`f(x, x)` and `f(y, f(y, y))` unify: `x` is the third and `y` the second power of a variable. -/

private def powers : Input :=
  (symbols, [0], 2, (f (x 2) (x 2) 4).1, (f (y 1) (f (y 1) (y 1) 3) 4).1)
private def powerRows : List Row :=
  [(x 2, []), (y 1, []), (f (x 2) (x 2) 4, [x 2, x 2]), (f (y 1) (y 1) 3, [y 1, y 1]),
    (f (y 1) (f (y 1) (y 1) 3) 4, [y 1, f (y 1) (y 1) 3])]

private theorem powers_valid :
    Valid powers ([(3, []), (0, [2]), (0, [3]), (0, [4]), (0, [6])], powerRows) := by
  decide

example : ACUnificationFeasible powers := (sound powers_valid).2

-- The multiplicities of the arguments must add up.
example : ¬ Valid powers ([(3, []), (0, [2]), (0, [3]), (0, [4]), (0, [5])], powerRows) := by
  decide

-- The same variable cannot get a second value elsewhere in the table.
example : ¬ Valid powers
    ([(3, []), (0, [2]), (0, [3]), (0, [4]), (0, [6])], (x 1, []) :: powerRows) := by
  decide

-- An AC value is no empty product and no factor of itself.
example : ¬ Below [0] [(0, [])] 0 := by decide
example : ¬ Below [0] [(3, []), (0, [0, 1])] 1 := by decide

/-! ### Free symbols

`f(x, g(a))` and `f(g(y), a)` unify with `x` and `y` both equal to `a`. -/

private def mixed : Input := (symbols, [0], 2, (f (x 1) (g (a 1) 2) 3).1, (f (g (y 1) 2) (a 1) 3).1)
private def mixedRows : List Row :=
  [(x 1, []), (y 1, []), (a 1, []), (g (a 1) 2, [a 1]), (g (y 1) 2, [y 1]),
    (f (x 1) (g (a 1) 2) 3, [x 1, g (a 1) 2]), (f (g (y 1) 2) (a 1) 3, [g (y 1) 2, a 1])]

private theorem mixed_valid :
    Valid mixed ([(3, []), (2, []), (1, [1]), (0, [0, 1, 1])], mixedRows) := by
  decide

example : ACUnificationFeasible mixed := (sound mixed_valid).2

-- A value keeps the head of the term, and it is not its own argument.
example : ¬ Valid mixed ([(3, []), (3, []), (1, [1]), (0, [0, 1, 1])], mixedRows) := by decide
example : ¬ Valid mixed ([(3, []), (2, []), (1, [2]), (0, [0, 1, 1])], mixedRows) := by decide

end MetaMathlibExt.Complexity.NPComplete.ACUnification
