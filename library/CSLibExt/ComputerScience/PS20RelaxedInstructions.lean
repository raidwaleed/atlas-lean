/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Tactic.TypeStar

@[expose] public section

namespace Cslib.ComputerScience.PS20RelaxedInstructions

/-- **Shared locations of the generation branch.** The location set consists of the four
distinct names $x$, $\mathit{index}$, $\mathit{term}$, and $\mathit{validate}$. -/
inductive Location where
  | x
  | index
  | term
  | validate

/-- **Relaxed instructions with continuations.** For a value set $D$ and a continuation set
$K$, a relaxed read specifies a location and a function $D \to K$ selecting the continuation
from the value read. A relaxed write specifies a location, a constant in $D$ to store, and
one continuation in $K$. -/
inductive Instruction (D K : Type*) where
  | readRlx (loc : Location) (onValue : D → K)
  | writeRlx (loc : Location) (value : D) (next : K)

end Cslib.ComputerScience.PS20RelaxedInstructions
