/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic

/-! # Directed graphs with vertex colors -/

@[expose] public section

namespace Cslib.MachineLearning.AggregateCombineGNN

/-- An `n`-graph on the vertex type `V`: a directed graph, self-loops allowed, together with `n`
vertex colors `U_c ⊆ V`. The source's vertex set is nonempty and finite; this is imposed by
`[Fintype V]` and `[Nonempty V]` where it is used. -/
structure NGraph (n : ℕ) (V : Type*) extends Digraph V where
  /-- The vertices of color `c`. -/
  color : Fin n → Set V

end Cslib.MachineLearning.AggregateCombineGNN
