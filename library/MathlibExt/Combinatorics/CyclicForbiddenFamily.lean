/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosProblem180Wanted
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Defs

/-!
# Cyclic forbidden families

A finite family of finite simple graphs, each given as a `SimpleFiniteGraph` on the vertex type
`Fin vertNum`, is cyclic when every member contains a cycle, that is, when no member is acyclic in
the sense of Mathlib's `SimpleGraph.IsAcyclic`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ForbiddenFamily

open MathlibExt.Combinatorics.ErdosProblem180Wanted

/-- **Cyclic forbidden families.** A finite family $\mathcal F$ of finite simple graphs is cyclic
if every member contains a cycle. In other words, for each $F \in \mathcal F$, the graph $F$ is not
acyclic: the simple graph on `Fin F.vertNum` with adjacency `F.Adj` does not satisfy Mathlib's
`SimpleGraph.IsAcyclic`, which says that no closed walk is a cycle. The quantifier is over all
members, and the definition does not require the family to be nonempty, so the empty family is
cyclic. -/
def IsCyclic (𝓕 : Finset SimpleFiniteGraph) : Prop :=
  ∀ F ∈ 𝓕, ¬ (SimpleGraph.mk F.Adj ⟨F.symm⟩ ⟨F.loopless⟩).IsAcyclic

end MathlibExt.Combinatorics.ForbiddenFamily
