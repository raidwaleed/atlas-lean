/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

namespace Domains.Biology.Phylogenetics.CharacterCompatibility

/-- **Compatible characters.** A family $C$ of partitions of a finite taxon set $X$ is
compatible if there is a finite unrooted tree whose leaves are bijectively labelled by $X$
and which satisfies the following condition for every $\chi \in C$: the map sending each
labelled leaf to its block of $\chi$ extends to a map from all vertices to the blocks of
$\chi$ such that each fiber induces a connected subgraph. A leaf is a vertex with exactly
one neighbor. -/
def Compatible {m : ℕ} (C : Set (Setoid (Fin m))) : Prop :=
  ∃ (k : ℕ) (T : SimpleGraph (Fin k)), T.IsTree ∧
    ∃ e : Fin m ≃ {v : Fin k // ∃! w : Fin k, T.Adj v w},
      ∀ χ ∈ C, ∃ f : Fin k → Quotient χ,
        (∀ x : Fin m, f (e x).val = Quotient.mk χ x) ∧
        ∀ s : Quotient χ, (T.induce {v | f v = s}).Connected

end Domains.Biology.Phylogenetics.CharacterCompatibility
