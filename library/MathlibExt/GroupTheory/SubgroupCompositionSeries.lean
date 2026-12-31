/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Finite composition series of a group

The predicate `IsCompositionSeries` on finite sequences of subgroups: a chain
`⊥ = s₀ ≤ s₁ ≤ ⋯ ≤ s_m = ⊤`, each term normal in the next with simple quotient.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted

/-- **Finite composition series.** Let $G$ be a group and $m$ a natural number. A sequence
$s_0, s_1, \dots, s_m$ of subgroups of $G$ is a composition series of length $m$ if $s_0$ is the
trivial subgroup, $s_m = G$, and for each $i < m$ the subgroup $s_i$ is a normal subgroup of
$s_{i+1}$ and the quotient $s_{i+1}/s_i$ is a simple group. -/
def IsCompositionSeries {G : Type} [Group G] {m : ℕ} (s : Fin (m + 1) → Subgroup G) : Prop :=
  s 0 = ⊥ ∧ s (Fin.last m) = ⊤ ∧ ∀ i : Fin m, s i.castSucc ≤ s i.succ ∧
    ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
      IsSimpleGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))

end MathlibExt.GroupTheory.AlternatingSpectrumCompositionFactorsKourovka16Problem27Wanted
