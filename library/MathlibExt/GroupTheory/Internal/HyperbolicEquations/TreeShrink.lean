/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SublinearSplittings
public import MathlibExt.GroupTheory.TreeAction.Internal.Cocycle

/-!
# Marks contained in a vertex stabilizer
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open SimpleGraph MulAction Set Metric Filter Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] [MulAction G X]

-- Members of `M` contained in a vertex stabilizer, considered as subgroups of it.
def atVertex (M : Set (Subgroup G)) (x : X) : Set (Subgroup (stabilizer G x)) :=
  {B | ∃ A ∈ M, A ≤ stabilizer G x ∧ B = A.subgroupOf (stabilizer G x)}

end MathlibExt.GroupTheory.Shortening.Internal
