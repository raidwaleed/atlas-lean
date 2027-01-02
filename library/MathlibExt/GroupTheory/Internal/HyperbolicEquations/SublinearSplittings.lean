/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SublinearGerm

/-!
# Deformations into a subgroup up to conjugacy on marked subgroups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G U : Type*} [Group G] [Group U]

-- The homomorphism `f` admits a deformation into `S` conjugate to `f` on each subgroup of `H`,
-- with possibly different conjugators in `U`.
def Shrinks (S : Subgroup U) (f : G →* U) (H : Set (Subgroup G)) : Prop :=
  ∃ ψ : G →* S, ∀ A ∈ H, ∃ c : U, ∀ x ∈ A, (ψ x : U) = c * f x * c⁻¹

end MathlibExt.GroupTheory.Shortening.Internal
