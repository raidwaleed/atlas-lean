/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PermutationStability

/-!
# Metabelian groups as abelian extensions of abelian groups

A group `G` has a normal subgroup `N` such that both `N` and `G ⧸ N` are commutative if and only
if `G` is metabelian, that is, its second derived subgroup `[G', G']` is trivial. No finiteness
is assumed. For the forward direction, the commutative quotient puts `G'` inside `N`, so
`[G', G'] ≤ [N, N] = ⊥`; for the converse, take `N = G'`.
-/

@[expose] public section

namespace PermutationStability

open Subgroup

/-- **A group is metabelian exactly when it has an abelian normal subgroup with abelian
quotient.** Let $G$ be a group (not necessarily finite). Then $G$ has a normal subgroup $N$
such that both $N$ and the quotient group $G/N$ are commutative if and only if $G$ is
metabelian, that is, its second derived subgroup $G^{(2)} = [G', G']$ is trivial. -/
theorem metabelian_iff_exists_normal_isMulCommutative (G : Type*) [Group G] :
    (∃ (N : Subgroup G) (_ : N.Normal), IsMulCommutative N ∧ IsMulCommutative (G ⧸ N)) ↔
      Metabelian G := by
  unfold Metabelian
  rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one]
  constructor
  · rintro ⟨N, hN, hNc, hQ⟩
    have hle : _root_.commutator G ≤ N :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ
    exact le_bot_iff.mp ((commutator_mono hle hle).trans
      ((commutator_self_eq_bot_iff (H := N)).mpr hNc).le)
  · intro h
    exact ⟨_root_.commutator G, inferInstance, commutator_self_eq_bot_iff.mp h,
      inferInstance⟩

end PermutationStability
