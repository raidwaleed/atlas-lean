/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Finite extensions of residually finite groups
-/

namespace MathlibExt

/-- A group `G` is residually finite if it has a residually finite normal subgroup `N`
with finite quotient `G ⧸ N`. Normality makes the quotient a group, though only the
finiteness of the coset space is needed for the index argument.

Source: Federico Berlai, *Residual properties of free products*, Communications in Algebra
44(7) (2016), 2959–2980, DOI 10.1080/00927872.2015.1065858, §3, Lemma 3.3 and its proof
(not read; unverified). Open version: arXiv:1405.0244v2 (not read; unverified). -/
public theorem residuallyFinite_of_finite_quotient {G : Type*} [Group G] (N : Subgroup G)
    [_hNormal : N.Normal] [Finite (G ⧸ N)] [Group.ResiduallyFinite N] :
    Group.ResiduallyFinite G := by
  apply Group.residuallyFinite_iff_forall_finiteIndex.mpr
  intro g hg
  have hN : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let x : N := ⟨g, hg N⟩
  suffices x = 1 from congrArg N.subtype this
  apply Group.residuallyFinite_iff_forall_finiteIndex.mp ‹Group.ResiduallyFinite N›
  intro H hH
  apply (Subgroup.mem_map_iff_mem N.subtype_injective).mp
  refine @hg (H.map N.subtype) ?_
  rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
  exact mul_ne_zero hH.index_ne_zero hN.index_ne_zero

end MathlibExt
