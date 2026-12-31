/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProductSolvableNormalSubgroups
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests of the solvability of a product of two solvable normal subgroups

The theorem is read with the set product, then used to show that a maximal solvable normal subgroup
contains every other one. The last test shows that it can fail when neither subgroup is normal.
-/

open Equiv Subgroup
open MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted
open scoped Pointwise

-- The set of products `hk` is a solvable subgroup.
example {G : Type*} [Group G] (H K : Subgroup G) (hH : H.Normal) (hK : K.Normal)
    (hHs : Group.IsSolvable H) (hKs : Group.IsSolvable K) :
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) ∧ Group.IsSolvable L :=
  ⟨H ⊔ K, mul_normal H K, product_solvable_normal_subgroups H K hH hK hHs hKs⟩

-- A maximal solvable normal subgroup contains every solvable normal subgroup.
example {G : Type*} [Group G] (R S : Subgroup G)
    (hR : Maximal (fun N : Subgroup G => N.Normal ∧ Group.IsSolvable N) R)
    (hS : S.Normal) (hSs : Group.IsSolvable S) : S ≤ R := by
  have hRn := hR.prop.1
  exact le_sup_right.trans <| hR.le_of_ge
    ⟨inferInstance, product_solvable_normal_subgroups R S hRn hS hR.prop.2 hSs⟩ le_sup_left

-- A 5-cycle and a transposition generate the symmetric group on five letters, which is not
-- solvable, although the two cyclic subgroups are.
example : ∃ H K : Subgroup (Perm (Fin 5)), Group.IsSolvable H ∧ Group.IsSolvable K ∧
    ¬ Group.IsSolvable ↥(H ⊔ K) := by
  refine ⟨zpowers (finRotate 5), zpowers (swap 0 (finRotate 5 0)), inferInstance, inferInstance,
    fun h => Perm.not_isSolvable_fin_5 ?_⟩
  rw [zpowers_eq_closure, zpowers_eq_closure, ← closure_union, Set.singleton_union,
    Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate] at h
  exact Group.isSolvable_of_surjective (f := (⊤ : Subgroup (Perm (Fin 5))).subtype)
    fun g => ⟨⟨g, mem_top g⟩, rfl⟩
