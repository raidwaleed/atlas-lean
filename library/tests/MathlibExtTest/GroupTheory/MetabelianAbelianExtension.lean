/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MetabelianAbelianExtension

open PermutationStability

-- For any group, an abelian normal subgroup with abelian quotient makes it metabelian.
example {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]
    [IsMulCommutative (G ⧸ N)] : Metabelian G :=
  (metabelian_iff_exists_normal_isMulCommutative G).mp ⟨N, inferInstance, inferInstance,
    inferInstance⟩

-- Conversely, a metabelian group has such a normal subgroup.
example {G : Type*} [Group G] (h : Metabelian G) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsMulCommutative N ∧ IsMulCommutative (G ⧸ N) :=
  (metabelian_iff_exists_normal_isMulCommutative G).mpr h

-- A commutative group is metabelian, with `N` the whole group.
example {G : Type*} [CommGroup G] : Metabelian G :=
  (metabelian_iff_exists_normal_isMulCommutative G).mp ⟨⊤, inferInstance, inferInstance,
    inferInstance⟩
