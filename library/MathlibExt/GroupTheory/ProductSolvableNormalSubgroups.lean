/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Product of two solvable normal subgroups

If $H$ and $K$ are solvable normal subgroups of a group, then $HK$ is solvable: by the second
isomorphism theorem $HK/H$ is isomorphic to $K/(H \cap K)$, a quotient of the solvable group $K$, so
$HK$ is an extension of a solvable group by the solvable group $H$.
-/

public section

namespace MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted

/-- **Product of two solvable normal subgroups is solvable.** Let $G$ be a group and let $H$ and
$K$ be normal subgroups of $G$. If $H$ and $K$ are solvable, then the subgroup $HK = \{hk : h \in
H, k \in K\}$ of $G$ is solvable. The product $HK$ is formalized as `H ⊔ K`, whose carrier
coincides with the set product by `Subgroup.mul_normal`. The hypothesis that $K$ is normal is not
needed: the proof uses only that $H$ is.

Source: K. Conrad, _Subgroup series I_, author's PDF generated 18 June 2025, Corollary 5.13(2),
p. 17, https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf -/
theorem product_solvable_normal_subgroups {G : Type*} [Group G]
    (H K : Subgroup G) (hH : H.Normal) (_hK : K.Normal)
    (hHs : Group.IsSolvable ↥H) (hKs : Group.IsSolvable ↥K) :
    Group.IsSolvable ↥(H ⊔ K) := by
  rw [sup_comm]
  let e := QuotientGroup.quotientInfEquivProdNormalQuotient K H
  have : Group.IsSolvable (↥(K ⊔ H) ⧸ H.subgroupOf (K ⊔ H)) :=
    Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact Group.isSolvable_of_ker_le_range (Subgroup.inclusion le_sup_right)
    (QuotientGroup.mk' (H.subgroupOf (K ⊔ H))) (by simp [Subgroup.inclusion_range])

end MathlibExt.GroupTheory.ProductSolvableNormalSubgroupsWanted
