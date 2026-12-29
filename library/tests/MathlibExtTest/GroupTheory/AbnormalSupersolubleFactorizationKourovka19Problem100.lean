/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100

open MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
open SupersolubleTriple Subgroup
open scoped Pointwise

example : abnormalSupersolubleTriFactorizationSupersoluble :=
  abnormalSupersolubleTriFactorizationSupersoluble_holds

section

variable {G : Type} [Group G] [Finite G] {H K : Subgroup G}

-- Neither factor needs to contain the kernel of the quotient map.
example (N : Subgroup G) [N.Normal] (hH : IsAbnormal H) (hK : IsAbnormal K)
    (hf : (H : Set G) * (K : Set G) = Set.univ) (h : IsSupersoluble (G ⧸ N)) :
    let f := QuotientGroup.mk' N
    normalClosure ((H.map f ⊓ K.map f : Subgroup (G ⧸ N)) : Set (G ⧸ N)) = ⊤ := by
  intro f
  have hs := QuotientGroup.mk'_surjective N
  exact generate_of_abnormal h (abnormal_map hH f hs) (abnormal_map hK f hs)
    (product_map hf f hs) _ subset_normalClosure

-- A noncentral normal subgroup of prime order cannot commute with the whole intersection.
example (S : Subgroup G) [S.Normal] (hS : (Nat.card S).Prime) (hn : ¬S ≤ center G)
    (h : IsSupersoluble G) (hH : IsAbnormal H) (hK : IsAbnormal K)
    (hf : (H : Set G) * (K : Set G) = Set.univ) : ⁅H ⊓ K, S⁆ = S := by
  have : Fact (Nat.card S).Prime := ⟨hS⟩
  have hle : ⁅H ⊓ K, S⁆ ≤ S := commutator_le_right _ _
  rcases (⁅H ⊓ K, S⁆.subgroupOf S).eq_bot_or_eq_top_of_prime_card with hb | ht
  · have hbot := eq_bot_iff.mpr ((subgroupOf_eq_bot.mp hb) le_rfl hle)
    have hc := generate_of_abnormal h hH hK hf (centralizer (S : Set G))
      (commutator_eq_bot_iff_le_centralizer.mp hbot)
    exact (hn (centralizer_eq_top_iff_subset.mp hc)).elim
  · exact hle.antisymm (subgroupOf_eq_top.mp ht)

-- A zero-length series also works when all three factors coincide.
example [Subsingleton G] : IsSupersoluble G := by
  have ha : IsAbnormal (⊤ : Subgroup G) := fun x => mem_sup_left (mem_top x)
  have ht := series_trivial (⊤ : Subgroup G)
  have hf : ((⊤ : Subgroup G) : Set G) * ((⊤ : Subgroup G) : Set G) = Set.univ := by
    exact Set.eq_univ_of_forall fun x => ⟨x, trivial, 1, trivial, mul_one x⟩
  exact abnormalSupersolubleTriFactorizationSupersoluble_holds G ⊤ ⊤ ⊤ ha ha ha ht ht ht hf hf hf

end

-- Every nonzero vector spans the line; the two projections may both be the identity.
example {k G : Type} [Field k] [Group G] (ρ : G →* k ≃ₗ[k] k) (H K : Subgroup G)
    (h : (H : Set G) * (K : Set G) = Set.univ) : H ⊓ K ≤ scalarSubgroup ρ := by
  have full (x : k) (hx : x ≠ 0) : k ∙ x = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro y
    exact Submodule.mem_span_singleton.mpr ⟨y / x, div_mul_cancel₀ y hx⟩
  have one (A : Subgroup G) : (1 : k) ∈ eigenvectors ρ A :=
    fun g _ => ⟨ρ g 1, by rw [smul_eq_mul, mul_one]⟩
  have split (A : Subgroup G) : HasSplitLine ρ A :=
    ⟨1, one A, one_ne_zero, LinearMap.id, rfl, fun x => by rw [full 1 one_ne_zero]; trivial,
      fun _ _ _ => rfl⟩
  refine inf_le_scalarSubgroup ?_ h (split H) (split K) ?_
  · intro v hv
    apply top_le_iff.mp
    rw [← full v hv, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨1, by change ρ 1 v = v; rw [map_one]; rfl⟩
  · apply top_le_iff.mp
    rw [← full 1 one_ne_zero, Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_left (Submodule.subset_span (one H))
