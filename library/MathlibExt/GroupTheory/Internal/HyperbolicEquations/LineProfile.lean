/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LineReflections

/-!
# An assembly profile for an axial action
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G T : Type*} [Group G] [MetricSpace T] [MulAction G T] {A : Subgroup G}

-- Every subgroup of a virtually abelian subgroup of `G` is relatively finitely generated.
theorem VirtAb.relative_below (h : VirtAb A) (E : Subgroup G) (he : E ≤ A) : RelativeFG E :=
  (h.pull (Subgroup.inclusion he) (Subgroup.inclusion_injective he)).relative

-- Assume `Detects G`. A virtually abelian subgroup `A` with an axial action relative to its
-- elliptic subgroups has a profile over the ambient class `Elliptic G T`.
theorem profile_axial (hd : Detects G) (hv : VirtAb A) (ha : Axial A T (Elliptic A T)) :
    Profile A (Elliptic G T) := by
  obtain ⟨L, hL, D, l, hm, hl, _, hf⟩ := ha
  let q := QuotientGroup.mk' D.nullGroup
  let K := q.ker.map A.subtype
  have hk (s : ℝ) : K ≤ vertex A (l s) := by
    unfold K
    rw [show q.ker = D.nullGroup from QuotientGroup.ker_mk' _]
    exact Subgroup.map_mono (hm.null_fixes s)
  have hvx (s : ℝ) : vertex A (l s) ≤ stabilizer G (l s) := by
    rintro _ ⟨g, hg, rfl⟩; exact hg
  obtain ⟨S, hs, hS⟩ := hm.point_orbits hl
  let M := insert K ((fun s => vertex A (l s)) '' S)
  have hh : M ⊆ Elliptic G T := by
    rintro _ (rfl | ⟨s, _, rfl⟩)
    · exact ⟨l 0, (hk 0).trans (hvx 0)⟩
    · exact ⟨l s, hvx s⟩
  have hle : ∀ B ∈ M, K ≤ B ∧ B ≤ A := by
    rintro _ (rfl | ⟨s, _, rfl⟩)
    · exact ⟨le_rfl, Subgroup.map_subtype_le _⟩
    · exact ⟨hk s, vertex_le _ _⟩
  have := D.image_fg
  have := D.image_virtual.presented
  refine profile_quotient (q := q) hd (QuotientGroup.mk'_surjective _)
    D.image_virtual.all_fg D.image_virtual.all_presented ?_ (mem_insert K _)
    ((hs.image _).insert K) hh hle ?_
  · intro E he
    exact ⟨hv.relative_below E (he.trans (Subgroup.map_subtype_le _)),
      l 0, he.trans ((hk 0).trans (hvx 0))⟩
  · intro E he hE
    obtain ⟨t, ht⟩ := hf _ (elliptic_subgroupOf he A)
    obtain ⟨s, hs, g, hg⟩ := hS t
    refine ⟨vertex A (l s), mem_insert_of_mem _ (mem_image_of_mem _ hs), g.val, ?_⟩
    rw [← vertex_conj]
    exact (Subgroup.map_subgroupOf_eq_of_le hE).ge.trans
      (Subgroup.map_mono ((show E.subgroupOf A ≤ stabilizer A (l t) from ht).trans hg))

end MathlibExt.GroupTheory.Shortening.Internal
