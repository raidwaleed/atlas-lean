/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.ThinCut
public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingDiagram

/-!
# Finite presentation of the stabilizer of a compatible family of splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem

open Filter Subgroup MulAction EndAlg
open scoped Pointwise

universe u

variable {G : Type u} [Group G] (S : SplittingSystem G)

attribute [local instance] normalConj

section FinitelyGenerated

variable [Group.FG G]

/- A non-virtually-cyclic finitely generated group has finite stabilizers of sides. -/
theorem proper (hn : ∀ g : G, ¬ (zpowers g).FiniteIndex) : S.Proper :=
  fun a => finite_stabilizer_of_not_vc hn (S.isCut a).ne_bot (S.isCut a).ne_top

/- In a finitely generated group, every nonzero class contains an oriented side of the system. -/
theorem cofinal (c : EndAlg G) (hc : c ≠ ⊥) : ∃ a : S.sides, a.val ≤ c := by
  obtain ⟨s, hs⟩ := S.nonempty
  obtain ⟨b, hb⟩ := s.exists_mem
  obtain ⟨A, hA, rfl⟩ := exists_rep c
  by_contra hn
  apply hc
  rw [mk_eq_bot]
  have ev := hA.eventual_side b
  change {g : G | ¬ (g ∈ A → g • b ≤ EndAlg.mk A hA ∨ g • bᶜ ≤ EndAlg.mk A hA)}.Finite at ev
  refine ev.subset fun g hg h => ?_
  rcases h hg with h | h
  · exact hn ⟨⟨_, s, hs, FinSplitting.smul_mem g hb⟩, h⟩
  · exact hn ⟨⟨_, s, hs, FinSplitting.smul_mem g (FinSplitting.compl_mem hb)⟩, h⟩

private theorem another (a b : S.sides) (hb : b < a) :
    ∃ d : S.sides, d ≠ b ∧ d < a ∧ S.tip (S.flip d) = S.tip a := by
  have hne : a.val ⊓ b.valᶜ ≠ ⊥ := by
    intro h
    apply hb.not_ge
    have hh : a.val ≤ b.valᶜᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h)
    rwa [compl_compl] at hh
  obtain ⟨c, hc⟩ := S.cofinal _ hne
  have hca : c < a := by
    refine lt_of_le_of_ne (show c.val ≤ a.val from hc.trans inf_le_left) ?_
    intro h
    subst c
    have he : b.val ≤ b.valᶜ := (show b.val ≤ a.val from hb.le).trans (hc.trans inf_le_right)
    exact (S.isCut b).ne_bot ((inf_eq_left.mpr he).symm.trans inf_compl_eq_bot)
  obtain ⟨d, hcd, hd, he⟩ := S.before S.discrete hca
  refine ⟨d, ?_, hd, he⟩
  intro heq
  subst d
  have hh : c.val ≤ b.val ⊓ b.valᶜ := le_inf hcd (hc.trans inf_le_right)
  rw [inf_compl_eq_bot] at hh
  exact (S.isCut c).ne_bot (le_bot_iff.mp hh)

private theorem three {X : Type*} (P : X → Prop) (a b c : X) (ha : P a) (hb : P b) (hc : P c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : X) : ∃ z, P z ∧ z ≠ x ∧ z ≠ y := by
  by_cases h : a = x ∨ a = y
  · by_cases k : b = x ∨ b = y
    · refine ⟨c, hc, ?_, ?_⟩ <;> grind
    · exact ⟨b, hb, not_or.mp k⟩
  · exact ⟨a, ha, not_or.mp h⟩

/- A system with finite side stabilizers in a finitely generated group branches at
each of the original vertices of its subdivided tree. -/
private theorem branch_tip (hp : S.Proper) (a : S.sides) (x y : S.Point) :
    ∃ z, S.graph.Adj (S.tip a) z ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨b, hb, htb⟩ := S.next_smaller S.discrete hp (S.recovers hp) a
  obtain ⟨d, hdb, hd, htd⟩ := S.another a b hb
  have next (c : S.sides) (ht : S.tip (S.flip c) = S.tip a) : S.graph.Adj (S.tip a) (S.mid c) := by
    simpa only [ht, mid_flip] using S.adjacent (S.flip c)
  have ne (c : S.sides) (h : c < a) : S.mid a ≠ S.mid c := by
    intro he
    exact S.self_notMem_mid a (by rw [he]; exact Or.inl h)
  refine three _ _ _ _ (S.adjacent a) (next b htb) (next d htd) (ne b hb) (ne d hd) ?_ x y
  intro e
  have eq := S.side_unique (htd.trans htb.symm) (by rw [mid_flip, mid_flip, e])
  exact hdb (by simpa using congrArg S.flip eq)

end FinitelyGenerated

/- For a hyperbolic group, the subgroup of the outer automorphism group fixing each
member of a nonempty finite compatible family of splittings is finitely presented if
the outer group of each vertex stabilizer of its tree is finitely presented. -/
theorem finitelyPresented (hG : Group.IsHyperbolic G)
    (hf : ∀ x : S.Point, Group.IsFinitelyPresented (Outer (stabilizer G x))) :
    Group.IsFinitelyPresented (fixingSubgroup (Outer G) S.cells) := by
  have := hG.fg
  by_cases hn : ∀ g : G, ¬ (zpowers g).FiniteIndex
  · obtain ⟨s, hs⟩ := S.nonempty
    obtain ⟨a, ha⟩ := s.exists_mem
    have hp := S.proper hn
    exact S.fp_of_branching hG S.discrete hp (S.recovers hp)
      ⟨_, S.branch_tip hp ⟨_, s, hs, ha⟩⟩ hf
  push Not at hn
  obtain ⟨t, ht⟩ := hn
  have : Finite (Outer G) := finite_outerAut_of_finiteIndex_zpowers t ht
  infer_instance

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem
