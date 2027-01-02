/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Sum
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TransverseCover

/-!
# The skeleton of a transverse covering with an action

V. Guirardel, *Actions of finitely generated groups on R-trees*, arXiv:math/0607295v3, §1.3.
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Set Metric MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G I J : Type v} [Group G] [MulAction G I] [MulAction G J]
  {T : Type u} [MetricSpace T] [MulAction G T] {Y : I → Set T} {r : J → T} {D : Set T}

-- An invariant transverse cover together with equivariant incidence data.
structure EquivariantCover (G : Type v) [Group G] [MulAction G I] [MulAction G J]
    [MulAction G T] (D : Set T) (Y : I → Set T) (r : J → T) extends Cover D Y r where
  point : ∀ g : G, ∀ j, r (g • j) = g • r j
  piece : ∀ g : G, ∀ i, ∀ x ∈ Y i, g • x ∈ Y (g • i)
  fixed : ∀ L ∈ Elliptic G T, ∃ t ∈ D, L ≤ stabilizer G t

namespace EquivariantCover

variable (h : EquivariantCover G D Y r)

include h in
-- Translation preserves the adjacency relation of the incidence graph.
theorem adjacency (g : G) (x y : I ⊕ J) (hxy : (incidence Y r).Adj x y) :
    (incidence Y r).Adj (g • x) (g • y) := by
  rcases x with i | j <;> rcases y with k | l
  · exact False.elim hxy
  · change r (g • l) ∈ Y (g • i)
    rw [h.point]; exact h.piece g i _ hxy
  · change r (g • j) ∈ Y (g • k)
    rw [h.point]; exact h.piece g k _ hxy
  · exact False.elim hxy

include h in
-- The stabilizer of a junction vertex fixes its distinguished point.
theorem right_vertex (j : J) : ∀ g : stabilizer G (Sum.inr j : I ⊕ J), g • r j = r j := by
  intro g
  have he : (g : G) • j = j := Sum.inr.inj g.2
  change (g : G) • r j = r j
  rw [← h.point, he]

include h in
-- The pointwise edge stabilizers of the incidence graph are elliptic.
theorem edges : edgeStabilizers G (incidence Y r) ⊆ Elliptic G T := by
  rintro _ ⟨(i | j), (k | l), hxy, rfl⟩
  · exact False.elim hxy
  · exact ⟨r l, fun g hg => h.right_vertex l ⟨g, hg.2⟩⟩
  · exact ⟨r j, fun g hg => h.right_vertex j ⟨g, hg.1⟩⟩
  · exact False.elim hxy

include h in
-- Point stabilizers in the tree are elliptic on the incidence graph.
theorem elliptics : Elliptic G T ⊆ Elliptic G (I ⊕ J) := by
  intro L hl
  obtain ⟨t, ht, hL⟩ := h.fixed L hl
  by_cases hm : t ∈ range r
  · obtain ⟨j, rfl⟩ := hm
    refine ⟨Sum.inr j, fun g hg => ?_⟩
    have hj : g • j = j := h.injective ((h.point g j).trans (hL hg))
    exact congrArg (Sum.inr (α := I)) hj
  · obtain ⟨F, _, hf⟩ := h.finite_on t ht t ht
    obtain ⟨i, _, hi⟩ := hf t (by simp)
    refine ⟨Sum.inl i, fun g hg => ?_⟩
    have he : g • i = i := by
      by_contra hn
      exact hm (h.marks i (g • i) (Ne.symm hn) t hi (by
        have hh := h.piece g i t hi
        rwa [show g • t = t from hL hg] at hh))
    exact congrArg (Sum.inl (β := J)) he

include h in
-- The equivariant cover gives a skeleton under the stated vertex conditions.
theorem skeleton [Countable I] [Countable J] (ht : IsRealTree T)
    (hb : ∀ i : I, BasicAction (stabilizer G i) T) : Skeleton G T := by
  refine ⟨I ⊕ J, inferInstance, inferInstance, incidence Y r, h.tree ht, h.adjacency, ?_,
    h.edges, h.elliptics, ?_⟩
  · rintro g (i | j) (k | l) hxy he
    · exact False.elim hxy
    · exact False.elim (Sum.inl_ne_inr he)
    · exact False.elim (Sum.inr_ne_inl he)
    · exact False.elim hxy
  · rintro (i | j)
    · have he : stabilizer G (Sum.inl i : I ⊕ J) = stabilizer G i := by
        ext g
        exact ⟨fun h => Sum.inl.inj h, fun h => congrArg (Sum.inl (β := J)) h⟩
      rw [he]; exact hb i
    · exact Or.inl ⟨r j, h.right_vertex j⟩

end EquivariantCover

end MathlibExt.GroupTheory.Shortening.Internal
