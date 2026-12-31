/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TransverseIncidence

/-!
# Transverse coverings and their incidence trees

V. Guirardel, *Actions of finitely generated groups on R-trees*, arXiv:math/0607295v3, §1.3.
-/

@[expose] public section

open Set Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {I J T : Type*} [MetricSpace T] {Y : I → Set T} {r : J → T}

-- A transverse cover with finitely many pieces needed along each arc.
structure Cover (D : Set T) (Y : I → Set T) (r : J → T) : Prop where
  nonempty : Nonempty I
  transverse : Transverse Y
  convex : ∀ i, IsConvexSubtree (Y i)
  closed : ∀ i, IsClosed (Y i)
  intersects : ∀ i, ∃ t ∈ D, t ∈ Y i
  marks : ∀ i k, i ≠ k → ∀ x ∈ Y i, x ∈ Y k → x ∈ range r
  injective : Function.Injective r
  incident : ∀ j, ∃ i, r j ∈ Y i
  finite_on : ∀ a ∈ D, ∀ b ∈ D, ∃ F : Set I, F.Finite ∧
    ∀ x, dist a x + dist x b = dist a b → ∃ i ∈ F, x ∈ Y i

variable {D : Set T}

private theorem Cover.touch (h : Cover D Y r) {i k : I} {x : T} (hi : x ∈ Y i) (hk : x ∈ Y k) :
    (incidence Y r).Reachable (.inl i) (.inl k) := by
  by_cases he : i = k
  · subst k; exact SimpleGraph.Reachable.refl _
  obtain ⟨j, rfl⟩ := h.marks i k he x hi hk
  exact (incidence_adj hi).reachable.trans (incidence_adj hk).reachable.symm

private theorem Cover.join (h : Cover D Y r) (hT : IsGeodesicSpace T) (i k : I) :
    (incidence Y r).Reachable (.inl i) (.inl k) := by
  obtain ⟨a, ha, hai⟩ := h.intersects i
  obtain ⟨b, hb, hbk⟩ := h.intersects k
  obtain ⟨F, hf, hF⟩ := h.finite_on a ha b hb
  let P (j : I) := (incidence Y r).Reachable (.inl i) (.inl j)
  let U := ⋃ j ∈ {j ∈ F | P j}, Y j
  let V := ⋃ j ∈ {j ∈ F | ¬ P j}, Y j
  have hu : IsClosed U := (hf.sep P).isClosed_biUnion fun j _ => h.closed j
  have hv : IsClosed V := (hf.sep (fun j => ¬ P j)).isClosed_biUnion fun j _ => h.closed j
  obtain ⟨γ, hγ⟩ := hT a b
  let W := γ '' Icc 0 (dist a b)
  have hc : IsPreconnected W := by
    refine isPreconnected_Icc.image γ ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
    rw [hγ.2.2 s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : W ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, hj, hm⟩ := hF (γ t) (by
      rw [hγ.dist_left ht.1 ht.2, hγ.dist_right ht.1 ht.2]; ring)
    by_cases hp : P j
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, ⟨hj, hp⟩, hm⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, ⟨hj, hp⟩, hm⟩)
  by_contra hn
  have hau : (W ∩ U).Nonempty := by
    obtain ⟨j, hj, hm⟩ := hF a (by simp)
    exact ⟨a, ⟨0, ⟨le_rfl, dist_nonneg⟩, hγ.1⟩,
      mem_iUnion₂.mpr ⟨j, ⟨hj, h.touch hai hm⟩, hm⟩⟩
  have hbv : (W ∩ V).Nonempty := by
    obtain ⟨j, hj, hm⟩ := hF b (by simp)
    have hnj : ¬ P j := fun hp => hn (hp.trans (h.touch hm hbk))
    exact ⟨b, ⟨dist a b, ⟨dist_nonneg, le_rfl⟩, hγ.2.1⟩,
      mem_iUnion₂.mpr ⟨j, ⟨hj, hnj⟩, hm⟩⟩
  obtain ⟨x, -, hxu, hxv⟩ := isPreconnected_closed_iff.mp hc U V hu hv hsub hau hbv
  obtain ⟨j, ⟨-, hp⟩, hj⟩ := mem_iUnion₂.mp hxu
  obtain ⟨l, ⟨-, hnp⟩, hl⟩ := mem_iUnion₂.mp hxv
  exact hnp (hp.trans (h.touch hj hl))

-- The incidence graph of the cover is a tree.
theorem Cover.tree (h : Cover D Y r) (hT : IsRealTree T) : (incidence Y r).IsTree := by
  have : Nonempty I := h.nonempty
  refine ⟨⟨?_⟩, incidence_acyclic hT h.transverse h.convex h.injective⟩
  have hh : ∀ x : I ⊕ J, ∃ i, (incidence Y r).Reachable x (.inl i) := by
    rintro (i | j)
    · exact ⟨i, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨i, hi⟩ := h.incident j
      exact ⟨i, (incidence_adj hi).reachable.symm⟩
  intro x y
  obtain ⟨i, hi⟩ := hh x
  obtain ⟨k, hk⟩ := hh y
  exact (hi.trans (h.join hT.1 i k)).trans hk.symm

end MathlibExt.GroupTheory.Shortening.Internal
