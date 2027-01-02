/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StepComposition

/-!
# Fixed points in invariant simplicial subtrees
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

-- In a forest the first hit on a path is unchanged between adjacent target vertices.
theorem first_same {x y z : X} (h : T.IsAcyclic) (f : X → Bool) {p : T.Walk x y}
    {q : T.Walk x z} (hp : p.IsPath) (hq : q.IsPath) (hy : f y = true) (hz : f z = true)
    (he : T.Adj y z) : p.support.find? f = q.support.find? f := by
  by_cases hm : y ∈ q.support
  · rw [h.path_concat hp hq he hm, Walk.support_concat, List.find?_append]
    cases ht : p.support.find? f with
    | none => exact (List.find?_eq_none.mp ht y p.end_mem_support hy).elim
    | some _ => rfl
  · have hm' := h.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq he hm
    rw [h.path_concat hq hp he.symm hm', Walk.support_concat, List.find?_append]
    cases ht : q.support.find? f with
    | none => exact (List.find?_eq_none.mp ht z q.end_mem_support hz).elim
    | some _ => rfl

-- A subgroup fixing a vertex of a tree fixes a vertex in any nonempty invariant subtree.
theorem fixed_in_induce (h : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    {Y : Set X} (hi : ∀ g : A, ∀ x ∈ Y, g • x ∈ Y) (hc : (T.induce Y).Connected)
    (x : X) : ∃ y ∈ Y, vertex A x ≤ vertex A y := by
  classical
  obtain ⟨o⟩ := hc.nonempty
  choose p hp using fun y : Y => (h.existsUnique_path x y.val).exists
  let f (z : X) := decide (z ∈ Y)
  have hf (z : Y) : f z = true := decide_eq_true z.property
  have hd (u v : Y) : (p u).support.find? f = (p v).support.find? f := by
    obtain ⟨w⟩ := hc u v
    induction w with
    | nil => rfl
    | cons he _ ih =>
      exact (first_same h.isAcyclic f (hp _) (hp _) (hf _) (hf _) he).trans ih
  have hsome : ((p o).support.find? f).isSome :=
    List.find?_isSome.mpr ⟨o, (p o).end_mem_support, hf o⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hfy : f y = true := List.find?_some hy
  refine ⟨y, of_decide_eq_true hfy, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine mem_vertex.mpr ?_
  let u : T →g T := ⟨fun z => g • z, fun {a b} => hact g a b⟩
  let z : Y := ⟨g • o.val, hi _ _ o.property⟩
  let w := ((p o).map u).copy (show u x = x from hg) (show u o = z.val from rfl)
  have hw : w.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_map, List.nodup_map_iff]
    · have := hp o; rwa [Walk.isPath_def] at this
    · exact MulAction.injective g
  have hfu : f ∘ u = f := by
    funext a
    have he : g • a ∈ Y ↔ a ∈ Y :=
      ⟨fun hm => by simpa using hi g⁻¹ _ hm, hi _ _⟩
    change decide (g • a ∈ Y) = decide (a ∈ Y)
    simp only [he]
  have he := (hd z o).trans hy
  rw [(h.existsUnique_path x z.val).unique (hp z) hw, Walk.support_copy, Walk.support_map,
    List.find?_map, hfu, hy] at he
  exact Option.some.inj he

end MathlibExt.GroupTheory.Shortening.Internal
