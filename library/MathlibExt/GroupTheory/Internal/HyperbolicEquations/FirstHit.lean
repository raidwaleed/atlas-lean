/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SimplicialGate

/-!
# Projection onto connected sets of vertices
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set MulAction SimpleGraph

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {X G : Type*} [Group G] [MulAction G X] {T : SimpleGraph X} {Y : Set X}

-- Any two vertices in the set can be joined by a walk inside it.
def LinkedVertices (T : SimpleGraph X) (Y : Set X) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ Y

private theorem along_walk {Z : Type*} {v : X → Z} {x y : X} (w : T.Walk x y)
    (h : ∀ z ∈ w.support, z ∈ Y)
    (he : ∀ a b, T.Adj a b → a ∈ Y → b ∈ Y → v a = v b) : v x = v y := by
  induction w with
  | nil => rfl
  | @cons a b c hab w ih =>
    rw [Walk.support_cons, List.forall_mem_cons] at h
    exact (he a b hab h.1 (h.2 _ w.start_mem_support)).trans (ih h.2)

private theorem first_away {x y z : X} (h : T.IsAcyclic) (f : X → Bool) {p : T.Walk y x}
    {q : T.Walk z x} (hp : p.IsPath) (hq : q.IsPath) (hy : f y = false) (hz : f z = false)
    (he : T.Adj y z) : p.support.find? f = q.support.find? f := by
  by_cases hm : y ∈ q.reverse.support
  · have hh := h.path_concat hp.reverse hq.reverse he hm
    have hh' := congrArg (fun w => w.support.reverse) hh
    simp only [Walk.support_concat, Walk.support_reverse, List.reverse_reverse,
      List.reverse_append, List.reverse_singleton, List.singleton_append] at hh'
    rw [hh', List.find?_cons, hz]
  · have hm' := h.mem_support_of_ne_mem_support_of_adj_of_isPath hp.reverse hq.reverse he hm
    have hh := h.path_concat hq.reverse hp.reverse he.symm hm'
    have hh' := congrArg (fun w => w.support.reverse) hh
    simp only [Walk.support_concat, Walk.support_reverse, List.reverse_reverse,
      List.reverse_append, List.reverse_singleton, List.singleton_append] at hh'
    rw [hh', List.find?_cons, hy]

-- For a group acting on a tree by graph automorphisms, there is a map into any nonempty
-- connected vertex set, constant across each edge outside it and equivariant under each group
-- element preserving that set.
theorem vertex_projection (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hc : LinkedVertices T Y) (hne : Y.Nonempty) :
    ∃ p : X → X, (∀ x, p x ∈ Y) ∧ (∀ x y, T.Adj x y → x ∉ Y → y ∉ Y → p x = p y) ∧
      ∀ g : G, (∀ x, g • x ∈ Y ↔ x ∈ Y) → ∀ x, p (g • x) = g • p x := by
  classical
  obtain ⟨o, ho⟩ := hne
  choose w hw using fun x y => (hT.existsUnique_path x y).exists
  let f (z : X) := decide (z ∈ Y)
  let F x y := (w x y).support.find? f
  have hh (x : X) : ∃ y, F x o = some y := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨o, (w x o).end_mem_support, decide_eq_true ho⟩)
  choose p hp using hh
  have hxy (x y : X) (hy : y ∈ Y) : F x y = some (p x) := by
    obtain ⟨r, hr⟩ := hc y hy o ho
    exact (along_walk (v := F x) r hr fun a b ha h₁ h₂ => first_same hT.isAcyclic f
      (hw x a) (hw x b) (decide_eq_true h₁) (decide_eq_true h₂) ha).trans (hp x)
  refine ⟨p, fun x => ?_, fun x y ha hx hy => ?_, fun g hg x => ?_⟩
  · have he : f (p x) = true := List.find?_some (hp x)
    exact of_decide_eq_true he
  · apply Option.some.inj
    rw [← hp, ← hp]
    exact first_away hT.isAcyclic f (hw x o) (hw y o) (decide_eq_false hx)
      (decide_eq_false hy) ha
  · let u : T →g T := ⟨fun z => g • z, fun {a b} => hact g a b⟩
    have hu : Function.Injective u := MulAction.injective g
    have he : w (g • x) (g • o) = (w x o).map u :=
      (hT.existsUnique_path _ _).unique (hw _ _) (Walk.IsPath.map hu (hw x o))
    have hfu : f ∘ u = f := by
      funext z
      change decide (g • z ∈ Y) = decide (z ∈ Y)
      simp only [hg z]
    have hd := hxy (g • x) (g • o) ((hg o).mpr ho)
    unfold F at hd hp
    rw [he, Walk.support_map, List.find?_map, hfu, hp] at hd
    exact Option.some.inj hd.symm

-- A walk from `x` to `g • x` meets every nonempty connected invariant set if `g` has no
-- fixed vertex.
theorem meets_invariant (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    {g : G} (hg : ∀ x : X, g • x ≠ x) (hc : LinkedVertices T Y) (hne : Y.Nonempty)
    (hi : ∀ x, g • x ∈ Y ↔ x ∈ Y) {x : X} (w : T.Walk x (g • x)) :
    ∃ y ∈ w.support, y ∈ Y := by
  obtain ⟨p, -, ha, hp⟩ := vertex_projection hT hact hc hne
  by_contra! hn
  have he : p x = p (g • x) := along_walk (Y := Yᶜ) w hn ha
  exact hg _ ((hp g hi x).symm.trans he.symm)

end MathlibExt.GroupTheory.Shortening.Internal
