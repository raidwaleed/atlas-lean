/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GraphAction
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# The two sides of an edge of a tree
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open CerednikDrinfeld.Mumford SimpleGraph

variable {X : Type*} (T : SimpleGraph X)

/- The vertices joined to `v` after deletion of the edge from `u` to `v`. -/
def side (u v : X) : Set X := {w | (T.deleteEdges {s(u, v)}).Reachable v w}

variable {T}

/- The end of an oriented edge lies on its own side. -/
theorem mem_side (u v : X) : v ∈ side T u v := Reachable.refl v

/- Other edges do not change the side. -/
theorem side_step {u v a b : X} (hab : T.Adj a b) (hne : s(a, b) ≠ s(u, v)) :
    a ∈ side T u v ↔ b ∈ side T u v := by
  have h : (T.deleteEdges {s(u, v)}).Adj a b := by
    rw [deleteEdges_adj]; exact ⟨hab, hne⟩
  exact ⟨fun ha => ha.trans h.reachable, fun hb => hb.trans h.symm.reachable⟩

/- The origin of an oriented edge of a tree does not lie on the side of its end. -/
theorem notMem_side (hT : T.IsTree) {u v : X} (h : T.Adj u v) : u ∉ side T u v := fun hu =>
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h) (Reachable.symm hu)

/- Every vertex of a tree lies on one of the two sides of an edge. -/
private theorem mem_side_or (hT : T.IsTree) (u v w : X) : w ∈ side T u v ∨ w ∈ side T v u := by
  obtain ⟨p⟩ := hT.connected w v
  induction p with
  | nil => exact Or.inl (mem_side _ _)
  | @cons a b c h p ih =>
    by_cases he : s(a, b) = s(u, c)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (mem_side _ _)
      · exact Or.inl (mem_side _ _)
    · exact ih.imp (side_step h he).mpr (side_step h (by rwa [Sym2.eq_swap (a := c)])).mpr

/- The two sides of an edge of a tree are complementary. -/
theorem side_symm (hT : T.IsTree) {u v : X} (h : T.Adj u v) (w : X) :
    w ∈ side T v u ↔ w ∉ side T u v := by
  refine ⟨fun h₁ h₂ => notMem_side hT h ?_, fun h' => (mem_side_or hT u v w).resolve_left h'⟩
  have h₁' : (T.deleteEdges {s(u, v)}).Reachable u w := by
    rw [Sym2.eq_swap]; exact h₁
  exact Reachable.trans h₂ h₁'.symm

/- Sides are carried to sides by the group action. -/
theorem smul_side {G : Type*} [Group G] [MulAction G X] [GraphAction G T] (g : G) (u v w : X) :
    g • w ∈ side T (g • u) (g • v) ↔ w ∈ side T u v := by
  have key (g : G) (u v w : X) (h : w ∈ side T u v) : g • w ∈ side T (g • u) (g • v) := by
    obtain ⟨p, hp⟩ := reachable_deleteEdges_iff_exists_walk.mp h
    refine reachable_deleteEdges_iff_exists_walk.mpr ⟨p.map (smulHom g), fun hm => hp ?_⟩
    have hm' : s(g • u, g • v) ∈ p.edges.map (Sym2.map (smulHom (𝒯 := T) g)) := by
      rw [← Walk.edges_map]; exact hm
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm'
    have : e = s(u, v) := Sym2.map.injective (MulAction.injective g) heq
    exact this ▸ he
  refine ⟨fun h => ?_, key g u v w⟩
  simpa using key g⁻¹ _ _ _ h

/- Only finitely many oriented edges of a tree separate two given vertices. -/
theorem finite_separating (hT : T.IsTree) (a b : X) :
    {d : T.Dart | ¬ (a ∈ side T d.fst d.snd ↔ b ∈ side T d.fst d.snd)}.Finite := by
  obtain ⟨p⟩ := hT.connected a b
  have hf : {d : T.Dart | d ∈ p.darts}.Finite := List.finite_toSet p.darts
  refine (hf.union (hf.preimage (Dart.symm_involutive.injective.injOn))).subset fun d hd => ?_
  have he : s(d.fst, d.snd) ∈ p.edges := by
    by_contra h
    have hr := reachable_deleteEdges_iff_exists_walk.mpr ⟨p, h⟩
    exact hd ⟨fun ha => Reachable.trans ha hr, fun hb => Reachable.trans hb hr.symm⟩
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d', hd', h⟩ := he
  rcases (dart_edge_eq_iff d' d).mp h with rfl | rfl
  · exact Or.inl hd'
  · right
    change d.symm ∈ p.darts
    exact hd'

/- Membership in a side is constant along a walk which avoids the edge. -/
private theorem mem_side_iff_of_walk {u v a b : X} (w : T.Walk a b) (hw : s(u, v) ∉ w.edges) :
    a ∈ side T u v ↔ b ∈ side T u v := by
  induction w with
  | nil => exact Iff.rfl
  | @cons a c b h w ih =>
    have h₁ : s(a, c) ≠ s(u, v) := fun he =>
      hw (by rw [Walk.edges_cons, he]; exact List.mem_cons_self)
    have h₂ : s(u, v) ∉ w.edges := fun he =>
      hw (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he)
    exact (side_step h h₁).trans (ih h₂)

/- In a tree, if `side T u v` contains `u'` but `side T u' v'` excludes `u`, then
`side T u' v'` lies inside `side T u v` for an edge from `u` to `v`. -/
theorem side_nested_aux (hT : T.IsTree) {u v u' v' : X} (h : T.Adj u v)
    (hu' : u' ∈ side T u v) (hn : u ∉ side T u' v') :
    side T u' v' ⊆ side T u v := by
  classical
  intro z hz
  by_contra hzA
  have hzA' : z ∈ side T v u := (side_symm hT h z).mpr hzA
  obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.mp (show
    (T.deleteEdges {s(u, v)}).Reachable u z by rw [Sym2.eq_swap]; exact hzA')
  have hsupp : ∀ y ∈ w.support, y ∈ side T v u := by
    intro y hy
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : T.Walk u y, s(u, v) ∉ w₁.edges :=
      ⟨w.takeUntil y hy, fun he => hw (w.edges_takeUntil_subset_edges hy he)⟩
    have := reachable_deleteEdges_iff_exists_walk.mpr ⟨w₁, hw₁⟩
    change (T.deleteEdges {s(v, u)}).Reachable u y
    rw [Sym2.eq_swap]; exact this
  have hw' : s(u', v') ∉ w.edges := by
    intro he
    have := hsupp u' (w.fst_mem_support_of_mem_edges he)
    exact (side_symm hT h u').mp this hu'
  exact hn ((mem_side_iff_of_walk w hw').mpr hz)

/- The sides of two edges of a tree are nested. -/
theorem side_nested (hT : T.IsTree) {u v u' v' : X} (h : T.Adj u v) (h' : T.Adj u' v') :
    side T u' v' ⊆ side T u v ∨ side T u' v' ⊆ (side T u v)ᶜ ∨
      (side T u' v')ᶜ ⊆ side T u v ∨ (side T u' v')ᶜ ⊆ (side T u v)ᶜ := by
  have hc (a b : X) (hab : T.Adj a b) : (side T a b)ᶜ = side T b a := by
    ext z; exact (side_symm hT hab z).symm
  by_cases he : s(u', v') = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]; exact Or.inl subset_rfl
    · rw [h₁, h₂, hc u v h]; exact Or.inr (Or.inl subset_rfl)
  have hsame : u' ∈ side T u v ↔ v' ∈ side T u v := side_step h' he
  by_cases hu : u' ∈ side T u v
  · have hv := hsame.mp hu
    by_cases hn : u ∈ side T u' v'
    · have hn' : u ∉ side T v' u' := fun h₀ => ((side_symm hT h' u).mp h₀) hn
      have := side_nested_aux hT h hv hn'
      rw [← hc u' v' h'] at this
      exact Or.inr (Or.inr (Or.inl this))
    · exact Or.inl (side_nested_aux hT h hu hn)
  · have hu₂ : u' ∈ side T v u := (side_symm hT h u').mpr hu
    have hv₂ : v' ∈ side T v u := (side_symm hT h v').mpr (fun h₀ => hu (hsame.mpr h₀))
    by_cases hn : v ∈ side T u' v'
    · have hn' : v ∉ side T v' u' := fun h₀ => ((side_symm hT h' v).mp h₀) hn
      have := side_nested_aux hT h.symm hv₂ hn'
      rw [← hc u' v' h', ← hc u v h] at this
      exact Or.inr (Or.inr (Or.inr this))
    · have := side_nested_aux hT h.symm hu₂ hn
      rw [← hc u v h] at this
      exact Or.inr (Or.inl this)

/- An oriented side of an edge separating two points. -/
private theorem exists_oriented (hT : T.IsTree) {u v x y : X} (h : T.Adj u v)
    (hs : ¬ (x ∈ side T u v ↔ y ∈ side T u v)) :
    ∃ A : Set X, (A = side T u v ∨ A = (side T u v)ᶜ) ∧ x ∉ A ∧ y ∈ A ∧ (u ∈ A ∨ v ∈ A) := by
  by_cases hx : x ∈ side T u v
  · refine ⟨(side T u v)ᶜ, Or.inr rfl, fun h' => h' hx, fun h' => hs ⟨fun _ => h', fun _ => hx⟩,
      Or.inl (notMem_side hT h)⟩
  · exact ⟨side T u v, Or.inl rfl, hx, by tauto, Or.inr (mem_side u v)⟩

private theorem q_compl_left {A A' : Set X} (h : A ⊆ A' ∨ A ⊆ A'ᶜ ∨ Aᶜ ⊆ A' ∨ Aᶜ ⊆ A'ᶜ) :
    Aᶜ ⊆ A' ∨ Aᶜ ⊆ A'ᶜ ∨ Aᶜᶜ ⊆ A' ∨ Aᶜᶜ ⊆ A'ᶜ := by
  rw [compl_compl]
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private theorem q_compl_right {A A' : Set X} (h : A ⊆ A' ∨ A ⊆ A'ᶜ ∨ Aᶜ ⊆ A' ∨ Aᶜ ⊆ A'ᶜ) :
    A ⊆ A'ᶜ ∨ A ⊆ A'ᶜᶜ ∨ Aᶜ ⊆ A'ᶜ ∨ Aᶜ ⊆ A'ᶜᶜ := by
  rw [compl_compl]
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

private theorem nested_oriented (hT : T.IsTree) {u v u' v' : X} (h : T.Adj u v) (h' : T.Adj u' v')
    {A A' : Set X} (hA : A = side T u v ∨ A = (side T u v)ᶜ)
    (hA' : A' = side T u' v' ∨ A' = (side T u' v')ᶜ) :
    A ⊆ A' ∨ A ⊆ A'ᶜ ∨ Aᶜ ⊆ A' ∨ Aᶜ ⊆ A'ᶜ := by
  have hn := side_nested hT h' h
  rcases hA with rfl | rfl <;> rcases hA' with rfl | rfl
  · exact hn
  · exact q_compl_right hn
  · exact q_compl_left hn
  · exact q_compl_left (q_compl_right hn)

/- Two darts on the same edge have equal or complementary sides. -/
theorem side_eq_of_edge (hT : T.IsTree) {u v u' v' : X} (h : T.Adj u v)
    (he : s(u, v) = s(u', v')) : side T u' v' = side T u v ∨ side T u' v' = (side T u v)ᶜ := by
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left; rw [← h₁, ← h₂]
  · right; rw [← h₁, ← h₂]; ext z; exact side_symm hT h z

/- If an edge separates a point from two others, and a second edge separates the point from only
one of them, then the first edge separates the point from both ends of the second one. -/
theorem sep_ends (hT : T.IsTree) {u v u' v' x w₁ w₂ : X} (h : T.Adj u v) (h' : T.Adj u' v')
    (h₁ : ¬ (x ∈ side T u' v' ↔ w₁ ∈ side T u' v'))
    (h₂ : ¬ (x ∈ side T u' v' ↔ w₂ ∈ side T u' v'))
    (h₃ : ¬ (x ∈ side T u v ↔ w₁ ∈ side T u v)) (h₄ : x ∈ side T u v ↔ w₂ ∈ side T u v) :
    ¬ (x ∈ side T u' v' ↔ u ∈ side T u' v') ∧ ¬ (x ∈ side T u' v' ↔ v ∈ side T u' v') := by
  have he : s(u, v) ≠ s(u', v') := by
    intro he
    rcases side_eq_of_edge hT h he with hs | hs <;> rw [hs] at h₂
    · exact h₂ h₄
    · exact h₂ (not_congr h₄)
  have hsame : u ∈ side T u' v' ↔ v ∈ side T u' v' := side_step h he
  obtain ⟨A, hA, hxA, hwA, hend⟩ := exists_oriented hT h h₃
  obtain ⟨A', hA', hxA', hwA', -⟩ := exists_oriented hT h' h₁
  have hw₂A : w₂ ∉ A := by
    rcases hA with rfl | rfl
    · exact fun hw => hxA (h₄.mpr hw)
    · exact fun hw => hw (h₄.mp (not_not.mp hxA))
  have hw₂A' : w₂ ∈ A' := by
    rcases hA' with rfl | rfl
    · by_contra hw; exact h₂ ⟨fun hx => (hxA' hx).elim, fun hw' => (hw hw').elim⟩
    · intro hw; exact h₂ ⟨fun _ => hw, fun _ => not_not.mp hxA'⟩
  have hsub : A ⊆ A' := by
    rcases nested_oriented hT h h' hA hA' with hs | hs | hs | hs
    · exact hs
    · exact (hs hwA hwA').elim
    · exact (hxA' (hs hxA)).elim
    · exact (hw₂A (by by_contra h₀; exact hs h₀ hw₂A')).elim
  have hboth : u ∈ A' ∧ v ∈ A' := by
    have hsame' : u ∈ A' ↔ v ∈ A' := by
      rcases hA' with rfl | rfl
      · exact hsame
      · exact not_congr hsame
    rcases hend with hu | hv
    · exact ⟨hsub hu, hsame'.mp (hsub hu)⟩
    · exact ⟨hsame'.mpr (hsub hv), hsub hv⟩
  rcases hA' with rfl | rfl
  · exact ⟨fun h₀ => hxA' (h₀.mpr hboth.1), fun h₀ => hxA' (h₀.mpr hboth.2)⟩
  · exact ⟨fun h₀ => hboth.1 (h₀.mp (not_not.mp hxA')),
      fun h₀ => hboth.2 (h₀.mp (not_not.mp hxA'))⟩

/- An oriented edge of a tree is determined by its side. -/
theorem dart_eq_of_side_eq (hT : T.IsTree) (d e : T.Dart)
    (h : side T d.fst d.snd = side T e.fst e.snd) : d = e := by
  have he₂ : e.snd ∈ side T d.fst d.snd := h ▸ mem_side _ _
  have he₁ : e.fst ∉ side T d.fst d.snd := h ▸ notMem_side hT e.adj
  have hs : s(e.fst, e.snd) = s(d.fst, d.snd) := by
    by_contra hne
    exact he₁ ((side_step e.adj hne).mpr he₂)
  rcases (dart_edge_eq_iff e d).mp hs with h' | h'
  · exact h'.symm
  · exfalso
    rw [h'] at he₂
    exact notMem_side hT d.adj he₂

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
