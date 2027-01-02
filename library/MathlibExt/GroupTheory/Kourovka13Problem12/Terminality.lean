/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.BranchCuts
public import MathlibExt.GroupTheory.Kourovka13Problem12.TerminalSystems
public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingStabilizer

/-!
# Maximal compatible systems have terminal vertex groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem

open SimpleGraph MulAction CerednikDrinfeld.Mumford TreeSides EndAlg

universe u

variable {G : Type u} [Group G] (S : SplittingSystem G)

private lemma half_change {X : Type*} {T : SimpleGraph X} (ht : T.IsTree)
    {u v y z : X} (e : T.Adj u v) (h : T.Adj y z) :
    ¬ (y ∈ half T u v ↔ z ∈ half T u v) ↔ (y = u ∧ z = v) ∨ (z = u ∧ y = v) := by
  have h' (p : X) : p ∉ half T u v ↔ p ∈ half T v u := by
    rw [← half_compl ht e]; rfl
  constructor
  · intro hn
    by_cases hy : y ∈ half T u v
    · have hz : z ∉ half T u v := fun hz => hn (iff_of_true hy hz)
      exact Or.inl (cross ht e h hy ((h' _).mp hz))
    have hz : z ∈ half T u v := not_not.mp fun hz => hn (iff_of_false hy hz)
    exact Or.inr (cross ht e h.symm hz ((h' _).mp hy))
  have hx : u ∈ half T u v := by
    change T.dist u u < T.dist v u
    rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr e.symm]; decide
  have hw : v ∉ half T u v := by
    change ¬ T.dist u v < T.dist v v
    rw [SimpleGraph.dist_self]; exact Nat.not_lt_zero _
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> tauto

/- In a discrete system, a side belongs to the view of a point exactly when the point is closer to
the endpoint of the side than to its midpoint. -/
theorem view_iff_half (hd : S.Discrete) (a : S.sides) (x : S.Point) :
    a ∈ x.view ↔ x ∈ half S.graph (S.tip a) (S.mid a) := by
  have ht := S.isTree hd
  have h := (reachable_iff_reflTransGen _ _).mp (ht.connected (S.tip a) x)
  induction h with
  | refl =>
    refine iff_of_true (S.self_mem_tip a) ?_
    change S.graph.dist (S.tip a) (S.tip a) < S.graph.dist (S.mid a) (S.tip a)
    rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr (S.adjacent a).symm]; decide
  | @tail y z _ h ih =>
    have he := (S.view_change h a).trans (half_change ht (S.adjacent a) h).symm
    tauto

private lemma same_branch (hd : S.Discrete) (x : S.Point) (a : S.sides) (g h : G)
    (hg : ¬ (g ∈ S.traceSet x a ↔ a ∈ x.view))
    (hh : ¬ (h ∈ S.traceSet x a ↔ a ∈ x.view)) :
    S.graph.dist (g • x) (h • x) < S.graph.dist (g • x) x + S.graph.dist x (h • x) := by
  have ht := S.isTree hd
  change ¬ (a ∈ (g • x).view ↔ a ∈ x.view) at hg
  change ¬ (a ∈ (h • x).view ↔ a ∈ x.view) at hh
  rw [S.view_iff_half hd, S.view_iff_half hd] at hg hh
  by_cases hx : x ∈ half S.graph (S.tip a) (S.mid a)
  · refine not_between_half ht (S.adjacent a).symm ?_ ?_ ?_
    · rw [← half_compl ht (S.adjacent a), Set.mem_compl_iff]; tauto
    · rw [← half_compl ht (S.adjacent a), Set.mem_compl_iff]; tauto
    · rw [← half_compl ht (S.adjacent a), Set.mem_compl_iff]; tauto
  exact not_between_half ht (S.adjacent a) hx (by tauto) (by tauto)

/- In a discrete system with recovered sides, a cut constant on the inverse images of the branches
at `x` is compatible with every splitting of the system. -/
private theorem compatible_of_branch (hd : S.Discrete) (hr : S.Recovers) (x : S.Point)
    (A : Set G) (ha : AlmostInvariant A) (hc : IsCut (EndAlg.mk A ha))
    (hv : ∀ g h : G, S.graph.dist (g • x) (h • x) <
      S.graph.dist (g • x) x + S.graph.dist x (h • x) → (g ∈ A ↔ h ∈ A)) :
    ∀ s ∈ S.cells, hc.splitting.Compat s := by
  intro s hs
  obtain ⟨b, hb⟩ := s.exists_mem
  apply FinSplitting.Compat.symm
  apply (FinSplitting.compat_iff hb (FinSplitting.mem_splitting hc)).mpr
  intro k
  let a : S.sides := ⟨k • b, s, hs, FinSplitting.smul_mem k hb⟩
  obtain ⟨h, he⟩ := hr x a
  change Nested a.val (EndAlg.mk A ha)
  rw [← he]
  apply Nested.symm
  apply nested_of_constant ha h (fun g => ¬ (g ∈ S.traceSet x a ↔ a ∈ x.view))
  · exact fun g l hg hl => hv g l (S.same_branch hd x a g l hg hl)
  intro g l hg hl
  exact (not_not.mp hg).trans (not_not.mp hl).symm

/- Every recovered cell has finite or cofinite trace on every vertex group. -/
theorem restriction_dichotomy (hr : S.Recovers) (x : S.Point) (A : Set G) (ha : AlmostInvariant A)
    (hm : EndAlg.mk A ha ∈ S.sides) :
    ((stabilizer G x).subtype ⁻¹' A).Finite ∨ ((stabilizer G x).subtype ⁻¹' Aᶜ).Finite := by
  let a : S.sides := ⟨_, hm⟩
  obtain ⟨h, he⟩ := hr x a
  have hd := EndAlg.mk_eq_mk.mp (show EndAlg.mk _ h = EndAlg.mk A ha from he)
  have ht (g : stabilizer G x) : g.val ∈ S.traceSet x a ↔ a ∈ x.view := by
    change a ∈ (g.val • x).view ↔ _
    rw [mem_stabilizer_iff.mp g.property]
  by_cases hx : a ∈ x.view
  · refine Or.inr ((hd.1.preimage (stabilizer G x).subtype_injective.injOn).subset ?_)
    exact fun g hg => ⟨(ht g).mpr hx, hg⟩
  refine Or.inl ((hd.2.preimage (stabilizer G x).subtype_injective.injOn).subset ?_)
  exact fun g hg => ⟨hg, fun h' => hx ((ht g).mp h')⟩

/- In a discrete system with finite side stabilizers and recovered sides, a splitting over a finite
group of a finitely generated infinite vertex group gives a splitting which is not in the system and
compatible with all its members. -/
private theorem enlarge_at_vertex (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers)
    (x : S.Point) [Infinite (stabilizer G x)] [Group.FG (stabilizer G x)]
    (hx : SplitsOverFinite (stabilizer G x)) :
    ∃ t : FinSplitting G, t ∉ S.cells ∧ ∀ s ∈ S.cells, t.Compat s := by
  obtain ⟨Y, hY, U, hU, hu, hn, hn', he⟩ := hx
  obtain ⟨p⟩ := hu.connected.nonempty
  obtain ⟨f, _, hf, hc⟩ := branch_projection (G := G) x (S.isTree hd) (S.edge_finite hp x) hu hn' p
  let ρ : BranchMap G S.graph x Y := ⟨f, hf, hc⟩
  obtain ⟨a, b, e, h₁, h₂⟩ := two_infinite hu (ρ.proj 1) hn
  have ha := ρ.almostInvariant (S.isTree hd) hu he e
  have hcut := ρ.isCut (S.isTree hd) hu e ha h₁ h₂
  refine ⟨hcut.splitting, ?_, S.compatible_of_branch hd hr x _ ha hcut ?_⟩
  · intro hmem
    have hbad := S.restriction_dichotomy hr x _ ha
      ⟨_, hmem, FinSplitting.mem_splitting hcut⟩
    rw [Set.preimage_compl, ρ.trace, orbit_compl hu _ e] at hbad
    exact hbad.elim h₁ h₂
  intro g h heq
  exact Iff.of_eq (congrArg (fun y => y ∈ half U a b) (ρ.branch _ _ heq))

/- In a maximal discrete system with finite side stabilizers and recovered traces,
the infinite vertex groups of a word-hyperbolic group do not split over finite groups. -/
theorem terminal_of_maximal (hG : Group.IsHyperbolic G) (hd : S.Discrete) (hp : S.Proper)
    (hr : S.Recovers) (hm : S.IsMaximal) : S.Terminal := by
  intro x hx hs
  have := (S.vertex_hyperbolic hG hd hp x).fg
  obtain ⟨t, ht, hc⟩ := S.enlarge_at_vertex hd hp hr x hs
  exact ht (hm t hc)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem
