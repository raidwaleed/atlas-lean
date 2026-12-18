/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CherryDistribution
public import Domains.Biology.Phylogenetics.UnrootedCherryDistributionPitchforkMeanEq
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Cherries and pitchforks of unrooted PDA trees

Choi, Thompson and Wu study the number `Bₙ` of cherries — pairs of taxa whose
leaves share a neighbour — of a random unrooted binary phylogenetic tree with
`n` taxa, under the PDA model, where the tree is uniform over the `(2n - 5)‼`
isomorphism classes.

This module proves:
- `uniformProb_cherryCount_succ`: the PDA cherry recursion in `n`,
- `uniformProb_cherryCount_strictLogConcave`: strict log-concavity of the PDA cherry law,
- `uniformProb_cherryCount_mode`: the unique mode `⌈n/4⌉` for `n > 8`.

Sources: Kwok Pui Choi, Ariadne Thompson and Taoyang Wu, "On cherry and
pitchfork distributions of random rooted and unrooted phylogenetic trees",
Theoretical Population Biology 132 (2020), 1-15,
https://doi.org/10.1016/j.tpb.2020.02.001; read in arXiv:2002.12643v1, whose
numbering is used here, https://doi.org/10.48550/arXiv.2002.12643.
-/

namespace WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted

/-! ### Section 1: Cherry count in terms of binary hierarchies -/

private def hierarchyCherryCount {α : Type*} (S : Finset α) (H : Finset (Finset α)) : ℕ :=
  (H.filter (·.card = 2)).card + (H.filter (·.card = S.card - 1)).card

private lemma dist_triangle_tree {V : Type} {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v w
  have := SimpleGraph.dist_le (p.append q)
  rw [SimpleGraph.Walk.length_append, hp, hq] at this
  exact this

private lemma degree_label_one {X : Type} (T : UnrootedBinaryTree X) (x : X) :
    T.G.degree (T.label x : T.V) = 1 :=
  (T.label x).2

private lemma adj_unique_of_deg_one {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v u w : V} (hv : G.degree v = 1)
    (hu : G.Adj v u) (hw : G.Adj v w) : u = w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hv
  obtain ⟨z, hz⟩ := hv
  have hu' : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hu
  have hw' : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hw
  rw [hz, Finset.mem_singleton] at hu' hw'
  rw [hu', hw']

private lemma exists_adj_of_deg_one {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : G.degree v = 1) : ∃ u : V, G.Adj v u := by
  have hne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hv]
    omega
  obtain ⟨u, hu⟩ := hne
  exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩

private lemma parent_unique_tree {V : Type} {G : SimpleGraph V}
    (hG : G.IsTree) {s v p₁ p₂ : V} (h₁ : G.Adj v p₁) (h₂ : G.Adj v p₂)
    (hd₁ : G.dist s p₁ + 1 = G.dist s v) (hd₂ : G.dist s p₂ + 1 = G.dist s v) :
    p₁ = p₂ := by
  classical
  obtain ⟨q, hq, _⟩ := hG.connected.exists_path_of_dist s v
  have key : ∀ p, G.Adj v p → G.dist s p + 1 = G.dist s v → p = q.penultimate := by
    intro p hp hd
    obtain ⟨r, hr, hrl⟩ := hG.connected.exists_path_of_dist s p
    have hv : v ∉ r.support := by
      intro hm
      have := SimpleGraph.dist_le (r.takeUntil v hm)
      have := r.length_takeUntil_le_length hm
      omega
    exact hG.isAcyclic.eq_penultimate_of_adj_end hq hp
      (hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hr hp hv)
  rw [key _ h₁ hd₁, key _ h₂ hd₂]

private lemma two_children_tree {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s v : V} (hv : G.degree v = 3) (hvs : v ≠ s) :
    ∃ l r : V, l ≠ r ∧ G.Adj v l ∧ G.Adj v r ∧
      G.dist s l = G.dist s v + 1 ∧ G.dist s r = G.dist s v + 1 ∧
      ∀ w, G.Adj v w → G.dist s w = G.dist s v + 1 → w = l ∨ w = r := by
  classical
  obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent hG.connected hvs
  have hpm : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).mpr hp
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpm, SimpleGraph.card_neighborFinset_eq_degree, hv]
  obtain ⟨c₁, c₂, hne, hcs⟩ := Finset.card_eq_two.mp hcard
  have hchild : ∀ c ∈ (G.neighborFinset v).erase p,
      G.Adj v c ∧ G.dist s c = G.dist s v + 1 := by
    intro c hc
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hc
    refine ⟨hc.2, ?_⟩
    rcases hG.dist_eq_dist_add_one_of_adj s hc.2 with h | h
    · exact absurd (parent_unique_tree hG hc.2 hp h.symm hdp) hc.1
    · exact h
  have h₁ := hchild c₁ (by rw [hcs]; simp)
  have h₂ := hchild c₂ (by rw [hcs]; simp)
  refine ⟨c₁, c₂, hne, h₁.1, h₂.1, h₁.2, h₂.2, fun c hc hdc => ?_⟩
  have hmem : c ∈ (G.neighborFinset v).erase p := by
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => by subst h; omega, hc⟩
  rw [hcs] at hmem
  simpa using hmem

private lemma no_child_of_leaf_tree {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {s v c : V} (hv : G.degree v = 1) (hvs : v ≠ s)
    (hc : G.Adj v c) (hd : G.dist s c = G.dist s v + 1) : False := by
  obtain ⟨p, hp, hdp⟩ := SimpleGraph.exists_parent hG.connected hvs
  have := adj_unique_of_deg_one hv hc hp
  subst this
  omega

private lemma label_ne_root_tree {X : Type} (T : UnrootedBinaryTree X) {a x : X} (hx : x ≠ a) :
    (T.label x : T.V) ≠ T.label a :=
  fun h => hx (T.label.injective (Subtype.ext h))

private lemma cluster_mem_iff {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) (v : T.V) (x : X) :
    x ∈ cluster T a v ↔ x ≠ a ∧
      T.G.dist (T.label a) v + T.G.dist v (T.label x) = T.G.dist (T.label a) (T.label x) := by
  simp [cluster]

private lemma cluster_root_eq {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) :
    cluster T a (T.label a) = Finset.univ.erase a := by
  ext x
  simp [cluster_mem_iff]

private lemma cluster_label_eq {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) {a x : X} (hx : x ≠ a) :
    cluster T a (T.label x) = {x} := by
  ext y
  rw [cluster_mem_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hya, hy⟩
    by_contra hyx
    have hpos : 0 < T.G.dist (T.label x) (T.label y) :=
      T.isTree.connected.pos_dist_of_ne (fun h => hyx (T.label.injective (Subtype.ext h)).symm)
    obtain ⟨w, hw⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label x) (T.label y)
    generalize hly : (T.label y : T.V) = ly at w hw
    cases w with
    | nil => exact absurd (T.label.injective (Subtype.ext hly)) hyx
    | cons hc w' =>
      rename_i u
      have hdc : T.G.dist (T.label a) u = T.G.dist (T.label a) (T.label x) + 1 := by
        rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hc with h | h
        · have hle := dist_triangle_tree T.isTree.connected (T.label a) u (T.label y)
          have hle2 := SimpleGraph.dist_le w'
          rw [SimpleGraph.Walk.length_cons] at hw
          rw [hly] at hle hy
          omega
        · exact h
      exact no_child_of_leaf_tree T.isTree (degree_label_one T x)
        (label_ne_root_tree T hx) hc hdc
  · rintro rfl
    exact ⟨hx, by simp⟩

private lemma cluster_mono_beyond {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) {u v : T.V}
    (huv : T.G.dist (T.label a) u + T.G.dist u v = T.G.dist (T.label a) v) :
    cluster T a v ⊆ cluster T a u := by
  intro x hx
  rw [cluster_mem_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have h1 := dist_triangle_tree T.isTree.connected (T.label a) u (T.label x)
  have h2 := dist_triangle_tree T.isTree.connected u v (T.label x)
  omega

private lemma dist_lt_card_tree {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (u v : V) : G.dist u v < Fintype.card V := by
  classical
  obtain ⟨p, hp, hlen⟩ := hG.connected.exists_path_of_dist u v
  have hnodup := hp.support_nodup.length_le_card
  have hsup := p.length_support
  omega

private lemma cluster_nonempty_of_ne {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) :
    ∀ k : ℕ, ∀ v : T.V, Fintype.card T.V - T.G.dist (T.label a) v ≤ k →
      v ≠ T.label a → (cluster T a v).Nonempty := by
  intro k
  induction k with
  | zero =>
    intro v hk hvs
    have hlt := dist_lt_card_tree T.isTree (T.label a) v
    omega
  | succ k ih =>
    intro v hk hvs
    by_cases hdeg : T.G.degree v = 1
    · obtain ⟨x, hx⟩ := T.label.surjective ⟨v, hdeg⟩
      have hxv : (T.label x : T.V) = v := congrArg Subtype.val hx
      have hxa : x ≠ a := fun he => hvs (by rw [← hxv, he])
      rw [← hxv, cluster_label_eq T hxa]
      exact Finset.singleton_nonempty x
    · have hv3 : T.G.degree v = 3 := T.degree_eq_three v hdeg
      obtain ⟨c₁, _, _, ha₁, _, hd₁, _, _⟩ := two_children_tree T.isTree hv3 hvs
      have hc1_ne : c₁ ≠ T.label a := by
        intro he
        rw [he, SimpleGraph.dist_self] at hd₁
        omega
      have hlt := dist_lt_card_tree T.isTree (T.label a) c₁
      have hsub := ih c₁ (by omega) hc1_ne
      refine hsub.mono (cluster_mono_beyond T a ?_)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₁]
      omega

private lemma cluster_disjoint_children {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) {v c₁ c₂ : T.V}
    (hc₁ : T.G.Adj v c₁) (hc₂ : T.G.Adj v c₂)
    (hd₁ : T.G.dist (T.label a) c₁ = T.G.dist (T.label a) v + 1)
    (hd₂ : T.G.dist (T.label a) c₂ = T.G.dist (T.label a) v + 1)
    (hne : c₁ ≠ c₂) :
    Disjoint (cluster T a c₁) (cluster T a c₂) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [cluster_mem_iff] at hx₁ hx₂
  obtain ⟨p₁, hp₁, hlen₁⟩ := T.isTree.connected.exists_path_of_dist c₁ (T.label x)
  obtain ⟨p₂, hp₂, hlen₂⟩ := T.isTree.connected.exists_path_of_dist c₂ (T.label x)
  have hnot1 : v ∉ p₁.support := by
    intro hv
    have hle1 := SimpleGraph.dist_le (p₁.takeUntil v hv)
    have hle2 := SimpleGraph.dist_le (p₁.dropUntil v hv)
    have hspec := congrArg SimpleGraph.Walk.length (p₁.take_spec hv)
    rw [SimpleGraph.Walk.length_append] at hspec
    have htr := dist_triangle_tree T.isTree.connected (T.label a) v (T.label x)
    have hdv : T.G.dist c₁ v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc₁.symm
    omega
  have hnot2 : v ∉ p₂.support := by
    intro hv
    have hle1 := SimpleGraph.dist_le (p₂.takeUntil v hv)
    have hle2 := SimpleGraph.dist_le (p₂.dropUntil v hv)
    have hspec := congrArg SimpleGraph.Walk.length (p₂.take_spec hv)
    rw [SimpleGraph.Walk.length_append] at hspec
    have htr := dist_triangle_tree T.isTree.connected (T.label a) v (T.label x)
    have hdv : T.G.dist c₂ v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc₂.symm
    omega
  have hq1 : (SimpleGraph.Walk.cons hc₁ p₁).IsPath :=
    SimpleGraph.Walk.IsPath.cons hp₁ hnot1
  have hq2 : (SimpleGraph.Walk.cons hc₂ p₂).IsPath :=
    SimpleGraph.Walk.IsPath.cons hp₂ hnot2
  have : Subsingleton (T.G.Path v (T.label x)) :=
    T.isTree.isAcyclic.subsingleton_path v (T.label x)
  have heq : (⟨SimpleGraph.Walk.cons hc₁ p₁, hq1⟩ : T.G.Path v (T.label x)) =
      ⟨SimpleGraph.Walk.cons hc₂ p₂, hq2⟩ := Subsingleton.elim _ _
  have h1 := congrArg (fun p : T.G.Path v (T.label x) => p.1.getVert 1) heq
  exact hne (by simpa using h1)

private lemma cluster_eq_singleton_implies {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) {v : T.V} (hvs : v ≠ T.label a)
    {x : X} (hx : cluster T a v = {x}) : v = T.label x := by
  by_cases hdeg : T.G.degree v = 1
  · obtain ⟨y, hy⟩ := T.label.surjective ⟨v, hdeg⟩
    have hyv : (T.label y : T.V) = v := congrArg Subtype.val hy
    have hya : y ≠ a := fun he => hvs (by rw [← hyv, he])
    rw [← hyv, cluster_label_eq T hya] at hx
    have heq := Finset.singleton_injective hx
    rw [← hyv, heq]
  · exfalso
    have hv3 : T.G.degree v = 3 := T.degree_eq_three v hdeg
    obtain ⟨c₁, c₂, hne, ha₁, ha₂, hd₁, hd₂, _⟩ := two_children_tree T.isTree hv3 hvs
    have hc1_ne : c₁ ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hd₁; omega
    have hc2_ne : c₂ ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hd₂; omega
    have hne1 := cluster_nonempty_of_ne T a (Fintype.card T.V) c₁ (Nat.sub_le _ _) hc1_ne
    have hne2 := cluster_nonempty_of_ne T a (Fintype.card T.V) c₂ (Nat.sub_le _ _) hc2_ne
    have hsub1 : cluster T a c₁ ⊆ {x} := hx ▸ cluster_mono_beyond T a (by
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₁]; omega)
    have hsub2 : cluster T a c₂ ⊆ {x} := hx ▸ cluster_mono_beyond T a (by
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha₂]; omega)
    obtain ⟨y₁, hy₁⟩ := hne1
    obtain ⟨y₂, hy₂⟩ := hne2
    have e1 := Finset.mem_singleton.mp (hsub1 hy₁)
    have e2 := Finset.mem_singleton.mp (hsub2 hy₂)
    subst e1; subst e2
    exact (Finset.disjoint_left.mp (cluster_disjoint_children T a ha₁ ha₂ hd₁ hd₂ hne)) hy₁ hy₂

private lemma cluster_child_ne_parent {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) {v c : T.V}
    (hvs : v ≠ T.label a) (hc : T.G.Adj v c)
    (hdc : T.G.dist (T.label a) c = T.G.dist (T.label a) v + 1) :
    cluster T a c ≠ cluster T a v := by
  intro heq
  have hv3 : T.G.degree v = 3 := T.degree_eq_three v (fun h => by
    obtain ⟨x, hx⟩ := T.label.surjective ⟨v, h⟩
    have hxv : (T.label x : T.V) = v := congrArg Subtype.val hx
    have hxa : x ≠ a := fun he => hvs (by rw [← hxv, he])
    rw [← hxv] at hc hdc
    exact no_child_of_leaf_tree T.isTree (degree_label_one T x) (label_ne_root_tree T hxa) hc hdc)
  obtain ⟨c₁, c₂, hne, ha₁, ha₂, hd₁, hd₂, hall⟩ := two_children_tree T.isTree hv3 hvs
  obtain ⟨d, had, hdd, hdc_ne⟩ :
      ∃ d, T.G.Adj v d ∧ T.G.dist (T.label a) d = T.G.dist (T.label a) v + 1 ∧ d ≠ c := by
    rcases hall c hc hdc with rfl | rfl
    · exact ⟨c₂, ha₂, hd₂, hne.symm⟩
    · exact ⟨c₁, ha₁, hd₁, hne⟩
  have hd_ne : d ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hdd; omega
  obtain ⟨x, hx⟩ := cluster_nonempty_of_ne T a (Fintype.card T.V) d (Nat.sub_le _ _) hd_ne
  have hxv : x ∈ cluster T a v := cluster_mono_beyond T a (by
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr had]; omega) hx
  rw [← heq] at hxv
  exact (Finset.disjoint_left.mp
    (cluster_disjoint_children T a had hc hdd hdc hdc_ne)) hx hxv

private lemma cherry_non_root_iff {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a b c : X) (hab : b ≠ a) (hac : c ≠ a) (hbc : b ≠ c)
    (hn : 4 ≤ Fintype.card X) :
    (∃ v, T.G.Adj (T.label b : T.V) v ∧ T.G.Adj (T.label c : T.V) v) ↔
      {b, c} ∈ clusterSet T a := by
  have hbn : (T.label b : T.V) ≠ T.label a := label_ne_root_tree T hab
  have hcn : (T.label c : T.V) ≠ T.label a := label_ne_root_tree T hac
  have hbcn : (T.label b : T.V) ≠ T.label c :=
    fun h => hbc (T.label.injective (Subtype.ext h))
  have hlabel (x : X) (hx : x ≠ a) (v : T.V) (hv : T.G.Adj (T.label x : T.V) v) :
      T.G.dist (T.label a) (T.label x) = T.G.dist (T.label a) v + 1 := by
    rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hv with h | h
    · exact h
    · exact False.elim (no_child_of_leaf_tree T.isTree (degree_label_one T x)
        (label_ne_root_tree T hx) hv h)
  constructor
  · rintro ⟨v, hbv, hcv⟩
    have hvs : v ≠ T.label a := by
      rintro rfl
      exact hbcn (adj_unique_of_deg_one (degree_label_one T a) hbv.symm hcv.symm)
    have hv3 : T.G.degree v = 3 := T.degree_eq_three v (fun h =>
      hbcn (adj_unique_of_deg_one h hbv.symm hcv.symm))
    have hbd := hlabel b hab v hbv
    have hcd := hlabel c hac v hcv
    obtain ⟨l, r, hlr, hl, hr, hdl, hdr, hall⟩ := two_children_tree T.isTree hv3 hvs
    have hchildren (w : T.V) (hw : T.G.Adj v w)
        (hdw : T.G.dist (T.label a) w = T.G.dist (T.label a) v + 1) :
        w = T.label b ∨ w = T.label c := by
      have hb := hall (T.label b) hbv.symm hbd
      have hc := hall (T.label c) hcv.symm hcd
      have hw := hall w hw hdw
      rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hw with hw | hw <;>
        simp_all
    have hvcl : cluster T a v = {b, c} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxa, hxb⟩ := (cluster_mem_iff T a v x).mp hx
        have hvx : v ≠ T.label x := by
          intro h; have h1 := degree_label_one T x; rw [← h, hv3] at h1; omega
        obtain ⟨w, hw⟩ := T.isTree.connected.exists_walk_length_eq_dist v (T.label x)
        generalize hlx : (T.label x : T.V) = lx at w hw
        cases w with
        | nil => exact absurd hlx hvx.symm
        | cons hw_adj w' =>
          rename_i u
          have hdw : T.G.dist (T.label a) u = T.G.dist (T.label a) v + 1 := by
            rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hw_adj with h | h
            · have hle := dist_triangle_tree T.isTree.connected (T.label a) u (T.label x)
              have hle2 := SimpleGraph.dist_le w'
              rw [SimpleGraph.Walk.length_cons] at hw
              rw [hlx] at hle hxb
              omega
            · exact h
          have hwx : x ∈ cluster T a u := by
            rw [cluster_mem_iff]
            refine ⟨hxa, ?_⟩
            have hle1 := dist_triangle_tree T.isTree.connected (T.label a) u (T.label x)
            have hle2 := SimpleGraph.dist_le w'
            rw [SimpleGraph.Walk.length_cons] at hw
            rw [hlx] at hle1 hxb ⊢
            omega
          rcases hchildren u hw_adj hdw with hwb | hwc
          · rw [hwb, cluster_label_eq T hab] at hwx
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hwx))
          · rw [hwc, cluster_label_eq T hac] at hwx
            exact Finset.mem_insert.mpr (Or.inr hwx)
      · intro hx
        rcases Finset.mem_insert.mp hx with hxb | hx
        · rw [hxb]
          apply (cluster_mem_iff T a v b).mpr
          refine ⟨hab, ?_⟩
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hbv.symm]
          omega
        · rw [Finset.mem_singleton.mp hx]
          apply (cluster_mem_iff T a v c).mpr
          refine ⟨hac, ?_⟩
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hcv.symm]
          omega
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hvcl⟩
  · intro hp
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hp
    have hvs : v ≠ T.label a := by
      intro he
      rw [he, cluster_root_eq T a] at hv
      have hcard : Fintype.card X - 1 = 2 := by
        have := congrArg Finset.card hv
        simpa [Finset.card_erase_of_mem (Finset.mem_univ a), hbc] using this
      omega
    have hv3 : T.G.degree v = 3 := T.degree_eq_three v (fun h => by
      obtain ⟨x, hx⟩ := T.label.surjective ⟨v, h⟩
      have hxv : (T.label x : T.V) = v := congrArg Subtype.val hx
      have hxa : x ≠ a := fun he => hvs (by rw [← hxv, he])
      rw [← hxv, cluster_label_eq T hxa] at hv
      have := congrArg Finset.card hv
      simp [hbc] at this)
    obtain ⟨l, r, hlr, hl, hr, hdl, hdr, _⟩ := two_children_tree T.isTree hv3 hvs
    have hls : l ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hdl; omega
    have hrs : r ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hdr; omega
    have hlsub : cluster T a l ⊆ {b, c} := by
      rw [← hv]
      apply cluster_mono_beyond T a
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hl]
      omega
    have hrsub : cluster T a r ⊆ {b, c} := by
      rw [← hv]
      apply cluster_mono_beyond T a
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hr]
      omega
    have hlne : cluster T a l ≠ {b, c} := by rw [← hv]; exact cluster_child_ne_parent T a hvs hl hdl
    have hrne : cluster T a r ≠ {b, c} := by rw [← hv]; exact cluster_child_ne_parent T a hvs hr hdr
    have hsingle (w : T.V) (hws : w ≠ T.label a) (hs : cluster T a w ⊆ {b, c})
        (hne : cluster T a w ≠ {b, c}) : w = T.label b ∨ w = T.label c := by
      have hcard : (cluster T a w).card = 1 := by
        have hpos := (cluster_nonempty_of_ne T a (Fintype.card T.V) w (Nat.sub_le _ _) hws).card_pos
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hne⟩)
        simp only [Finset.card_pair hbc] at hlt
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hxmem : x ∈ ({b, c} : Finset X) := hs (hx ▸ Finset.mem_singleton_self x)
      rcases Finset.mem_insert.mp hxmem with rfl | he
      · exact Or.inl (cluster_eq_singleton_implies T a hws hx)
      · have he := Finset.mem_singleton.mp he; subst he
        exact Or.inr (cluster_eq_singleton_implies T a hws hx)
    rcases hsingle l hls hlsub hlne with rfl | rfl <;>
      rcases hsingle r hrs hrsub hrne with rfl | rfl
    · exact False.elim (hlr rfl)
    · exact ⟨v, hl.symm, hr.symm⟩
    · exact ⟨v, hr.symm, hl.symm⟩
    · exact False.elim (hlr rfl)

private lemma cherry_root_iff {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a x : X) (hxa : x ≠ a) (hn : 4 ≤ Fintype.card X) :
    (∃ v, T.G.Adj (T.label a : T.V) v ∧ T.G.Adj (T.label x : T.V) v) ↔
      (Finset.univ.erase a).erase x ∈ clusterSet T a := by
  obtain ⟨v₀, hv₀⟩ := exists_adj_of_deg_one (degree_label_one T a)
  have hv₀_ne : v₀ ≠ T.label a := hv₀.ne.symm
  have hv₀_deg : T.G.degree v₀ = 3 := by
    refine T.degree_eq_three v₀ (fun h => ?_)
    obtain ⟨y, hy⟩ := T.label.surjective ⟨v₀, h⟩
    have hyv : (T.label y : T.V) = v₀ := congrArg Subtype.val hy
    have hya : y ≠ a := fun he => hv₀_ne (by rw [← hyv, he])
    have hroot := cluster_root_eq T a
    have hsub : Finset.univ.erase a ⊆ {y} := by
      intro z hz
      have hza : z ≠ a := Finset.ne_of_mem_erase hz
      have hd_az : T.G.dist (T.label a) (T.label z) = 1 + T.G.dist v₀ (T.label z) := by
        obtain ⟨w, hw⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label a) (T.label z)
        generalize hlz : (T.label z : T.V) = lz at w hw
        cases w with
        | nil => exact absurd (T.label.injective (Subtype.ext hlz)) hza
        | cons hadj w' =>
          have hv := adj_unique_of_deg_one (degree_label_one T a) hv₀ hadj
          subst hv
          have hle := dist_triangle_tree T.isTree.connected (T.label a) v₀ (T.label z)
          have hle2 := SimpleGraph.dist_le w'
          have h1 : T.G.dist (T.label a) v₀ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv₀
          rw [SimpleGraph.Walk.length_cons] at hw
          rw [hlz] at hle
          omega
      have hz_mem : z ∈ cluster T a v₀ := by
        rw [cluster_mem_iff]
        exact ⟨hza, by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hv₀]; omega⟩
      rw [← hyv, cluster_label_eq T hya] at hz_mem
      exact hz_mem
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Finset.card_singleton]
      at hcard
    omega
  obtain ⟨l, r, hlr, hl, hr, hdl, hdr, hall⟩ := two_children_tree T.isTree hv₀_deg hv₀_ne
  have hdv₀ : T.G.dist (T.label a) v₀ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hv₀
  have hcl_v₀ : cluster T a v₀ = Finset.univ.erase a := by
    ext z
    rw [cluster_mem_iff]
    constructor
    · exact fun h => Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ z⟩
    · intro hz
      have hza : z ≠ a := Finset.ne_of_mem_erase hz
      refine ⟨hza, ?_⟩
      obtain ⟨w, hw⟩ := T.isTree.connected.exists_walk_length_eq_dist (T.label a) (T.label z)
      generalize hlz : (T.label z : T.V) = lz at w hw
      cases w with
      | nil => exact absurd (T.label.injective (Subtype.ext hlz)) hza
      | cons hadj w' =>
        have hv := adj_unique_of_deg_one (degree_label_one T a) hv₀ hadj
        subst hv
        have hle := dist_triangle_tree T.isTree.connected (T.label a) v₀ (T.label z)
        have hle2 := SimpleGraph.dist_le w'
        rw [SimpleGraph.Walk.length_cons] at hw
        rw [hlz] at hle
        omega
  have hdisj := cluster_disjoint_children T a hl hr hdl hdr hlr
  have hunion : cluster T a l ∪ cluster T a r = Finset.univ.erase a := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset
        (hcl_v₀ ▸ cluster_mono_beyond T a (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hl]; omega))
        (hcl_v₀ ▸ cluster_mono_beyond T a (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hr]; omega))
    · intro z hz
      have hza : z ≠ a := Finset.ne_of_mem_erase hz
      have hzv₀ : (T.label z : T.V) ≠ v₀ := fun h => by
        have := degree_label_one T z
        rw [h, hv₀_deg] at this
        omega
      obtain ⟨w, hw⟩ := T.isTree.connected.exists_walk_length_eq_dist v₀ (T.label z)
      generalize hlz : (T.label z : T.V) = lz at w hw
      cases w with
      | nil => exact absurd hlz hzv₀
      | cons hadj w' =>
        rename_i u
        have hdz : T.G.dist (T.label a) u = T.G.dist (T.label a) v₀ + 1 := by
          rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hadj with h | h
          · exfalso
            have hle := dist_triangle_tree T.isTree.connected (T.label a) u (T.label z)
            have hle2 := SimpleGraph.dist_le w'
            rw [SimpleGraph.Walk.length_cons] at hw
            have hz_cl := (cluster_mem_iff T a v₀ z).mp (hcl_v₀ ▸ hz)
            rw [hlz] at hle hz_cl
            omega
          · exact h
        have hz_mem : z ∈ cluster T a u := by
          rw [cluster_mem_iff]
          refine ⟨hza, ?_⟩
          have hle1 := dist_triangle_tree T.isTree.connected (T.label a) u (T.label z)
          have hle2 := SimpleGraph.dist_le w'
          have hz_cl := (cluster_mem_iff T a v₀ z).mp (hcl_v₀ ▸ hz)
          rw [SimpleGraph.Walk.length_cons] at hw
          rw [hlz] at hle1 hz_cl ⊢
          omega
        rcases hall u hadj hdz with hl_eq | hr_eq
        · rw [hl_eq] at hz_mem; exact Finset.mem_union_left _ hz_mem
        · rw [hr_eq] at hz_mem; exact Finset.mem_union_right _ hz_mem
  constructor
  · rintro ⟨v, hav, hxv⟩
    have hv : v = v₀ := adj_unique_of_deg_one (degree_label_one T a) hav hv₀
    subst v
    have hdx : T.G.dist (T.label a) (T.label x) = T.G.dist (T.label a) v₀ + 1 := by
      rcases T.isTree.dist_eq_dist_add_one_of_adj (T.label a) hxv.symm with h | h
      · exfalso
        exact no_child_of_leaf_tree T.isTree (degree_label_one T x)
          (label_ne_root_tree T hxa) hxv h
      · exact h
    rcases hall (T.label x) hxv.symm hdx with hxl | hxr
    · have hcr : cluster T a r = (Finset.univ.erase a).erase x := by
        have hcl : cluster T a l = {x} := by rw [← hxl, cluster_label_eq T hxa]
        ext z
        have hmem := congrArg (fun s => z ∈ s) hunion
        simp only [Finset.mem_union, hcl, Finset.mem_singleton] at hmem
        rw [Finset.mem_erase]
        constructor
        · intro hzr
          exact ⟨fun hzx => (Finset.disjoint_left.mp hdisj) (by rw [hcl, hzx]; simp) hzr,
            hmem.mp (Or.inr hzr)⟩
        · rintro ⟨hzx, hz_er⟩
          rcases hmem.mpr hz_er with h | h
          · exact absurd h hzx
          · exact h
      exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hcr⟩
    · have hcl : cluster T a l = (Finset.univ.erase a).erase x := by
        have hcr : cluster T a r = {x} := by rw [← hxr, cluster_label_eq T hxa]
        ext z
        have hmem := congrArg (fun s => z ∈ s) hunion
        simp only [Finset.mem_union, hcr, Finset.mem_singleton] at hmem
        rw [Finset.mem_erase]
        constructor
        · intro hzl
          exact ⟨fun hzx => (Finset.disjoint_left.mp hdisj) hzl (by rw [hcr, hzx]; simp),
            hmem.mp (Or.inl hzl)⟩
        · rintro ⟨hzx, hz_er⟩
          rcases hmem.mpr hz_er with h | h
          · exact h
          · exact absurd h hzx
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hcl⟩
  · intro hmem
    have hH := isBinaryHierarchy_clusterSet T a
    have hcard_er : ((Finset.univ.erase a).erase x).card = Fintype.card X - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
      omega
    have hls : l ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hdl; omega
    have hrs : r ≠ T.label a := by intro he; rw [he, SimpleGraph.dist_self] at hdr; omega
    have hl_mem : cluster T a l ∈ clusterSet T a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hr_mem : cluster T a r ∈ clusterSet T a := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hne1 := cluster_nonempty_of_ne T a (Fintype.card T.V) l (Nat.sub_le _ _) hls
    have hne2 := cluster_nonempty_of_ne T a (Fintype.card T.V) r (Nat.sub_le _ _) hrs
    have hx_er : x ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩
    have hx_lr : x ∈ cluster T a l ∪ cluster T a r := hunion ▸ hx_er
    have hside : ∀ (c₁ c₂ : T.V), T.G.Adj v₀ c₁ → c₁ ≠ T.label a →
        cluster T a c₁ ∪ cluster T a c₂ = Finset.univ.erase a →
        Disjoint (cluster T a c₁) (cluster T a c₂) →
        (cluster T a c₂).Nonempty → x ∈ cluster T a c₁ →
        ∃ v, T.G.Adj (T.label a) v ∧ T.G.Adj (T.label x) v := by
      intro c₁ c₂ hc₁ hc₁_ne hu hd hne₂ hxc₁
      have hc1_mem : cluster T a c₁ ∈ clusterSet T a :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hc1_sub : cluster T a c₁ ⊆ Finset.univ.erase a := by
        intro z hz; exact hu ▸ Finset.mem_union_left _ hz
      have hdisj_er : Disjoint ((Finset.univ.erase a).erase x) (cluster T a c₁) := by
        rcases hH.2.2.2.1 _ hmem _ hc1_mem with h | h | h
        · exfalso
          obtain ⟨y, hy⟩ := hne₂
          have hy_er : y ∈ (Finset.univ.erase a).erase x := by
            have hy_u : y ∈ Finset.univ.erase a := hu ▸ Finset.mem_union_right _ hy
            have hy_ne : y ≠ x := fun he => (Finset.disjoint_left.mp hd) (he ▸ hxc₁) hy
            exact Finset.mem_erase.mpr ⟨hy_ne, hy_u⟩
          exact (Finset.disjoint_left.mp hd) (h hy_er) hy
        · exact absurd (h hxc₁) (Finset.notMem_erase x _)
        · exact h
      have hc1_eq : cluster T a c₁ = {x} := by
        ext z
        rw [Finset.mem_singleton]
        constructor
        · intro hz
          by_contra hzx
          have hz_er : z ∈ (Finset.univ.erase a).erase x :=
            Finset.mem_erase.mpr ⟨hzx, hc1_sub hz⟩
          exact (Finset.disjoint_left.mp hdisj_er) hz_er hz
        · rintro rfl; exact hxc₁
      have hlab : c₁ = T.label x := cluster_eq_singleton_implies T a hc₁_ne hc1_eq
      exact ⟨v₀, hv₀, hlab ▸ hc₁.symm⟩
    rcases Finset.mem_union.mp hx_lr with hxl | hxr
    · exact hside l r hl hls hunion hdisj hne2 hxl
    · exact hside r l hr hrs
        (Finset.union_comm (cluster T a l) (cluster T a r) ▸ hunion) hdisj.symm hne1 hxr

private lemma cherryCount_eq_hierarchyCount {X : Type} [Fintype X] [DecidableEq X]
    (T : UnrootedBinaryTree X) (a : X) (hn : 4 ≤ Fintype.card X) :
    cherryCount T = hierarchyCherryCount (Finset.univ.erase a) (clusterSet T a) := by
  classical
  have hH := isBinaryHierarchy_clusterSet T a
  let S := Finset.univ.erase a
  have hS_card : S.card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  let P1 := {D : Finset X // D ∈ (clusterSet T a).filter (·.card = 2)}
  let P2 := {D : Finset X // D ∈ (clusterSet T a).filter (·.card = S.card - 1)}
  let C := {s : Finset X // s.card = 2 ∧ ∃ v : T.V, ∀ x ∈ s, T.G.Adj (T.label x : T.V) v}
  have e : C ≃ P1 ⊕ P2 := by
    refine
      { toFun := fun ⟨s, hs_card, hv⟩ =>
          if has : a ∈ s then
            let x := Classical.choose (Finset.card_eq_one.mp (by
              rw [Finset.card_erase_of_mem has, hs_card]))
            have hx_eq : s.erase a = {x} :=
              Classical.choose_spec (Finset.card_eq_one.mp (by
                rw [Finset.card_erase_of_mem has, hs_card]))
            have hxa : x ≠ a := fun he => by
              have := hx_eq ▸ Finset.mem_singleton_self x
              exact (Finset.notMem_erase a s) (he ▸ this)
            have hs_eq : s = {a, x} := by
              rw [← Finset.insert_erase has, hx_eq, Finset.insert_eq]
            have hroot : S.erase x ∈ clusterSet T a := by
              rw [← cherry_root_iff T a x hxa hn]
              obtain ⟨v, hv⟩ := hv
              exact ⟨v, hv a has, hv x (hs_eq ▸ by simp)⟩
            Sum.inr ⟨S.erase x, Finset.mem_filter.mpr ⟨hroot,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)⟩⟩
          else
            have hcl : s ∈ clusterSet T a := by
              obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hs_card
              have hba : b ≠ a := fun he => has (he ▸ by simp)
              have hca : c ≠ a := fun he => has (he ▸ by simp)
              rw [← cherry_non_root_iff T a b c hba hca hbc hn]
              obtain ⟨v, hv⟩ := hv
              exact ⟨v, hv b (by simp), hv c (by simp)⟩
            Sum.inl ⟨s, Finset.mem_filter.mpr ⟨hcl, hs_card⟩⟩
        invFun := fun
          | Sum.inl ⟨D, hD⟩ =>
            have hD' := Finset.mem_filter.mp hD
            have hsub : D ⊆ S := (hH.2.1 D hD'.1).2
            have ha_not : a ∉ D := fun ha => (Finset.notMem_erase a _) (hsub ha)
            have hv : ∃ v : T.V, ∀ x ∈ D, T.G.Adj (T.label x : T.V) v := by
              obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hD'.2
              have hba : b ≠ a := fun he => ha_not (he ▸ by simp)
              have hca : c ≠ a := fun he => ha_not (he ▸ by simp)
              obtain ⟨v, hb, hc⟩ := (cherry_non_root_iff T a b c hba hca hbc hn).mpr hD'.1
              refine ⟨v, fun x hx => ?_⟩
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hb
              · rw [Finset.mem_singleton.mp hx]; exact hc
            ⟨D, hD'.2, hv⟩
          | Sum.inr ⟨D, hD⟩ =>
            have hD' := Finset.mem_filter.mp hD
            have hsub : D ⊆ S := (hH.2.1 D hD'.1).2
            have hdiff : (S \ D).card = 1 := by
              rw [Finset.card_sdiff_of_subset hsub, hD'.2]
              omega
            let x := Classical.choose (Finset.card_eq_one.mp hdiff)
            have hx_eq : S \ D = {x} := Classical.choose_spec (Finset.card_eq_one.mp hdiff)
            have hx_mem : x ∈ S \ D := hx_eq ▸ Finset.mem_singleton_self x
            have hxS : x ∈ S := (Finset.mem_sdiff.mp hx_mem).1
            have hxa : x ≠ a := Finset.ne_of_mem_erase hxS
            have hD_eq : D = S.erase x := by
              ext z
              rw [Finset.mem_erase]
              constructor
              · intro hz
                exact ⟨fun he => (Finset.mem_sdiff.mp hx_mem).2 (he ▸ hz), hsub hz⟩
              · rintro ⟨hzx, hzS⟩
                by_contra hzD
                have hzs : z ∈ S \ D := Finset.mem_sdiff.mpr ⟨hzS, hzD⟩
                rw [hx_eq, Finset.mem_singleton] at hzs
                exact hzx hzs
            have hv : ∃ v : T.V, ∀ y ∈ ({a, x} : Finset X), T.G.Adj (T.label y : T.V) v := by
              obtain ⟨v, ha, hx⟩ := (cherry_root_iff T a x hxa hn).mpr (hD_eq ▸ hD'.1)
              refine ⟨v, fun y hy => ?_⟩
              rcases Finset.mem_insert.mp hy with rfl | hy
              · exact ha
              · rw [Finset.mem_singleton.mp hy]; exact hx
            ⟨{a, x}, Finset.card_pair hxa.symm, hv⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨s, hs_card, hv⟩
      by_cases has : a ∈ s
      · simp only [has, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        have hx_eq : s.erase a = {Classical.choose (Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem has, hs_card]))} :=
          Classical.choose_spec (Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem has, hs_card]))
        set x := Classical.choose (Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem has, hs_card]))
        have hxa : x ≠ a := fun he => by
          have := hx_eq ▸ Finset.mem_singleton_self x
          exact (Finset.notMem_erase a s) (he ▸ this)
        have hdiff_eq : S \ S.erase x = {x} := by
          simp [S, Finset.sdiff_erase (Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩)]
        have hdiff : (S \ S.erase x).card = 1 := by rw [hdiff_eq]; simp
        have hy_eq : S \ S.erase x = {Classical.choose (Finset.card_eq_one.mp hdiff)} :=
          Classical.choose_spec (Finset.card_eq_one.mp hdiff)
        have hxy : Classical.choose (Finset.card_eq_one.mp hdiff) = x :=
          Finset.singleton_injective (hy_eq.symm.trans hdiff_eq)
        rw [hxy, ← Finset.insert_erase has, hx_eq, Finset.insert_eq]
      · simp only [has, ↓reduceDIte]
    · rintro (⟨D, hD⟩ | ⟨D, hD⟩)
      · have hD' := Finset.mem_filter.mp hD
        have ha_not : a ∉ D := fun ha => (Finset.notMem_erase a _) ((hH.2.1 D hD'.1).2 ha)
        simp only [ha_not, ↓reduceDIte]
      · have hD' := Finset.mem_filter.mp hD
        have hsub : D ⊆ S := (hH.2.1 D hD'.1).2
        have hdiff : (S \ D).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hD'.2]; omega
        set x := Classical.choose (Finset.card_eq_one.mp hdiff)
        have hx_eq : S \ D = {x} := Classical.choose_spec (Finset.card_eq_one.mp hdiff)
        have hx_mem : x ∈ S \ D := hx_eq ▸ Finset.mem_singleton_self x
        have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hx_mem).1
        have hD_eq : D = S.erase x := by
          ext z; rw [Finset.mem_erase]
          constructor
          · intro hz; exact ⟨fun he => (Finset.mem_sdiff.mp hx_mem).2 (he ▸ hz), hsub hz⟩
          · rintro ⟨hzx, hzS⟩; by_contra hzD
            have hzs : z ∈ S \ D := Finset.mem_sdiff.mpr ⟨hzS, hzD⟩
            rw [hx_eq, Finset.mem_singleton] at hzs; exact hzx hzs
        have ha_in : a ∈ ({a, x} : Finset X) := by simp
        dsimp only
        rw [dite_eq_left ha_in]
        congr 1
        apply Subtype.ext
        dsimp only
        have her : ({a, x} : Finset X).erase a = {x} := by
          ext z; simp [hxa.symm]
        have hy_eq : ({a, x} : Finset X).erase a = {Classical.choose (Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem ha_in, Finset.card_pair hxa.symm]))} :=
          Classical.choose_spec (Finset.card_eq_one.mp (by
            rw [Finset.card_erase_of_mem ha_in, Finset.card_pair hxa.symm]))
        have hxy := Finset.singleton_injective (hy_eq.symm.trans her)
        rw [hxy, ← hD_eq]
  rw [cherryCount, Nat.card_congr e, Nat.card_sum]
  simp only [P1, P2, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-! ### Section 2: Insertion/pruning bijection and cherry recurrence on binary hierarchies -/

private lemma nat_card_classesWith_eq_hierarchies (n k : ℕ) (hn : 4 ≤ n) :
    Nat.card (classesWith n (· = k)) =
      Nat.card {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy (Finset.univ.erase ⟨0, by omega⟩) H ∧
          hierarchyCherryCount (Finset.univ.erase ⟨0, by omega⟩) H = k} := by
  classical
  let a0 : Fin n := ⟨0, by omega⟩
  let e := quotEquivHierarchy a0
  have hiff (q : TreeClass n) :
      q ∈ classesWith n (· = k) ↔
        hierarchyCherryCount (Finset.univ.erase a0) (e q).1 = k := by
    induction q using Quot.ind with
    | mk T =>
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hch := cherryCount_eq_hierarchyCount T a0 (hcard.symm ▸ hn)
      change (∃ T', Quot.mk _ T' = Quot.mk _ T ∧ cherryCount T' = k) ↔ _
      constructor
      · rintro ⟨T', hT', hk⟩
        have hcs : clusterSet T' a0 = clusterSet T a0 := congrArg (fun q => (e q).1) hT'
        have hch' := cherryCount_eq_hierarchyCount T' a0 (hcard.symm ▸ hn)
        rw [← hk, hch', hcs]
        rfl
      · intro hk
        exact ⟨T, rfl, hch.trans hk⟩
  let e' : classesWith n (· = k) ≃
      {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy (Finset.univ.erase a0) H ∧
          hierarchyCherryCount (Finset.univ.erase a0) H = k} :=
    { toFun := fun ⟨q, hq⟩ => ⟨(e q).1, (e q).2, (hiff q).mp hq⟩
      invFun := fun ⟨H, hH, hk⟩ => ⟨e.symm ⟨H, hH⟩, (hiff _).mpr (by simpa using hk)⟩
      left_inv := fun ⟨q, _⟩ => Subtype.ext (e.left_inv q)
      right_inv := fun ⟨H, hH, _⟩ => by simp [e] }
  exact Nat.card_congr e'

private lemma card_of_isBinaryHierarchy {α : Type*} [DecidableEq α] :
    ∀ m : ℕ, ∀ S : Finset α, S.card = m → ∀ H : Finset (Finset α),
      IsBinaryHierarchy S H → H.card = 2 * S.card - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm H hH
    rcases Nat.lt_trichotomy S.card 1 with hlt | heq | hgt
    · exfalso
      have hne := (hH.2.1 S hH.1).1.card_pos
      omega
    · have hH_eq : H = {S} := by
        ext C
        rw [Finset.mem_singleton]
        constructor
        · intro hC
          obtain ⟨hCne, hCsub⟩ := hH.2.1 C hC
          have := hCne.card_pos
          exact Finset.eq_of_subset_of_card_le hCsub (by omega)
        · rintro rfl; exact hH.1
      rw [hH_eq, Finset.card_singleton, heq]
    · obtain ⟨D₁, hD1, D₂, hD2, hdisj, hunion⟩ := hH.2.2.2.2 S hH.1 hgt
      have hD1_pos : 0 < D₁.card := (hH.2.1 D₁ hD1).1.card_pos
      have hD2_pos : 0 < D₂.card := (hH.2.1 D₂ hD2).1.card_pos
      have hsum : D₁.card + D₂.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hD1_lt : D₁.card < m := by omega
      have hD2_lt : D₂.card < m := by omega
      let H₁ := H.filter (· ⊆ D₁)
      let H₂ := H.filter (· ⊆ D₂)
      have isBH_sub : ∀ D ∈ H, IsBinaryHierarchy D (H.filter (· ⊆ D)) := by
        intro D hD
        refine ⟨Finset.mem_filter.mpr ⟨hD, Finset.Subset.rfl⟩, ?_, ?_, ?_, ?_⟩
        · intro C hC
          rw [Finset.mem_filter] at hC
          exact ⟨(hH.2.1 C hC.1).1, hC.2⟩
        · intro x hx
          exact Finset.mem_filter.mpr ⟨hH.2.2.1 x ((hH.2.1 D hD).2 hx),
            Finset.singleton_subset_iff.mpr hx⟩
        · intro C hC E hE
          exact hH.2.2.2.1 C (Finset.mem_filter.mp hC).1 E (Finset.mem_filter.mp hE).1
        · intro C hC hC1
          obtain ⟨E₁, hE1, E₂, hE2, hed, heu⟩ :=
            hH.2.2.2.2 C (Finset.mem_filter.mp hC).1 hC1
          have hCsub := (Finset.mem_filter.mp hC).2
          exact ⟨E₁, Finset.mem_filter.mpr ⟨hE1, Finset.subset_union_left.trans (heu ▸ hCsub)⟩,
            E₂, Finset.mem_filter.mpr ⟨hE2, Finset.subset_union_right.trans (heu ▸ hCsub)⟩,
            hed, heu⟩
      have hH_eq : H = insert S (H₁ ∪ H₂) := by
        ext C
        rw [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro hC
          by_cases hCS : C = S
          · exact Or.inl hCS
          · right
            have hCne := (hH.2.1 C hC).1
            have hCsub := (hH.2.1 C hC).2
            rcases hH.2.2.2.1 C hC D₁ hD1 with h1 | h1 | h1
            · exact Or.inl ⟨hC, h1⟩
            · by_cases hCD1 : C = D₁
              · exact Or.inl ⟨hC, hCD1 ▸ Finset.Subset.rfl⟩
              · exfalso
                have hssub : D₁ ⊂ C := ssubset_iff_subset_ne.mpr ⟨h1, Ne.symm hCD1⟩
                obtain ⟨z, hzC, hzD1⟩ := Finset.exists_of_ssubset hssub
                have hzD2 : z ∈ D₂ := by
                  have := hunion ▸ hCsub hzC
                  exact (Finset.mem_union.mp this).resolve_left hzD1
                rcases hH.2.2.2.1 C hC D₂ hD2 with h2 | h2 | h2
                · obtain ⟨w, hw⟩ := (hH.2.1 D₁ hD1).1
                  exact (Finset.disjoint_left.mp hdisj) hw (h2 (h1 hw))
                · exact hCS (Finset.Subset.antisymm hCsub (hunion ▸ Finset.union_subset h1 h2))
                · exact (Finset.disjoint_left.mp h2) hzC hzD2
            · right
              refine ⟨hC, fun z hz => ?_⟩
              exact (Finset.mem_union.mp (hunion ▸ hCsub hz)).resolve_left
                ((Finset.disjoint_left.mp h1) hz)
        · rintro (rfl | ⟨⟨hC, _⟩ | ⟨hC, _⟩⟩) <;> [exact hH.1; exact hC; exact hC]
      have hS_not : S ∉ H₁ ∪ H₂ := by
        simp only [H₁, H₂, Finset.mem_union, Finset.mem_filter, not_or, not_and]
        exact ⟨fun _ h => by have := Finset.card_le_card h; omega,
          fun _ h => by have := Finset.card_le_card h; omega⟩
      have hdisj_H : Disjoint H₁ H₂ := by
        rw [Finset.disjoint_left]
        intro C hC1 hC2
        rw [Finset.mem_filter] at hC1 hC2
        obtain ⟨z, hz⟩ := (hH.2.1 C hC1.1).1
        exact (Finset.disjoint_left.mp hdisj) (hC1.2 hz) (hC2.2 hz)
      have h1 := ih D₁.card hD1_lt D₁ rfl H₁ (isBH_sub D₁ hD1)
      have h2 := ih D₂.card hD2_lt D₂ rfl H₂ (isBH_sub D₂ hD2)
      rw [hH_eq, Finset.card_insert_of_notMem hS_not, Finset.card_union_of_disjoint hdisj_H,
        h1, h2]
      omega

private def insertCluster {α : Type*} [DecidableEq α] (x : α) (C : Finset α)
    (H : Finset (Finset α)) : Finset (Finset α) :=
  (H.image fun D => if C ⊆ D then insert x D else D) ∪ {{x}, C}

private def pruneCluster {α : Type*} [DecidableEq α] (x : α)
    (H' : Finset (Finset α)) : Finset (Finset α) :=
  (H'.erase {x}).image (fun D => D.erase x)

private lemma isBinaryHierarchy_insertCluster {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∉ S) {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) {C : Finset α} (hC : C ∈ H) :
    IsBinaryHierarchy (insert x S) (insertCluster x C H) := by
  have hx_not_mem : ∀ D ∈ H, x ∉ D := fun D hD hxD => hx ((hH.2.1 D hD).2 hxD)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨S, hH.1, by simp [(hH.2.1 C hC).2]⟩
  · intro D hD
    rw [insertCluster, Finset.mem_union, Finset.mem_image] at hD
    rcases hD with ⟨E, hE, rfl⟩ | hD
    · split_ifs
      · exact ⟨Finset.insert_nonempty x E, Finset.insert_subset_insert x (hH.2.1 E hE).2⟩
      · exact ⟨(hH.2.1 E hE).1, (hH.2.1 E hE).2.trans (Finset.subset_insert x S)⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with hDx | hDC
      · rw [hDx]; exact ⟨Finset.singleton_nonempty x,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x S)⟩
      · rw [hDC]; exact ⟨(hH.2.1 C hC).1, (hH.2.1 C hC).2.trans (Finset.subset_insert x S)⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · apply Finset.mem_union_right
      simp
    · by_cases hyC : C ⊆ {y}
      · have hCy : C = {y} :=
          Finset.Subset.antisymm hyC (Finset.singleton_subset_iff.mpr
            (by obtain ⟨z, hz⟩ := (hH.2.1 C hC).1; have := hyC hz; simp_all))
        rw [hCy]
        apply Finset.mem_union_right
        simp
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨{y}, hH.2.2.1 y hyS, by simp [hyC]⟩
  · intro D₁ hD₁ D₂ hD₂
    have hD_cases : ∀ D ∈ insertCluster x C H,
        D = {x} ∨ D = C ∨ (∃ E ∈ H, C ⊆ E ∧ D = insert x E) ∨ (∃ E ∈ H, ¬ C ⊆ E ∧ D = E) := by
      intro D hD
      rw [insertCluster, Finset.mem_union, Finset.mem_image] at hD
      rcases hD with ⟨E, hE, rfl⟩ | hD
      · by_cases hCE : C ⊆ E
        · exact Or.inr (Or.inr (Or.inl ⟨E, hE, hCE, by simp [hCE]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨E, hE, hCE, by simp [hCE]⟩))
      · rw [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rcases hD_cases D₁ hD₁ with h1 | h1 | ⟨E₁, hE1, hCE1, h1⟩ | ⟨E₁, hE1, hCE1, h1⟩ <;>
    rcases hD_cases D₂ hD₂ with h2 | h2 | ⟨E₂, hE2, hCE2, h2⟩ | ⟨E₂, hE2, hCE2, h2⟩ <;>
    rw [h1, h2]
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr (hx_not_mem C hC)))
    · exact Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x E₂))
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr (hx_not_mem E₂ hE2)))
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr (hx_not_mem C hC)))
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inl (hCE2.trans (Finset.subset_insert x E₂))
    · exact hH.2.2.2.1 C hC E₂ hE2
    · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x E₁)))
    · exact Or.inr (Or.inl (hCE1.trans (Finset.subset_insert x E₁)))
    · rcases hH.2.2.2.1 E₁ hE1 E₂ hE2 with h | h | h
      · exact Or.inl (Finset.insert_subset_insert x h)
      · exact Or.inr (Or.inl (Finset.insert_subset_insert x h))
      · exfalso
        obtain ⟨z, hz⟩ := (hH.2.1 C hC).1
        exact (Finset.disjoint_left.mp h) (hCE1 hz) (hCE2 hz)
    · rcases hH.2.2.2.1 E₁ hE1 E₂ hE2 with h | h | h
      · exact absurd (hCE1.trans h) hCE2
      · exact Or.inr (Or.inl (h.trans (Finset.subset_insert x E₁)))
      · exact Or.inr (Or.inr (Finset.disjoint_insert_left.mpr ⟨hx_not_mem E₂ hE2, h⟩))
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr (hx_not_mem E₁ hE1)))
    · exact hH.2.2.2.1 E₁ hE1 C hC
    · rcases hH.2.2.2.1 E₁ hE1 E₂ hE2 with h | h | h
      · exact Or.inl (h.trans (Finset.subset_insert x E₂))
      · exact absurd (hCE2.trans h) hCE1
      · exact Or.inr (Or.inr (Finset.disjoint_insert_right.mpr ⟨hx_not_mem E₁ hE1, h⟩))
    · exact hH.2.2.2.1 E₁ hE1 E₂ hE2
  · intro D hD hD1
    rw [insertCluster, Finset.mem_union, Finset.mem_image] at hD
    rcases hD with ⟨E, hE, rfl⟩ | hD
    · by_cases hCE : C ⊆ E
      · simp only [hCE, ↓reduceIte] at hD1 ⊢
        by_cases hEC : E = C
        · refine ⟨{x}, Finset.mem_union_right _ (by simp), C,
            Finset.mem_union_right _ (by simp),
            Finset.disjoint_singleton_left.mpr (hx_not_mem C hC), ?_⟩
          rw [hEC]
          ext z; simp [Finset.mem_insert]
        · have hE1 : 1 < E.card := by
            have := (hH.2.1 C hC).1.card_pos
            have := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hCE, Ne.symm hEC⟩)
            omega
          obtain ⟨D₁, hD1', D₂, hD2', hdisj, hunion⟩ := hH.2.2.2.2 E hE hE1
          have hC_sub_one : C ⊆ D₁ ∨ C ⊆ D₂ := by
            obtain ⟨z, hzC⟩ := (hH.2.1 C hC).1
            have hz_u : z ∈ D₁ ∪ D₂ := hunion ▸ hCE hzC
            rcases Finset.mem_union.mp hz_u with hz1 | hz2
            · rcases hH.2.2.2.1 C hC D₁ hD1' with h | h | h
              · exact Or.inl h
              · by_cases h_eq : D₁ = C
                · exact Or.inl (h_eq ▸ Finset.Subset.rfl)
                · exfalso
                  have hss : D₁ ⊂ C := ssubset_iff_subset_ne.mpr ⟨h, h_eq⟩
                  obtain ⟨w, hwC, hwD1⟩ := Finset.exists_of_ssubset hss
                  have hwD2 : w ∈ D₂ := (Finset.mem_union.mp (hunion ▸ hCE hwC)).resolve_left hwD1
                  rcases hH.2.2.2.1 C hC D₂ hD2' with h2 | h2 | h2
                  · obtain ⟨u, hu⟩ := (hH.2.1 D₁ hD1').1
                    exact (Finset.disjoint_left.mp hdisj) hu (h2 (h hu))
                  · exact hEC (Finset.Subset.antisymm (hunion ▸ Finset.union_subset h h2) hCE)
                  · exact (Finset.disjoint_left.mp h2) hwC hwD2
              · exact absurd hz1 ((Finset.disjoint_left.mp h) hzC)
            · rcases hH.2.2.2.1 C hC D₂ hD2' with h | h | h
              · exact Or.inr h
              · by_cases h_eq : D₂ = C
                · exact Or.inr (h_eq ▸ Finset.Subset.rfl)
                · exfalso
                  have hss : D₂ ⊂ C := ssubset_iff_subset_ne.mpr ⟨h, h_eq⟩
                  obtain ⟨w, hwC, hwD2⟩ := Finset.exists_of_ssubset hss
                  have hwD1 : w ∈ D₁ := (Finset.mem_union.mp (hunion ▸ hCE hwC)).resolve_right hwD2
                  rcases hH.2.2.2.1 C hC D₁ hD1' with h1 | h1 | h1
                  · obtain ⟨u, hu⟩ := (hH.2.1 D₂ hD2').1
                    exact (Finset.disjoint_left.mp hdisj) (h1 (h hu)) hu
                  · exact hEC (Finset.Subset.antisymm (hunion ▸ Finset.union_subset h1 h) hCE)
                  · exact (Finset.disjoint_left.mp h1) hwC hwD1
              · exact absurd hz2 ((Finset.disjoint_left.mp h) hzC)
          rcases hC_sub_one with hC1 | hC2
          · have hC_not2 : ¬ C ⊆ D₂ := fun hC2 => by
              obtain ⟨z, hz⟩ := (hH.2.1 C hC).1
              exact (Finset.disjoint_left.mp hdisj) (hC1 hz) (hC2 hz)
            refine ⟨insert x D₁, Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨D₁, hD1', by simp [hC1]⟩),
              D₂, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D₂, hD2', by simp [hC_not2]⟩),
              Finset.disjoint_insert_left.mpr ⟨hx_not_mem D₂ hD2', hdisj⟩, ?_⟩
            rw [Finset.insert_union, hunion]
          · have hC_not1 : ¬ C ⊆ D₁ := fun hC1 => by
              obtain ⟨z, hz⟩ := (hH.2.1 C hC).1
              exact (Finset.disjoint_left.mp hdisj) (hC1 hz) (hC2 hz)
            refine ⟨D₁, Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨D₁, hD1', by simp [hC_not1]⟩),
              insert x D₂, Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨D₂, hD2', by simp [hC2]⟩),
              Finset.disjoint_insert_right.mpr ⟨hx_not_mem D₁ hD1', hdisj⟩, ?_⟩
            rw [Finset.union_insert, hunion]
      · simp only [hCE, ↓reduceIte] at hD1 ⊢
        obtain ⟨D₁, hD1', D₂, hD2', hdisj, hunion⟩ := hH.2.2.2.2 E hE hD1
        have hC_not1 : ¬ C ⊆ D₁ := fun h => hCE (h.trans (hunion ▸ Finset.subset_union_left))
        have hC_not2 : ¬ C ⊆ D₂ := fun h => hCE (h.trans (hunion ▸ Finset.subset_union_right))
        exact ⟨D₁, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D₁, hD1', by simp [hC_not1]⟩),
          D₂, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D₂, hD2', by simp [hC_not2]⟩),
          hdisj, hunion⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with hDx | hDC
      · rw [hDx] at hD1; simp at hD1
      · rw [hDC] at hD1 ⊢
        obtain ⟨D₁, hD1', D₂, hD2', hdisj, hunion⟩ := hH.2.2.2.2 C hC hD1
        have hC_not1 : ¬ C ⊆ D₁ := fun h => by
          have h1 := Finset.card_le_card h
          have h2 := (hH.2.1 D₂ hD2').1.card_pos
          have h3 := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj] at h3
          omega
        have hC_not2 : ¬ C ⊆ D₂ := fun h => by
          have h1 := Finset.card_le_card h
          have h2 := (hH.2.1 D₁ hD1').1.card_pos
          have h3 := congrArg Finset.card hunion
          rw [Finset.card_union_of_disjoint hdisj] at h3
          omega
        exact ⟨D₁, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D₁, hD1', by simp [hC_not1]⟩),
          D₂, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨D₂, hD2', by simp [hC_not2]⟩),
          hdisj, hunion⟩

private lemma pruneCluster_insertCluster {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∉ S) {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) {C : Finset α} (hC : C ∈ H) :
    pruneCluster x (insertCluster x C H) = H := by
  have hx_not : ∀ D ∈ H, x ∉ D := fun D hD hxD => hx ((hH.2.1 D hD).2 hxD)
  ext D
  rw [pruneCluster, Finset.mem_image]
  constructor
  · rintro ⟨E, hE, rfl⟩
    rw [Finset.mem_erase] at hE
    rcases hE with ⟨hEx, hE⟩
    rw [insertCluster, Finset.mem_union, Finset.mem_image] at hE
    rcases hE with ⟨F, hF, rfl⟩ | hE
    · split_ifs
      · rwa [Finset.erase_insert (hx_not F hF)]
      · rwa [Finset.erase_eq_of_notMem (hx_not F hF)]
    · rw [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with hEx' | hEC
      · exact absurd hEx' hEx
      · rw [hEC, Finset.erase_eq_of_notMem (hx_not C hC)]
        exact hC
  · intro hD
    by_cases hCD : C ⊆ D
    · refine ⟨insert x D, Finset.mem_erase.mpr ⟨?_, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨D, hD, by simp [hCD]⟩)⟩, Finset.erase_insert (hx_not D hD)⟩
      intro he
      have hsub : D ⊆ ∅ := by
        intro z hz
        have : z ∈ ({x} : Finset α) := he ▸ Finset.mem_insert_of_mem hz
        exact absurd (Finset.mem_singleton.mp this ▸ hz) (hx_not D hD)
      exact absurd (Finset.subset_empty.mp hsub) (hH.2.1 D hD).1.ne_empty
    · refine ⟨D, Finset.mem_erase.mpr ⟨?_, Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨D, hD, by simp [hCD]⟩)⟩, Finset.erase_eq_of_notMem (hx_not D hD)⟩
      intro he
      exact hx_not D hD (he ▸ Finset.mem_singleton_self x)

private lemma insertCluster_unique_site {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∉ S) {H : Finset (Finset α)}
    (hH : IsBinaryHierarchy S H) {C D : Finset α} (hC : C ∈ H)
    (hD : D ∈ insertCluster x C H) (hxD : x ∉ D) (hxD' : insert x D ∈ insertCluster x C H) :
    D = C := by
  have hx_not : ∀ E ∈ H, x ∉ E := fun E hE hxE => hx ((hH.2.1 E hE).2 hxE)
  rw [insertCluster, Finset.mem_union, Finset.mem_image] at hxD'
  rcases hxD' with ⟨E, hE, hEeq⟩ | hxD'
  · split_ifs at hEeq with hCE
    · have hDE : D = E := by
        have := congrArg (fun s => s.erase x) hEeq
        simpa [Finset.erase_insert hxD, Finset.erase_insert (hx_not E hE)] using this.symm
      subst hDE
      rw [insertCluster, Finset.mem_union, Finset.mem_image] at hD
      rcases hD with ⟨F, hF, hFeq⟩ | hD
      · split_ifs at hFeq with hCF
        · exact absurd (hFeq ▸ Finset.mem_insert_self x F) hxD
        · rw [← hFeq] at hCE
          exact absurd hCE hCF
      · rw [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with hDx | hDC
        · exact absurd (hDx ▸ Finset.mem_singleton_self x) hxD
        · rw [hDC]
    · exact absurd (hEeq ▸ Finset.mem_insert_self x D) (hx_not E hE)
  · rw [Finset.mem_insert, Finset.mem_singleton] at hxD'
    rcases hxD' with h1 | h1
    · have hsub : D ⊆ ∅ := by
        intro z hz
        have : z ∈ ({x} : Finset α) := h1 ▸ Finset.mem_insert_of_mem hz
        exact absurd (Finset.mem_singleton.mp this ▸ hz) hxD
      have hD_empty : D = ∅ := Finset.subset_empty.mp hsub
      rw [insertCluster, Finset.mem_union, Finset.mem_image] at hD
      rcases hD with ⟨F, hF, hFeq⟩ | hD
      · split_ifs at hFeq
        · exact absurd (hFeq ▸ Finset.mem_insert_self x F) hxD
        · exact absurd (hFeq ▸ hD_empty) (hH.2.1 F hF).1.ne_empty
      · rw [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with hDx | hDC
        · exact absurd (hDx ▸ Finset.mem_singleton_self x) hxD
        · exact absurd (hDC ▸ hD_empty) (hH.2.1 C hC).1.ne_empty
    · exact absurd (h1 ▸ Finset.mem_insert_self x D) (hx_not C hC)

private lemma exists_insertCluster_of_isBinaryHierarchy {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∉ S) (hS : S.Nonempty)
    {H' : Finset (Finset α)} (hH' : IsBinaryHierarchy (insert x S) H') :
    ∃ H, IsBinaryHierarchy S H ∧ ∃ C ∈ H, insertCluster x C H = H' := by
  let fam := H'.filter (fun D => {x} ⊂ D)
  have hfam_ne : fam.Nonempty := by
    refine ⟨insert x S, Finset.mem_filter.mpr ⟨hH'.1, ?_⟩⟩
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x S), ?_⟩
    intro he
    obtain ⟨y, hy⟩ := hS
    have hyx : y ∈ ({x} : Finset α) := he ▸ Finset.mem_insert_of_mem hy
    exact hx (Finset.mem_singleton.mp hyx ▸ hy)
  obtain ⟨M, hMfam, hMmin⟩ := Finset.exists_min_image fam Finset.card hfam_ne
  rw [Finset.mem_filter] at hMfam
  rcases hMfam with ⟨hM, hxM⟩
  have hM1 : 1 < M.card := by
    have := Finset.card_lt_card hxM
    simpa using this
  obtain ⟨D₁, hD1, D₂, hD2, hdisj, hunion⟩ := hH'.2.2.2.2 M hM hM1
  have hx_in_M : x ∈ M := hxM.1 (Finset.mem_singleton_self x)
  have hsplit : ∀ A B : Finset α, A ∈ H' → B ∈ H' → Disjoint A B → A ∪ B = M → x ∈ A →
      ∃ H, IsBinaryHierarchy S H ∧ ∃ C ∈ H, insertCluster x C H = H' := by
    intro A B hA hB hAB hAB_eq hxA
    have hA_eq : A = {x} := by
      by_contra hAne
      have hss : {x} ⊂ A := ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr hxA, Ne.symm hAne⟩
      have hAfam : A ∈ fam := Finset.mem_filter.mpr ⟨hA, hss⟩
      have hle := hMmin A hAfam
      have hBpos : 0 < B.card := (hH'.2.1 B hB).1.card_pos
      have hsum : A.card + B.card = M.card := by
        rw [← Finset.card_union_of_disjoint hAB, hAB_eq]
      omega
    have hxB : x ∉ B := fun h => (Finset.disjoint_left.mp hAB) hxA h
    have hM_eq : M = insert x B := by rw [← hAB_eq, hA_eq, Finset.singleton_union]
    have hM_sub : ∀ E ∈ H', x ∈ E → E = {x} ∨ M ⊆ E := by
      intro E hE hxE
      by_cases hEx : E = {x}
      · exact Or.inl hEx
      · right
        have hss : {x} ⊂ E := ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr hxE, Ne.symm hEx⟩
        have hEfam : E ∈ fam := Finset.mem_filter.mpr ⟨hE, hss⟩
        have hle := hMmin E hEfam
        rcases hH'.2.2.2.1 M hM E hE with h | h | h
        · exact h
        · have heq := Finset.eq_of_subset_of_card_le h hle
          rw [heq]
        · exact absurd hxE ((Finset.disjoint_left.mp h) hx_in_M)
    have h_not_x_sub : ∀ E ∈ H', x ∉ E → B ⊆ E → E = B := by
      intro E hE hxE hBE
      rcases hH'.2.2.2.1 E hE M hM with h | h | h
      · apply Finset.Subset.antisymm _ hBE
        intro z hz
        have hzM : z ∈ insert x B := hM_eq ▸ h hz
        exact (Finset.mem_insert.mp hzM).resolve_left (fun he => hxE (he ▸ hz))
      · exact absurd (h (hM_eq ▸ Finset.mem_insert_self x B)) hxE
      · obtain ⟨z, hz⟩ := (hH'.2.1 B hB).1
        exact absurd (hM_eq ▸ Finset.mem_insert_of_mem hz)
          (Finset.disjoint_left.mp h (hBE hz))
    let H := pruneCluster x H'
    have hH : IsBinaryHierarchy S H := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨insert x S, Finset.mem_erase.mpr ⟨?_, hH'.1⟩,
          Finset.erase_insert hx⟩
        intro he
        obtain ⟨y, hy⟩ := hS
        have : y ∈ ({x} : Finset α) := he ▸ Finset.mem_insert_of_mem hy
        exact hx (Finset.mem_singleton.mp this ▸ hy)
      · intro E hE
        dsimp only [H] at hE
        rw [pruneCluster, Finset.mem_image] at hE
        obtain ⟨F, hF, rfl⟩ := hE
        rw [Finset.mem_erase] at hF
        refine ⟨?_, ?_⟩
        · by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          have hsub : F ⊆ {x} := fun z hz => by
            by_contra hzx
            have : z ∈ F.erase x :=
              Finset.mem_erase.mpr ⟨fun he => hzx (he ▸ Finset.mem_singleton_self x), hz⟩
            rw [h_empty] at this
            simp at this
          have heq : F = {x} := Finset.Subset.antisymm hsub
            (Finset.singleton_subset_iff.mpr (by
              obtain ⟨z, hz⟩ := (hH'.2.1 F hF.2).1
              by_contra hzx
              have : z ∈ F.erase x := Finset.mem_erase.mpr ⟨fun he => hzx (he ▸ hz), hz⟩
              rw [h_empty] at this
              simp at this))
          exact hF.1 heq
        · intro z hz
          rw [Finset.mem_erase] at hz
          have hzS := (hH'.2.1 F hF.2).2 hz.2
          exact (Finset.mem_insert.mp hzS).resolve_left hz.1
      · intro y hy
        have hyx : y ≠ x := fun he => hx (he ▸ hy)
        refine Finset.mem_image.mpr ⟨{y}, Finset.mem_erase.mpr ⟨?_,
          hH'.2.2.1 y (Finset.mem_insert_of_mem hy)⟩, ?_⟩
        · intro he
          exact hyx (Finset.singleton_injective he)
        · exact Finset.erase_eq_of_notMem (by simp [hyx.symm])
      · intro E₁ hE1 E₂ hE2
        dsimp only [H] at hE1 hE2
        rw [pruneCluster, Finset.mem_image] at hE1 hE2
        obtain ⟨F₁, hF1, rfl⟩ := hE1
        obtain ⟨F₂, hF2, rfl⟩ := hE2
        rw [Finset.mem_erase] at hF1 hF2
        rcases hH'.2.2.2.1 F₁ hF1.2 F₂ hF2.2 with h | h | h
        · exact Or.inl (Finset.erase_subset_erase x h)
        · exact Or.inr (Or.inl (Finset.erase_subset_erase x h))
        · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun z hz1 hz2 =>
            (Finset.disjoint_left.mp h) (Finset.mem_of_mem_erase hz1)
              (Finset.mem_of_mem_erase hz2)))
      · intro E hE hE1
        dsimp only [H] at hE
        rw [pruneCluster, Finset.mem_image] at hE
        obtain ⟨F, hF, rfl⟩ := hE
        rw [Finset.mem_erase] at hF
        have hF1 : 1 < F.card := lt_of_lt_of_le hE1 Finset.card_erase_le
        obtain ⟨E₁, hE1', E₂, hE2', hed, heu⟩ := hH'.2.2.2.2 F hF.2 hF1
        by_cases hx1 : E₁ = {x}
        · have hx2 : E₂ = F.erase x := by
            ext z; rw [Finset.mem_erase]
            have hmem := congrArg (fun s => z ∈ s) heu
            simp only [Finset.mem_union, hx1, Finset.mem_singleton] at hmem
            constructor
            · intro hz
              exact ⟨fun he => (Finset.disjoint_left.mp hed) (by rw [hx1, he]; simp) hz,
                hmem.mp (Or.inr hz)⟩
            · rintro ⟨hzx, hzF⟩
              exact (hmem.mpr hzF).resolve_left hzx
          have hE2_1 : 1 < E₂.card := by rwa [hx2]
          obtain ⟨G₁, hG1, G₂, hG2, hgd, hgu⟩ := hH'.2.2.2.2 E₂ hE2' hE2_1
          have hx_not_G1 : x ∉ G₁ := fun h => by
            have := hgu ▸ Finset.mem_union_left G₂ h
            rw [hx2] at this; exact (Finset.notMem_erase x F) this
          have hx_not_G2 : x ∉ G₂ := fun h => by
            have := hgu ▸ Finset.mem_union_right G₁ h
            rw [hx2] at this; exact (Finset.notMem_erase x F) this
          have hG1_ne : G₁ ≠ {x} := fun he => hx_not_G1 (he ▸ Finset.mem_singleton_self x)
          have hG2_ne : G₂ ≠ {x} := fun he => hx_not_G2 (he ▸ Finset.mem_singleton_self x)
          refine ⟨G₁.erase x, Finset.mem_image.mpr ⟨G₁, Finset.mem_erase.mpr ⟨hG1_ne, hG1⟩, rfl⟩,
            G₂.erase x, Finset.mem_image.mpr ⟨G₂, Finset.mem_erase.mpr ⟨hG2_ne, hG2⟩, rfl⟩,
            ?_, ?_⟩
          · rw [Finset.erase_eq_of_notMem hx_not_G1, Finset.erase_eq_of_notMem hx_not_G2]
            exact hgd
          · rw [Finset.erase_eq_of_notMem hx_not_G1, Finset.erase_eq_of_notMem hx_not_G2, hgu, hx2]
        · by_cases hx2 : E₂ = {x}
          · have hx1' : E₁ = F.erase x := by
              ext z; rw [Finset.mem_erase]
              have hmem := congrArg (fun s => z ∈ s) heu
              simp only [Finset.mem_union, hx2, Finset.mem_singleton] at hmem
              constructor
              · intro hz
                exact ⟨fun he => (Finset.disjoint_left.mp hed) hz (by rw [hx2, he]; simp),
                  hmem.mp (Or.inl hz)⟩
              · rintro ⟨hzx, hzF⟩
                exact (hmem.mpr hzF).resolve_right hzx
            have hE1_1 : 1 < E₁.card := by rwa [hx1']
            obtain ⟨G₁, hG1, G₂, hG2, hgd, hgu⟩ := hH'.2.2.2.2 E₁ hE1' hE1_1
            have hx_not_G1 : x ∉ G₁ := fun h => by
              have := hgu ▸ Finset.mem_union_left G₂ h
              rw [hx1'] at this; exact (Finset.notMem_erase x F) this
            have hx_not_G2 : x ∉ G₂ := fun h => by
              have := hgu ▸ Finset.mem_union_right G₁ h
              rw [hx1'] at this; exact (Finset.notMem_erase x F) this
            have hG1_ne : G₁ ≠ {x} := fun he => hx_not_G1 (he ▸ Finset.mem_singleton_self x)
            have hG2_ne : G₂ ≠ {x} := fun he => hx_not_G2 (he ▸ Finset.mem_singleton_self x)
            refine ⟨G₁.erase x, Finset.mem_image.mpr ⟨G₁, Finset.mem_erase.mpr ⟨hG1_ne, hG1⟩, rfl⟩,
              G₂.erase x, Finset.mem_image.mpr ⟨G₂, Finset.mem_erase.mpr ⟨hG2_ne, hG2⟩, rfl⟩,
              ?_, ?_⟩
            · rw [Finset.erase_eq_of_notMem hx_not_G1, Finset.erase_eq_of_notMem hx_not_G2]
              exact hgd
            · rw [Finset.erase_eq_of_notMem hx_not_G1, Finset.erase_eq_of_notMem hx_not_G2, hgu,
                hx1']
          · refine ⟨E₁.erase x, Finset.mem_image.mpr ⟨E₁, Finset.mem_erase.mpr ⟨hx1, hE1'⟩, rfl⟩,
              E₂.erase x, Finset.mem_image.mpr ⟨E₂, Finset.mem_erase.mpr ⟨hx2, hE2'⟩, rfl⟩, ?_, ?_⟩
            · exact Finset.disjoint_left.mpr fun z hz1 hz2 =>
                (Finset.disjoint_left.mp hed) (Finset.mem_of_mem_erase hz1)
                  (Finset.mem_of_mem_erase hz2)
            · rw [← Finset.erase_union_distrib, heu]
    have hB_mem : B ∈ H :=
      Finset.mem_image.mpr ⟨B, Finset.mem_erase.mpr
        ⟨fun he => hxB (he ▸ Finset.mem_singleton_self x), hB⟩,
        Finset.erase_eq_of_notMem hxB⟩
    refine ⟨H, hH, B, hB_mem, ?_⟩
    ext E
    rw [insertCluster, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨D, hD, rfl⟩ | hE)
      · dsimp only [H] at hD
        rw [pruneCluster, Finset.mem_image] at hD
        obtain ⟨F, hF, rfl⟩ := hD
        rw [Finset.mem_erase] at hF
        split_ifs with hBF
        · by_cases hxF : x ∈ F
          · rw [Finset.insert_erase hxF]; exact hF.2
          · rw [Finset.erase_eq_of_notMem hxF] at hBF ⊢
            rw [h_not_x_sub F hF.2 hxF hBF, ← hM_eq]
            exact hM
        · by_cases hxF : x ∈ F
          · exfalso
            rcases hM_sub F hF.2 hxF with hFx | hMF
            · exact hF.1 hFx
            · apply hBF
              intro z hz
              exact Finset.mem_erase.mpr ⟨fun he => hxB (he ▸ hz),
                hMF (hM_eq ▸ Finset.mem_insert_of_mem hz)⟩
          · rw [Finset.erase_eq_of_notMem hxF]; exact hF.2
      · rw [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with rfl | rfl
        · exact hH'.2.2.1 x (Finset.mem_insert_self x S)
        · exact hB
    · intro hE
      by_cases hxE : x ∈ E
      · by_cases hEx : E = {x}
        · right; simp [hEx]
        · left
          refine ⟨E.erase x, Finset.mem_image.mpr ⟨E, Finset.mem_erase.mpr ⟨hEx, hE⟩, rfl⟩, ?_⟩
          have hME : M ⊆ E := (hM_sub E hE hxE).resolve_left hEx
          have hBE : B ⊆ E.erase x := fun z hz =>
            Finset.mem_erase.mpr ⟨fun he => hxB (he ▸ hz),
              hME (hM_eq ▸ Finset.mem_insert_of_mem hz)⟩
          simp [hBE, Finset.insert_erase hxE]
      · by_cases hBE : B ⊆ E
        · right; simp [h_not_x_sub E hE hxE hBE]
        · left
          refine ⟨E, Finset.mem_image.mpr ⟨E, Finset.mem_erase.mpr
            ⟨fun he => hxE (he ▸ Finset.mem_singleton_self x), hE⟩,
            Finset.erase_eq_of_notMem hxE⟩, by simp [hBE]⟩
  rcases hH'.2.1 D₁ hD1 with ⟨_, _⟩
  by_cases hx1 : x ∈ D₁
  · exact hsplit D₁ D₂ hD1 hD2 hdisj hunion hx1
  · have hx2 : x ∈ D₂ := (Finset.mem_union.mp (hunion ▸ hx_in_M)).resolve_left hx1
    exact hsplit D₂ D₁ hD2 hD1 hdisj.symm (Finset.union_comm D₁ D₂ ▸ hunion) hx2

private noncomputable def insertClusterEquiv {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α) (hx : x ∉ S) (hS : S.Nonempty) :
    (Σ H : {H : Finset (Finset α) // IsBinaryHierarchy S H}, {C : Finset α // C ∈ H.1}) ≃
      {H' : Finset (Finset α) // IsBinaryHierarchy (insert x S) H'} := by
  refine Equiv.ofBijective
    (fun ⟨⟨H, hH⟩, ⟨C, hC⟩⟩ =>
      ⟨insertCluster x C H, isBinaryHierarchy_insertCluster hx hH hC⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨H₁, hH1⟩, ⟨C₁, hC1⟩⟩ ⟨⟨H₂, hH2⟩, ⟨C₂, hC2⟩⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    have hH_eq : H₁ = H₂ := by
      have := congrArg (pruneCluster x) hval
      rwa [pruneCluster_insertCluster hx hH1 hC1, pruneCluster_insertCluster hx hH2 hC2] at this
    subst hH_eq
    have hC2_in : C₂ ∈ insertCluster x C₁ H₁ := by
      rw [hval]
      exact Finset.mem_union_right _ (by simp)
    have hxC2 : x ∉ C₂ := fun h => hx ((hH1.2.1 C₂ hC2).2 h)
    have hC2'_in : insert x C₂ ∈ insertCluster x C₁ H₁ := by
      rw [hval]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨C₂, hC2, by simp⟩)
    have hC_eq := insertCluster_unique_site hx hH1 hC1 hC2_in hxC2 hC2'_in
    subst hC_eq
    rfl
  · rintro ⟨H', hH'⟩
    obtain ⟨H, hH, C, hC, h_eq⟩ := exists_insertCluster_of_isBinaryHierarchy hx hS hH'
    exact ⟨⟨⟨H, hH⟩, ⟨C, hC⟩⟩, Subtype.ext h_eq⟩

private def pairedLeaves {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Finset α :=
  (H.filter (·.card = 2)).biUnion id

private def topSingleton {α : Type*} [DecidableEq α] (S : Finset α) (H : Finset (Finset α)) :
    Finset α :=
  S.filter (fun y => S.erase y ∈ H)

private def incSet {α : Type*} [DecidableEq α] (S : Finset α) (H : Finset (Finset α)) :
    Finset (Finset α) :=
  ((S.filter (fun y => y ∉ pairedLeaves H ∧ y ∉ topSingleton S H)).image
    (fun y => ({y} : Finset α))) ∪ (if (topSingleton S H).Nonempty then ∅ else {S})

private lemma pairedLeaves_subset {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    pairedLeaves H ⊆ S := by
  intro y hy
  rw [pairedLeaves, Finset.mem_biUnion] at hy
  obtain ⟨D, hD, hyD⟩ := hy
  exact (hH.2.1 D (Finset.mem_filter.mp hD).1).2 hyD

private lemma pairedLeaves_card {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    (pairedLeaves H).card = 2 * (H.filter (·.card = 2)).card := by
  rw [pairedLeaves, Finset.card_biUnion]
  · simp only [id_eq]
    rw [Finset.sum_congr rfl (fun D hD => (Finset.mem_filter.mp hD).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro D₁ hD1 D₂ hD2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hD1 hD2
    rcases hH.2.2.2.1 D₁ hD1.1 D₂ hD2.1 with h | h | h
    · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)) hne
    · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)).symm hne
    · exact h

private lemma topSingleton_card_le_one {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    (topSingleton S H).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro y₁ hy1 y₂ hy2
  by_contra hne
  rw [topSingleton, Finset.mem_filter] at hy1 hy2
  rcases hH.2.2.2.1 (S.erase y₁) hy1.2 (S.erase y₂) hy2.2 with h | h | h
  · exact hne (by
      have := h (Finset.mem_erase.mpr ⟨fun he => hne he.symm, hy2.1⟩)
      exact absurd this (Finset.notMem_erase y₂ S))
  · exact hne (by
      have := h (Finset.mem_erase.mpr ⟨hne, hy1.1⟩)
      exact absurd this (Finset.notMem_erase y₁ S))
  · have hdiff : (S.erase y₁ \ {y₂}).Nonempty := by
      have hc : (S.erase y₁).card = S.card - 1 := Finset.card_erase_of_mem hy1.1
      have h1 : 1 < (S.erase y₁).card := by omega
      obtain ⟨z, hz1, w, hz2, hne'⟩ := Finset.one_lt_card.mp h1
      by_cases hzy : z = y₂
      · exact ⟨w, Finset.mem_sdiff.mpr ⟨hz2, by simp [hzy ▸ hne'.symm]⟩⟩
      · exact ⟨z, Finset.mem_sdiff.mpr ⟨hz1, by simp [hzy]⟩⟩
    obtain ⟨z, hz⟩ := hdiff
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hz
    exact (Finset.disjoint_left.mp h) hz.1
      (Finset.mem_erase.mpr ⟨hz.2, Finset.erase_subset y₁ S hz.1⟩)

private lemma topSingleton_card_eq {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    (topSingleton S H).card = (H.filter (·.card = S.card - 1)).card := by
  refine Finset.card_bij (fun y _ => S.erase y) ?_ ?_ ?_
  · intro y hy
    rw [topSingleton, Finset.mem_filter] at hy
    exact Finset.mem_filter.mpr ⟨hy.2, Finset.card_erase_of_mem hy.1⟩
  · intro y₁ hy1 y₂ hy2 heq
    rw [topSingleton, Finset.mem_filter] at hy1 hy2
    by_contra hne
    have hy2_mem : y₂ ∈ S.erase y₁ := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hy2.1⟩
    rw [heq] at hy2_mem
    exact Finset.notMem_erase y₂ S hy2_mem
  · intro D hD
    rw [Finset.mem_filter] at hD
    have hsub := (hH.2.1 D hD.1).2
    have hdiff : (S \ D).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hD.2]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdiff
    have hy_mem : y ∈ S \ D := hy ▸ Finset.mem_singleton_self y
    rw [Finset.mem_sdiff] at hy_mem
    have hDeq : D = S.erase y := by
      ext z; rw [Finset.mem_erase]
      constructor
      · intro hz; exact ⟨fun he => hy_mem.2 (he ▸ hz), hsub hz⟩
      · rintro ⟨hzy, hzS⟩; by_contra hzD
        have hzs : z ∈ S \ D := Finset.mem_sdiff.mpr ⟨hzS, hzD⟩
        rw [hy, Finset.mem_singleton] at hzs; exact hzy hzs
    refine ⟨y, Finset.mem_filter.mpr ⟨hy_mem.1, hDeq ▸ hD.1⟩, hDeq.symm⟩

private lemma disjoint_pairedLeaves_topSingleton {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    Disjoint (pairedLeaves H) (topSingleton S H) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [pairedLeaves, Finset.mem_biUnion] at hy1
  rw [topSingleton, Finset.mem_filter] at hy2
  obtain ⟨D, hD, hyD⟩ := hy1
  rw [Finset.mem_filter] at hD
  rcases hH.2.2.2.1 D hD.1 (S.erase y) hy2.2 with h | h | h
  · exact (Finset.notMem_erase y S) (h hyD)
  · have h1 := Finset.card_le_card h
    have h2 := Finset.card_erase_of_mem hy2.1
    rcases (by omega : S.card = 3 ∨ 4 ≤ S.card) with h3 | h4
    · have heq : S.erase y = D := Finset.eq_of_subset_of_card_le h (by omega)
      exact (Finset.notMem_erase y S) (heq.symm ▸ hyD)
    · have hD2 := hD.2; omega
  · have hD1 : 1 < D.card := by rw [hD.2]; omega
    obtain ⟨z, hzD, hzy⟩ := Finset.exists_mem_ne hD1 y
    have hzS : z ∈ S := (hH.2.1 D hD.1).2 hzD
    exact (Finset.disjoint_left.mp h) hzD (Finset.mem_erase.mpr ⟨hzy, hzS⟩)

private lemma incSet_subset {α : Type*} [DecidableEq α] {S : Finset α}
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) : incSet S H ⊆ H := by
  intro C hC
  rw [incSet, Finset.mem_union] at hC
  rcases hC with hC | hC
  · rw [Finset.mem_image] at hC
    obtain ⟨y, hy, rfl⟩ := hC
    exact hH.2.2.1 y (Finset.mem_filter.mp hy).1
  · split_ifs at hC
    · simp at hC
    · rw [Finset.mem_singleton.mp hC]
      exact hH.1

private lemma incSet_card {α : Type*} [DecidableEq α] {S : Finset α} (hS : 3 ≤ S.card)
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    (incSet S H).card = S.card + 1 - 2 * hierarchyCherryCount S H := by
  rw [incSet, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
    have hdisj := disjoint_pairedLeaves_topSingleton hS hH
    have hsub1 := pairedLeaves_subset hH
    have hsub2 : topSingleton S H ⊆ S := Finset.filter_subset _ _
    have hunion_sub : pairedLeaves H ∪ topSingleton S H ⊆ S := Finset.union_subset hsub1 hsub2
    have hfilt : S.filter (fun y => y ∉ pairedLeaves H ∧ y ∉ topSingleton S H) =
        S \ (pairedLeaves H ∪ topSingleton S H) := by
      ext y; simp [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or]
    rw [hfilt, Finset.card_sdiff_of_subset hunion_sub, Finset.card_union_of_disjoint hdisj,
      pairedLeaves_card hH, topSingleton_card_eq hS hH]
    have htop := topSingleton_card_le_one hS hH
    rw [topSingleton_card_eq hS hH] at htop
    rw [hierarchyCherryCount]
    have hle : 2 * (H.filter (·.card = 2)).card + (H.filter (·.card = S.card - 1)).card ≤
        S.card := by
      have hc := Finset.card_le_card hunion_sub
      rwa [Finset.card_union_of_disjoint hdisj, pairedLeaves_card hH,
        topSingleton_card_eq hS hH] at hc
    split_ifs with hne
    · have hpos : 0 < (topSingleton S H).card := hne.card_pos
      rw [topSingleton_card_eq hS hH] at hpos
      simp only [Finset.card_empty, add_zero]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : (H.filter (·.card = S.card - 1)).card = 0 := by
        rw [← topSingleton_card_eq hS hH, hne, Finset.card_empty]
      simp only [Finset.card_singleton]
      omega
  · rw [Finset.disjoint_left]
    intro C hC1 hC2
    rw [Finset.mem_image] at hC1
    obtain ⟨y, _, rfl⟩ := hC1
    split_ifs at hC2
    · simp at hC2
    · have := Finset.mem_singleton.mp hC2
      have hsc := congrArg Finset.card this
      simp only [Finset.card_singleton] at hsc
      omega

private lemma hierarchyCherryCount_insertCluster_eq {α : Type*} [DecidableEq α]
    {S : Finset α} {x : α} (hx : x ∉ S) (hS : 3 ≤ S.card)
    {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) {C : Finset α} (hC : C ∈ H) :
    hierarchyCherryCount (insert x S) (insertCluster x C H) =
      if C ∈ incSet S H then hierarchyCherryCount S H + 1 else hierarchyCherryCount S H := by
  have hx_not : ∀ D ∈ H, x ∉ D := fun D hD hxD => hx ((hH.2.1 D hD).2 hxD)
  have hS_ins : (insert x S).card - 1 = S.card := by rw [Finset.card_insert_of_notMem hx]; simp
  -- Part 1: 2-element clusters
  have htwo_card : ((insertCluster x C H).filter (·.card = 2)).card =
      if h1 : C.card = 1 ∧ ∀ D ∈ H.filter (·.card = 2), ¬ C ⊆ D then
        (H.filter (·.card = 2)).card + 1
      else (H.filter (·.card = 2)).card := by
    by_cases hC1 : C.card = 1
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC1
      have hyS : y ∈ S := (hH.2.1 {y} hC).2 (Finset.mem_singleton_self y)
      have hyx : x ∉ ({y} : Finset α) := hx_not {y} hC
      have hins_card : (insert x ({y} : Finset α)).card = 2 := by
        rw [Finset.card_insert_of_notMem hyx, Finset.card_singleton]
      have hins_not : insert x ({y} : Finset α) ∉ H.filter (·.card = 2) := fun h =>
        hx_not _ (Finset.mem_filter.mp h).1 (Finset.mem_insert_self x {y})
      by_cases hall : ∀ D ∈ H.filter (·.card = 2), ¬ ({y} : Finset α) ⊆ D
      · have heq : (insertCluster x {y} H).filter (·.card = 2) =
            insert (insert x {y}) (H.filter (·.card = 2)) := by
          ext D
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, insertCluster,
            Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨(⟨E, hE, hDE⟩ | hD), hD2⟩
            · by_cases hCE : ({y} : Finset α) ⊆ E
              · simp only [hCE, ↓reduceIte] at hDE
                have hE1 : E.card = 1 := by
                  rw [← hDE, Finset.card_insert_of_notMem (hx_not E hE)] at hD2; omega
                have hEy : {y} = E := Finset.eq_of_subset_of_card_le hCE (by simp [hE1])
                left; rw [← hDE, ← hEy]
              · simp only [hCE, ↓reduceIte] at hDE
                right; exact ⟨hDE ▸ hE, hDE ▸ hD2⟩
            · rw [Finset.mem_insert, Finset.mem_singleton] at hD
              rcases hD with rfl | rfl <;> simp at hD2
          · rintro (hD_eq | ⟨hE, hE2⟩)
            · rw [hD_eq]
              exact ⟨Or.inl ⟨{y}, hC, by simp⟩, hins_card⟩
            · exact ⟨Or.inl ⟨D, hE, by simp [hall D (Finset.mem_filter.mpr ⟨hE, hE2⟩)]⟩, hE2⟩
        rw [heq, Finset.card_insert_of_notMem hins_not]
        split_ifs with h
        · rfl
        · exact absurd ⟨rfl, hall⟩ h
      · push Not at hall
        obtain ⟨D₀, hD0, hsub0⟩ := hall
        have hD0' := Finset.mem_filter.mp hD0
        have huniq : ∀ D ∈ H.filter (·.card = 2), ({y} : Finset α) ⊆ D → D = D₀ := by
          intro D hD hsub
          have hD' := Finset.mem_filter.mp hD
          rcases hH.2.2.2.1 D hD'.1 D₀ hD0'.1 with h | h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
          · exact absurd (hsub0 (Finset.mem_singleton_self y))
              (Finset.disjoint_left.mp h (hsub (Finset.mem_singleton_self y)))
        have heq : (insertCluster x {y} H).filter (·.card = 2) =
            insert (insert x {y}) ((H.filter (·.card = 2)).erase D₀) := by
          ext D
          rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter,
            insertCluster, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨(⟨E, hE, hDE⟩ | hD), hD2⟩
            · by_cases hCE : ({y} : Finset α) ⊆ E
              · simp only [hCE, ↓reduceIte] at hDE
                have hE1 : E.card = 1 := by
                  rw [← hDE, Finset.card_insert_of_notMem (hx_not E hE)] at hD2; omega
                left; rw [← hDE, Finset.eq_of_subset_of_card_le hCE (by simp [hE1])]
              · simp only [hCE, ↓reduceIte] at hDE
                right; exact ⟨fun he => hCE (hDE ▸ he ▸ hsub0), hDE ▸ hE, hDE ▸ hD2⟩
            · rw [Finset.mem_insert, Finset.mem_singleton] at hD
              rcases hD with rfl | rfl <;> simp at hD2
          · rintro (hD_eq | ⟨hDne, hE, hE2⟩)
            · rw [hD_eq]
              exact ⟨Or.inl ⟨{y}, hC, by simp⟩, hins_card⟩
            · have hnot : ¬ ({y} : Finset α) ⊆ D := fun h =>
                hDne (huniq D (Finset.mem_filter.mpr ⟨hE, hE2⟩) h)
              exact ⟨Or.inl ⟨D, hE, by simp [hnot]⟩, hE2⟩
        have hins_not' : insert x {y} ∉ (H.filter (·.card = 2)).erase D₀ := fun h =>
          hins_not (Finset.erase_subset _ _ h)
        have hcond : ¬ (({y} : Finset α).card = 1 ∧
            ∀ D ∈ H.filter (·.card = 2), ¬ ({y} : Finset α) ⊆ D) := fun h => h.2 D₀ hD0 hsub0
        simp only [hcond, ↓reduceDIte, heq,
          Finset.card_insert_of_notMem hins_not', Finset.card_erase_of_mem hD0]
        have := Finset.card_pos.mpr ⟨D₀, hD0⟩
        omega
    · have hC_pos : 0 < C.card := (hH.2.1 C hC).1.card_pos
      have hC2 : 2 ≤ C.card := by omega
      have heq : (insertCluster x C H).filter (·.card = 2) = H.filter (·.card = 2) := by
        ext D
        rw [Finset.mem_filter, Finset.mem_filter, insertCluster, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨(⟨E, hE, hDE⟩ | hD), hD2⟩
          · by_cases hCE : C ⊆ E
            · simp only [hCE, ↓reduceIte] at hDE
              rw [← hDE, Finset.card_insert_of_notMem (hx_not E hE)] at hD2
              have := Finset.card_le_card hCE
              omega
            · simp only [hCE, ↓reduceIte] at hDE
              exact ⟨hDE ▸ hE, hDE ▸ hD2⟩
          · rw [Finset.mem_insert, Finset.mem_singleton] at hD
            rcases hD with hDx | hDC
            · rw [hDx] at hD2; simp at hD2
            · rw [hDC] at hD2 ⊢; exact ⟨hC, hD2⟩
        · rintro ⟨hE, hE2⟩
          by_cases hCE : C ⊆ D
          · have hCD : C = D := Finset.eq_of_subset_of_card_le hCE (by omega)
            rw [← hCD] at hE2 ⊢
            exact ⟨Or.inr (by simp), hE2⟩
          · exact ⟨Or.inl ⟨D, hE, by simp [hCE]⟩, hE2⟩
      simp only [hC1, false_and, ↓reduceDIte, heq]
  -- Part 2: `(S.card)`-element clusters in `H'`
  have htop_card : ((insertCluster x C H).filter (·.card = (insert x S).card - 1)).card =
      if C = S then 1
      else if ∃ y₀ ∈ topSingleton S H, C ≠ {y₀} then 1
      else 0 := by
    rw [hS_ins]
    by_cases hCS : C = S
    · have heq : (insertCluster x C H).filter (·.card = S.card) = {S} := by
        ext D
        rw [Finset.mem_filter, Finset.mem_singleton, insertCluster, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨(⟨E, hE, rfl⟩ | hD), hD_card⟩
          · split_ifs at hD_card with hSE
            · have hES : E = S :=
                Finset.Subset.antisymm (hH.2.1 E hE).2 (hCS ▸ hSE)
              rw [hES, Finset.card_insert_of_notMem hx] at hD_card
              omega
            · exfalso
              exact hSE (hCS ▸ (Finset.eq_of_subset_of_card_le (hH.2.1 E hE).2
                (by omega)).symm.subset)
          · rw [Finset.mem_insert, Finset.mem_singleton] at hD
            rcases hD with hDx | hDC
            · rw [hDx] at hD_card; simp at hD_card; omega
            · rw [hDC, hCS]
        · rintro rfl
          exact ⟨Or.inr (by simp [hCS]), rfl⟩
      rw [heq, Finset.card_singleton]
      split_ifs
      rfl
    · simp only [hCS, ↓reduceIte]
      by_cases hex : ∃ y₀ ∈ topSingleton S H, C ≠ {y₀}
      · obtain ⟨y₀, hy0, hCy0⟩ := hex
        have hy0' := Finset.mem_filter.mp hy0
        have hCsub : C ⊆ S.erase y₀ := by
          rcases hH.2.2.2.1 C hC (S.erase y₀) hy0'.2 with h | h | h
          · exact h
          · have hCS_sub : S.erase y₀ ⊆ C := h
            by_cases hy0C : y₀ ∈ C
            · exfalso
              exact hCS (Finset.Subset.antisymm (hH.2.1 C hC).2 (fun z hz => by
                by_cases hzy : z = y₀
                · exact hzy ▸ hy0C
                · exact hCS_sub (Finset.mem_erase.mpr ⟨hzy, hz⟩)))
            · exact fun z hz =>
                Finset.mem_erase.mpr ⟨fun he => hy0C (he ▸ hz), (hH.2.1 C hC).2 hz⟩
          · have hsub : C ⊆ {y₀} := fun z hz => by
              by_contra hzy
              exact (Finset.disjoint_left.mp h) hz
                (Finset.mem_erase.mpr ⟨fun he => hzy (he ▸ Finset.mem_singleton_self y₀),
                  (hH.2.1 C hC).2 hz⟩)
            have hC1 : C.card = 1 :=
              le_antisymm ((Finset.card_le_card hsub).trans (by simp)) (hH.2.1 C hC).1.card_pos
            exact absurd (Finset.eq_of_subset_of_card_le hsub (by simp [hC1])) hCy0
        have heq : (insertCluster x C H).filter (·.card = S.card) = {insert x (S.erase y₀)} := by
          ext D
          rw [Finset.mem_filter, Finset.mem_singleton, insertCluster, Finset.mem_union,
            Finset.mem_image]
          constructor
          · rintro ⟨(⟨E, hE, hDE⟩ | hD), hD_card⟩
            · by_cases hCE : C ⊆ E
              · simp only [hCE, ↓reduceIte] at hDE
                have hE_card : E.card = S.card - 1 := by
                  rw [← hDE, Finset.card_insert_of_notMem (hx_not E hE)] at hD_card; omega
                have hE_top : E = S.erase y₀ := by
                  have hsub := (hH.2.1 E hE).2
                  have hdiff : (S \ E).card = 1 := by
                    rw [Finset.card_sdiff_of_subset hsub, hE_card]; omega
                  obtain ⟨y₁, hy1⟩ := Finset.card_eq_one.mp hdiff
                  have hy1_mem : y₁ ∈ S \ E := hy1 ▸ Finset.mem_singleton_self y₁
                  rw [Finset.mem_sdiff] at hy1_mem
                  have hE_eq : E = S.erase y₁ := by
                    ext z; rw [Finset.mem_erase]
                    constructor
                    · intro hz; exact ⟨fun he => hy1_mem.2 (he ▸ hz), hsub hz⟩
                    · rintro ⟨hzy, hzS⟩; by_contra hzE
                      have hzs : z ∈ S \ E := Finset.mem_sdiff.mpr ⟨hzS, hzE⟩
                      rw [hy1, Finset.mem_singleton] at hzs; exact hzy hzs
                  have hy1_top : y₁ ∈ topSingleton S H :=
                    Finset.mem_filter.mpr ⟨hy1_mem.1, hE_eq ▸ hE⟩
                  have h1 := topSingleton_card_le_one hS hH
                  have := Finset.card_le_one.mp h1 y₁ hy1_top y₀ hy0
                  rw [this] at hE_eq
                  exact hE_eq
                rw [← hDE, hE_top]
              · simp only [hCE, ↓reduceIte] at hDE
                exfalso
                have := Finset.eq_of_subset_of_card_le (hH.2.1 E hE).2 (by rw [hDE]; omega)
                exact hCE (this ▸ (hH.2.1 C hC).2)
            · rw [Finset.mem_insert, Finset.mem_singleton] at hD
              rcases hD with hDx | hDC
              · rw [hDx] at hD_card; simp at hD_card; omega
              · rw [hDC] at hD_card
                exact absurd (Finset.eq_of_subset_of_card_le (hH.2.1 C hC).2 (by omega)) hCS
          · rintro rfl
            refine ⟨Or.inl ⟨S.erase y₀, hy0'.2, by simp [hCsub]⟩, ?_⟩
            rw [Finset.card_insert_of_notMem (hx_not _ hy0'.2), Finset.card_erase_of_mem hy0'.1]
            omega
        have hcond : ∃ y₀ ∈ topSingleton S H, C ≠ {y₀} := ⟨y₀, hy0, hCy0⟩
        simp only [hcond, ↓reduceIte, heq, Finset.card_singleton]
      · have heq : (insertCluster x C H).filter (·.card = S.card) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro D hD
          rw [Finset.mem_filter, insertCluster, Finset.mem_union, Finset.mem_image] at hD
          rcases hD with ⟨(⟨E, hE, rfl⟩ | hD), hD_card⟩
          · split_ifs at hD_card with hCE
            · have hE_card : E.card = S.card - 1 := by
                rw [Finset.card_insert_of_notMem (hx_not E hE)] at hD_card; omega
              have hsub := (hH.2.1 E hE).2
              have hdiff : (S \ E).card = 1 := by
                rw [Finset.card_sdiff_of_subset hsub, hE_card]; omega
              obtain ⟨y₁, hy1⟩ := Finset.card_eq_one.mp hdiff
              have hy1_mem : y₁ ∈ S \ E := hy1 ▸ Finset.mem_singleton_self y₁
              rw [Finset.mem_sdiff] at hy1_mem
              have hE_eq : E = S.erase y₁ := by
                ext z; rw [Finset.mem_erase]
                constructor
                · intro hz; exact ⟨fun he => hy1_mem.2 (he ▸ hz), hsub hz⟩
                · rintro ⟨hzy, hzS⟩; by_contra hzE
                  have hzs : z ∈ S \ E := Finset.mem_sdiff.mpr ⟨hzS, hzE⟩
                  rw [hy1, Finset.mem_singleton] at hzs; exact hzy hzs
              have hy1_top : y₁ ∈ topSingleton S H := Finset.mem_filter.mpr ⟨hy1_mem.1, hE_eq ▸ hE⟩
              have hCy1 : C = {y₁} := by
                by_contra hne
                exact hex ⟨y₁, hy1_top, hne⟩
              rw [hCy1, hE_eq] at hCE
              exact (Finset.notMem_erase y₁ S) (hCE (Finset.mem_singleton_self y₁))
            · have := Finset.eq_of_subset_of_card_le (hH.2.1 E hE).2 (by omega)
              exact hCE (this ▸ (hH.2.1 C hC).2)
          · rw [Finset.mem_insert, Finset.mem_singleton] at hD
            rcases hD with hDx | hDC
            · rw [hDx] at hD_card; simp at hD_card; omega
            · rw [hDC] at hD_card
              exact hCS (Finset.eq_of_subset_of_card_le (hH.2.1 C hC).2 (by omega))
        simp only [hex, ↓reduceIte, heq, Finset.card_empty]
  -- Combine Part 1 and Part 2
  rw [hierarchyCherryCount, hierarchyCherryCount, htwo_card, htop_card]
  have hdisj_pt := disjoint_pairedLeaves_topSingleton hS hH
  have hC_inc_iff : C ∈ incSet S H ↔
      (C.card = 1 ∧ (∀ D ∈ H.filter (·.card = 2), ¬ C ⊆ D) ∧
        ∀ y₀ ∈ topSingleton S H, C ≠ {y₀}) ∨
      (C = S ∧ ¬ (topSingleton S H).Nonempty) := by
    rw [incSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨y, hy, rfl⟩ | hC_right)
      · rw [Finset.mem_filter] at hy
        left
        refine ⟨Finset.card_singleton y, fun D hD hsub => ?_, fun y₀ hy0 he => ?_⟩
        · have hyD : y ∈ D := hsub (Finset.mem_singleton_self y)
          exact hy.2.1 (Finset.mem_biUnion.mpr ⟨D, hD, hyD⟩)
        · exact hy.2.2 (Finset.singleton_injective he ▸ hy0)
      · split_ifs at hC_right with hne
        · simp at hC_right
        · right; exact ⟨Finset.mem_singleton.mp hC_right, hne⟩
    · rintro (⟨hC1, hnot2, hnottop⟩ | ⟨rfl, hnot_ne⟩)
      · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC1
        left
        refine ⟨y, Finset.mem_filter.mpr ⟨(hH.2.1 {y} hC).2 (Finset.mem_singleton_self y), ?_, ?_⟩,
          rfl⟩
        · intro hyp
          rw [pairedLeaves, Finset.mem_biUnion] at hyp
          obtain ⟨D, hD, hyD⟩ := hyp
          exact hnot2 D hD (Finset.singleton_subset_iff.mpr hyD)
        · intro hy0
          exact hnottop y hy0 rfl
      · right
        simp [hnot_ne]
  rw [← topSingleton_card_eq hS hH]
  by_cases hC_inc : C ∈ incSet S H
  · simp only [hC_inc, ↓reduceIte]
    rcases hC_inc_iff.mp hC_inc with ⟨hC1, hnot2, hnottop⟩ | ⟨hCS, hnot_ne⟩
    · have hcond1 : C.card = 1 ∧ ∀ D ∈ H.filter (·.card = 2), ¬ C ⊆ D := ⟨hC1, hnot2⟩
      have hCS : C ≠ S := fun h => by rw [h] at hC1; omega
      by_cases htop_ne : (topSingleton S H).Nonempty
      · obtain ⟨y₀, hy0⟩ := htop_ne
        have htop_card1 : (topSingleton S H).card = 1 :=
          le_antisymm (topSingleton_card_le_one hS hH) (Finset.Nonempty.card_pos ⟨y₀, hy0⟩)
        rw [htop_card1]
        have hcond2 : ∃ y₀ ∈ topSingleton S H, C ≠ {y₀} := ⟨y₀, hy0, hnottop y₀ hy0⟩
        simp only [hCS, hcond2, ↓reduceIte]
        split_ifs
        rfl
      · have htop_0 : (topSingleton S H).card = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty] at htop_ne
          rw [htop_ne, Finset.card_empty]
        rw [htop_0]
        have hcond2 : ¬ ∃ y₀ ∈ topSingleton S H, C ≠ {y₀} :=
          fun ⟨y₀, hy0, _⟩ => htop_ne ⟨y₀, hy0⟩
        simp only [hCS, hcond2, ↓reduceIte]
        split_ifs
        rfl
    · have hS1 : S.card ≠ 1 := by omega
      have htop_0 : (topSingleton S H).card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at hnot_ne
        rw [hnot_ne, Finset.card_empty]
      rw [htop_0]
      simp only [hCS, ↓reduceIte]
      split_ifs with ha
      · exact absurd (hCS ▸ ha.1) hS1
      · rfl
  · simp only [hC_inc, ↓reduceIte]
    by_cases h1 : C.card = 1 ∧ ∀ D ∈ H.filter (·.card = 2), ¬ C ⊆ D
    · have hCS : C ≠ S := fun h => by rw [h] at h1; omega
      have hex : ∃ y₀ ∈ topSingleton S H, C = {y₀} := by
        by_contra hall
        push Not at hall
        exact hC_inc (hC_inc_iff.mpr (Or.inl ⟨h1.1, h1.2, hall⟩))
      obtain ⟨y₀, hy0, rfl⟩ := hex
      have htop_card1 : (topSingleton S H).card = 1 :=
        le_antisymm (topSingleton_card_le_one hS hH) (Finset.Nonempty.card_pos ⟨y₀, hy0⟩)
      have hnot_other : ¬ ∃ y₁ ∈ topSingleton S H, ({y₀} : Finset α) ≠ {y₁} := by
        rintro ⟨y₁, hy1, hne⟩
        have := Finset.card_le_one.mp (topSingleton_card_le_one hS hH) y₀ hy0 y₁ hy1
        exact hne (by rw [this])
      rw [htop_card1]
      simp only [hCS, hnot_other, ↓reduceIte]
      split_ifs
      rfl
    · simp only [h1, ↓reduceDIte]
      by_cases hCS : C = S
      · simp only [hCS, ↓reduceIte]
        have htop_ne : (topSingleton S H).Nonempty := by
          by_contra hnot
          exact hC_inc (hC_inc_iff.mpr (Or.inr ⟨hCS, hnot⟩))
        have htop_card1 : (topSingleton S H).card = 1 :=
          le_antisymm (topSingleton_card_le_one hS hH) (Finset.Nonempty.card_pos htop_ne)
        rw [htop_card1]
      · simp only [hCS, ↓reduceIte]
        by_cases htop_ne : (topSingleton S H).Nonempty
        · obtain ⟨y₀, hy0⟩ := htop_ne
          have htop_card1 : (topSingleton S H).card = 1 :=
            le_antisymm (topSingleton_card_le_one hS hH) (Finset.Nonempty.card_pos ⟨y₀, hy0⟩)
          have hCy0 : C ≠ {y₀} := fun he => by
            apply h1
            refine ⟨by rw [he]; simp, fun D hD hsub => ?_⟩
            have hy0_p : y₀ ∈ pairedLeaves H :=
              Finset.mem_biUnion.mpr ⟨D, hD, hsub (by rw [he]; simp)⟩
            exact (Finset.disjoint_left.mp hdisj_pt) hy0_p hy0
          have hcond2 : ∃ y₀ ∈ topSingleton S H, C ≠ {y₀} := ⟨y₀, hy0, hCy0⟩
          simp only [hcond2, ↓reduceIte, htop_card1]
        · have htop_0 : (topSingleton S H).card = 0 := by
            rw [Finset.not_nonempty_iff_eq_empty] at htop_ne
            rw [htop_ne, Finset.card_empty]
          have hcond2 : ¬ ∃ y₀ ∈ topSingleton S H, C ≠ {y₀} :=
            fun ⟨y₀, hy0, _⟩ => htop_ne ⟨y₀, hy0⟩
          simp only [hcond2, ↓reduceIte, htop_0]

private lemma two_mul_hierarchyCherryCount_le {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    2 * hierarchyCherryCount S H ≤ S.card + 1 := by
  have hdisj := disjoint_pairedLeaves_topSingleton hS hH
  have hunion : pairedLeaves H ∪ topSingleton S H ⊆ S :=
    Finset.union_subset (pairedLeaves_subset hH) (Finset.filter_subset _ _)
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, pairedLeaves_card hH, topSingleton_card_eq hS hH] at hle
  have htop := topSingleton_card_le_one hS hH
  rw [topSingleton_card_eq hS hH] at htop
  rw [hierarchyCherryCount]
  omega

private lemma exists_two_card_of_isBinaryHierarchy {α : Type*} [DecidableEq α] :
    ∀ m : ℕ, ∀ S : Finset α, S.card = m → 2 ≤ S.card →
      ∀ H : Finset (Finset α), IsBinaryHierarchy S H →
        ∃ D ∈ H, D.card = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm hS2 H hH
    obtain ⟨D₁, hD1, D₂, hD2, hdisj, hunion⟩ := hH.2.2.2.2 S hH.1 (by omega)
    have hsum : D₁.card + D₂.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h1 := (hH.2.1 D₁ hD1).1.card_pos
    have h2 := (hH.2.1 D₂ hD2).1.card_pos
    rcases (by omega : S.card = 2 ∨ 3 ≤ S.card) with hS_eq2 | hS_ge3
    · exact ⟨S, hH.1, hS_eq2⟩
    · have hcase : 2 ≤ D₁.card ∨ 2 ≤ D₂.card := by omega
      have isBH_sub : ∀ D ∈ H, IsBinaryHierarchy D (H.filter (· ⊆ D)) := by
        intro D hD
        refine ⟨Finset.mem_filter.mpr ⟨hD, Finset.Subset.rfl⟩, ?_, ?_, ?_, ?_⟩
        · intro C hC; exact ⟨(hH.2.1 C (Finset.mem_filter.mp hC).1).1, (Finset.mem_filter.mp hC).2⟩
        · intro x hx
          exact Finset.mem_filter.mpr ⟨hH.2.2.1 x ((hH.2.1 D hD).2 hx),
            Finset.singleton_subset_iff.mpr hx⟩
        · intro C hC E hE
          exact hH.2.2.2.1 C (Finset.mem_filter.mp hC).1 E (Finset.mem_filter.mp hE).1
        · intro C hC hC1
          obtain ⟨E₁, hE1, E₂, hE2, hed, heu⟩ := hH.2.2.2.2 C (Finset.mem_filter.mp hC).1 hC1
          have hCsub := (Finset.mem_filter.mp hC).2
          exact ⟨E₁, Finset.mem_filter.mpr ⟨hE1, Finset.subset_union_left.trans (heu ▸ hCsub)⟩,
            E₂, Finset.mem_filter.mpr ⟨hE2, Finset.subset_union_right.trans (heu ▸ hCsub)⟩,
            hed, heu⟩
      rcases hcase with hD1_2 | hD2_2
      · obtain ⟨E, hE, hE2⟩ := ih D₁.card (by omega) D₁ rfl hD1_2 (H.filter (· ⊆ D₁))
          (isBH_sub D₁ hD1)
        exact ⟨E, (Finset.mem_filter.mp hE).1, hE2⟩
      · obtain ⟨E, hE, hE2⟩ := ih D₂.card (by omega) D₂ rfl hD2_2 (H.filter (· ⊆ D₂))
          (isBH_sub D₂ hD2)
        exact ⟨E, (Finset.mem_filter.mp hE).1, hE2⟩

private lemma two_le_hierarchyCherryCount {α : Type*} [DecidableEq α] {S : Finset α}
    (hS : 3 ≤ S.card) {H : Finset (Finset α)} (hH : IsBinaryHierarchy S H) :
    2 ≤ hierarchyCherryCount S H := by
  classical
  have h1 : 1 ≤ (H.filter (·.card = 2)).card := by
    obtain ⟨D, hD, hD2⟩ := exists_two_card_of_isBinaryHierarchy S.card S rfl (by omega) H hH
    exact Finset.card_pos.mpr ⟨D, Finset.mem_filter.mpr ⟨hD, hD2⟩⟩
  by_cases h2 : 2 ≤ (H.filter (·.card = 2)).card
  · rw [hierarchyCherryCount]; omega
  · have h_eq1 : (H.filter (·.card = 2)).card = 1 := by omega
    obtain ⟨D₁, hD1, D₂, hD2, hdisj, hunion⟩ := hH.2.2.2.2 S hH.1 (by omega)
    have hsum : D₁.card + D₂.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have h1_pos := (hH.2.1 D₁ hD1).1.card_pos
    have h2_pos := (hH.2.1 D₂ hD2).1.card_pos
    have hnot_both : ¬ (2 ≤ D₁.card ∧ 2 ≤ D₂.card) := by
      rintro ⟨hd1, hd2⟩
      have isBH_sub : ∀ D ∈ H, IsBinaryHierarchy D (H.filter (· ⊆ D)) := by
        intro D hD
        refine ⟨Finset.mem_filter.mpr ⟨hD, Finset.Subset.rfl⟩, ?_, ?_, ?_, ?_⟩
        · intro C hC; exact ⟨(hH.2.1 C (Finset.mem_filter.mp hC).1).1, (Finset.mem_filter.mp hC).2⟩
        · intro x hx
          exact Finset.mem_filter.mpr ⟨hH.2.2.1 x ((hH.2.1 D hD).2 hx),
            Finset.singleton_subset_iff.mpr hx⟩
        · intro C hC E hE
          exact hH.2.2.2.1 C (Finset.mem_filter.mp hC).1 E (Finset.mem_filter.mp hE).1
        · intro C hC hC1
          obtain ⟨E₁, hE1, E₂, hE2, hed, heu⟩ := hH.2.2.2.2 C (Finset.mem_filter.mp hC).1 hC1
          have hCsub := (Finset.mem_filter.mp hC).2
          exact ⟨E₁, Finset.mem_filter.mpr ⟨hE1, Finset.subset_union_left.trans (heu ▸ hCsub)⟩,
            E₂, Finset.mem_filter.mpr ⟨hE2, Finset.subset_union_right.trans (heu ▸ hCsub)⟩,
            hed, heu⟩
      obtain ⟨A, hA, hA2⟩ := exists_two_card_of_isBinaryHierarchy D₁.card D₁ rfl hd1
        (H.filter (· ⊆ D₁)) (isBH_sub D₁ hD1)
      obtain ⟨B, hB, hB2⟩ := exists_two_card_of_isBinaryHierarchy D₂.card D₂ rfl hd2
        (H.filter (· ⊆ D₂)) (isBH_sub D₂ hD2)
      have hA' := Finset.mem_filter.mp hA
      have hB' := Finset.mem_filter.mp hB
      have hAB : A ≠ B := fun he => by
        obtain ⟨z, hz⟩ := (hH.2.1 A hA'.1).1
        exact (Finset.disjoint_left.mp hdisj) (hA'.2 hz) (hB'.2 (he ▸ hz))
      have hcard2 : 1 < (H.filter (·.card = 2)).card :=
        Finset.one_lt_card_iff.mpr ⟨A, B, Finset.mem_filter.mpr ⟨hA'.1, hA2⟩,
          Finset.mem_filter.mpr ⟨hB'.1, hB2⟩, hAB⟩
      omega
    have htop1 : 1 ≤ (H.filter (·.card = S.card - 1)).card := by
      rcases (by omega : D₁.card = 1 ∨ D₂.card = 1) with hd1 | hd2
      · exact Finset.card_pos.mpr ⟨D₂, Finset.mem_filter.mpr ⟨hD2, by omega⟩⟩
      · exact Finset.card_pos.mpr ⟨D₁, Finset.mem_filter.mpr ⟨hD1, by omega⟩⟩
    rw [hierarchyCherryCount]
    omega

private noncomputable def countCherryHierarchies (m k : ℕ) : ℕ :=
  Nat.card {H : Finset (Finset (Fin m)) //
    IsBinaryHierarchy Finset.univ H ∧ hierarchyCherryCount Finset.univ H = k}

private lemma isBinaryHierarchy_map_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (S : Finset α) (H : Finset (Finset α)) :
    IsBinaryHierarchy (S.map f) (H.image (Finset.map f)) ↔ IsBinaryHierarchy S H := by
  have h1 : S.map f ∈ H.image (Finset.map f) ↔ S ∈ H := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨C, hC, hCe⟩
      have := Finset.map_injective f hCe
      rwa [← this]
    · intro hS; exact ⟨S, hS, rfl⟩
  constructor
  · intro h
    refine ⟨h1.mp h.1, ?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨hne, hsub⟩ := h.2.1 _ (Finset.mem_image_of_mem _ hC)
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        rw [Finset.mem_map] at hy
        obtain ⟨x, hx, _⟩ := hy
        exact ⟨x, hx⟩
      · intro x hx
        have := hsub (Finset.mem_map_of_mem f hx)
        rwa [Finset.mem_map'] at this
    · intro x hx
      have := h.2.2.1 (f x) (Finset.mem_map_of_mem f hx)
      rw [Finset.mem_image] at this
      obtain ⟨C, hC, hCe⟩ := this
      have hC_eq : C = {x} := Finset.map_injective f (by simpa using hCe)
      rwa [← hC_eq]
    · rintro C hC D hD
      rcases h.2.2.2.1 _ (Finset.mem_image_of_mem _ hC) _
          (Finset.mem_image_of_mem _ hD) with hcd | hdc | hd
      · exact Or.inl (Finset.map_subset_map.mp hcd)
      · exact Or.inr (Or.inl (Finset.map_subset_map.mp hdc))
      · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun z hz1 hz2 =>
          Finset.disjoint_left.mp hd (Finset.mem_map_of_mem f hz1) (Finset.mem_map_of_mem f hz2)))
    · intro C hC hC1
      obtain ⟨E₁, hE1, E₂, hE2, hed, heu⟩ :=
        h.2.2.2.2 _ (Finset.mem_image_of_mem _ hC) (by simpa using hC1)
      rw [Finset.mem_image] at hE1 hE2
      obtain ⟨D₁, hD1, rfl⟩ := hE1
      obtain ⟨D₂, hD2, rfl⟩ := hE2
      refine ⟨D₁, hD1, D₂, hD2, Finset.disjoint_left.mpr fun z hz1 hz2 =>
        Finset.disjoint_left.mp hed (Finset.mem_map_of_mem f hz1) (Finset.mem_map_of_mem f hz2), ?_⟩
      apply Finset.map_injective f
      simpa [Finset.map_union] using heu
  · intro h
    refine ⟨h1.mpr h.1, ?_, ?_, ?_, ?_⟩
    · intro C hC
      rw [Finset.mem_image] at hC
      obtain ⟨D, hD, rfl⟩ := hC
      obtain ⟨hne, hsub⟩ := h.2.1 D hD
      exact ⟨⟨f hne.choose, Finset.mem_map_of_mem f hne.choose_spec⟩,
        Finset.map_subset_map.mpr hsub⟩
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine Finset.mem_image.mpr ⟨{x}, h.2.2.1 x hx, by simp⟩
    · intro C₁ hC1 C₂ hC2
      rw [Finset.mem_image] at hC1 hC2
      obtain ⟨D₁, hD1, rfl⟩ := hC1
      obtain ⟨D₂, hD2, rfl⟩ := hC2
      rcases h.2.2.2.1 D₁ hD1 D₂ hD2 with h12 | h21 | hd
      · exact Or.inl (Finset.map_subset_map.mpr h12)
      · exact Or.inr (Or.inl (Finset.map_subset_map.mpr h21))
      · exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rw [Finset.mem_map] at hz1 hz2
          obtain ⟨a₁, ha1, rfl⟩ := hz1
          obtain ⟨a₂, ha2, heq⟩ := hz2
          exact Finset.disjoint_left.mp hd ha1 (f.injective heq ▸ ha2)))
    · intro C hC hC1
      rw [Finset.mem_image] at hC
      obtain ⟨D, hD, rfl⟩ := hC
      obtain ⟨D₁, hD1, D₂, hD2, hed, heu⟩ := h.2.2.2.2 D hD (by simpa using hC1)
      exact ⟨D₁.map f, Finset.mem_image_of_mem _ hD1,
        D₂.map f, Finset.mem_image_of_mem _ hD2,
        Finset.disjoint_left.mpr (fun z hz1 hz2 => by
          rw [Finset.mem_map] at hz1 hz2
          obtain ⟨a₁, ha1, rfl⟩ := hz1
          obtain ⟨a₂, ha2, heq⟩ := hz2
          exact Finset.disjoint_left.mp hed ha1 (f.injective heq ▸ ha2)),
        by rw [← Finset.map_union, heu]⟩

private lemma hierarchyCherryCount_map_emb {α β : Type*} [DecidableEq β]
    (f : α ↪ β) (S : Finset α) (H : Finset (Finset α)) :
    hierarchyCherryCount (S.map f) (H.image (Finset.map f)) = hierarchyCherryCount S H := by
  classical
  have hinj : Function.Injective (Finset.map f) := Finset.map_injective f
  have h1 : (H.image (Finset.map f)).filter (·.card = 2) =
      (H.filter (·.card = 2)).image (Finset.map f) := by
    ext D; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨C, hC, rfl⟩, hC2⟩; exact ⟨C, ⟨hC, by simpa using hC2⟩, rfl⟩
    · rintro ⟨C, ⟨hC, hC2⟩, rfl⟩; exact ⟨⟨C, hC, rfl⟩, by simpa using hC2⟩
  have h2 : (H.image (Finset.map f)).filter (·.card = (S.map f).card - 1) =
      (H.filter (·.card = S.card - 1)).image (Finset.map f) := by
    ext D; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨C, hC, rfl⟩, hC2⟩; exact ⟨C, ⟨hC, by simpa using hC2⟩, rfl⟩
    · rintro ⟨C, ⟨hC, hC2⟩, rfl⟩; exact ⟨⟨C, hC, rfl⟩, by simpa using hC2⟩
  rw [hierarchyCherryCount, hierarchyCherryCount, h1, h2, Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]

private lemma nat_card_hierarchies_map_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (S : Finset α) (k : ℕ) :
    Nat.card {H : Finset (Finset α) // IsBinaryHierarchy S H ∧ hierarchyCherryCount S H = k} =
      Nat.card {H' : Finset (Finset β) //
        IsBinaryHierarchy (S.map f) H' ∧ hierarchyCherryCount (S.map f) H' = k} := by
  classical
  refine Nat.card_congr (Equiv.ofBijective
    (fun ⟨H, hH, hk⟩ => ⟨H.image (Finset.map f), (isBinaryHierarchy_map_emb f S H).mpr hH,
      (hierarchyCherryCount_map_emb f S H).trans hk⟩) ⟨?_, ?_⟩)
  · rintro ⟨H₁, _, _⟩ ⟨H₂, _, _⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    exact Subtype.ext (Finset.image_injective (Finset.map_injective f) hval)
  · rintro ⟨H', hH', hk'⟩
    have hsub : ∀ D' ∈ H', ∃ D : Finset α, D.map f = D' := by
      intro D' hD'
      have hD'sub : D' ⊆ S.map f := (hH'.2.1 D' hD').2
      refine ⟨S.filter (fun x => f x ∈ D'), ?_⟩
      ext y
      simp_rw [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxD'⟩, rfl⟩; exact hxD'
      · intro hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp (hD'sub hy)
        exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    choose g hg using hsub
    let H := H'.attach.image (fun D' => g D'.1 D'.2)
    have hH_im : H.image (Finset.map f) = H' := by
      ext D'
      rw [Finset.mem_image]
      constructor
      · rintro ⟨D, hD, rfl⟩
        rw [Finset.mem_image] at hD
        obtain ⟨⟨E', hE'⟩, _, rfl⟩ := hD
        rwa [hg E' hE']
      · intro hD'
        exact ⟨g D' hD', Finset.mem_image.mpr ⟨⟨D', hD'⟩, Finset.mem_attach _ _, rfl⟩,
          hg D' hD'⟩
    have hH : IsBinaryHierarchy S H := (isBinaryHierarchy_map_emb f S H).mp (hH_im ▸ hH')
    have hk : hierarchyCherryCount S H = k := by
      rw [← hierarchyCherryCount_map_emb f S H, hH_im, hk']
    exact ⟨⟨H, hH, hk⟩, Subtype.ext hH_im⟩

private lemma nat_card_classesWith_eq_countCherryHierarchies (n k : ℕ) (hn : 4 ≤ n) :
    Nat.card (classesWith n (· = k)) = countCherryHierarchies (n - 1) k := by
  rw [nat_card_classesWith_eq_hierarchies n k hn]
  have hn1 : n - 1 + 1 = n := by omega
  let f0 : Fin (n - 1) ↪ Fin n :=
    (Fin.succAboveEmb (0 : Fin (n - 1 + 1))).trans (Fin.castOrderIso hn1).toEquiv.toEmbedding
  have him : (Finset.univ : Finset (Fin (n - 1))).map f0 = Finset.univ.erase ⟨0, by omega⟩ := by
    ext x
    rw [Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨y, _, rfl⟩
      refine ⟨?_, Finset.mem_univ _⟩
      intro h
      have h' := congrArg Fin.val h
      have hne : (Fin.succAbove (0 : Fin (n - 1 + 1)) y).val ≠ 0 := by
        intro hz
        exact Fin.succAbove_ne (0 : Fin (n - 1 + 1)) y (Fin.ext hz)
      exact hne h'
    · rintro ⟨hx0, _⟩
      have hx0' : (Fin.castOrderIso hn1).symm x ≠ 0 := by
        intro h
        apply hx0
        apply Fin.ext
        simpa using congrArg Fin.val h
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hx0'
      exact ⟨y, Finset.mem_univ _, by simp [f0, hy]⟩
  rw [← him, ← nat_card_hierarchies_map_emb f0 Finset.univ k]
  rfl

private lemma countCherryHierarchies_succ (m k : ℕ) (hm : 3 ≤ m) (hk : 1 < k) :
    countCherryHierarchies (m + 1) k =
      (m + 2 * k - 2) * countCherryHierarchies m k +
        (m + 3 - 2 * k) * countCherryHierarchies m (k - 1) := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.map Fin.castSuccEmb
  let x : Fin (m + 1) := Fin.last m
  have hx : x ∉ S := by
    simp only [S, Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
    intro y _ he
    exact Fin.castSucc_ne_last y he
  have hS_card : S.card = m := by simp [S]
  have hS_ne : S.Nonempty := by rw [← Finset.card_pos, hS_card]; omega
  have h_ins : insert x S = (Finset.univ : Finset (Fin (m + 1))) := by
    ext y
    simp only [Finset.mem_insert, S, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.coe_castSuccEmb, iff_true]
    rcases Fin.eq_castSucc_or_eq_last y with ⟨z, rfl⟩ | rfl
    · exact Or.inr ⟨z, rfl⟩
    · exact Or.inl rfl
  let A_eq := {H' : Finset (Finset (Fin (m + 1))) //
    IsBinaryHierarchy Finset.univ H' ∧ hierarchyCherryCount Finset.univ H' = k}
  let B0 := Σ H : {H : Finset (Finset (Fin (m + 1))) //
      IsBinaryHierarchy S H ∧ hierarchyCherryCount S H = k},
    {C : Finset (Fin (m + 1)) // C ∈ H.1 ∧ C ∉ incSet S H.1}
  let B1 := Σ H : {H : Finset (Finset (Fin (m + 1))) //
      IsBinaryHierarchy S H ∧ hierarchyCherryCount S H = k - 1},
    {C : Finset (Fin (m + 1)) // C ∈ incSet S H.1}
  let eqv := insertClusterEquiv S x hx hS_ne
  let g : B0 ⊕ B1 → A_eq := fun
    | Sum.inl ⟨⟨H, hH, hkH⟩, ⟨C, hC, hC_not⟩⟩ =>
      ⟨insertCluster x C H, h_ins ▸ isBinaryHierarchy_insertCluster hx hH hC, by
        rw [← h_ins, hierarchyCherryCount_insertCluster_eq hx (by omega : 3 ≤ S.card) hH hC]
        simp only [hC_not, ↓reduceIte, hkH]⟩
    | Sum.inr ⟨⟨H, hH, hkH⟩, ⟨C, hC_inc⟩⟩ =>
      have hC : C ∈ H := incSet_subset hH hC_inc
      ⟨insertCluster x C H, h_ins ▸ isBinaryHierarchy_insertCluster hx hH hC, by
        rw [← h_ins, hierarchyCherryCount_insertCluster_eq hx (by omega : 3 ≤ S.card) hH hC]
        simp only [hC_inc, ↓reduceIte, hkH]
        omega⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨H₁, hH1, hk1⟩, ⟨C₁, hC1, hC1n⟩⟩ | ⟨⟨H₁, hH1, hk1⟩, ⟨C₁, hC1i⟩⟩)
        (⟨⟨H₂, hH2, hk2⟩, ⟨C₂, hC2, hC2n⟩⟩ | ⟨⟨H₂, hH2, hk2⟩, ⟨C₂, hC2i⟩⟩) heq
      · dsimp only [g] at heq
        have hval : eqv ⟨⟨H₁, hH1⟩, ⟨C₁, hC1⟩⟩ = eqv ⟨⟨H₂, hH2⟩, ⟨C₂, hC2⟩⟩ :=
          Subtype.ext (congrArg (Subtype.val : A_eq → _) heq)
        have hinj := eqv.injective hval
        have hH_eq : H₁ = H₂ := congrArg (fun p => p.1.1) hinj
        subst hH_eq
        have hC_eq : C₁ = C₂ := congrArg (fun p => p.2.1) hinj
        subst hC_eq
        rfl
      · dsimp only [g] at heq
        have hC2 := incSet_subset hH2 hC2i
        have hval : eqv ⟨⟨H₁, hH1⟩, ⟨C₁, hC1⟩⟩ = eqv ⟨⟨H₂, hH2⟩, ⟨C₂, hC2⟩⟩ :=
          Subtype.ext (congrArg (Subtype.val : A_eq → _) heq)
        have hinj := eqv.injective hval
        have hH_eq : H₁ = H₂ := congrArg (fun p => p.1.1) hinj
        subst hH_eq
        have hC_eq : C₁ = C₂ := congrArg (fun p => p.2.1) hinj
        subst hC_eq
        exact absurd hC2i hC1n
      · dsimp only [g] at heq
        have hC1 := incSet_subset hH1 hC1i
        have hval : eqv ⟨⟨H₁, hH1⟩, ⟨C₁, hC1⟩⟩ = eqv ⟨⟨H₂, hH2⟩, ⟨C₂, hC2⟩⟩ :=
          Subtype.ext (congrArg (Subtype.val : A_eq → _) heq)
        have hinj := eqv.injective hval
        have hH_eq : H₁ = H₂ := congrArg (fun p => p.1.1) hinj
        subst hH_eq
        have hC_eq : C₁ = C₂ := congrArg (fun p => p.2.1) hinj
        subst hC_eq
        exact absurd hC1i hC2n
      · dsimp only [g] at heq
        have hC1 := incSet_subset hH1 hC1i
        have hC2 := incSet_subset hH2 hC2i
        have hval : eqv ⟨⟨H₁, hH1⟩, ⟨C₁, hC1⟩⟩ = eqv ⟨⟨H₂, hH2⟩, ⟨C₂, hC2⟩⟩ :=
          Subtype.ext (congrArg (Subtype.val : A_eq → _) heq)
        have hinj := eqv.injective hval
        have hH_eq : H₁ = H₂ := congrArg (fun p => p.1.1) hinj
        subst hH_eq
        have hC_eq : C₁ = C₂ := congrArg (fun p => p.2.1) hinj
        subst hC_eq
        rfl
    · rintro ⟨H', hH', hk'⟩
      obtain ⟨⟨⟨H, hH⟩, ⟨C, hC⟩⟩, h_eq⟩ := eqv.surjective ⟨H', h_ins ▸ hH'⟩
      have h_eq' : insertCluster x C H = H' := congrArg Subtype.val h_eq
      have hch := hierarchyCherryCount_insertCluster_eq hx (by omega : 3 ≤ S.card) hH hC
      rw [h_eq', h_ins] at hch
      by_cases hC_inc : C ∈ incSet S H
      · simp only [hC_inc, ↓reduceIte] at hch
        refine ⟨Sum.inr ⟨⟨H, hH, by omega⟩, ⟨C, hC_inc⟩⟩, Subtype.ext h_eq'⟩
      · simp only [hC_inc, ↓reduceIte] at hch
        refine ⟨Sum.inl ⟨⟨H, hH, by omega⟩, ⟨C, hC, hC_inc⟩⟩, Subtype.ext h_eq'⟩
  have hcard_eq : countCherryHierarchies (m + 1) k = Nat.card B0 + Nat.card B1 := by
    rw [countCherryHierarchies, ← Nat.card_congr (Equiv.ofBijective g hg_bij), Nat.card_sum]
  have hB0_card : Nat.card B0 = (m + 2 * k - 2) * countCherryHierarchies m k := by
    rw [Nat.card_sigma]
    have hfib : ∀ H : {H : Finset (Finset (Fin (m + 1))) //
        IsBinaryHierarchy S H ∧ hierarchyCherryCount S H = k},
        Nat.card {C : Finset (Fin (m + 1)) // C ∈ H.1 ∧ C ∉ incSet S H.1} = m + 2 * k - 2 := by
      intro ⟨H, hH, hkH⟩
      have heq : {C : Finset (Fin (m + 1)) // C ∈ H ∧ C ∉ incSet S H} ≃
          ↥(H \ incSet S H) :=
        { toFun := fun ⟨C, h1, h2⟩ => ⟨C, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
          invFun := fun ⟨C, h⟩ => ⟨C, (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_sdiff_of_subset (incSet_subset hH),
        card_of_isBinaryHierarchy S.card S rfl H hH, incSet_card (by omega : 3 ≤ S.card) hH,
        hS_card, hkH]
      have hle := two_mul_hierarchyCherryCount_le (by omega : 3 ≤ S.card) hH
      rw [hS_card, hkH] at hle
      omega
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    dsimp only [S]
    rw [← nat_card_hierarchies_map_emb Fin.castSuccEmb Finset.univ k, mul_comm]
    rfl
  have hB1_card : Nat.card B1 = (m + 3 - 2 * k) * countCherryHierarchies m (k - 1) := by
    rw [Nat.card_sigma]
    have hfib : ∀ H : {H : Finset (Finset (Fin (m + 1))) //
        IsBinaryHierarchy S H ∧ hierarchyCherryCount S H = k - 1},
        Nat.card {C : Finset (Fin (m + 1)) // C ∈ incSet S H.1} = m + 3 - 2 * k := by
      intro ⟨H, hH, hkH⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, incSet_card (by omega : 3 ≤ S.card) hH,
        hS_card, hkH]
      omega
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    dsimp only [S]
    rw [← nat_card_hierarchies_map_emb Fin.castSuccEmb Finset.univ (k - 1), mul_comm]
    rfl
  rw [hcard_eq, hB0_card, hB1_card]

private lemma countCherryHierarchies_eq_zero_of_lt_two {m k : ℕ} (hm : 3 ≤ m) (hk : k < 2) :
    countCherryHierarchies m k = 0 := by
  rw [countCherryHierarchies, Nat.card_eq_zero]
  left
  rw [isEmpty_subtype]
  intro H ⟨hH, hkH⟩
  have hge := two_le_hierarchyCherryCount (by simp; omega) hH
  omega

private lemma countCherryHierarchies_eq_zero_of_gt {m k : ℕ} (hm : 3 ≤ m) (hk : m + 1 < 2 * k) :
    countCherryHierarchies m k = 0 := by
  rw [countCherryHierarchies, Nat.card_eq_zero]
  left
  rw [isEmpty_subtype]
  intro H ⟨hH, hkH⟩
  have hle := two_mul_hierarchyCherryCount_le (by simp; omega) hH
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma countCherryHierarchies_three_two : countCherryHierarchies 3 2 = 3 := by
  have h3 := nat_card_classesWith_eq_countCherryHierarchies 4 2 (by norm_num)
  have hall : (classesWith 4 (· = 2) : Set (TreeClass 4)) = Set.univ := by
    ext q
    simp only [Set.mem_univ, iff_true]
    induction q using Quot.ind with
    | mk T =>
      have hch := cherryCount_eq_hierarchyCount T 0 (by simp)
      have hH := isBinaryHierarchy_clusterSet T 0
      have hge := two_le_hierarchyCherryCount (by simp) hH
      have hle := two_mul_hierarchyCherryCount_le (by simp) hH
      simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] at hle
      exact ⟨T, rfl, by omega⟩
  rw [← h3, hall, Nat.card_coe_set_eq, Set.ncard_univ,
    nat_card_unrootedBinaryTree 4 (by norm_num)]
  decide

private lemma countCherryHierarchies_closedForm (m : ℕ) (hm : 3 ≤ m) :
    ∀ k : ℕ, 2 ≤ k → 2 * k ≤ m + 1 →
      (countCherryHierarchies m k : ℝ) * (k.factorial : ℝ) * ((k - 2).factorial : ℝ) *
          ((m + 1 - 2 * k).factorial : ℝ) * (4 : ℝ) ^ (k - 1) =
        ((m + 1).factorial : ℝ) * ((m - 3).factorial : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk1 hk2
    have hk_eq : k = 2 := by omega
    subst hk_eq
    rw [countCherryHierarchies_three_two]
    norm_num [Nat.factorial]
  | succ m hm ih =>
    intro k hk1 hk2
    have hrec := countCherryHierarchies_succ m k hm (by omega : 1 < k)
    have hrecR : (countCherryHierarchies (m + 1) k : ℝ) =
        ((m : ℝ) + 2 * k - 2) * countCherryHierarchies m k +
          ((m : ℝ) + 3 - 2 * k) * countCherryHierarchies m (k - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) hrec
      push_cast at this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    rw [hrecR]
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      rw [countCherryHierarchies_eq_zero_of_lt_two hm (by omega : 1 < 2)]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hIH := ih 2 le_rfl (by omega)
      have hm1 : (m + 1 + 1 - 2 * 2) = (m - 3) + 1 := by omega
      have hm2 : (m + 1 - 2 * 2) = m - 3 := by omega
      have hm3 : (m + 1 - 3) = (m - 3) + 1 := by omega
      rw [hm1, hm3]
      rw [hm2] at hIH
      rw [Nat.factorial_succ (m - 3), Nat.factorial_succ (m + 1)]
      norm_num at hIH ⊢
      push_cast [Nat.cast_sub (by omega : 3 ≤ m)] at hIH ⊢
      calc (((m : ℝ) + 4 - 2) * countCherryHierarchies m 2) * 2 *
            (((m : ℝ) - 3 + 1) * (m - 3).factorial) * 4
          = ((m : ℝ) + 2) * ((m : ℝ) - 3 + 1) *
              ((countCherryHierarchies m 2 : ℝ) * 2 * 1 * (m - 3).factorial * 4) := by ring
        _ = ((m : ℝ) + 2) * ((m : ℝ) - 3 + 1) *
              ((m + 1).factorial * (m - 3).factorial) := by
            rw [← hIH]; ring
        _ = ((m : ℝ) + 1 + 1) * (m + 1).factorial *
              (((m : ℝ) - 3 + 1) * (m - 3).factorial) := by ring
    · have hk3 : 3 ≤ k := by omega
      have hIH_prev := ih (k - 1) (by omega) (by omega)
      have hk_sub1 : k - 1 - 2 = k - 3 := by omega
      have hk_sub2 : k - 1 - 1 = k - 2 := by omega
      have hm_sub1 : m + 1 - 2 * (k - 1) = (m + 2 - 2 * k) + 1 := by omega
      rw [hk_sub1, hk_sub2, hm_sub1, Nat.factorial_succ (m + 2 - 2 * k)] at hIH_prev
      by_cases hk_top : 2 * k = m + 2
      · rw [countCherryHierarchies_eq_zero_of_gt hm (by omega : m + 1 < 2 * k)]
        simp only [Nat.cast_zero, mul_zero, zero_add]
        have h0 : m + 1 + 1 - 2 * k = 0 := by omega
        have hm2_0 : m + 2 - 2 * k = 0 := by omega
        rw [h0, Nat.factorial_zero]
        rw [hm2_0] at hIH_prev
        have hk_fac : k.factorial = k * (k - 1).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]
        have hk2_fac : (k - 2).factorial = (k - 2) * (k - 3).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : k - 2 ≠ 0), show k - 2 - 1 = k - 3 by omega]
        have hm1_fac : (m + 1 + 1).factorial = (m + 2) * (m + 1).factorial :=
          Nat.factorial_succ (m + 1)
        have hm3_fac : (m + 1 - 3).factorial = (m - 2) * (m - 3).factorial := by
          have hsub1 : m + 1 - 3 = (m - 3) + 1 := by omega
          have hsub2 : m - 2 = (m - 3) + 1 := by omega
          rw [hsub1, Nat.factorial_succ (m - 3), hsub2]
        have hpow : (4 : ℝ) ^ (k - 1) = 4 * (4 : ℝ) ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        rw [hk_fac, hk2_fac, hm1_fac, hm3_fac, hpow]
        push_cast [Nat.cast_sub (by omega : 2 ≤ k)]
        have h4k : ((m : ℝ) + 3 - 2 * k) = 1 := by
          have : (m : ℝ) + 2 = 2 * k := by exact_mod_cast hk_top.symm
          linarith
        rw [h4k, one_mul]
        have h2k_eq : (m : ℝ) + 2 = 2 * k := by exact_mod_cast hk_top.symm
        have hm2_eq : (m : ℝ) - 2 = 2 * k - 4 := by linarith
        have hIH_prev' : (countCherryHierarchies m (k - 1) : ℝ) * (k - 1).factorial *
            (k - 3).factorial * (4 : ℝ) ^ (k - 2) = (m + 1).factorial * (m - 3).factorial := by
          simpa using hIH_prev
        calc (countCherryHierarchies m (k - 1) : ℝ) * (k * (k - 1).factorial) *
              ((k - 2) * (k - 3).factorial) * 1 * (4 * 4 ^ (k - 2))
            = (4 * k * (k - 2)) * ((countCherryHierarchies m (k - 1) : ℝ) * (k - 1).factorial *
                (k - 3).factorial * 4 ^ (k - 2)) := by ring
          _ = (4 * k * (k - 2)) * ((m + 1).factorial * (m - 3).factorial) := by rw [hIH_prev']
          _ = (2 * k) * (2 * k - 4) * ((m + 1).factorial * (m - 3).factorial) := by ring
          _ = ((m : ℝ) + 2) * ((m : ℝ) - 2) * ((m + 1).factorial * (m - 3).factorial) := by
              rw [h2k_eq, hm2_eq]
          _ = (m + 2) * (m + 1).factorial * ((m - 2) * (m - 3).factorial) := by ring
          _ = (m + 2) * (m + 1).factorial * (((m - 2 : ℕ) : ℝ) * (m - 3).factorial) := by
              push_cast [Nat.cast_sub (by omega : 2 ≤ m)]; rfl
      · have hk_le : 2 * k ≤ m + 1 := by omega
        have hIH_curr := ih k hk1 hk_le
        have hm1_fac : (m + 1 + 1).factorial = (m + 2) * (m + 1).factorial :=
          Nat.factorial_succ (m + 1)
        have hm3_fac : (m - 2).factorial = ((m - 3 : ℕ) + 1) * (m - 3).factorial := by
          rw [show m - 2 = (m - 3) + 1 by omega, Nat.factorial_succ]
        have hm2_curr : m + 1 + 1 - 2 * k = (m + 1 - 2 * k) + 1 := by omega
        rw [hm2_curr, Nat.factorial_succ (m + 1 - 2 * k)]
        have hk_fac : k.factorial = k * (k - 1).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]
        have hk2_fac : (k - 2).factorial = (k - 2) * (k - 3).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : k - 2 ≠ 0), show k - 2 - 1 = k - 3 by omega]
        have hpow : (4 : ℝ) ^ (k - 1) = 4 * (4 : ℝ) ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        have h1 : (((m : ℝ) + 2 * k - 2) * countCherryHierarchies m k) * k.factorial *
            (k - 2).factorial * (((m + 1 - 2 * k : ℕ) + 1) * (m + 1 - 2 * k).factorial) *
            4 ^ (k - 1) =
            ((m : ℝ) + 2 * k - 2) * ((m + 1 - 2 * k : ℕ) + 1) *
              ((m + 1).factorial * (m - 3).factorial) := by
          calc _ = ((m : ℝ) + 2 * k - 2) * ((m + 1 - 2 * k : ℕ) + 1) *
              ((countCherryHierarchies m k : ℝ) * k.factorial * (k - 2).factorial *
                (m + 1 - 2 * k).factorial * 4 ^ (k - 1)) := by ring
            _ = _ := by rw [hIH_curr]
        have h2 : (((m : ℝ) + 3 - 2 * k) * countCherryHierarchies m (k - 1)) * k.factorial *
            (k - 2).factorial * (((m + 1 - 2 * k : ℕ) + 1) * (m + 1 - 2 * k).factorial) *
            4 ^ (k - 1) =
            4 * k * (k - 2) * ((m + 1).factorial * (m - 3).factorial) := by
          have hm_id : (m + 2 - 2 * k : ℕ) = (m + 1 - 2 * k : ℕ) + 1 := by omega
          rw [hk_fac, hk2_fac, hpow]
          push_cast [Nat.cast_sub (by omega : 2 ≤ k)]
          have hIH_prev' : (countCherryHierarchies m (k - 1) : ℝ) * (k - 1).factorial *
              (k - 3).factorial * (((m + 2 - 2 * k : ℕ) + 1) * (m + 2 - 2 * k).factorial) *
              4 ^ (k - 2) = (m + 1).factorial * (m - 3).factorial := by
            simpa using hIH_prev
          have h_rem : ((m : ℝ) + 3 - 2 * k) = ((m + 2 - 2 * k : ℕ) + 1 : ℝ) := by
            push_cast [Nat.cast_sub (by omega : 2 * k ≤ m + 2)]; ring
          have hm_idR : ((m + 2 - 2 * k : ℕ) : ℝ) = ((m + 1 - 2 * k : ℕ) : ℝ) + 1 := by
            exact_mod_cast hm_id
          have hm_facR : ((m + 2 - 2 * k : ℕ).factorial : ℝ) =
              (((m + 1 - 2 * k : ℕ) : ℝ) + 1) * ((m + 1 - 2 * k : ℕ).factorial : ℝ) := by
            rw [hm_id, Nat.factorial_succ]; push_cast; rfl
          rw [hm_idR, hm_facR] at hIH_prev'
          rw [h_rem, hm_idR]
          calc _ = (4 * k * (k - 2)) * ((countCherryHierarchies m (k - 1) : ℝ) *
                (k - 1).factorial * (k - 3).factorial *
                ((((m + 1 - 2 * k : ℕ) : ℝ) + 1 + 1) *
                  ((((m + 1 - 2 * k : ℕ) : ℝ) + 1) * (m + 1 - 2 * k).factorial)) *
                4 ^ (k - 2)) := by ring
            _ = _ := by rw [hIH_prev']
        rw [add_mul, add_mul, add_mul, add_mul]
        push_cast
        rw [h1, h2, hm1_fac, hm3_fac]
        push_cast [Nat.cast_sub (by omega : 2 * k ≤ m + 1), Nat.cast_sub (by omega : 3 ≤ m)]
        ring

/-! ### Section 3: Main theorems -/

/-- **The PDA cherry recursion** (Choi, Thompson and Wu, Theorem 3, Eq. (23)).
For `n ≥ 4` and `1 < k < n` the uniform cherry probabilities satisfy
`P(B_{n+1} = k) = (n + 2k - 3)/(2n - 3) P(Bₙ = k) + (n - 2k + 2)/(2n - 3) P(Bₙ = k - 1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 3, Eq. (23). -/
public theorem uniformProb_cherryCount_succ (n k : ℕ) (hn : 4 ≤ n) (hk : 1 < k)
    (hkn : k < n) :
    uniformProb (n + 1) (· = k) =
      ((n : ℝ) + 2 * k - 3) / (2 * n - 3) * uniformProb n (· = k) +
        ((n : ℝ) - 2 * k + 2) / (2 * n - 3) * uniformProb n (· = k - 1) := by
  rw [uniformProb, uniformProb, uniformProb,
    nat_card_classesWith_eq_countCherryHierarchies (n + 1) k (by omega),
    nat_card_classesWith_eq_countCherryHierarchies n k hn,
    nat_card_classesWith_eq_countCherryHierarchies n (k - 1) hn,
    nat_card_unrootedBinaryTree (n + 1) (by omega),
    nat_card_unrootedBinaryTree n (by omega)]
  have hrec := countCherryHierarchies_succ (n - 1) k (by omega) hk
  have hn1 : n + 1 - 1 = n := by omega
  have hnm : n - 1 + 1 = n := by omega
  rw [hnm] at hrec
  have hdf : Nat.doubleFactorial (2 * (n + 1) - 5) =
      (2 * n - 3) * Nat.doubleFactorial (2 * n - 5) := by
    have h1 : 2 * (n + 1) - 5 = (2 * n - 5) + 2 := by omega
    rw [h1, Nat.doubleFactorial_add_two]
    have h2 : (2 * n - 5) + 2 = 2 * n - 3 := by omega
    rw [h2]
  rw [hdf]
  have hrecR : (countCherryHierarchies n k : ℝ) =
      ((n : ℝ) + 2 * k - 3) * countCherryHierarchies (n - 1) k +
        ((n : ℝ) - 2 * k + 2) * countCherryHierarchies (n - 1) (k - 1) := by
    by_cases hle : 2 * k ≤ n + 1
    · have := congrArg (Nat.cast (R := ℝ)) hrec
      push_cast [Nat.cast_sub (by omega : 2 ≤ n - 1 + 2 * k),
        Nat.cast_sub (by omega : 2 * k ≤ n - 1 + 3),
        Nat.cast_sub (by omega : 1 ≤ n)] at this
      linarith
    · have h0a : countCherryHierarchies n k = 0 := countCherryHierarchies_eq_zero_of_gt (by omega)
        (by omega : n + 1 < 2 * k)
      have h0b : countCherryHierarchies (n - 1) k = 0 :=
        countCherryHierarchies_eq_zero_of_gt (by omega) (by omega : n - 1 + 1 < 2 * k)
      rw [h0a, h0b]
      by_cases h_eq : 2 * k = n + 2
      · have : ((n : ℝ) - 2 * k + 2) = 0 := by
          have : (2 * k : ℝ) = n + 2 := by exact_mod_cast h_eq
          linarith
        rw [this]; simp
      · have h0c : countCherryHierarchies (n - 1) (k - 1) = 0 :=
          countCherryHierarchies_eq_zero_of_gt (by omega) (by omega : n - 1 + 1 < 2 * (k - 1))
        rw [h0c]; simp
  have hpos1 : (0 : ℝ) < (Nat.doubleFactorial (2 * n - 5) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hpos2 : (0 : ℝ) < (2 * (n : ℝ) - 3) := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2n3 : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hn1, Nat.cast_mul, h2n3, hrecR, add_div, mul_div_mul_comm, mul_div_mul_comm]

/-- **Strict log-concavity of the PDA cherry law** (Choi, Thompson and Wu,
Theorem 7, Eq. (54)). For `n ≥ 4` and `2 ≤ k ≤ n / 2` the uniform cherry
probability mass function satisfies `P(Bₙ = k)² > P(Bₙ = k-1) P(Bₙ = k+1)`.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 7, Eq. (54). -/
public theorem uniformProb_cherryCount_strictLogConcave (n k : ℕ) (hn : 4 ≤ n)
    (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    uniformProb n (· = k - 1) * uniformProb n (· = k + 1) <
      uniformProb n (· = k) ^ 2 := by
  rw [uniformProb, uniformProb, uniformProb,
    nat_card_classesWith_eq_countCherryHierarchies n (k - 1) hn,
    nat_card_classesWith_eq_countCherryHierarchies n (k + 1) hn,
    nat_card_classesWith_eq_countCherryHierarchies n k hn,
    nat_card_unrootedBinaryTree n (by omega)]
  have hden_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * n - 5) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  rw [div_mul_div_comm, ← sq, div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos hden_pos)]
  have hcf_k := countCherryHierarchies_closedForm (n - 1) (by omega) k hk (by omega)
  have hk_pos : 0 < (countCherryHierarchies (n - 1) k : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (countCherryHierarchies (n - 1) k : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul, zero_mul, zero_mul, zero_mul] at hcf_k
    have hr : (0 : ℝ) < ((n - 1 + 1).factorial : ℝ) * ((n - 1 - 3).factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact hr.ne hcf_k
  by_cases hk2 : k = 2
  · subst hk2
    rw [countCherryHierarchies_eq_zero_of_lt_two (by omega : 3 ≤ n - 1) (by omega : 1 < 2)]
    simp only [Nat.cast_zero, zero_mul]
    exact sq_pos_of_pos hk_pos
  · by_cases htop : n < 2 * (k + 1)
    · rw [countCherryHierarchies_eq_zero_of_gt (by omega : 3 ≤ n - 1)
        (by omega : n - 1 + 1 < 2 * (k + 1))]
      simp only [Nat.cast_zero, mul_zero]
      exact sq_pos_of_pos hk_pos
    · have hcf_prev := countCherryHierarchies_closedForm (n - 1) (by omega) (k - 1)
        (by omega) (by omega)
      have hcf_next := countCherryHierarchies_closedForm (n - 1) (by omega) (k + 1)
        (by omega) (by omega)
      have hm1 : n - 1 + 1 = n := by omega
      rw [hm1] at hcf_k hcf_prev hcf_next
      -- Compare ratios: `N(k)/N(k-1) > N(k+1)/N(k)`
      have hfac_pos : ∀ t : ℕ, (0 : ℝ) < (t.factorial : ℝ) :=
        fun t => Nat.cast_pos.mpr (Nat.factorial_pos t)
      have hratio1 : (countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2)) =
          (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
            ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) := by
        have h1 : (k.factorial : ℝ) = k * (k - 1).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]; push_cast; rfl
        have h2 : ((k - 2).factorial : ℝ) = ((k : ℝ) - 2) * (k - 3).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : k - 2 ≠ 0), show k - 2 - 1 = k - 3 by omega]
          push_cast [Nat.cast_sub (by omega : 2 ≤ k)]
          ring
        have h3 : ((n - 2 * (k - 1)).factorial : ℝ) =
            ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (n - 2 * k).factorial := by
          have ha : n - 2 * (k - 1) = (n - 2 * k + 1) + 1 := by omega
          have hb : n - 2 * k + 1 = (n - 2 * k) + 1 := by omega
          rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]
          push_cast [Nat.cast_sub (by omega : 2 * k ≤ n)]
          ring
        have h4 : (4 : ℝ) ^ (k - 1) = 4 * 4 ^ (k - 2) := by
          rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
        rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega, h3] at hcf_prev
        rw [h1, h2, h4] at hcf_k
        have hden : (0 : ℝ) < (k - 1).factorial * (k - 3).factorial * (n - 2 * k).factorial *
            4 ^ (k - 2) :=
          mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (Nat.cast_pos.mpr (Nat.factorial_pos _)))
            (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos (by norm_num) _)
        have hMul : (countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2)) *
            ((k - 1).factorial * (k - 3).factorial * (n - 2 * k).factorial * 4 ^ (k - 2)) =
            (countCherryHierarchies (n - 1) (k - 1) : ℝ) * ((n : ℝ) - 2 * k + 2) *
              ((n : ℝ) - 2 * k + 1) *
            ((k - 1).factorial * (k - 3).factorial * (n - 2 * k).factorial * 4 ^ (k - 2)) := by
          calc _ = (countCherryHierarchies (n - 1) k : ℝ) * (k * (k - 1).factorial) *
                (((k : ℝ) - 2) * (k - 3).factorial) * (n - 2 * k).factorial *
                (4 * 4 ^ (k - 2)) := by ring
            _ = (countCherryHierarchies (n - 1) (k - 1) : ℝ) * (k - 1).factorial *
                (k - 3).factorial * (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) *
                (n - 2 * k).factorial) * 4 ^ (k - 2) := hcf_k.trans hcf_prev.symm
            _ = _ := by ring
        exact mul_right_cancel₀ hden.ne' hMul
      have hratio2 : (countCherryHierarchies (n - 1) (k + 1) : ℝ) * (4 * (k + 1) * (k - 1)) =
          (countCherryHierarchies (n - 1) k : ℝ) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) := by
        have h1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
          rw [Nat.factorial_succ]; push_cast; rfl
        have h2 : ((k + 1 - 2).factorial : ℝ) = (k - 1) * (k - 2).factorial := by
          have : k + 1 - 2 = (k - 2) + 1 := by omega
          rw [this, Nat.factorial_succ]; push_cast [Nat.cast_sub (by omega : 2 ≤ k)]; ring
        have h3 : ((n - 2 * k).factorial : ℝ) =
            ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) * (n - 2 * (k + 1)).factorial := by
          have ha : n - 2 * k = (n - 2 * k - 1) + 1 := by omega
          have hb : n - 2 * k - 1 = (n - 2 * (k + 1)) + 1 := by omega
          rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]
          push_cast [Nat.cast_sub (by omega : 2 * (k + 1) ≤ n),
            Nat.cast_sub (by omega : 2 * k ≤ n)]
          ring
        have h4 : (4 : ℝ) ^ k = 4 * 4 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ']
        rw [show k + 1 - 1 = k by omega, h1, h2, h4] at hcf_next
        rw [h3] at hcf_k
        have hden : (0 : ℝ) < k.factorial * (k - 2).factorial * (n - 2 * (k + 1)).factorial *
            4 ^ (k - 1) :=
          mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (Nat.cast_pos.mpr (Nat.factorial_pos _)))
            (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos (by norm_num) _)
        have hMul : (countCherryHierarchies (n - 1) (k + 1) : ℝ) * (4 * (k + 1) * (k - 1)) *
            (k.factorial * (k - 2).factorial * (n - 2 * (k + 1)).factorial * 4 ^ (k - 1)) =
            (countCherryHierarchies (n - 1) k : ℝ) * ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) *
            (k.factorial * (k - 2).factorial * (n - 2 * (k + 1)).factorial * 4 ^ (k - 1)) := by
          calc _ = (countCherryHierarchies (n - 1) (k + 1) : ℝ) * ((k + 1) * k.factorial) *
                ((k - 1) * (k - 2).factorial) * (n - 2 * (k + 1)).factorial *
                (4 * 4 ^ (k - 1)) := by ring
            _ = (countCherryHierarchies (n - 1) k : ℝ) * k.factorial * (k - 2).factorial *
                (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) * (n - 2 * (k + 1)).factorial) *
                4 ^ (k - 1) := hcf_next.trans hcf_k.symm
            _ = _ := by ring
        exact mul_right_cancel₀ hden.ne' hMul
      -- Now multiply `hratio1` and `hratio2`!
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      have hnkR : (2 : ℝ) ≤ n - 2 * k := by
        have : 2 * k + 2 ≤ n := by omega
        have : (2 * k + 2 : ℝ) ≤ n := by exact_mod_cast this
        linarith
      have hmul : (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
            (countCherryHierarchies (n - 1) (k + 1) : ℝ) *
            (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (4 * (k + 1) * (k - 1))) =
          (countCherryHierarchies (n - 1) k : ℝ) ^ 2 *
            ((4 * k * (k - 2)) * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1))) := by
        calc (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
              (countCherryHierarchies (n - 1) (k + 1) : ℝ) *
              (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (4 * (k + 1) * (k - 1)))
            = ((countCherryHierarchies (n - 1) (k - 1) : ℝ) * ((n : ℝ) - 2 * k + 2) *
                ((n : ℝ) - 2 * k + 1)) *
              ((countCherryHierarchies (n - 1) (k + 1) : ℝ) * (4 * (k + 1) * (k - 1))) := by ring
          _ = ((countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2))) *
              ((countCherryHierarchies (n - 1) k : ℝ) * ((n : ℝ) - 2 * k) *
                ((n : ℝ) - 2 * k - 1)) := by rw [← hratio1, hratio2]
          _ = (countCherryHierarchies (n - 1) k : ℝ) ^ 2 *
              ((4 * k * (k - 2)) * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1))) := by ring
      have hpos_coeff : (0 : ℝ) <
          ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (4 * (k + 1) * (k - 1)) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
      have hdiff_coeff : (4 * k * (k - 2)) * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1)) <
          ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (4 * (k + 1) * (k - 1)) := by
        have hk_lt : 4 * (k : ℝ) * (k - 2) < 4 * (k + 1) * (k - 1) := by
          have hsub : 4 * ((k : ℝ) + 1) * (k - 1) - 4 * k * (k - 2) = 8 * k - 4 := by ring
          linarith
        have hd_lt : ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) <
            ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) := by
          have hsub : ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) -
              ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) = 4 * ((n : ℝ) - 2 * k) + 2 := by ring
          linarith
        have h1 : (4 * (k : ℝ) * (k - 2)) * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1)) <
            (4 * (k + 1) * (k - 1)) * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1)) :=
          mul_lt_mul_of_pos_right hk_lt (mul_pos (by linarith) (by linarith))
        have h2 : (4 * (k + 1) * (k - 1)) * (((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1)) <
            (4 * (k + 1) * (k - 1)) * (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1)) :=
          mul_lt_mul_of_pos_left hd_lt (mul_pos (by linarith) (by linarith))
        linarith
      have hsq_pos : (0 : ℝ) < (countCherryHierarchies (n - 1) k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      have hlt_prod : (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
            (countCherryHierarchies (n - 1) (k + 1) : ℝ) *
            (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (4 * (k + 1) * (k - 1))) <
          (countCherryHierarchies (n - 1) k : ℝ) ^ 2 *
            (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (4 * (k + 1) * (k - 1))) := by
        rw [hmul]
        exact mul_lt_mul_of_pos_left hdiff_coeff hsq_pos
      exact lt_of_mul_lt_mul_right hlt_prod hpos_coeff.le

/-- **The mode of the PDA cherry law** (Choi, Thompson and Wu, Theorem 7).
For `n > 8` the uniform cherry probabilities increase up to `⌈n/4⌉` and
decrease after it, so `⌈n/4⌉` is the unique mode.

Source: K. P. Choi, A. Thompson and T. Wu, "On cherry and pitchfork
distributions of random rooted and unrooted phylogenetic trees", Theor. Popul.
Biol. 132 (2020), 1-15; arXiv:2002.12643v1, Theorem 7. -/
public theorem uniformProb_cherryCount_mode (n : ℕ) (hn : 8 < n) :
    (∀ k, 2 ≤ k → k ≤ (n + 3) / 4 →
        uniformProb n (· = k - 1) < uniformProb n (· = k)) ∧
      ∀ k, (n + 3) / 4 ≤ k → 2 * k ≤ n →
        uniformProb n (· = k + 1) < uniformProb n (· = k) := by
  have hden_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * n - 5) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hratio : ∀ k : ℕ, 3 ≤ k → 2 * k ≤ n →
      (countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2)) =
        (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
          ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) := by
    intro k hk3 hkn
    have hcf_k := countCherryHierarchies_closedForm (n - 1) (by omega) k (by omega) (by omega)
    have hcf_prev := countCherryHierarchies_closedForm (n - 1) (by omega) (k - 1)
      (by omega) (by omega)
    have hm1 : n - 1 + 1 = n := by omega
    rw [hm1] at hcf_k hcf_prev
    have h1 : (k.factorial : ℝ) = k * (k - 1).factorial := by
      rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]; push_cast; rfl
    have h2 : ((k - 2).factorial : ℝ) = ((k : ℝ) - 2) * (k - 3).factorial := by
      rw [← Nat.mul_factorial_pred (by omega : k - 2 ≠ 0), show k - 2 - 1 = k - 3 by omega]
      push_cast [Nat.cast_sub (by omega : 2 ≤ k)]
      ring
    have h3 : ((n - 2 * (k - 1)).factorial : ℝ) =
        ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) * (n - 2 * k).factorial := by
      have ha : n - 2 * (k - 1) = (n - 2 * k + 1) + 1 := by omega
      have hb : n - 2 * k + 1 = (n - 2 * k) + 1 := by omega
      rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]
      push_cast [Nat.cast_sub (by omega : 2 * k ≤ n)]
      ring
    have h4 : (4 : ℝ) ^ (k - 1) = 4 * 4 ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    rw [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega, h3] at hcf_prev
    rw [h1, h2, h4] at hcf_k
    have hden : (0 : ℝ) < (k - 1).factorial * (k - 3).factorial * (n - 2 * k).factorial *
        4 ^ (k - 2) :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (Nat.factorial_pos _)))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos (by norm_num) _)
    have hMul : (countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2)) *
        ((k - 1).factorial * (k - 3).factorial * (n - 2 * k).factorial * 4 ^ (k - 2)) =
        (countCherryHierarchies (n - 1) (k - 1) : ℝ) * ((n : ℝ) - 2 * k + 2) *
          ((n : ℝ) - 2 * k + 1) *
        ((k - 1).factorial * (k - 3).factorial * (n - 2 * k).factorial * 4 ^ (k - 2)) := by
      calc _ = (countCherryHierarchies (n - 1) k : ℝ) * (k * (k - 1).factorial) *
            (((k : ℝ) - 2) * (k - 3).factorial) * (n - 2 * k).factorial *
            (4 * 4 ^ (k - 2)) := by ring
        _ = (countCherryHierarchies (n - 1) (k - 1) : ℝ) * (k - 1).factorial *
            (k - 3).factorial * (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) *
            (n - 2 * k).factorial) * 4 ^ (k - 2) := hcf_k.trans hcf_prev.symm
        _ = _ := by ring
    exact mul_right_cancel₀ hden.ne' hMul
  have hpos_count : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ n →
      (0 : ℝ) < (countCherryHierarchies (n - 1) k : ℝ) := by
    intro k hk hkn
    have hcf := countCherryHierarchies_closedForm (n - 1) (by omega) k hk (by omega)
    by_contra hle
    push Not at hle
    have h0 : (countCherryHierarchies (n - 1) k : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul, zero_mul, zero_mul, zero_mul] at hcf
    have hr : (0 : ℝ) < ((n - 1 + 1).factorial : ℝ) * ((n - 1 - 3).factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact hr.ne hcf
  constructor
  · intro k hk2 hk_le
    rw [uniformProb, uniformProb,
      nat_card_classesWith_eq_countCherryHierarchies n (k - 1) (by omega),
      nat_card_classesWith_eq_countCherryHierarchies n k (by omega),
      nat_card_unrootedBinaryTree n (by omega),
      div_lt_div_iff_of_pos_right hden_pos]
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      rw [countCherryHierarchies_eq_zero_of_lt_two (by omega : 3 ≤ n - 1) (by omega : 1 < 2)]
      simpa using hpos_count 2 le_rfl (by omega)
    · have hk3 : 3 ≤ k := by omega
      have hkn : 2 * k ≤ n := by omega
      have hr := hratio k hk3 hkn
      have hprev_pos := hpos_count (k - 1) (by omega) (by omega)
      have hnR : (9 : ℝ) ≤ n := by exact_mod_cast hn
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have h4k : (4 : ℝ) * k ≤ (n : ℝ) + 3 := by
        have : 4 * k ≤ n + 3 := by omega
        exact_mod_cast this
      have hlt : (4 * (k : ℝ) * (k - 2)) < ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) := by
        have hm : 0 ≤ ((n : ℝ) - 4 * k + 3) * ((n : ℝ) - 4 * k + 3 + 4 * k - 3) :=
          mul_nonneg (by linarith) (by linarith)
        have hsub : ((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1) - 4 * k * (k - 2) =
            ((n : ℝ) - 4 * k + 3) * ((n : ℝ) - 4 * k + 3 + 4 * k - 3) + 2 * k + 2 := by ring
        linarith
      have h1 : (countCherryHierarchies (n - 1) (k - 1) : ℝ) * (4 * k * (k - 2)) <
          (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
            (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1)) :=
        mul_lt_mul_of_pos_left hlt hprev_pos
      have h2 : (countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2)) =
          (countCherryHierarchies (n - 1) (k - 1) : ℝ) *
            (((n : ℝ) - 2 * k + 2) * ((n : ℝ) - 2 * k + 1)) := by
        calc (countCherryHierarchies (n - 1) k : ℝ) * (4 * k * (k - 2))
            = (countCherryHierarchies (n - 1) (k - 1) : ℝ) * ((n : ℝ) - 2 * k + 2) *
                ((n : ℝ) - 2 * k + 1) := hr
          _ = _ := by ring
      rw [← h2] at h1
      exact lt_of_mul_lt_mul_right h1 (mul_pos (by linarith) (by linarith)).le
  · intro k hk_ge hkn
    rw [uniformProb, uniformProb,
      nat_card_classesWith_eq_countCherryHierarchies n (k + 1) (by omega),
      nat_card_classesWith_eq_countCherryHierarchies n k (by omega),
      nat_card_unrootedBinaryTree n (by omega),
      div_lt_div_iff_of_pos_right hden_pos]
    by_cases htop : n < 2 * (k + 1)
    · rw [countCherryHierarchies_eq_zero_of_gt (by omega : 3 ≤ n - 1) (by omega)]
      simpa using hpos_count k (by omega) hkn
    · have hkn1 : 2 * (k + 1) ≤ n := by omega
      have hr := hratio (k + 1) (by omega) hkn1
      have hcurr_pos := hpos_count k (by omega) hkn
      have hnR : (9 : ℝ) ≤ n := by exact_mod_cast hn
      have hkR : (3 : ℝ) ≤ k := by
        have : 3 ≤ k := by omega
        exact_mod_cast this
      have h4k : (n : ℝ) ≤ 4 * (k : ℝ) := by
        have : n ≤ 4 * k := by omega
        exact_mod_cast this
      have hlt : ((n : ℝ) - 2 * (k + 1 : ℕ) + 2) * ((n : ℝ) - 2 * (k + 1 : ℕ) + 1) <
          4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 2) := by
        push_cast
        have hnk1 : (0 : ℝ) ≤ (n : ℝ) - 2 * k - 1 := by
          have : 2 * k + 2 ≤ n := by omega
          have : (2 * k + 2 : ℝ) ≤ n := by exact_mod_cast this
          linarith
        have hle1 : ((n : ℝ) - 2 * k) * ((n : ℝ) - 2 * k - 1) ≤
            (2 * (k : ℝ)) * (2 * k - 1) :=
          mul_le_mul (by linarith) (by linarith) hnk1 (by linarith)
        have hsub : 4 * ((k : ℝ) + 1) * (k + 1 - 2) - (2 * k) * (2 * k - 1) =
            2 * k - 4 := by ring
        linarith
      have h1 : (countCherryHierarchies (n - 1) k : ℝ) *
            (((n : ℝ) - 2 * (k + 1 : ℕ) + 2) * ((n : ℝ) - 2 * (k + 1 : ℕ) + 1)) <
          (countCherryHierarchies (n - 1) k : ℝ) *
            (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 2)) :=
        mul_lt_mul_of_pos_left hlt hcurr_pos
      have h2 : (countCherryHierarchies (n - 1) (k + 1) : ℝ) *
            (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 2)) =
          (countCherryHierarchies (n - 1) k : ℝ) *
            (((n : ℝ) - 2 * (k + 1 : ℕ) + 2) * ((n : ℝ) - 2 * (k + 1 : ℕ) + 1)) := by
        push_cast at hr ⊢
        calc (countCherryHierarchies (n - 1) (k + 1) : ℝ) * (4 * ((k : ℝ) + 1) * (k + 1 - 2))
            = (countCherryHierarchies (n - 1) k : ℝ) * ((n : ℝ) - 2 * (k + 1) + 2) *
                ((n : ℝ) - 2 * (k + 1) + 1) := hr
          _ = _ := by ring
      rw [← h2] at h1
      have hpos : (0 : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 2) := by
        push_cast; exact (mul_pos (by linarith) (by linarith)).le
      exact lt_of_mul_lt_mul_right h1 hpos

end WantedExt.Biology.Phylogenetics.UnrootedCherryDistributionWanted
