/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem

For every connected graph the Szeged index is at least the Wiener index, with equality exactly
when every block of the graph is a complete graph; in particular the two indices coincide on
trees.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)

/-- **Nonseparable vertex set.** A set $B$ of vertices of a simple graph $G$ is nonseparable if
the subgraph of $G$ induced by $B$ is connected, which in particular makes $B$ nonempty, and has
no cut vertex of its own: whenever $B$ has a vertex other than $x \in B$, the subgraph induced by
$B \setminus \{x\}$ is connected.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64) (not read;
unverified), for blocks as the maximal connected subgraphs that have no cut vertex of their own.
The condition here, the one before maximality, for induced subgraphs, is derived here. -/
def IsNonseparableVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  (G.induce B).Connected ∧ ∀ x ∈ B, (∃ y ∈ B, y ≠ x) → (G.induce (B \ {x})).Connected

/-- **Block.** A block of a simple graph $G$ is a maximal connected subgraph that has no cut
vertex of its own. It is recorded here by its vertex set $B$: $B$ is nonseparable and no
strictly larger vertex set is nonseparable.

Source: R. Diestel, *Graph Theory*, 6th ed., Springer, 2025 (Section 3.1, p. 64) (not read;
unverified). -/
def IsBlockVertexSet {V : Type*} (G : SimpleGraph V) (B : Set V) : Prop :=
  IsNonseparableVertexSet G B ∧
    ∀ B' : Set V, IsNonseparableVertexSet G B' → B ⊆ B' → B' = B

section WalkSeparation

open scoped BigOperators

private lemma dist_induce_univ {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).dist
      ⟨u, Finset.mem_coe.2 (Finset.mem_univ u)⟩
      ⟨v, Finset.mem_coe.2 (Finset.mem_univ v)⟩ = G.dist u v := by
  let e : (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≃g G :=
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, Finset.mem_coe.2 (Finset.mem_univ x)⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact (e.dist_eq ⟨u, _⟩ ⟨v, _⟩).symm

private lemma wienerIndex_univ_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    wienerIndex G Finset.univ =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then G.dist u v else 0 := by
  unfold wienerIndex
  simp only [dist_induce_univ]
  rw [Finset.sum_attach (Finset.univ : Finset (Fin n)) (fun u =>
    ∑ v ∈ (Finset.univ : Finset (Fin n)).attach, if u < v.1 then G.dist u v.1 else 0)]
  refine Finset.sum_congr rfl fun u _ =>
    Finset.sum_attach (Finset.univ : Finset (Fin n)) (fun v => if u < v then G.dist u v else 0)

open Classical in
private noncomputable def separatingPairs {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧
      ((G.dist p.1 u < G.dist p.1 v ∧ G.dist p.2 v < G.dist p.2 u) ∨
       (G.dist p.2 u < G.dist p.2 v ∧ G.dist p.1 v < G.dist p.1 u))

private lemma szegedCloserVertexCount_mul_eq_card_separatingPairs {n : ℕ}
    (G : SimpleGraph (Fin n)) (u v : Fin n) :
    szegedCloserVertexCount G u v * szegedCloserVertexCount G v u =
      (separatingPairs G u v).card := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun x => G.dist x u < G.dist x v
  let B : Finset (Fin n) := Finset.univ.filter fun y => G.dist y v < G.dist y u
  have hA : szegedCloserVertexCount G u v = A.card := by
    unfold szegedCloserVertexCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : szegedCloserVertexCount G v u = B.card := by
    unfold szegedCloserVertexCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, hB, ← Finset.card_product]
  refine Finset.card_bij (fun p _ => if p.1 < p.2 then p else (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hp
    have hne : x ≠ y := by
      intro h; subst h; exact lt_irrefl _ (lt_trans hp.1 hp.2)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp only [hlt, ite_true, separatingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hp
    · have hnot : ¬ x < y := not_lt.mpr hlt.le
      simp only [hnot, ite_false, separatingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, Or.inr hp⟩
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hp₁ hp₂
    by_cases h1 : x₁ < y₁ <;> by_cases h2 : x₂ < y₂
    · simp only [h1, h2, ite_true] at h
      exact h
    · simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact absurd (lt_trans hp₁.1 hp₂.2) (lt_irrefl _)
    · simp only [h1, h2, ite_false, ite_true, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact absurd (lt_trans hp₁.1 hp₂.2) (lt_irrefl _)
    · simp only [h1, h2, ite_false, Prod.mk.injEq] at h
      ext <;> simp [h]
  · intro ⟨x, y⟩ hp
    simp only [separatingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hxy, h1 | h2⟩
    · refine ⟨(x, y), ?_, by simp [hxy]⟩
      simp [A, B, h1]
    · refine ⟨(y, x), ?_, by simp [not_lt.mpr hxy.le]⟩
      simp [A, B, h2]

open Classical in
private noncomputable def separatingEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x y : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e : Fin n × Fin n =>
    (e.1 < e.2 ∧ G.Adj e.1 e.2) ∧
      ((G.dist x e.1 < G.dist x e.2 ∧ G.dist y e.2 < G.dist y e.1) ∨
       (G.dist y e.1 < G.dist y e.2 ∧ G.dist x e.2 < G.dist x e.1))

private lemma szegedIndexOfGraph_eq_sum_separatingEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    szegedIndexOfGraph G =
      ∑ x : Fin n, ∑ y : Fin n, if x < y then (separatingEdges G x y).card else 0 := by
  classical
  unfold szegedIndexOfGraph
  calc
    (∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ G.Adj u v then
          szegedCloserVertexCount G u v * szegedCloserVertexCount G v u
        else 0)
      = ∑ u : Fin n, ∑ v : Fin n,
          if u < v ∧ G.Adj u v then (separatingPairs G u v).card else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · exact szegedCloserVertexCount_mul_eq_card_separatingPairs G u v
        · rfl
    _ = ∑ e : Fin n × Fin n,
          ∑ p : Fin n × Fin n,
            if e.1 < e.2 ∧ G.Adj e.1 e.2 then
              if p ∈ separatingPairs G e.1 e.2 then 1 else 0
            else 0 := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs
        · rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1
          ext p
          simp
        · simp
    _ = ∑ p : Fin n × Fin n,
          ∑ e : Fin n × Fin n,
            if p.1 < p.2 ∧ e ∈ separatingEdges G p.1 p.2 then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e.1 < e.2 ∧ G.Adj e.1 e.2 <;> by_cases hp : p.1 < p.2
        · simp only [he, hp, ite_true, separatingPairs, separatingEdges, Finset.mem_filter,
            Finset.mem_univ, true_and, and_self]
        · simp [he, hp, separatingPairs, separatingEdges]
        · simp [he, hp, separatingEdges]
        · simp [he, hp, separatingEdges]
    _ = ∑ x : Fin n, ∑ y : Fin n, if x < y then (separatingEdges G x y).card else 0 := by
        rw [Fintype.sum_prod_type' (f := fun x y =>
          ∑ e : Fin n × Fin n, if x < y ∧ e ∈ separatingEdges G x y then 1 else 0)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hxy : x < y
        · simp only [hxy, true_and, ite_true]
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          congr 1
          ext e
          simp
        · simp [hxy]

private lemma exists_split_of_mem_darts {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n}
    (w : G.Walk x y) {d : G.Dart} (hd : d ∈ w.darts) :
    ∃ (p₁ : G.Walk x d.fst) (p₂ : G.Walk d.snd y), p₁.length + 1 + p₂.length = w.length := by
  induction w with
  | nil => simp at hd
  | @cons u v z h w' ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · exact ⟨.nil, w', by simp; omega⟩
    · obtain ⟨p₁, p₂, hlen⟩ := ih hd'
      exact ⟨.cons h p₁, p₂, by simp [← hlen]; omega⟩

private lemma dist_lt_of_mem_darts_shortest {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {x y : Fin n}
    (w : G.Walk x y) (hw : w.length = G.dist x y) {d : G.Dart} (hd : d ∈ w.darts) :
    G.dist x d.fst < G.dist x d.snd ∧ G.dist y d.snd < G.dist y d.fst := by
  obtain ⟨p₁, p₂, hlen⟩ := exists_split_of_mem_darts w hd
  have h1 : G.dist x d.fst ≤ p₁.length := SimpleGraph.dist_le p₁
  have h2 : G.dist d.snd y ≤ p₂.length := SimpleGraph.dist_le p₂
  have h3 : G.dist x d.snd ≤ p₁.length + 1 :=
    (SimpleGraph.dist_le (p₁.concat d.adj)).trans (by simp)
  have h4 : G.dist d.fst y ≤ 1 + p₂.length :=
    (SimpleGraph.dist_le (.cons d.adj p₂)).trans (by simp)
  have htri1 : G.dist x y ≤ G.dist x d.fst + 1 + G.dist d.snd y := by
    have ha := hG.dist_triangle (u := x) (v := d.fst) (w := y)
    have hb := hG.dist_triangle (u := d.fst) (v := d.snd) (w := y)
    have hc : G.dist d.fst d.snd ≤ 1 := by
      have := SimpleGraph.dist_le (.cons d.adj .nil)
      simpa using this
    omega
  have htri2 : G.dist x y ≤ G.dist x d.snd + G.dist d.snd y := hG.dist_triangle
  have htri3 : G.dist x y ≤ G.dist x d.fst + G.dist d.fst y := hG.dist_triangle
  rw [← hw, ← hlen] at htri1 htri2 htri3
  have hd_x_fst : G.dist x d.fst = p₁.length := by omega
  have hd_snd_y : G.dist d.snd y = p₂.length := by omega
  have hd_x_snd : G.dist x d.snd = p₁.length + 1 := by omega
  have hd_fst_y : G.dist d.fst y = 1 + p₂.length := by omega
  rw [G.dist_comm (u := y) (v := d.snd), G.dist_comm (u := y) (v := d.fst)]
  omega

private lemma dist_le_card_separatingEdges_of_connected {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) (x y : Fin n) :
    G.dist x y ≤ (separatingEdges G x y).card := by
  classical
  obtain ⟨w, hw_len⟩ := hG.exists_walk_length_eq_dist x y
  have hw_isPath : w.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist w hw_len
  let f : G.Dart → Fin n × Fin n := fun d =>
    if d.fst < d.snd then (d.fst, d.snd) else (d.snd, d.fst)
  have hlen : w.darts.length = G.dist x y := by
    rw [SimpleGraph.Walk.length_darts, hw_len]
  have hnodup_darts : w.darts.Nodup :=
    SimpleGraph.Walk.darts_nodup_of_support_nodup hw_isPath.support_nodup
  rw [← hlen, ← List.toFinset_card_of_nodup hnodup_darts]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro d hd
    simp only [Finset.mem_coe, List.mem_toFinset] at hd
    obtain ⟨hdx, hdy⟩ := dist_lt_of_mem_darts_shortest hG w hw_len hd
    have hne : d.fst ≠ d.snd := d.adj.ne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp only [f, hlt, ite_true, separatingEdges, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨d.adj, Or.inl ⟨hdx, hdy⟩⟩
    · have hnot : ¬ d.fst < d.snd := not_lt.mpr hlt.le
      simp only [f, hnot, ite_false, separatingEdges, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨hlt, d.adj.symm⟩, Or.inr ⟨hdy, hdx⟩⟩
  · intro d₁ hd₁ d₂ hd₂ hfeq
    simp only [Finset.mem_coe, List.mem_toFinset] at hd₁ hd₂
    have hedge : d₁.edge = d₂.edge := by
      dsimp [f] at hfeq
      simp only [SimpleGraph.Dart.edge]
      by_cases h1 : d₁.fst < d₁.snd <;> by_cases h2 : d₂.fst < d₂.snd
      · simp only [h1, h2, ite_true, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨h_a, h_b⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨h_a, h_b⟩)
      · simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨h_a, h_b⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨h_a, h_b⟩)
      · simp only [h1, h2, ite_false, ite_true, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨h_a, h_b⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨h_b, h_a⟩)
      · simp only [h1, h2, ite_false, Prod.mk.injEq] at hfeq
        rcases hfeq with ⟨h_a, h_b⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨h_b, h_a⟩)
    have hnodup : (w.darts.map SimpleGraph.Dart.edge).Nodup := by
      simpa [SimpleGraph.Walk.edges] using hw_isPath.isTrail.edges_nodup
    exact (List.nodup_map_iff_inj_on hnodup_darts).mp hnodup d₁ hd₁ d₂ hd₂ hedge

private lemma wienerIndex_le_szegedIndexOfGraph_aux {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G := by
  rw [wienerIndex_univ_eq, szegedIndexOfGraph_eq_sum_separatingEdges]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs
  · exact dist_le_card_separatingEdges_of_connected G hG x y
  · exact le_rfl

end WalkSeparation

section BlockGraphEquality

open scoped BigOperators

private lemma isNonseparableVertexSet_pair {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v : Fin n} (huv : G.Adj u v) : IsNonseparableVertexSet G ({u, v} : Set (Fin n)) := by
  refine ⟨?_, ?_⟩
  · refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, by simp⟩⟩ }
    have htoU : ∀ z : ({u, v} : Set (Fin n)), (G.induce ({u, v} : Set (Fin n))).Reachable
        ⟨u, by simp⟩ z := by
      intro ⟨z, hz⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simpa using huv)
    exact (htoU a).symm.trans (htoU b)
  · intro x hx ⟨y, hy, hyx⟩
    have hsub : (({u, v} : Set (Fin n)) \ {x}) = ({y} : Set (Fin n)) := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hyx
      · constructor
        · rintro ⟨rfl | rfl, hzx⟩
          · exact absurd rfl hzx
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hyx⟩
      · constructor
        · rintro ⟨rfl | rfl, hzx⟩
          · rfl
          · exact absurd rfl hzx
        · rintro rfl; exact ⟨Or.inl rfl, hyx⟩
      · exact absurd rfl hyx
    rw [hsub]
    refine { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_, nonempty := ⟨⟨y, Set.mem_singleton y⟩⟩ }
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha hb
    exact SimpleGraph.Reachable.refl _

private lemma exists_isBlockVertexSet_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    {u v : Fin n} (huv : G.Adj u v) :
    ∃ B : Set (Fin n), IsBlockVertexSet G B ∧ u ∈ B ∧ v ∈ B := by
  classical
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) =>
    u ∈ S ∧ v ∈ S ∧ IsNonseparableVertexSet G (S : Set (Fin n))
  have hmem : ({u, v} : Finset (Fin n)) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp, by simp, ?_⟩
    simpa [Finset.coe_insert, Finset.coe_singleton] using isNonseparableVertexSet_pair huv
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨{u, v}, hmem⟩
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hSF
  refine ⟨(S : Set (Fin n)), ⟨hSF.2.2, fun B' hB' hsub => ?_⟩, hSF.1, hSF.2.1⟩
  let S' : Finset (Fin n) := Set.toFinset B'
  have hS' : (S' : Set (Fin n)) = B' := Set.coe_toFinset B'
  have hS'F : S' ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, by rwa [hS']⟩
    · rw [← Finset.mem_coe, hS']; exact hsub hSF.1
    · rw [← Finset.mem_coe, hS']; exact hsub hSF.2.1
  have hle : S'.card ≤ S.card := hmax S' hS'F
  have hsub_fin : S ⊆ S' := fun z hz => by
    rw [← Finset.mem_coe, hS']
    exact hsub hz
  have heq : S = S' := Finset.eq_of_subset_of_card_le hsub_fin hle
  rw [← hS', ← heq]

private def induceHom {V : Type*} (G : SimpleGraph V) {A B : Set V} (h : A ⊆ B) :
    G.induce A →g G.induce B where
  toFun x := ⟨x.1, h x.2⟩
  map_rel' hxy := hxy

private lemma reachable_induce_of_walk {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    {x y : Fin n} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨x, hp x p.start_mem_support⟩ ⟨y, hp y p.end_mem_support⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v z h p' ih =>
    have h1 : (G.induce S).Adj ⟨u, hp u (by simp)⟩ ⟨v, hp v (by simp)⟩ := h
    exact h1.reachable.trans (ih fun w hw => hp w (by simp [hw]))

private lemma exists_walk_avoiding_of_isPath {n : ℕ} {G : SimpleGraph (Fin n)}
    {x y w u : Fin n} (p : G.Walk x y) (hp : p.IsPath) (hw : w ∈ p.support)
    (hu : u ∈ p.support) (huw : u ≠ w) :
    (∃ q : G.Walk x u, w ∉ q.support ∧ ∀ z ∈ q.support, z ∈ p.support) ∨
    (∃ q : G.Walk u y, w ∉ q.support ∧ ∀ z ∈ q.support, z ∈ p.support) := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw hu
    exact absurd (hu.trans hw.symm) huw
  | @cons x z y h p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    have hx_notin : x ∉ p'.support := by
      have hnd : (x :: p'.support).Nodup := by simpa using hp.support_nodup
      exact (List.nodup_cons.mp hnd).1
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw hu
    by_cases hwx : w = x
    · subst hwx
      rcases hu with rfl | hu'
      · exact absurd rfl huw
      · right
        let q := p'.dropUntil u hu'
        refine ⟨q, fun hmem => hx_notin (p'.support_dropUntil_subset_support hu' hmem),
          fun a ha => List.mem_cons_of_mem _ (p'.support_dropUntil_subset_support hu' ha)⟩
    · rcases hw with rfl | hw'
      · exact absurd rfl hwx
      · rcases hu with rfl | hu'
        · exact Or.inl ⟨.nil, by simp [hwx], fun a ha => by simp_all⟩
        · rcases ih hp' hw' hu' with ⟨q, hq1, hq2⟩ | ⟨q, hq1, hq2⟩
          · refine Or.inl ⟨.cons h q, ?_, ?_⟩
            · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
              rintro (rfl | hmem)
              · exact hwx rfl
              · exact hq1 hmem
            · intro a ha
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha ⊢
              rcases ha with rfl | ha'
              · exact Or.inl rfl
              · exact Or.inr (hq2 a ha')
          · exact Or.inr ⟨q, hq1, fun a ha => List.mem_cons_of_mem _ (hq2 a ha)⟩

private lemma isNonseparableVertexSet_union_path {n : ℕ} {G : SimpleGraph (Fin n)}
    {B : Set (Fin n)} (hB : IsNonseparableVertexSet G B) {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (p : G.Walk x y) (hp : p.IsPath)
    (_hdisj : ∀ z ∈ p.support, z ∈ B → z = x ∨ z = y) :
    IsNonseparableVertexSet G (B ∪ {z | z ∈ p.support}) := by
  let S : Set (Fin n) := B ∪ {z | z ∈ p.support}
  have hconnB : ∀ (a : Fin n) (ha : a ∈ B) (b : Fin n) (hb : b ∈ B),
      (G.induce S).Reachable ⟨a, Or.inl ha⟩ ⟨b, Or.inl hb⟩ := by
    intro a ha b hb
    obtain ⟨w⟩ := hB.1.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact (w.map (induceHom G Set.subset_union_left)).reachable
  have hconnP : ∀ (z : Fin n) (hz : z ∈ p.support),
      (G.induce S).Reachable ⟨x, Or.inl hx⟩ ⟨z, Or.inr hz⟩ := by
    intro z hz
    let htake := p.takeUntil z hz
    refine reachable_induce_of_walk htake fun w hw =>
      Or.inr (p.support_takeUntil_subset_support hz hw)
  refine ⟨{ preconnected := fun a b => ?_, nonempty := ⟨⟨x, Or.inl hx⟩⟩ }, ?_⟩
  · have hxa : ∀ u : S, (G.induce S).Reachable ⟨x, Or.inl hx⟩ u := by
      rintro ⟨u, hu | hu⟩
      · exact hconnB x hx u hu
      · exact hconnP u hu
    exact (hxa a).symm.trans (hxa b)
  · intro w hw _
    have hw_mem : w ∈ B ∨ w ∈ p.support := hw
    by_cases hwB : w ∈ B
    · have hbase_pt : ∃ b₀ ∈ B, b₀ ≠ w := by
        by_cases hwx : w = x
        · exact ⟨y, hy, hwx ▸ hxy.symm⟩
        · exact ⟨x, hx, fun h => hwx h.symm⟩
      obtain ⟨b₀, hb₀B, hb₀w⟩ := hbase_pt
      have hBsub : B \ {w} ⊆ S \ {w} := fun a ha => ⟨Or.inl ha.1, ha.2⟩
      have hBconn : (G.induce (B \ {w})).Connected := hB.2 w hwB ⟨b₀, hb₀B, hb₀w⟩
      refine { preconnected := ?_, nonempty := ⟨⟨b₀, ⟨Or.inl hb₀B, hb₀w⟩⟩⟩ }
      intro a b
      have hreach : ∀ u : (S \ {w} : Set (Fin n)), (G.induce (S \ {w})).Reachable
          ⟨b₀, ⟨Or.inl hb₀B, hb₀w⟩⟩ u := by
        rintro ⟨u, huS, huw⟩
        rcases huS with huB | huP
        · obtain ⟨q⟩ := hBconn.preconnected ⟨b₀, ⟨hb₀B, hb₀w⟩⟩ ⟨u, ⟨huB, huw⟩⟩
          exact (q.map (induceHom G hBsub)).reachable
        · have huw' : u ≠ w := huw
          by_cases hwP : w ∈ p.support
          · rcases exists_walk_avoiding_of_isPath p hp hwP huP huw' with
                ⟨q, hq1, hq2⟩ | ⟨q, hq1, hq2⟩
            · have hxw : x ≠ w := fun h => hq1 (h ▸ q.start_mem_support)
              have hqx := reachable_induce_of_walk (S := S \ {w}) q (fun z hz =>
                ⟨Or.inr (hq2 z hz), fun hzw => hq1 (hzw ▸ hz)⟩)
              obtain ⟨qb⟩ := hBconn.preconnected ⟨b₀, ⟨hb₀B, hb₀w⟩⟩ ⟨x, ⟨hx, hxw⟩⟩
              exact ((qb.map (induceHom G hBsub)).reachable).trans hqx
            · have hyw : y ≠ w := fun h => hq1 (h ▸ q.end_mem_support)
              have hqy := reachable_induce_of_walk (S := S \ {w}) q (fun z hz =>
                ⟨Or.inr (hq2 z hz), fun hzw => hq1 (hzw ▸ hz)⟩)
              obtain ⟨qb⟩ := hBconn.preconnected ⟨b₀, ⟨hb₀B, hb₀w⟩⟩ ⟨y, ⟨hy, hyw⟩⟩
              exact ((qb.map (induceHom G hBsub)).reachable).trans hqy.symm
          · have hxw : x ≠ w := fun h => hwP (h ▸ p.start_mem_support)
            let q := p.takeUntil u huP
            have hqx := reachable_induce_of_walk (S := S \ {w}) q (fun z hz =>
              ⟨Or.inr (p.support_takeUntil_subset_support huP hz),
               fun hzw => hwP (hzw ▸ p.support_takeUntil_subset_support huP hz)⟩)
            obtain ⟨qb⟩ := hBconn.preconnected ⟨b₀, ⟨hb₀B, hb₀w⟩⟩ ⟨x, ⟨hx, hxw⟩⟩
            exact ((qb.map (induceHom G hBsub)).reachable).trans hqx
      exact (hreach a).symm.trans (hreach b)
    · have hwP : w ∈ p.support := hw_mem.resolve_left hwB
      have hwx : w ≠ x := fun h => hwB (h ▸ hx)
      have hBsub : B ⊆ S \ {w} := fun a ha => ⟨Or.inl ha, fun h => hwB (h ▸ ha)⟩
      refine { preconnected := ?_, nonempty := ⟨⟨x, ⟨Or.inl hx, fun h => hwx h.symm⟩⟩⟩ }
      intro a b
      have hreach : ∀ u : (S \ {w} : Set (Fin n)), (G.induce (S \ {w})).Reachable
          ⟨x, ⟨Or.inl hx, fun h => hwx h.symm⟩⟩ u := by
        rintro ⟨u, huS, huw⟩
        rcases huS with huB | huP
        · obtain ⟨q⟩ := hB.1.preconnected ⟨x, hx⟩ ⟨u, huB⟩
          exact (q.map (induceHom G hBsub)).reachable
        · rcases exists_walk_avoiding_of_isPath p hp hwP huP huw with
              ⟨q, hq1, hq2⟩ | ⟨q, hq1, hq2⟩
          · exact reachable_induce_of_walk (S := S \ {w}) q fun z hz =>
              ⟨Or.inr (hq2 z hz), fun hzw => hq1 (hzw ▸ hz)⟩
          · have hqy := reachable_induce_of_walk (S := S \ {w}) q fun z hz =>
              ⟨Or.inr (hq2 z hz), fun hzw => hq1 (hzw ▸ hz)⟩
            obtain ⟨qb⟩ := hB.1.preconnected ⟨x, hx⟩ ⟨y, hy⟩
            exact ((qb.map (induceHom G hBsub)).reachable).trans hqy.symm
      exact (hreach a).symm.trans (hreach b)

private lemma walk_mem_block_of_internal_disjoint {n : ℕ} {G : SimpleGraph (Fin n)}
    {B : Set (Fin n)} (hB : IsBlockVertexSet G B) {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) (p : G.Walk x y) (hp : p.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ B → z = x ∨ z = y) :
    ∀ z ∈ p.support, z ∈ B := by
  have hnonsep := isNonseparableVertexSet_union_path hB.1 hx hy hxy p hp hdisj
  have heq := hB.2 (B ∪ {z | z ∈ p.support}) hnonsep Set.subset_union_left
  intro z hz
  have : z ∈ B ∪ {z | z ∈ p.support} := Or.inr hz
  rwa [heq] at this

private lemma walk_mem_block {n : ℕ} {G : SimpleGraph (Fin n)}
    {B : Set (Fin n)} (hB : IsBlockVertexSet G B) {x y : Fin n}
    (hx : x ∈ B) (hy : y ∈ B) (p : G.Walk x y) (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∈ B := by
  classical
  suffices h : ∀ (m : ℕ) {a b : Fin n} (ha : a ∈ B) (hb : b ∈ B)
      (q : G.Walk a b), q.IsPath → q.length ≤ m → ∀ z ∈ q.support, z ∈ B from
    h p.length hx hy p hp le_rfl
  intro m
  induction m with
  | zero =>
    intro a b ha hb q _ hlen z hz
    have hq0 : q.length = 0 := Nat.eq_zero_of_le_zero hlen
    cases q with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | cons _ _ => simp at hq0
  | succ m ih =>
    intro a b ha hb q hq hlen z hz
    by_cases hab : a = b
    · subst hab
      cases q with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ ha
      | cons _ q' =>
        exact absurd q'.end_mem_support (List.nodup_cons.mp hq.support_nodup).1
    · by_cases hdisj : ∀ w ∈ q.support, w ∈ B → w = a ∨ w = b
      · exact walk_mem_block_of_internal_disjoint hB ha hb hab q hq hdisj z hz
      · push Not at hdisj
        obtain ⟨w, hwq, hwB, hwa, hwb⟩ := hdisj
        let q₁ := q.takeUntil w hwq
        let q₂ := q.dropUntil w hwq
        have hspec : q₁.append q₂ = q := q.take_spec hwq
        have hlen12 : q₁.length + q₂.length = q.length := by
          rw [← SimpleGraph.Walk.length_append, hspec]
        have hnil_eq : ∀ {u v : Fin n} (r : G.Walk u v), r.length = 0 → u = v := by
          rintro u v (_ | _) h0
          · rfl
          · simp at h0
        have hq1_pos : 0 < q₁.length := by
          by_contra h0
          exact hwa (hnil_eq q₁ (by omega)).symm
        have hq2_pos : 0 < q₂.length := by
          by_contra h0
          exact hwb (hnil_eq q₂ (by omega))
        have hz12 : z ∈ q₁.support ∨ z ∈ q₂.support := by
          rw [← hspec, SimpleGraph.Walk.support_append] at hz
          rcases List.mem_append.mp hz with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (List.tail_subset _ h1)
        rcases hz12 with hz1 | hz2
        · exact ih ha hwB q₁ (hq.takeUntil hwq) (by omega) z hz1
        · exact ih hwB hb q₂ (hq.dropUntil hwq) (by omega) z hz2

private lemma exists_last_mem_support {n : ℕ} {G : SimpleGraph (Fin n)} {x u : Fin n}
    (p : G.Walk x u) (hp : p.IsPath) (S : Finset (Fin n)) (hex : ∃ z ∈ p.support, z ∈ S) :
    ∃ (b : Fin n) (hb : b ∈ p.support),
      b ∈ S ∧ ∀ z ∈ (p.dropUntil b hb).support, z ∈ S → z = b := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hzS⟩ := hex
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, by simp, hzS, fun w hw _ => by simpa [SimpleGraph.Walk.dropUntil] using hw⟩
  | @cons x v u h p' ih =>
    have hp' : p'.IsPath := hp.of_cons
    have hx_notin : x ∉ p'.support := by
      have hnd : (x :: p'.support).Nodup := by simpa using hp.support_nodup
      exact (List.nodup_cons.mp hnd).1
    by_cases hex' : ∃ z ∈ p'.support, z ∈ S
    · obtain ⟨b, hb, hbS, hlast⟩ := ih hp' hex'
      have hbx : b ≠ x := fun h => hx_notin (h ▸ hb)
      have hb_cons : b ∈ (SimpleGraph.Walk.cons h p').support := List.mem_cons_of_mem x hb
      refine ⟨b, hb_cons, hbS, fun z hz hzS => ?_⟩
      have hdrop : (SimpleGraph.Walk.cons h p').dropUntil b hb_cons = p'.dropUntil b hb := by
        dsimp [SimpleGraph.Walk.dropUntil]
        split_ifs with hxb
        · exact absurd hxb.symm hbx
        · rfl
      rw [hdrop] at hz
      exact hlast z hz hzS
    · obtain ⟨z, hz, hzS⟩ := hex
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · refine ⟨z, by simp, hzS, fun w hw hwS => ?_⟩
        have hdrop : (SimpleGraph.Walk.cons h p').dropUntil z (by simp) =
            SimpleGraph.Walk.cons h p' := by
          dsimp [SimpleGraph.Walk.dropUntil]
          simp
        rw [hdrop, SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · rfl
        · exact absurd ⟨w, hw', hwS⟩ hex'
      · exact absurd ⟨z, hz', hzS⟩ hex'

private lemma exists_first_mem_support {n : ℕ} {G : SimpleGraph (Fin n)} {v y : Fin n}
    (p : G.Walk v y) (S : Finset (Fin n)) (hex : ∃ z ∈ p.support, z ∈ S) :
    ∃ (b : Fin n) (hb : b ∈ p.support),
      b ∈ S ∧ ∀ z ∈ (p.takeUntil b hb).support, z ∈ S → z = b := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hzS⟩ := hex
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, by simp, hzS, fun w hw _ => by simpa using hw⟩
  | @cons v w y h p' ih =>
    by_cases hvS : v ∈ S
    · refine ⟨v, by simp, hvS, fun z hz _ => ?_⟩
      have htake : (SimpleGraph.Walk.cons h p').takeUntil v (by simp) = SimpleGraph.Walk.nil := by
        simp
      rw [htake] at hz
      simpa using hz
    · have hex' : ∃ z ∈ p'.support, z ∈ S := by
        obtain ⟨z, hz, hzS⟩ := hex
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact absurd hzS hvS
        · exact ⟨z, hz', hzS⟩
      obtain ⟨b, hb, hbS, hfirst⟩ := ih hex'
      have hbv : b ≠ v := fun h => hvS (h ▸ hbS)
      have hb_cons : b ∈ (SimpleGraph.Walk.cons h p').support := List.mem_cons_of_mem v hb
      refine ⟨b, hb_cons, hbS, fun z hz hzS => ?_⟩
      have htake : (SimpleGraph.Walk.cons h p').takeUntil b hb_cons =
          SimpleGraph.Walk.cons h (p'.takeUntil b hb) := by
        dsimp [SimpleGraph.Walk.takeUntil]
        split_ifs with hvb
        · exact absurd hvb.symm hbv
        · rfl
      rw [htake, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact absurd hzS hvS
      · exact hfirst z hz' hzS

private lemma dist_le_of_mem_clique_block {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {B : Set (Fin n)}
    (hclique : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b)
    {x u v z : Fin n} (hv : v ∈ B) (hz : z ∈ B)
    (hdx : G.dist x u < G.dist x v) : G.dist x u ≤ G.dist x z := by
  by_contra hlt
  push Not at hlt
  have hzv : z ≠ v := by rintro rfl; omega
  have hadj : G.Adj z v := hclique z hz v hv hzv
  obtain ⟨pz, hpz⟩ := (hG x z).exists_walk_length_eq_dist
  have hle : G.dist x v ≤ (pz.append (SimpleGraph.Walk.cons hadj .nil)).length :=
    G.dist_le _
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil] at hle
  omega

private lemma isPath_append_of_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {a b c : Fin n}
    {p₁ : G.Walk a b} {p₂ : G.Walk b c} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hdisj : ∀ z ∈ p₁.support, z ∈ p₂.support → z = b) :
    (p₁.append p₂).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  have hnd₂ : p₂.support.Nodup := hp₂.support_nodup
  have hhead : p₂.support = b :: p₂.support.tail := by
    cases p₂ with
    | nil => simp
    | cons _ _ => simp
  have hnd_tail : p₂.support.tail.Nodup := by
    rw [hhead] at hnd₂
    exact (List.nodup_cons.mp hnd₂).2
  have hb_notin : b ∉ p₂.support.tail := by
    rw [hhead] at hnd₂
    exact (List.nodup_cons.mp hnd₂).1
  refine List.Nodup.append hp₁.support_nodup hnd_tail ?_
  intro z hz₁ hz₂
  have hz_mem : z ∈ p₂.support := List.tail_subset _ hz₂
  have hzb : z = b := hdisj z hz₁ hz_mem
  exact hb_notin (hzb ▸ hz₂)

private lemma mem_walk_edges_of_clique_block {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected)
    (hclique : ∀ B : Set (Fin n), IsBlockVertexSet G B → ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b)
    {x y u v : Fin n} (huv : G.Adj u v)
    (hdx : G.dist x u < G.dist x v) (hdy : G.dist y v < G.dist y u)
    (w : G.Walk x y) (hw_len : w.length = G.dist x y) :
    s(u, v) ∈ w.darts.map SimpleGraph.Dart.edge := by
  classical
  obtain ⟨B, hB, hsubB⟩ := exists_isBlockVertexSet_of_adj G huv
  have huB : u ∈ B := hsubB.1
  have hvB : v ∈ B := hsubB.2
  have hBc : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b := hclique B hB
  obtain ⟨px, hpx_len⟩ := (hG x u).exists_walk_length_eq_dist
  obtain ⟨py, hpy_len⟩ := (hG v y).exists_walk_length_eq_dist
  have hpx_path : px.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist px hpx_len
  have hpy_path : py.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist py hpy_len
  let S : Finset (Fin n) := w.support.toFinset
  obtain ⟨b₁, hb₁_px, hb₁_S, hb₁_last⟩ :=
    exists_last_mem_support px hpx_path S ⟨x, px.start_mem_support, by simp [S]⟩
  obtain ⟨b₂, hb₂_py, hb₂_S, hb₂_first⟩ :=
    exists_first_mem_support py S ⟨y, py.end_mem_support, by simp [S]⟩
  have hb₁_w : b₁ ∈ w.support := by simpa [S] using hb₁_S
  have hb₂_w : b₂ ∈ w.support := by simpa [S] using hb₂_S
  let r₁ := px.dropUntil b₁ hb₁_px
  let r₂ := py.takeUntil b₂ hb₂_py
  have hr₁_path : r₁.IsPath := hpx_path.dropUntil hb₁_px
  have hr₂_path : r₂.IsPath := hpy_path.takeUntil hb₂_py
  have hr₁_dist : ∀ z ∈ r₁.support, z ≠ u → G.dist x z < G.dist x u := by
    intro z hz hzu
    have hz_px : z ∈ px.support := px.support_dropUntil_subset_support hb₁_px hz
    let p₁ := px.takeUntil z hz_px
    let p₂ := px.dropUntil z hz_px
    have hspec : p₁.append p₂ = px := px.take_spec hz_px
    have hlen : p₁.length + p₂.length = px.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hpos : 0 < p₂.length := by
      by_contra h0
      have h0' : p₂.length = 0 := by omega
      have heq : z = u := by
        have : ∀ {a b : Fin n} (q : G.Walk a b), q.length = 0 → a = b := by
          rintro a b (_ | _) hq0
          · rfl
          · simp at hq0
        exact this p₂ h0'
      exact hzu heq
    have hdxz : G.dist x z ≤ p₁.length := G.dist_le p₁
    omega
  have hr₂_dist : ∀ z ∈ r₂.support, z ≠ v → G.dist y z < G.dist y v := by
    intro z hz hzv
    have hz_py : z ∈ py.support := py.support_takeUntil_subset_support hb₂_py hz
    let p₁ := py.takeUntil z hz_py
    let p₂ := py.dropUntil z hz_py
    have hspec : p₁.append p₂ = py := py.take_spec hz_py
    have hlen : p₁.length + p₂.length = py.length := by
      rw [← SimpleGraph.Walk.length_append, hspec]
    have hpos : 0 < p₁.length := by
      by_contra h0
      have h0' : p₁.length = 0 := by omega
      have heq : v = z := by
        have : ∀ {a b : Fin n} (q : G.Walk a b), q.length = 0 → a = b := by
          rintro a b (_ | _) hq0
          · rfl
          · simp at hq0
        exact this p₁ h0'
      exact hzv heq.symm
    have hdyz : G.dist y z ≤ p₂.length := by
      rw [G.dist_comm]
      exact G.dist_le p₂
    have hpy_len' : py.length = G.dist y v := by rw [G.dist_comm]; exact hpy_len
    omega
  have hr₁_B : ∀ z ∈ r₁.support, z ∈ B → z = u := by
    intro z hz hzB
    by_contra hzu
    have hlt := hr₁_dist z hz hzu
    have hle := dist_le_of_mem_clique_block hG hBc hvB hzB hdx
    omega
  have hr₂_B : ∀ z ∈ r₂.support, z ∈ B → z = v := by
    intro z hz hzB
    by_contra hzv
    have hlt := hr₂_dist z hz hzv
    have hle := dist_le_of_mem_clique_block hG hBc huB hzB hdy
    omega
  have hr_disj : ∀ z ∈ r₁.support, z ∉ r₂.support := by
    intro z hz1 hz2
    obtain ⟨c, hc1, hc2, hc_last⟩ :=
      exists_last_mem_support r₁ hr₁_path r₂.support.toFinset ⟨z, hz1, by simpa using hz2⟩
    have hc2' : c ∈ r₂.support := by simpa using hc2
    let q₁ := (r₁.dropUntil c hc1).reverse
    let q₂ := (r₂.takeUntil c hc2').reverse
    have hq₁ : q₁.IsPath := (hr₁_path.dropUntil hc1).reverse
    have hq₂ : q₂.IsPath := (hr₂_path.takeUntil hc2').reverse
    have hq_disj : ∀ a ∈ q₁.support, a ∈ q₂.support → a = c := by
      intro a ha1 ha2
      have ha1' : a ∈ (r₁.dropUntil c hc1).support := by simpa [q₁] using ha1
      have ha2' : a ∈ (r₂.takeUntil c hc2').support := by simpa [q₂] using ha2
      have ha_r2 : a ∈ r₂.support := r₂.support_takeUntil_subset_support hc2' ha2'
      exact hc_last a ha1' (by simpa using ha_r2)
    have hq_path : (q₁.append q₂).IsPath := isPath_append_of_disjoint hq₁ hq₂ hq_disj
    have hcB : c ∈ B :=
      walk_mem_block hB huB hvB (q₁.append q₂) hq_path c (by simp)
    have hcu : c = u := hr₁_B c (r₁.support_dropUntil_subset_support hc1 (by simp)) hcB
    have hcv : c = v := hr₂_B c hc2' hcB
    exact huv.ne (hcu.symm.trans hcv)
  have hw_path : w.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist w hw_len
  have hedge_of_sub : ∀ (w_sub : G.Walk b₁ b₂),
      (∀ z ∈ w_sub.support, z ∈ w.support) →
      w_sub.IsPath → w_sub.length = G.dist b₁ b₂ →
      (∀ d ∈ w_sub.darts, d.edge ∈ w.darts.map SimpleGraph.Dart.edge) →
      s(u, v) ∈ w.darts.map SimpleGraph.Dart.edge := by
    intro w_sub hsupp hpath hlen hdarts
    have hdisj2 : ∀ z ∈ w_sub.support, z ∈ r₂.reverse.support → z = b₂ := by
      intro z hz1 hz2
      have hz2' : z ∈ r₂.support := by simpa using hz2
      exact hb₂_first z hz2' (by simpa [S] using hsupp z hz1)
    have hp2 : (w_sub.append r₂.reverse).IsPath :=
      isPath_append_of_disjoint hpath hr₂_path.reverse hdisj2
    have hdisj1 : ∀ z ∈ r₁.reverse.support, z ∈ (w_sub.append r₂.reverse).support → z = b₁ := by
      intro z hz1 hz2
      have hz1' : z ∈ r₁.support := by simpa using hz1
      rw [SimpleGraph.Walk.support_append] at hz2
      rcases List.mem_append.mp hz2 with hzw | hzr
      · exact hb₁_last z hz1' (by simpa [S] using hsupp z hzw)
      · exact absurd (List.dropLast_subset _ (by simpa using hzr)) (hr_disj z hz1')
    have hq_path : (r₁.reverse.append (w_sub.append r₂.reverse)).IsPath :=
      isPath_append_of_disjoint hr₁_path.reverse hp2 hdisj1
    have hb₁_B : b₁ ∈ B := walk_mem_block hB huB hvB _ hq_path b₁ (by simp)
    have hb₂_B : b₂ ∈ B := walk_mem_block hB huB hvB _ hq_path b₂ (by simp)
    have hb₁_eq : b₁ = u := hr₁_B b₁ (by simp [r₁]) hb₁_B
    have hb₂_eq : b₂ = v := hr₂_B b₂ (by simp [r₂]) hb₂_B
    have hdist_uv : G.dist u v = 1 := by
      have hle : G.dist u v ≤ (SimpleGraph.Walk.cons huv .nil).length := G.dist_le _
      have hne0 : G.dist u v ≠ 0 := by
        intro h0
        exact huv.ne ((hG u v).dist_eq_zero_iff.mp h0)
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      omega
    have hlen1 : w_sub.length = 1 := by
      rw [hlen, hb₁_eq, hb₂_eq, hdist_uv]
    cases w_sub with
    | nil => simp at hlen1
    | @cons _ c _ h' p' =>
      have hp0 : p'.length = 0 := by simpa using hlen1
      have hcb₂ : c = b₂ := by
        have : ∀ {a b : Fin n} (q : G.Walk a b), q.length = 0 → a = b := by
          rintro a b (_ | _) hq0
          · rfl
          · simp at hq0
        exact this p' hp0
      subst hcb₂
      have hd_mem : (⟨(b₁, c), h'⟩ : G.Dart) ∈ (SimpleGraph.Walk.cons h' p').darts := by simp
      have h_in := hdarts ⟨(b₁, c), h'⟩ hd_mem
      have hedge_eq : (⟨(b₁, c), h'⟩ : G.Dart).edge = s(u, v) := by
        simp [SimpleGraph.Dart.edge, hb₁_eq, hb₂_eq]
      rwa [hedge_eq] at h_in
  by_cases hb₁₂ : b₁ ∈ (w.takeUntil b₂ hb₂_w).support
  · let w₁ := (w.takeUntil b₂ hb₂_w).takeUntil b₁ hb₁₂
    let w₁₂ := (w.takeUntil b₂ hb₂_w).dropUntil b₁ hb₁₂
    let w₃ := w.dropUntil b₂ hb₂_w
    have hspec1 : w₁.append w₁₂ = w.takeUntil b₂ hb₂_w := (w.takeUntil b₂ hb₂_w).take_spec hb₁₂
    have hspec2 : (w.takeUntil b₂ hb₂_w).append w₃ = w := w.take_spec hb₂_w
    have hlen_sum : w₁.length + w₁₂.length + w₃.length = w.length := by
      rw [← SimpleGraph.Walk.length_append, hspec1, ← SimpleGraph.Walk.length_append, hspec2]
    have htri : G.dist x y ≤ w₁.length + G.dist b₁ b₂ + w₃.length := by
      obtain ⟨pm, hpm⟩ := (hG b₁ b₂).exists_walk_length_eq_dist
      have hle := G.dist_le (w₁.append (pm.append w₃))
      simp only [SimpleGraph.Walk.length_append] at hle
      omega
    have hlen12 : w₁₂.length = G.dist b₁ b₂ := by
      have hd12 : G.dist b₁ b₂ ≤ w₁₂.length := G.dist_le w₁₂
      omega
    refine hedge_of_sub w₁₂ ?_ ((hw_path.takeUntil hb₂_w).dropUntil hb₁₂) hlen12 ?_
    · intro z hz
      exact w.support_takeUntil_subset_support hb₂_w
        ((w.takeUntil b₂ hb₂_w).support_dropUntil_subset_support hb₁₂ hz)
    · intro d hd
      have hd' : d ∈ w.darts := by
        rw [← hspec2, ← hspec1, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_append]
        exact List.mem_append_left _ (List.mem_append_right _ hd)
      exact List.mem_map_of_mem hd'
  · have hb₁₂' : b₁ ∈ (w.dropUntil b₂ hb₂_w).support := by
      have hspec := w.take_spec hb₂_w
      have hb₁_app : b₁ ∈ ((w.takeUntil b₂ hb₂_w).append (w.dropUntil b₂ hb₂_w)).support := by
        rwa [hspec]
      rw [SimpleGraph.Walk.support_append] at hb₁_app
      rcases List.mem_append.mp hb₁_app with h1 | h2
      · exact absurd h1 hb₁₂
      · exact List.tail_subset _ h2
    let w₁ := w.takeUntil b₂ hb₂_w
    let w₂₁ := (w.dropUntil b₂ hb₂_w).takeUntil b₁ hb₁₂'
    let w₃ := (w.dropUntil b₂ hb₂_w).dropUntil b₁ hb₁₂'
    have hspec1 : w₂₁.append w₃ = w.dropUntil b₂ hb₂_w := (w.dropUntil b₂ hb₂_w).take_spec hb₁₂'
    have hspec2 : w₁.append (w.dropUntil b₂ hb₂_w) = w := w.take_spec hb₂_w
    have hlen_sum : w₁.length + w₂₁.length + w₃.length = w.length := by
      rw [Nat.add_assoc, ← SimpleGraph.Walk.length_append, hspec1,
          ← SimpleGraph.Walk.length_append, hspec2]
    have htri : G.dist x y ≤ w₁.length + G.dist b₂ b₁ + w₃.length := by
      obtain ⟨pm, hpm⟩ := (hG b₂ b₁).exists_walk_length_eq_dist
      have hle := G.dist_le (w₁.append (pm.append w₃))
      simp only [SimpleGraph.Walk.length_append] at hle
      omega
    have hlen21 : w₂₁.reverse.length = G.dist b₁ b₂ := by
      have hd21 : G.dist b₂ b₁ ≤ w₂₁.length := G.dist_le w₂₁
      rw [SimpleGraph.Walk.length_reverse, G.dist_comm]
      omega
    refine hedge_of_sub w₂₁.reverse ?_ ((hw_path.dropUntil hb₂_w).takeUntil hb₁₂').reverse hlen21 ?_
    · intro z hz
      have hz' : z ∈ w₂₁.support := by simpa using hz
      exact w.support_dropUntil_subset_support hb₂_w
        ((w.dropUntil b₂ hb₂_w).support_takeUntil_subset_support hb₁₂' hz')
    · intro d hd
      rw [SimpleGraph.Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      have hd'_w : d' ∈ w.darts := by
        rw [← hspec2, ← hspec1, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_append]
        exact List.mem_append_right _ (List.mem_append_left _ hd')
      have hed : d'.symm.edge = d'.edge := SimpleGraph.Dart.edge_symm d'
      rw [hed]
      exact List.mem_map_of_mem hd'_w

private lemma szegedIndexOfGraph_eq_wienerIndex_of_clique_blocks {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (hclique : ∀ B : Set (Fin n), IsBlockVertexSet G B → ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) :
    szegedIndexOfGraph G = wienerIndex G Finset.univ := by
  classical
  refine le_antisymm ?_ (wienerIndex_le_szegedIndexOfGraph_aux G hG)
  rw [wienerIndex_univ_eq, szegedIndexOfGraph_eq_sum_separatingEdges]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · obtain ⟨w, hw_len⟩ := (hG x y).exists_walk_length_eq_dist
    let f : Fin n × Fin n → Sym2 (Fin n) := fun e => s(e.1, e.2)
    have hcard :
        (separatingEdges G x y).card ≤ (w.darts.map SimpleGraph.Dart.edge).toFinset.card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro e he
        rw [Finset.mem_coe, separatingEdges, Finset.mem_filter] at he
        rcases he.2 with ⟨⟨_, hadj⟩, ⟨hdx, hdy⟩ | ⟨hdy, hdx⟩⟩
        · simpa [f] using mem_walk_edges_of_clique_block hG hclique hadj hdx hdy w hw_len
        · have hmem := mem_walk_edges_of_clique_block hG hclique hadj.symm hdx hdy w hw_len
          simpa [f, Sym2.eq_swap] using hmem
      · intro e₁ he₁ e₂ he₂ heq
        rw [Finset.mem_coe, separatingEdges, Finset.mem_filter] at he₁ he₂
        dsimp [f] at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          have := he₁.2.1.1
          have := he₂.2.1.1
          omega
    calc
      (separatingEdges G x y).card ≤ (w.darts.map SimpleGraph.Dart.edge).toFinset.card := hcard
      _ ≤ (w.darts.map SimpleGraph.Dart.edge).length := List.toFinset_card_le _
      _ = w.darts.length := List.length_map _
      _ = w.length := SimpleGraph.Walk.length_darts w
      _ = G.dist x y := hw_len
  · exact le_rfl

private lemma card_separatingEdges_eq_dist_of_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected)
    (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    {x y : Fin n} (hxy : x < y) :
    (separatingEdges G x y).card = G.dist x y := by
  rw [wienerIndex_univ_eq, szegedIndexOfGraph_eq_sum_separatingEdges] at heq
  have hle : ∀ a b : Fin n,
      (if a < b then G.dist a b else 0) ≤ (if a < b then (separatingEdges G a b).card else 0) := by
    intro a b
    split_ifs
    · exact dist_le_card_separatingEdges_of_connected G hG a b
    · exact le_rfl
  have h_eq := (Finset.sum_eq_sum_iff_of_le (fun a _ => Finset.sum_le_sum fun b _ => hle a b)).mp
    heq.symm
  have h_xy := h_eq x (Finset.mem_univ x)
  have h_xy' := (Finset.sum_eq_sum_iff_of_le (fun b _ => hle x b)).mp h_xy y (Finset.mem_univ y)
  simpa [hxy] using h_xy'.symm

private lemma mem_walk_edges_of_separating_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected)
    (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    {x y : Fin n} (hxy : x < y) (w : G.Walk x y) (hw_len : w.length = G.dist x y)
    {e : Fin n × Fin n} (he : e ∈ separatingEdges G x y) :
    s(e.1, e.2) ∈ w.darts.map SimpleGraph.Dart.edge := by
  classical
  have hcard : (separatingEdges G x y).card = G.dist x y :=
    card_separatingEdges_eq_dist_of_eq G hG heq hxy
  let f : G.Dart → Fin n × Fin n :=
    fun d => if d.fst < d.snd then (d.fst, d.snd) else (d.snd, d.fst)
  have hw_isPath : w.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist w hw_len
  have hnodup_darts : w.darts.Nodup :=
    SimpleGraph.Walk.darts_nodup_of_support_nodup hw_isPath.support_nodup
  have hsub : w.darts.toFinset.image f ⊆ separatingEdges G x y := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    rw [List.mem_toFinset] at hd
    obtain ⟨hdx, hdy⟩ := dist_lt_of_mem_darts_shortest hG w hw_len hd
    rcases lt_or_gt_of_ne d.adj.ne with hlt | hlt
    · simp only [f, hlt, ite_true]
      rw [separatingEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨hlt, d.adj⟩, Or.inl ⟨hdx, hdy⟩⟩
    · have hnot : ¬ d.fst < d.snd := not_lt.mpr hlt.le
      simp only [f, hnot, ite_false]
      rw [separatingEdges, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨hlt, d.adj.symm⟩, Or.inr ⟨hdy, hdx⟩⟩
  have hinj : Set.InjOn f (w.darts.toFinset : Set G.Dart) := by
    intro d₁ hd₁ d₂ hd₂ hfeq
    simp only [Finset.mem_coe, List.mem_toFinset] at hd₁ hd₂
    have hedge : d₁.edge = d₂.edge := by
      dsimp [f] at hfeq
      simp only [SimpleGraph.Dart.edge]
      by_cases h1 : d₁.fst < d₁.snd <;> by_cases h2 : d₂.fst < d₂.snd
      · simp only [h1, h2, ite_true, Prod.mk.injEq] at hfeq
        exact Sym2.eq_iff.mpr (Or.inl hfeq)
      · simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq] at hfeq
        exact Sym2.eq_iff.mpr (Or.inr hfeq)
      · simp only [h1, h2, ite_false, ite_true, Prod.mk.injEq] at hfeq
        exact Sym2.eq_iff.mpr (Or.inr hfeq.symm)
      · simp only [h1, h2, ite_false, Prod.mk.injEq] at hfeq
        exact Sym2.eq_iff.mpr (Or.inl hfeq.symm)
    have hnodup : (w.darts.map SimpleGraph.Dart.edge).Nodup := by
      simpa [SimpleGraph.Walk.edges] using hw_isPath.isTrail.edges_nodup
    exact (List.nodup_map_iff_inj_on hnodup_darts).mp hnodup d₁ hd₁ d₂ hd₂ hedge
  have hcard_img : (w.darts.toFinset.image f).card = (separatingEdges G x y).card := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnodup_darts,
        SimpleGraph.Walk.length_darts, hw_len, hcard]
  have himg_eq : w.darts.toFinset.image f = separatingEdges G x y :=
    Finset.eq_of_subset_of_card_le hsub hcard_img.ge
  rw [← himg_eq, Finset.mem_image] at he
  rcases he with ⟨d, hd, hfd⟩
  rw [List.mem_toFinset] at hd
  have hedge : s(e.1, e.2) = d.edge := by
    dsimp [f] at hfd
    by_cases h1 : d.fst < d.snd
    · simp only [h1, ite_true] at hfd
      rw [← hfd]; rfl
    · simp only [h1, ite_false] at hfd
      rw [← hfd, Sym2.eq_swap]; rfl
  rw [hedge]
  exact List.mem_map_of_mem hd

private lemma geodetic_edges_of_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    {x y : Fin n} (w₁ w₂ : G.Walk x y)
    (hw₁ : w₁.length = G.dist x y) (hw₂ : w₂.length = G.dist x y) :
    ∀ d ∈ w₁.darts, d.edge ∈ w₂.darts.map SimpleGraph.Dart.edge := by
  intro d hd
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨hdx, hdy⟩ := dist_lt_of_mem_darts_shortest hG w₁ hw₁ hd
    rcases lt_or_gt_of_ne d.adj.ne with hlt | hlt
    · have he : (d.fst, d.snd) ∈ separatingEdges G x y := by
        rw [separatingEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨hlt, d.adj⟩, Or.inl ⟨hdx, hdy⟩⟩
      exact mem_walk_edges_of_separating_eq G hG heq hxy w₂ hw₂ he
    · have he : (d.snd, d.fst) ∈ separatingEdges G x y := by
        rw [separatingEdges, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨hlt, d.adj.symm⟩, Or.inr ⟨hdy, hdx⟩⟩
      have hmem := mem_walk_edges_of_separating_eq G hG heq hxy w₂ hw₂ he
      rwa [Sym2.eq_swap] at hmem
  · have hnil : w₁.length = 0 := by simpa [SimpleGraph.dist_self] using hw₁
    cases w₁ with
    | nil => simp at hd
    | cons _ _ => simp at hnil
  · obtain ⟨hdy, hdx⟩ := dist_lt_of_mem_darts_shortest hG w₁ hw₁ hd
    have hw₂' : w₂.reverse.length = G.dist y x := by
      rw [SimpleGraph.Walk.length_reverse, G.dist_comm]; exact hw₂
    have hmem : d.edge ∈ w₂.reverse.darts.map SimpleGraph.Dart.edge := by
      rcases lt_or_gt_of_ne d.adj.ne with hlt | hlt
      · have he : (d.fst, d.snd) ∈ separatingEdges G y x := by
          rw [separatingEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨hlt, d.adj⟩, Or.inr ⟨hdy, hdx⟩⟩
        exact mem_walk_edges_of_separating_eq G hG heq hyx w₂.reverse hw₂' he
      · have he : (d.snd, d.fst) ∈ separatingEdges G y x := by
          rw [separatingEdges, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨hlt, d.adj.symm⟩, Or.inl ⟨hdx, hdy⟩⟩
        have hmem := mem_walk_edges_of_separating_eq G hG heq hyx w₂.reverse hw₂' he
        rwa [Sym2.eq_swap] at hmem
    rw [SimpleGraph.Walk.darts_reverse, List.mem_map] at hmem
    obtain ⟨d', hd', hed'⟩ := hmem
    rw [List.mem_reverse, List.mem_map] at hd'
    obtain ⟨d'', hd'', rfl⟩ := hd'
    rw [← hed', SimpleGraph.Dart.edge_symm]
    exact List.mem_map_of_mem hd''

private lemma unique_common_neighbor_of_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.Connected) (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    {a b z₁ z₂ : Fin n} (hdist : G.dist a b = 2)
    (ha1 : G.Adj a z₁) (hb1 : G.Adj z₁ b) (ha2 : G.Adj a z₂) (hb2 : G.Adj z₂ b) :
    z₁ = z₂ := by
  let w₁ : G.Walk a b := SimpleGraph.Walk.cons ha1 (SimpleGraph.Walk.cons hb1 .nil)
  let w₂ : G.Walk a b := SimpleGraph.Walk.cons ha2 (SimpleGraph.Walk.cons hb2 .nil)
  have hw₁ : w₁.length = G.dist a b := by simp [w₁, hdist]
  have hw₂ : w₂.length = G.dist a b := by simp [w₂, hdist]
  have hd_mem : (⟨(a, z₁), ha1⟩ : G.Dart) ∈ w₁.darts := by simp [w₁]
  have hedge := geodetic_edges_of_eq G hG heq w₁ w₂ hw₁ hw₂ ⟨(a, z₁), ha1⟩ hd_mem
  simp only [w₂, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, SimpleGraph.Dart.edge] at hedge
  rcases hedge with h1 | h2
  · rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨_, hz⟩ | ⟨_, hzb⟩
    · exact hz
    · exact absurd hzb.symm ha1.ne
  · rw [Sym2.eq_iff] at h2
    rcases h2 with ⟨haz, _⟩ | ⟨hab, _⟩
    · exact absurd haz ha2.ne
    · have : G.dist a b = 0 := by rw [hab, SimpleGraph.dist_self]
      omega

private def IsSimpleCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (c : Fin k → Fin n) :
    Prop :=
  4 ≤ k ∧ Function.Injective c ∧
    ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def IsInducedCycle {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (c : Fin k → Fin n) :
    Prop :=
  4 ≤ k ∧ Function.Injective c ∧
    ∀ i j : Fin k, G.Adj (c i) (c j) ↔
      (i.1 + 1) % k = j.1 ∨ (j.1 + 1) % k = i.1

private lemma isInducedCycle_of_min_nonclique_simple_cycle {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected)
    (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    (k : ℕ) (hk : 4 ≤ k) (c : Fin k → Fin n) (hc : IsSimpleCycle G k c)
    (hnonclique : ∃ i j : Fin k, i ≠ j ∧ ¬ G.Adj (c i) (c j))
    (hmin : ∀ k', 4 ≤ k' → k' < k →
      ∀ c' : Fin k' → Fin n, IsSimpleCycle G k' c' → ∀ i j : Fin k', i ≠ j → G.Adj (c' i) (c' j)) :
    IsInducedCycle G k c := by
  refine ⟨hk, hc.2.1, fun i j => ?_⟩
  constructor
  · intro hadj
    by_contra hnot
    have hij : i ≠ j := by
      rintro rfl
      exact hadj.ne rfl
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hadj.symm (by tauto) hij.symm (by omega)
    let L₁ : ℕ := j.1 - i.1 + 1
    let L₂ : ℕ := k - (j.1 - i.1) + 1
    have hL12 : L₁ + L₂ = k + 2 := by omega
    have hL1_ge : 3 ≤ L₁ := by
      by_contra hlt3
      have h1 : j.1 = i.1 + 1 := by omega
      apply hnot
      left
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    have hL2_ge : 3 ≤ L₂ := by
      by_contra hlt3
      have h1 : i.1 = 0 ∧ j.1 = k - 1 := by omega
      apply hnot
      right
      rw [h1.2, show k - 1 + 1 = k by omega, Nat.mod_self, h1.1]
    have hL1_lt : L₁ < k := by omega
    have hL2_lt : L₂ < k := by omega
    let c₁ : Fin L₁ → Fin n := fun t => c ⟨i.1 + t.1, by omega⟩
    let c₂ : Fin L₂ → Fin n := fun t => c ⟨(j.1 + t.1) % k, Nat.mod_lt _ (by omega)⟩
    have hc₁_inj : Function.Injective c₁ := by
      intro a b hab
      have := hc.2.1 hab
      ext; simp only [Fin.ext_iff] at this; omega
    have hc₂_inj : Function.Injective c₂ := by
      intro a b hab
      have := hc.2.1 hab
      simp only [Fin.ext_iff] at this
      have hmod : (j.1 + a.1) % k = (j.1 + b.1) % k := this
      have ha_lt : j.1 + a.1 < j.1 + k := by omega
      have hb_lt : j.1 + b.1 < j.1 + k := by omega
      ext
      by_cases ha : j.1 + a.1 < k <;> by_cases hb : j.1 + b.1 < k
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hb] at hmod
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    have hc₁_adj : ∀ t : Fin L₁,
        G.Adj (c₁ t) (c₁ ⟨(t.1 + 1) % L₁, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩) := by
      intro t
      by_cases ht : t.1 + 1 < L₁
      · have hidx : (⟨(t.1 + 1) % L₁, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin L₁) =
            ⟨t.1 + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
        rw [hidx]
        dsimp [c₁]
        have hstep := hc.2.2 ⟨i.1 + t.1, by omega⟩
        have hstep_idx : (⟨((i.1 + t.1) + 1) % k,
            Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + (t.1 + 1), by omega⟩ :=
          Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [hstep_idx] at hstep
        exact hstep
      · have ht_eq : t.1 = j.1 - i.1 := by omega
        have hidx : (⟨(t.1 + 1) % L₁, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin L₁) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [ht_eq, show j.1 - i.1 + 1 = L₁ by rfl, Nat.mod_self])
        rw [hidx]
        have hc1_t : c₁ t = c j := by
          dsimp [c₁]; congr 1; ext; dsimp; omega
        have hc1_0 : c₁ ⟨0, by omega⟩ = c i := by dsimp [c₁]
        rw [hc1_t, hc1_0]
        exact hadj.symm
    have hc₂_adj : ∀ t : Fin L₂,
        G.Adj (c₂ t) (c₂ ⟨(t.1 + 1) % L₂, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩) := by
      intro t
      by_cases ht : t.1 + 1 < L₂
      · have hidx : (⟨(t.1 + 1) % L₂, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin L₂) =
            ⟨t.1 + 1, ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
        rw [hidx]
        dsimp [c₂]
        have hstep := hc.2.2 ⟨(j.1 + t.1) % k, Nat.mod_lt _ (by omega)⟩
        have hstep_idx : (⟨(((j.1 + t.1) % k) + 1) % k,
            Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(j.1 + (t.1 + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [hstep_idx] at hstep
        exact hstep
      · have ht_eq : t.1 = L₂ - 1 := by omega
        have hidx : (⟨(t.1 + 1) % L₂, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin L₂) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [ht_eq, show L₂ - 1 + 1 = L₂ by omega, Nat.mod_self])
        rw [hidx]
        have hc2_t : c₂ t = c i := by
          dsimp [c₂]; congr 1; ext; dsimp
          rw [ht_eq, show j.1 + (L₂ - 1) = i.1 + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.isLt]
        have hc2_0 : c₂ ⟨0, by omega⟩ = c j := by
          dsimp [c₂]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt j.isLt
        rw [hc2_t, hc2_0]
        exact hadj
    have hclique_three : ∀ {L : ℕ} {c' : Fin L → Fin n}, L = 3 →
        (∀ t : Fin L, G.Adj (c' t)
          (c' ⟨(t.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩)) →
        ∀ a b : Fin L, a ≠ b → G.Adj (c' a) (c' b) := by
      intro L c' hL hadj' a b hab
      subst hL
      fin_cases a <;> fin_cases b <;> dsimp <;> first
        | exact absurd rfl hab
        | exact hadj' 0
        | exact hadj' 1
        | exact hadj' 2
        | exact (hadj' 0).symm
        | exact (hadj' 1).symm
        | exact (hadj' 2).symm
    have hclique1 : ∀ a b : Fin L₁, a ≠ b → G.Adj (c₁ a) (c₁ b) := by
      by_cases h4 : 4 ≤ L₁
      · exact hmin L₁ h4 hL1_lt c₁ ⟨h4, hc₁_inj, hc₁_adj⟩
      · exact hclique_three (by omega) hc₁_adj
    have hclique2 : ∀ a b : Fin L₂, a ≠ b → G.Adj (c₂ a) (c₂ b) := by
      by_cases h4 : 4 ≤ L₂
      · exact hmin L₂ h4 hL2_lt c₂ ⟨h4, hc₂_inj, hc₂_adj⟩
      · exact hclique_three (by omega) hc₂_adj
    obtain ⟨p, q, hpq, hnpq⟩ := hnonclique
    have mem_split : ∀ x : Fin k,
        (∃ a : Fin L₁, x.1 = i.1 + a.1) ∨ (∃ b : Fin L₂, x.1 = (j.1 + b.1) % k) := by
      intro x
      by_cases hx1 : i.1 ≤ x.1 ∧ x.1 ≤ j.1
      · left; exact ⟨⟨x.1 - i.1, by omega⟩, by dsimp; omega⟩
      · right
        by_cases hx2 : j.1 < x.1
        · refine ⟨⟨x.1 - j.1, by omega⟩, ?_⟩
          dsimp
          rw [show j.1 + (x.1 - j.1) = x.1 by omega, Nat.mod_eq_of_lt x.isLt]
        · refine ⟨⟨k - j.1 + x.1, by omega⟩, ?_⟩
          dsimp
          rw [show j.1 + (k - j.1 + x.1) = x.1 + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt x.isLt]
    have cross_case : ∀ u v : Fin k, ∀ ap : Fin L₁, u.1 = i.1 + ap.1 →
        ∀ bq : Fin L₂, v.1 = (j.1 + bq.1) % k → u ≠ v → ¬ G.Adj (c u) (c v) → False := by
      intro u v ap hap bq hbq huv hnuv
      have hci_1 : c₁ ⟨0, by omega⟩ = c i := by dsimp [c₁]
      have hcj_1 : c₁ ⟨j.1 - i.1, by omega⟩ = c j := by dsimp [c₁]; congr 1; ext; dsimp; omega
      have hcj_2 : c₂ ⟨0, by omega⟩ = c j := by
        dsimp [c₂]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt j.isLt
      have hci_2 : c₂ ⟨L₂ - 1, by omega⟩ = c i := by
        dsimp [c₂]; congr 1; ext; dsimp
        rw [show j.1 + (L₂ - 1) = i.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
      have hu_c1 : c u = c₁ ap := by dsimp [c₁]; congr 1; exact Fin.ext hap
      have hv_c2 : c v = c₂ bq := by dsimp [c₂]; congr 1; exact Fin.ext hbq
      have hu_ne_i : ap ≠ ⟨0, by omega⟩ := by
        intro h0
        apply hnuv
        have hu_eq : c u = c i := by rw [hu_c1, h0, hci_1]
        have hb_ne : bq ≠ ⟨0, by omega⟩ := by
          intro h0
          have hv_eq : c v = c j := by rw [hv_c2, h0, hcj_2]
          exact hnuv (by rw [hu_eq, hv_eq]; exact hadj)
        rw [hu_eq, ← hci_2, hv_c2]
        exact hclique2 ⟨L₂ - 1, by omega⟩ bq (by
          intro h1
          have : c v = c i := by rw [hv_c2, ← h1, hci_2]
          exact huv (hc.2.1 (hu_eq.trans this.symm)))
      have hu_ne_j : ap ≠ ⟨j.1 - i.1, by omega⟩ := by
        intro h
        apply hnuv
        have hu_eq : c u = c j := by rw [hu_c1, h, hcj_1]
        have hb_ne0 : bq ≠ ⟨0, by omega⟩ := by
          intro h0
          have : c v = c j := by rw [hv_c2, h0, hcj_2]
          exact huv (hc.2.1 (hu_eq.trans this.symm))
        rw [hu_eq, ← hcj_2, hv_c2]
        exact hclique2 ⟨0, by omega⟩ bq hb_ne0.symm
      have hv_ne_j : bq ≠ ⟨0, by omega⟩ := by
        intro h0
        apply hnuv
        have hv_eq : c v = c j := by rw [hv_c2, h0, hcj_2]
        rw [hu_c1, hv_eq, ← hcj_1]
        exact hclique1 ap ⟨j.1 - i.1, by omega⟩ hu_ne_j
      have hv_ne_i : bq ≠ ⟨L₂ - 1, by omega⟩ := by
        intro h0
        apply hnuv
        have hv_eq : c v = c i := by rw [hv_c2, h0, hci_2]
        rw [hu_c1, hv_eq, ← hci_1]
        exact hclique1 ap ⟨0, by omega⟩ hu_ne_i
      have hui : G.Adj (c u) (c i) := by
        rw [hu_c1, ← hci_1]; exact hclique1 ap ⟨0, by omega⟩ hu_ne_i
      have huj : G.Adj (c u) (c j) := by
        rw [hu_c1, ← hcj_1]; exact hclique1 ap ⟨j.1 - i.1, by omega⟩ hu_ne_j
      have hvi : G.Adj (c v) (c i) := by
        rw [hv_c2, ← hci_2]; exact hclique2 bq ⟨L₂ - 1, by omega⟩ hv_ne_i
      have hvj : G.Adj (c v) (c j) := by
        rw [hv_c2, ← hcj_2]; exact hclique2 bq ⟨0, by omega⟩ hv_ne_j
      have hdist2 : G.dist (c u) (c v) = 2 := by
        have hle : G.dist (c u) (c v) ≤
            (SimpleGraph.Walk.cons hui (SimpleGraph.Walk.cons hvi.symm .nil)).length :=
          G.dist_le _
        have hne0 : G.dist (c u) (c v) ≠ 0 := by
          intro h0; exact huv (hc.2.1 ((hG (c u) (c v)).dist_eq_zero_iff.mp h0))
        have hne1 : G.dist (c u) (c v) ≠ 1 := by
          intro h1; exact hnuv ((G.dist_eq_one_iff_adj).mp h1)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
        omega
      have hij_eq := unique_common_neighbor_of_eq G hG heq hdist2 hui hvi.symm huj hvj.symm
      exact hij (hc.2.1 hij_eq)
    rcases mem_split p with ⟨ap, hap⟩ | ⟨bp, hbp⟩ <;>
    rcases mem_split q with ⟨aq, haq⟩ | ⟨bq, hbq⟩
    · apply hnpq
      have hne : ap ≠ aq := by
        intro h; apply hpq; ext; rw [hap, haq, h]
      have h1 := hclique1 ap aq hne
      have hp1 : c p = c₁ ap := by dsimp [c₁]; congr 1; exact Fin.ext hap
      have hq1 : c q = c₁ aq := by dsimp [c₁]; congr 1; exact Fin.ext haq
      rw [hp1, hq1]; exact h1
    · exact cross_case p q ap hap bq hbq hpq hnpq
    · exact cross_case q p aq haq bp hbp hpq.symm (fun h => hnpq h.symm)
    · apply hnpq
      have hne : bp ≠ bq := by
        intro h; apply hpq; ext
        have : (j.1 + bp.1) % k = (j.1 + bq.1) % k := by rw [h]
        rw [← hbp, ← hbq] at this; exact this
      have h1 := hclique2 bp bq hne
      have hp2 : c p = c₂ bp := by dsimp [c₂]; congr 1; exact Fin.ext hbp
      have hq2 : c q = c₂ bq := by dsimp [c₂]; congr 1; exact Fin.ext hbq
      rw [hp2, hq2]; exact h1
  · rintro (h1 | h1)
    · have hj : j = ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hj]; exact hc.2.2 i
    · have hi : i = ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hi]; exact (hc.2.2 j).symm

private lemma walk_split_at_getElem {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) (hi : i < p.support.length) :
    ∃ (p₁ : G.Walk a (p.support[i]'hi)) (p₂ : G.Walk (p.support[i]'hi) b),
      p₁.length = i ∧ p₂.length = p.length - i := by
  induction p generalizing i with
  | nil =>
    have hi0 : i = 0 := by
      simp only [SimpleGraph.Walk.support_nil, List.length_singleton] at hi
      omega
    subst hi0
    exact ⟨.nil, .nil, rfl, rfl⟩
  | @cons x y z h p' ih =>
    cases i with
    | zero =>
      exact ⟨.nil, SimpleGraph.Walk.cons h p', rfl, rfl⟩
    | succ i' =>
      have hi' : i' < p'.support.length := by simpa using hi
      obtain ⟨p₁', p₂', hlen1, hlen2⟩ := ih i' hi'
      refine ⟨SimpleGraph.Walk.cons h p₁', p₂', ?_, ?_⟩
      · simp [hlen1]
      · simp [hlen2]

private lemma walk_support_get_zero {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : p.support[0]'(by simp [p.length_support]) = a := by
  cases p <;> rfl

private lemma walk_support_get_length {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : p.support[p.length]'(by simp [p.length_support]) = b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma walk_get_adj {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons x y z h p' ih =>
    cases i with
    | zero =>
      cases p' with
      | nil => exact h
      | cons _ _ => exact h
    | succ i' =>
      exact ih i' (by simpa using hi)

private lemma exists_nonclique_simple_cycle_of_nonclique_block {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ)
    {B : Set (Fin n)} (hB : IsBlockVertexSet G B)
    {a₀ b₀ : Fin n} (ha₀ : a₀ ∈ B) (hb₀ : b₀ ∈ B) (hne0 : a₀ ≠ b₀) (hnadj0 : ¬ G.Adj a₀ b₀) :
    ∃ k : ℕ, 4 ≤ k ∧ ∃ c : Fin k → Fin n,
      IsSimpleCycle G k c ∧ ∃ i j : Fin k, i ≠ j ∧ ¬ G.Adj (c i) (c j) := by
  classical
  have hB_conn : (G.induce B).Connected := hB.1.1
  obtain ⟨p, hp_len⟩ := (hB_conn ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).exists_walk_length_eq_dist
  have hp2 : 2 ≤ p.length := by
    by_contra hlt
    have hle1 : p.length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · cases p with
      | nil => exact hne0 rfl
      | cons _ _ => simp at h0
    · cases p with
      | nil => simp at h1
      | @cons _ y _ h p' =>
        have hp'0 : p'.length = 0 := by simpa using h1
        cases p' with
        | nil => exact hnadj0 h
        | cons _ _ => simp at hp'0
  rcases p with _ | ⟨h1, p₁⟩
  · simp at hp2
  rcases p₁ with _ | ⟨h2, p₂⟩
  · simp at hp2
  rename_i z' b'
  let a : Fin n := a₀
  let z : Fin n := z'.1
  let b : Fin n := b'.1
  have haB : a ∈ B := ha₀
  have hzB : z ∈ B := z'.2
  have hbB : b ∈ B := b'.2
  have haz : G.Adj a z := h1
  have hzb : G.Adj z b := h2
  have hab_ne : a ≠ b := by
    intro heq_ab
    have hsub : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 p₂)).length =
        2 + p₂.length := by simp only [SimpleGraph.Walk.length_cons]; omega
    have hle : (G.induce B).dist ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ ≤ p₂.length := by
      have h' : (⟨a₀, ha₀⟩ : B) = b' := Subtype.ext heq_ab
      rw [h']
      exact (G.induce B).dist_le p₂
    omega
  have hab_nadj : ¬ G.Adj a b := by
    intro hadj_ab
    have hadj_ind : (G.induce B).Adj ⟨a₀, ha₀⟩ b' := hadj_ab
    have hle : (G.induce B).dist ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ ≤
        (SimpleGraph.Walk.cons hadj_ind p₂).length := (G.induce B).dist_le _
    simp only [SimpleGraph.Walk.length_cons] at hle
    have hsub : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 p₂)).length =
        2 + p₂.length := by simp only [SimpleGraph.Walk.length_cons]; omega
    omega
  have haz_ne : a ≠ z := haz.ne
  have hbz_ne : b ≠ z := hzb.ne.symm
  have hBz_conn : (G.induce (B \ {z})).Connected := hB.1.2 z hzB ⟨a, haB, haz_ne⟩
  obtain ⟨Q, hQ_len⟩ :=
    (hBz_conn ⟨a, haB, haz_ne⟩ ⟨b, hbB, hbz_ne⟩).exists_walk_length_eq_dist
  let m : ℕ := Q.length
  have hm_ge : 2 ≤ m := by
    by_contra hlt
    have hle1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1'
    · have hnil : ∀ {u v : (B \ {z} : Set (Fin n))}
          (r : (G.induce (B \ {z})).Walk u v), r.length = 0 → u.1 = v.1 := by
        rintro u v (_ | _) hr
        · rfl
        · simp at hr
      exact hab_ne (hnil Q h0)
    · have hadj1 : ∀ {u v : (B \ {z} : Set (Fin n))}
          (r : (G.induce (B \ {z})).Walk u v), r.length = 1 → G.Adj u.1 v.1 := by
        rintro u v (_ | ⟨hq, (_ | _)⟩) hr
        · simp at hr
        · exact hq
        · simp at hr
      exact hab_nadj (hadj1 Q h1')
  have hQ_supp_len : Q.support.length = m + 1 := Q.length_support
  let q : Fin (m + 1) → Fin n := fun t => (Q.support[t.1]'(by omega)).1
  have hq0 : q ⟨0, by omega⟩ = a := by
    dsimp [q]; exact congrArg Subtype.val (walk_support_get_zero Q)
  have hqm : q ⟨m, by omega⟩ = b := by
    dsimp [q]; exact congrArg Subtype.val (walk_support_get_length Q)
  have hQ_path : Q.IsPath := SimpleGraph.Walk.isPath_of_length_eq_dist Q hQ_len
  have hq_inj : Function.Injective q := by
    intro t₁ t₂ hteq
    have h1 : Q.support[t₁.1]'(by omega) = Q.support[t₂.1]'(by omega) := Subtype.ext hteq
    have hnodup := hQ_path.support_nodup
    ext
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    exact Fin.mk.inj (@hinj ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ h1)
  have hq_adj : ∀ t : Fin m, G.Adj (q ⟨t.1, by omega⟩) (q ⟨t.1 + 1, by omega⟩) := by
    intro t
    exact walk_get_adj Q t.1 (by rw [hQ_supp_len]; omega)
  have hq_ind : ∀ i j : Fin (m + 1), i.1 + 2 ≤ j.1 → ¬ G.Adj (q i) (q j) := by
    intro i j hij hadj_ij
    obtain ⟨Q₁, _, hlen1, _⟩ := walk_split_at_getElem Q i.1 (by omega)
    obtain ⟨_, Q₂, _, hlen2⟩ := walk_split_at_getElem Q j.1 (by omega)
    have hadj_ind : (G.induce (B \ {z})).Adj (Q.support[i.1]'(by omega))
        (Q.support[j.1]'(by omega)) := hadj_ij
    have hle : (G.induce (B \ {z})).dist ⟨a, haB, haz_ne⟩ ⟨b, hbB, hbz_ne⟩ ≤
        (Q₁.append (SimpleGraph.Walk.cons hadj_ind Q₂)).length :=
      (G.induce (B \ {z})).dist_le _
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hle
    rw [hlen1, hlen2] at hle
    have hQm : Q.length = m := rfl
    omega
  have hnot_all : ¬ ∀ t : Fin (m + 1), G.Adj (q t) z := by
    intro hall
    have hq0_z : G.Adj (q ⟨0, by omega⟩) z := hall ⟨0, by omega⟩
    have hq2_z : G.Adj (q ⟨2, by omega⟩) z := hall ⟨2, by omega⟩
    have hq0_1 : G.Adj (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) := hq_adj ⟨0, by omega⟩
    have hq1_2 : G.Adj (q ⟨1, by omega⟩) (q ⟨2, by omega⟩) := hq_adj ⟨1, by omega⟩
    have hq02_nadj : ¬ G.Adj (q ⟨0, by omega⟩) (q ⟨2, by omega⟩) :=
      hq_ind ⟨0, by omega⟩ ⟨2, by omega⟩ (by dsimp; omega)
    have hq02_ne : q ⟨0, by omega⟩ ≠ q ⟨2, by omega⟩ :=
      fun h => absurd (hq_inj h) (by intro h'; simp [Fin.ext_iff] at h')
    have hdist2 : G.dist (q ⟨0, by omega⟩) (q ⟨2, by omega⟩) = 2 := by
      have hle : G.dist (q ⟨0, by omega⟩) (q ⟨2, by omega⟩) ≤
          (SimpleGraph.Walk.cons hq0_1 (SimpleGraph.Walk.cons hq1_2 .nil)).length := G.dist_le _
      have hne0 : G.dist (q ⟨0, by omega⟩) (q ⟨2, by omega⟩) ≠ 0 := by
        intro h0; exact hq02_ne ((hG _ _).dist_eq_zero_iff.mp h0)
      have hne1 : G.dist (q ⟨0, by omega⟩) (q ⟨2, by omega⟩) ≠ 1 := by
        intro h1; exact hq02_nadj (G.dist_eq_one_iff_adj.mp h1)
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      omega
    have hz_eq := unique_common_neighbor_of_eq G hG heq hdist2 hq0_z hq2_z.symm hq0_1 hq1_2
    exact (Q.support[1]'(by omega)).2.2 hz_eq.symm
  push Not at hnot_all
  have hex_nat : ∃ t : ℕ, ∃ (_ : t ≤ m), ¬ G.Adj (q ⟨t, by omega⟩) z := by
    obtain ⟨t, ht⟩ := hnot_all
    exact ⟨t.1, Nat.lt_succ_iff.mp t.isLt, ht⟩
  let j₀ : ℕ := Nat.find hex_nat
  have hj₀_spec : ∃ (_ : j₀ ≤ m), ¬ G.Adj (q ⟨j₀, by omega⟩) z := Nat.find_spec hex_nat
  have hj₀_le : j₀ ≤ m := hj₀_spec.1
  have hj₀_nadj : ¬ G.Adj (q ⟨j₀, by omega⟩) z := hj₀_spec.2
  have hj₀_pos : 0 < j₀ := by
    by_contra h0
    have h0' : (⟨j₀, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    apply hj₀_nadj
    rw [h0', hq0]
    exact haz
  have hj₀_lt : j₀ < m := by
    by_contra hge
    have hm_eq : j₀ = m := by omega
    apply hj₀_nadj
    simpa [hm_eq, hqm] using hzb.symm
  let i₁ : ℕ := j₀ - 1
  have hi₁_adj : G.Adj (q ⟨i₁, by omega⟩) z := by
    by_contra hn
    have hlt := Nat.find_min hex_nat (show i₁ < j₀ by omega)
    exact hlt ⟨by omega, hn⟩
  have hex_i2 : ∃ t : ℕ, j₀ < t ∧ ∃ (_ : t ≤ m), G.Adj (q ⟨t, by omega⟩) z :=
    ⟨m, hj₀_lt, le_rfl, by simpa [hqm] using hzb.symm⟩
  let i₂ : ℕ := Nat.find hex_i2
  have hi₂_spec : j₀ < i₂ ∧ ∃ (_ : i₂ ≤ m), G.Adj (q ⟨i₂, by omega⟩) z := Nat.find_spec hex_i2
  have hi₂_le : i₂ ≤ m := hi₂_spec.2.1
  have hi₂_adj : G.Adj (q ⟨i₂, by omega⟩) z := hi₂_spec.2.2
  let k : ℕ := i₂ - i₁ + 2
  have hk4 : 4 ≤ k := by omega
  let c : Fin k → Fin n := fun t =>
    if ht : t.1 = 0 then z else q ⟨i₁ + (t.1 - 1), by omega⟩
  have hc_inj : Function.Injective c := by
    intro a₁ a₂ ha
    by_cases h1 : a₁.1 = 0 <;> by_cases h2 : a₂.1 = 0
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      simp only [c, h1, ↓reduceDIte, h2] at ha
      exact (Q.support[i₁ + (a₂.1 - 1)]'(by omega)).2.2 ha.symm
    · exfalso
      simp only [c, h1, ↓reduceDIte, h2] at ha
      exact (Q.support[i₁ + (a₁.1 - 1)]'(by omega)).2.2 ha
    · simp only [c, h1, ↓reduceDIte, h2] at ha
      have hq_eq := hq_inj ha
      simp only [Fin.ext_iff] at hq_eq
      ext; omega
  have hc_adj : ∀ t : Fin k,
      G.Adj (c t) (c ⟨(t.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩) := by
    intro t
    by_cases ht0 : t.1 = 0
    · have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin k) =
          ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      rw [hidx]
      have ht0' : t = 0 := Fin.ext ht0
      have hc0 : c t = z := by simp [c, ht0']
      have hc1 : c ⟨1, by omega⟩ = q ⟨i₁, by omega⟩ := by
        dsimp [c]; exact dite_eq_right (by intro h; simp at h; omega)
      rw [hc0, hc1]
      exact hi₁_adj.symm
    · by_cases ht_last : t.1 = k - 1
      · have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin k) =
            ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; rw [ht_last, show k - 1 + 1 = k by omega, Nat.mod_self])
        rw [hidx]
        have hct : c t = q ⟨i₂, by omega⟩ := by
          simp only [c, ht0, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        have hc0 : c ⟨0, by omega⟩ = z := by simp [c]
        rw [hct, hc0]
        exact hi₂_adj
      · have hlt : t.1 + 1 < k := by omega
        have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin k) =
            ⟨t.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hidx]
        have hct : c t = q ⟨i₁ + (t.1 - 1), by omega⟩ := by
          dsimp [c]; exact dite_eq_right ht0
        have hct1 : c ⟨t.1 + 1, hlt⟩ = q ⟨i₁ + (t.1 - 1) + 1, by omega⟩ := by
          simp only [c, show t.1 + 1 ≠ 0 by omega, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        rw [hct, hct1]
        have hstep := hq_adj ⟨i₁ + (t.1 - 1), by omega⟩
        convert hstep using 2
  refine ⟨k, hk4, c, ⟨hk4, hc_inj, hc_adj⟩, ⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_⟩
  · intro h; simp [Fin.ext_iff] at h
  · have hc0 : c ⟨0, by omega⟩ = z := by simp [c]
    have hc2 : c ⟨2, by omega⟩ = q ⟨j₀, by omega⟩ := by
      simp only [c, show (2 : ℕ) ≠ 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    rw [hc0, hc2]
    exact fun h => hj₀_nadj h.symm

private lemma walk_along_cycle_fwd {n k : ℕ} {G : SimpleGraph (Fin n)} (c : Fin k → Fin n)
    (hc : IsSimpleCycle G k c) (a : Fin k) (d : ℕ) :
    ∃ w : G.Walk (c a) (c ⟨(a.1 + d) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩),
      w.length = d ∧
      ∀ u ∈ w.support, ∃ s ≤ d,
        u = c ⟨(a.1 + s) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
  induction d with
  | zero =>
    have hidx : (⟨(a.1 + 0) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) = a :=
      Fin.ext (by dsimp; exact Nat.mod_eq_of_lt a.isLt)
    rw [hidx]
    refine ⟨.nil, rfl, fun u hu => ⟨0, le_rfl, ?_⟩⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  | succ d' ih =>
    obtain ⟨w', hlen', hsupp'⟩ := ih
    let a' : Fin k := ⟨(a.1 + d') % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
    have hadj : G.Adj (c a')
        (c ⟨(a.1 + (d' + 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩) := by
      have hstep := hc.2.2 a'
      have hidx : (⟨(a'.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a'.isLt)⟩ : Fin k) =
          ⟨(a.1 + (d' + 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
        ext; dsimp [a']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [hidx] at hstep
    refine ⟨w'.append (SimpleGraph.Walk.cons hadj .nil), ?_, ?_⟩
    · simp [hlen']
    · intro u hu
      rw [SimpleGraph.Walk.support_append] at hu
      rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨s, hs, hsu⟩ := hsupp' u h1
        exact ⟨s, Nat.le_succ_of_le hs, hsu⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.mem_singleton] at h2
        exact ⟨d' + 1, le_rfl, h2⟩

private lemma first_edge_mem_walk_along_cycle_fwd {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : Fin k → Fin n) (hc : IsSimpleCycle G k c) (a : Fin k) (d : ℕ) (hd : 1 ≤ d) :
    ∃ w : G.Walk (c a) (c ⟨(a.1 + d) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩),
      w.length = d ∧
      (∀ u ∈ w.support, ∃ s ≤ d,
        u = c ⟨(a.1 + s) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩) ∧
      s(c a, c ⟨(a.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩) ∈
        w.darts.map SimpleGraph.Dart.edge := by
  induction d with
  | zero => omega
  | succ d' ih =>
    by_cases hd0 : d' = 0
    · subst hd0
      have hidx : (⟨(a.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) =
          ⟨(a.1 + (0 + 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := rfl
      refine ⟨SimpleGraph.Walk.cons (hc.2.2 a) .nil, rfl, ?_, ?_⟩
      · intro u hu
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨0, by omega, by simp [Nat.mod_eq_of_lt a.isLt]⟩
        · exact ⟨1, by omega, rfl⟩
      · simp [SimpleGraph.Dart.edge]
    · obtain ⟨w', hlen', hsupp', hedge'⟩ := ih (by omega)
      let a' : Fin k := ⟨(a.1 + d') % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
      have hadj : G.Adj (c a')
          (c ⟨(a.1 + (d' + 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩) := by
        have hstep := hc.2.2 a'
        have hidx : (⟨(a'.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a'.isLt)⟩ : Fin k) =
            ⟨(a.1 + (d' + 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
          ext; dsimp [a']; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [hidx] at hstep
      refine ⟨w'.append (SimpleGraph.Walk.cons hadj .nil), by simp [hlen'], ?_, ?_⟩
      · intro u hu
        rw [SimpleGraph.Walk.support_append] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · obtain ⟨s, hs, hsu⟩ := hsupp' u h1
          exact ⟨s, Nat.le_succ_of_le hs, hsu⟩
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.tail_cons, List.mem_singleton] at h2
          exact ⟨d' + 1, le_rfl, h2⟩
      · rw [SimpleGraph.Walk.darts_append, List.map_append]
        exact List.mem_append_left _ hedge'

private def cycleDist (k : ℕ) (a b : Fin k) : ℕ :=
  min ((b.1 + k - a.1) % k) ((a.1 + k - b.1) % k)

private lemma cycleDist_symm (k : ℕ) (a b : Fin k) : cycleDist k a b = cycleDist k b a := by
  simp [cycleDist, min_comm]

private lemma cycleDist_le_dist_helper {n k : ℕ} {G : SimpleGraph (Fin n)}
    (c : Fin k → Fin n) (hc : IsSimpleCycle G k c) (a b : Fin k) :
    G.dist (c a) (c b) ≤ cycleDist k a b := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt a.isLt
  have hfwd : G.dist (c a) (c b) ≤ (b.1 + k - a.1) % k := by
    obtain ⟨w, hlen, _⟩ := walk_along_cycle_fwd c hc a ((b.1 + k - a.1) % k)
    have hidx : (⟨(a.1 + (b.1 + k - a.1) % k) % k, Nat.mod_lt _ hk0⟩ : Fin k) = b := by
      ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      by_cases hab : a.1 ≤ b.1
      · rw [show a.1 + (b.1 + k - a.1) = b.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt b.isLt]
      · rw [show a.1 + (b.1 + k - a.1) = b.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt b.isLt]
    simpa [hlen] using G.dist_le (w.copy rfl (congrArg c hidx))
  have hbwd : G.dist (c a) (c b) ≤ (a.1 + k - b.1) % k := by
    rw [G.dist_comm]
    obtain ⟨w, hlen, _⟩ := walk_along_cycle_fwd c hc b ((a.1 + k - b.1) % k)
    have hidx : (⟨(b.1 + (a.1 + k - b.1) % k) % k, Nat.mod_lt _ hk0⟩ : Fin k) = a := by
      ext; dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show b.1 + (a.1 + k - b.1) = a.1 + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt a.isLt]
    simpa [hlen] using G.dist_le (w.copy rfl (congrArg c hidx))
  exact le_min hfwd hbwd

private lemma fwd_mod_eq {k : ℕ} (a b : Fin k) :
    (b.1 + k - a.1) % k = if a.1 ≤ b.1 then b.1 - a.1 else k + b.1 - a.1 := by
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rw [show b.1 + k - a.1 = (b.1 - a.1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  · rw [show b.1 + k - a.1 = k + b.1 - a.1 by omega, Nat.mod_eq_of_lt (by omega)]

private lemma cycleDist_triangle (k : ℕ) (a t b : Fin k) :
    cycleDist k a b ≤ cycleDist k a t + cycleDist k t b := by
  dsimp [cycleDist]
  rw [fwd_mod_eq a b, fwd_mod_eq b a, fwd_mod_eq a t, fwd_mod_eq t a,
      fwd_mod_eq t b, fwd_mod_eq b t]
  split_ifs <;> omega

private lemma dist_eq_cycleDist_of_min_cycle {n k : ℕ} (G : SimpleGraph (Fin n))
    (hk : 4 ≤ k) (c : Fin k → Fin n) (hc : IsSimpleCycle G k c)
    (hind : IsInducedCycle G k c)
    (hmin : ∀ k', 4 ≤ k' → k' < k →
      ∀ c' : Fin k' → Fin n, IsSimpleCycle G k' c' → ∀ i j : Fin k', i ≠ j → G.Adj (c' i) (c' j)) :
    ∀ a b : Fin k, G.dist (c a) (c b) = cycleDist k a b := by
  classical
  intro a₀ b₀
  refine le_antisymm (cycleDist_le_dist_helper c hc a₀ b₀) ?_
  by_contra hlt
  push Not at hlt
  have hex_m : ∃ m : ℕ, ∃ (a b : Fin k) (w : G.Walk (c a) (c b)),
      w.IsPath ∧ w.length = m ∧ m < cycleDist k a b := by
    have hreach : G.Reachable (c a₀) (c b₀) := by
      obtain ⟨w, _, _⟩ := walk_along_cycle_fwd c hc a₀ ((b₀.1 + k - a₀.1) % k)
      have hidx : (⟨(a₀.1 + (b₀.1 + k - a₀.1) % k) % k,
          Nat.mod_lt _ (Nat.zero_lt_of_lt a₀.isLt)⟩ : Fin k) = b₀ := by
        ext; dsimp; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a₀.1 + (b₀.1 + k - a₀.1) = b₀.1 + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt b₀.isLt]
      exact (w.copy rfl (congrArg c hidx)).reachable
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    exact ⟨w.length, a₀, b₀, w, SimpleGraph.Walk.isPath_of_length_eq_dist w hw, rfl, by omega⟩
  let m : ℕ := Nat.find hex_m
  obtain ⟨a, b, w, hw_path, hwm, hm_lt⟩ := Nat.find_spec hex_m
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hle1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hnil : ∀ {u v : Fin n} (r : G.Walk u v), r.length = 0 → u = v := by
        rintro u v (_ | _) hr
        · rfl
        · simp at hr
      have hab : a = b := hc.2.1 (hnil w (by omega))
      subst hab
      simp [cycleDist] at hm_lt
    · have hadj1 : ∀ {u v : Fin n} (r : G.Walk u v), r.length = 1 → G.Adj u v := by
        rintro u v (_ | ⟨hadj, (_ | _)⟩) hr
        · simp at hr
        · exact hadj
        · simp at hr
      have hcyc := (hind.2.2 a b).mp (hadj1 w (by omega))
      have hd1 : cycleDist k a b ≤ 1 := by
        dsimp [cycleDist]
        rcases hcyc with h1' | h1'
        · refine min_le_of_left_le ?_
          rw [fwd_mod_eq]; have := a.isLt; have := b.isLt
          by_cases ha : a.1 + 1 < k
          · rw [Nat.mod_eq_of_lt ha] at h1'; split_ifs <;> omega
          · rw [show a.1 = k - 1 by omega, show k - 1 + 1 = k by omega, Nat.mod_self] at h1'
            split_ifs <;> omega
        · refine min_le_of_right_le ?_
          rw [fwd_mod_eq]; have := a.isLt; have := b.isLt
          by_cases hb : b.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hb] at h1'; split_ifs <;> omega
          · rw [show b.1 = k - 1 by omega, show k - 1 + 1 = k by omega, Nat.mod_self] at h1'
            split_ifs <;> omega
      omega
  have hd_ge3 : 3 ≤ cycleDist k a b := by omega
  have hdisj : ∀ z ∈ w.support, z ≠ c a → z ≠ c b → ∀ t : Fin k, z ≠ c t := by
    intro z hz hza hzb t hzt
    subst hzt
    let w₁ := w.takeUntil (c t) hz
    let w₂ := w.dropUntil (c t) hz
    have hspec : w₁.append w₂ = w := w.take_spec hz
    have hsum : w₁.length + w₂.length = m := by
      rw [← SimpleGraph.Walk.length_append, hspec, hwm]
    have hnil_eq : ∀ {u v : Fin n} (r : G.Walk u v), r.length = 0 → u = v := by
      rintro u v (_ | _) hr
      · rfl
      · simp at hr
    have hlen1_lt : w₁.length < m := by
      have hpos : 0 < w₂.length := by
        by_contra h0
        exact hzb (hnil_eq w₂ (by omega))
      omega
    have hlen2_lt : w₂.length < m := by
      have hpos : 0 < w₁.length := by
        by_contra h0
        exact hza (hnil_eq w₁ (by omega)).symm
      omega
    have htri := cycleDist_triangle k a t b
    by_cases h1 : w₁.length < cycleDist k a t
    · exact Nat.find_min hex_m hlen1_lt ⟨a, t, w₁, hw_path.takeUntil hz, rfl, h1⟩
    · have h2 : w₂.length < cycleDist k t b := by omega
      exact Nat.find_min hex_m hlen2_lt ⟨t, b, w₂, hw_path.dropUntil hz, rfl, h2⟩
  wlog hdir : (b.1 + k - a.1) % k ≤ (a.1 + k - b.1) % k generalizing a b w
  · refine this b a w.reverse hw_path.reverse (by simpa using hwm)
      (by rwa [cycleDist_symm]) (by rwa [cycleDist_symm])
      (fun z hz hzb hza t hzt => ?_) (by omega)
    exact hdisj z (by simpa using hz) hza hzb t hzt
  let d : ℕ := (b.1 + k - a.1) % k
  have hd_eq : cycleDist k a b = d := min_eq_left hdir
  have hd_le : 2 * d ≤ k := by
    have : (b.1 + k - a.1) % k + (a.1 + k - b.1) % k = k := by
      have := a.isLt; have := b.isLt
      by_cases hab : a.1 = b.1
      · have : a = b := Fin.ext hab
        subst this
        simp [cycleDist] at hd_ge3
      · by_cases hlt_ab : a.1 < b.1
        · rw [show b.1 + k - a.1 = (b.1 - a.1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [show a.1 + k - b.1 = (a.1 - b.1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    omega
  have hb_mod : (a.1 + d) % k = b.1 := by
    dsimp [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show a.1 + (b.1 + k - a.1) = b.1 + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.isLt]
  let L : ℕ := m + d
  have hL4 : 4 ≤ L := by omega
  have hLk : L < k := by omega
  have hw_supp_len : w.support.length = m + 1 := by rw [w.length_support, hwm]
  let c' : Fin L → Fin n := fun t =>
    if ht : t.1 ≤ m then w.support[t.1]'(by omega)
    else c ⟨(a.1 + (m + d - t.1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  have hw0 : w.support[0]'(by rw [hw_supp_len]; omega) = c a := walk_support_get_zero w
  have hwm_pt : w.support[m]'(by rw [hw_supp_len]; omega) = c b := by
    have hlast := walk_support_get_length w
    simpa [hwm] using hlast
  have hadd_mod_inj : ∀ x y : ℕ, x < k → y < k → (a.1 + x) % k = (a.1 + y) % k → x = y := by
    intro x y hx hy hxy
    have ha := a.isLt
    by_cases hax : a.1 + x < k <;> by_cases hay : a.1 + y < k
    · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_of_lt hay] at hxy; omega
    · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hxy; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hay] at hxy; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
  have hcross_inj : ∀ (t₁ t₂ : Fin L) (h1 : t₁.1 ≤ m), ¬ (t₂.1 ≤ m) →
      w.support[t₁.1]'(by rw [hw_supp_len]; omega) =
        c ⟨(a.1 + (m + d - t₂.1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ → False := by
    intro t₁ t₂ h1 h2 ht_eq
    have ht1_lt : t₁.1 < w.support.length := by rw [hw_supp_len]; omega
    have ht1_mem : w.support[t₁.1]'ht1_lt ∈ w.support := List.getElem_mem ht1_lt
    have hnodup := hw_path.support_nodup
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have h0_lt : 0 < w.support.length := by rw [hw_supp_len]; omega
    have hne_a : w.support[t₁.1]'ht1_lt ≠ c a := by
      intro heq_a
      have h0 := Fin.mk.inj (@hinj ⟨t₁.1, ht1_lt⟩ ⟨0, h0_lt⟩ (heq_a.trans hw0.symm))
      have ht1_0 : t₁.1 = 0 := h0
      have h_eq' : c a =
          c ⟨(a.1 + (m + d - t₂.1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
        rw [← heq_a, ht_eq]
      have hidx := hc.2.1 h_eq'
      simp only [Fin.ext_iff] at hidx
      have hmod0 : (a.1 + 0) % k = (a.1 + (m + d - t₂.1)) % k := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]; exact hidx
      have := hadd_mod_inj 0 (m + d - t₂.1) (by omega) (by omega) hmod0
      omega
    have hne_b : w.support[t₁.1]'(by omega) ≠ c b := by
      intro heq_b
      have h_eq' : c b =
          c ⟨(a.1 + (m + d - t₂.1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
        rw [← heq_b, ht_eq]
      have hidx := hc.2.1 h_eq'
      simp only [Fin.ext_iff] at hidx
      have hmodd : (a.1 + d) % k = (a.1 + (m + d - t₂.1)) % k := by
        rw [hb_mod]; exact hidx
      have := hadd_mod_inj d (m + d - t₂.1) (by omega) (by omega) hmodd
      omega
    exact hdisj _ ht1_mem hne_a hne_b _ ht_eq
  have hc'_inj : Function.Injective c' := by
    intro t₁ t₂ ht_eq
    by_cases h1 : t₁.1 ≤ m <;> by_cases h2 : t₂.1 ≤ m
    · simp only [c', h1, ↓reduceDIte, h2] at ht_eq
      have hinj := List.nodup_iff_injective_getElem.mp hw_path.support_nodup
      exact Fin.ext (Fin.mk.inj
        (@hinj ⟨t₁.1, by rw [hw_supp_len]; omega⟩ ⟨t₂.1, by rw [hw_supp_len]; omega⟩ ht_eq))
    · simp only [c', h1, ↓reduceDIte, h2] at ht_eq
      exact absurd ht_eq (hcross_inj t₁ t₂ h1 h2)
    · simp only [c', h1, ↓reduceDIte, h2] at ht_eq
      exact absurd ht_eq.symm (hcross_inj t₂ t₁ h2 h1)
    · simp only [c', h1, ↓reduceDIte, h2] at ht_eq
      have hidx := hc.2.1 ht_eq
      simp only [Fin.ext_iff] at hidx
      have := hadd_mod_inj (m + d - t₁.1) (m + d - t₂.1) (by omega) (by omega) hidx
      ext; omega
  have hc'_adj : ∀ t : Fin L,
      G.Adj (c' t) (c' ⟨(t.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩) := by
    intro t
    by_cases ht_last : t.1 = L - 1
    · have hidx : (⟨(t.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin L) =
          ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; rw [ht_last, show L - 1 + 1 = L by omega, Nat.mod_self])
      rw [hidx]
      have hct : c' t = c ⟨(a.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
        simp only [c', show ¬ t.1 ≤ m by omega, ↓reduceDIte]
        congr 1; ext; dsimp; rw [ht_last, show m + d - (L - 1) = 1 by omega]
      have hc0' : c' ⟨0, by omega⟩ = c a := by simp [c', hw0]
      rw [hct, hc0']
      exact (hc.2.2 a).symm
    · have hlt : t.1 + 1 < L := by omega
      have hidx : (⟨(t.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩ : Fin L) =
          ⟨t.1 + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hidx]
      by_cases ht_m : t.1 < m
      · have h1 : t.1 ≤ m := by omega
        have h2 : t.1 + 1 ≤ m := by omega
        simp only [c', h1, ↓reduceDIte, h2]
        exact walk_get_adj w t.1 (by omega)
      · by_cases ht_eq_m : t.1 = m
        · have h1 : t.1 ≤ m := by omega
          have h2 : ¬ (t.1 + 1 ≤ m) := by omega
          simp only [c', h1, ↓reduceDIte, h2]
          have htb : w.support[t.1]'(by omega) = c b := by
            simp only [ht_eq_m, hwm_pt]
          rw [htb]
          have hidx_k : (⟨(a.1 + (m + d - (t.1 + 1))) % k,
              Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) =
              ⟨(a.1 + (d - 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
            ext; dsimp; rw [show m + d - (t.1 + 1) = d - 1 by omega]
          rw [hidx_k]
          have hstep := hc.2.2 ⟨(a.1 + (d - 1)) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
          have hstep_idx : (⟨((a.1 + (d - 1)) % k + 1) % k,
              Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) = b := by
            ext; dsimp
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                show a.1 + (d - 1) + 1 = a.1 + d by omega, hb_mod]
          rw [hstep_idx] at hstep
          exact hstep.symm
        · have h1 : ¬ (t.1 ≤ m) := by omega
          have h2 : ¬ (t.1 + 1 ≤ m) := by omega
          simp only [c', h1, ↓reduceDIte, h2]
          let s : ℕ := m + d - (t.1 + 1)
          have hs_idx : (⟨(a.1 + (m + d - t.1)) % k,
              Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ : Fin k) =
              ⟨((a.1 + s) % k + 1) % k,
              Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
            ext; dsimp [s]
            conv_rhs =>
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show a.1 + (m + d - (t.1 + 1)) + 1 = a.1 + (m + d - t.1) by omega]
          rw [hs_idx]
          exact (hc.2.2 ⟨(a.1 + s) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩).symm
  have hnot_adj : ¬ G.Adj (c' ⟨0, by omega⟩) (c' ⟨m, by omega⟩) := by
    have hc0' : c' ⟨0, by omega⟩ = c a := by simp [c', hw0]
    have hcm' : c' ⟨m, by omega⟩ = c b := by simp [c', hwm_pt]
    rw [hc0', hcm', hind.2.2 a b]
    rintro (h1 | h1)
    · have : cycleDist k a b ≤ 1 := by
        dsimp [cycleDist]
        refine min_le_of_left_le ?_
        have := a.isLt; have := b.isLt
        by_cases ha : a.1 + 1 < k
        · rw [Nat.mod_eq_of_lt ha] at h1
          rw [show b.1 + k - a.1 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have ha_eq : a.1 = k - 1 := by omega
          rw [ha_eq, show k - 1 + 1 = k by omega, Nat.mod_self] at h1
          rw [show b.1 + k - a.1 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    · have : cycleDist k a b ≤ 1 := by
        dsimp [cycleDist]
        refine min_le_of_right_le ?_
        have := a.isLt; have := b.isLt
        by_cases hb : b.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hb] at h1
          rw [show a.1 + k - b.1 = 1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hb_eq : b.1 = k - 1 := by omega
          rw [hb_eq, show k - 1 + 1 = k by omega, Nat.mod_self] at h1
          rw [show a.1 + k - b.1 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
  exact hnot_adj (hmin L hL4 hLk c' ⟨hL4, hc'_inj, hc'_adj⟩ ⟨0, by omega⟩ ⟨m, by omega⟩
    (by intro h; simp [Fin.ext_iff] at h; omega))

private lemma clique_blocks_of_szegedIndexOfGraph_eq_wienerIndex {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (heq : szegedIndexOfGraph G = wienerIndex G Finset.univ) :
    ∀ B : Set (Fin n), IsBlockVertexSet G B → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y := by
  classical
  intro B hB x₀ hx₀ y₀ hy₀ hxy₀
  by_contra hnadj₀
  have hex : ∃ k : ℕ, 4 ≤ k ∧ ∃ c : Fin k → Fin n,
      IsSimpleCycle G k c ∧ ∃ i j : Fin k, i ≠ j ∧ ¬ G.Adj (c i) (c j) :=
    exists_nonclique_simple_cycle_of_nonclique_block G hG heq hB hx₀ hy₀ hxy₀ hnadj₀
  let k : ℕ := Nat.find hex
  obtain ⟨hk4, c, hc, hnonclique⟩ := Nat.find_spec hex
  have hmin : ∀ k', 4 ≤ k' → k' < k →
      ∀ c' : Fin k' → Fin n, IsSimpleCycle G k' c' →
      ∀ i j : Fin k', i ≠ j → G.Adj (c' i) (c' j) := by
    intro k' hk' hlt' c' hc' i' j' hij'
    by_contra hnadj'
    exact Nat.find_min hex hlt' ⟨hk', c', hc', i', j', hij', hnadj'⟩
  have hind := isInducedCycle_of_min_nonclique_simple_cycle G hG heq k hk4 c hc hnonclique hmin
  have hdist_eq := dist_eq_cycleDist_of_min_cycle G hk4 c hc hind hmin
  let m : ℕ := k / 2
  let x : Fin n := c ⟨0, by omega⟩
  let y : Fin n := c ⟨m, by omega⟩
  have hm_ge2 : 2 ≤ m := by omega
  have hd_xy : G.dist x y = m := by
    rw [hdist_eq ⟨0, by omega⟩ ⟨m, by omega⟩]
    dsimp [cycleDist]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        show 0 + Nat.find hex - m = k - m by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨w₁, hw₁_len, hw₁_supp⟩ := walk_along_cycle_fwd c hc ⟨0, by omega⟩ m
  have hw₁_idx : (⟨(0 + m) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨m, by omega⟩ :=
    Fin.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
  let w₁' : G.Walk x y := w₁.copy rfl (congrArg c hw₁_idx)
  have hw₁'_len : w₁'.length = G.dist x y := by rw [hd_xy, SimpleGraph.Walk.length_copy, hw₁_len]
  by_cases heven : k = 2 * m
  · obtain ⟨w₂_rev, hw₂_len, hw₂_supp⟩ := walk_along_cycle_fwd c hc ⟨m, by omega⟩ m
    have hw₂_idx : (⟨(m + m) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; rw [show m + m = k by omega, Nat.mod_self])
    let w₂ : G.Walk x y := (w₂_rev.copy rfl (congrArg c hw₂_idx)).reverse
    have hw₂_len' : w₂.length = G.dist x y := by
      dsimp [w₂]; rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hd_xy, hw₂_len]
    have hedge_w1 : s(x, c ⟨1, by omega⟩) ∈ w₁'.darts.map SimpleGraph.Dart.edge := by
      obtain ⟨w₁e, hw₁e_len, _, hw₁e_edge⟩ :=
        first_edge_mem_walk_along_cycle_fwd c hc ⟨0, by omega⟩ m (by omega)
      let w₁e' : G.Walk x y := w₁e.copy rfl (congrArg c hw₁_idx)
      have hw₁e'_len : w₁e'.length = G.dist x y := by
        rw [hd_xy, SimpleGraph.Walk.length_copy, hw₁e_len]
      have hidx1 : (⟨(0 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨1, by omega⟩ :=
        Fin.ext (by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega))
      have h_mem : s(x, c ⟨1, by omega⟩) ∈ w₁e'.darts.map SimpleGraph.Dart.edge := by
        dsimp only [w₁e', x]
        rw [SimpleGraph.Walk.darts_copy]
        convert hw₁e_edge
        exact (Nat.mod_eq_of_lt (by omega : 1 < Nat.find hex)).symm
      rw [List.mem_map] at h_mem
      obtain ⟨d, hd_e, hed⟩ := h_mem
      have hd_w1 := geodetic_edges_of_eq G hG heq w₁e' w₁' hw₁e'_len hw₁'_len d hd_e
      rwa [hed] at hd_w1
    rw [List.mem_map] at hedge_w1
    obtain ⟨d, hd_w1, hed⟩ := hedge_w1
    have hedge_w2 := geodetic_edges_of_eq G hG heq w₁' w₂ hw₁'_len hw₂_len' d hd_w1
    rw [hed, List.mem_map] at hedge_w2
    obtain ⟨d₂, hd₂_w2, hed₂⟩ := hedge_w2
    have hc1_mem : c ⟨1, by omega⟩ ∈ w₂.support := by
      have : c ⟨1, by omega⟩ = d₂.fst ∨ c ⟨1, by omega⟩ = d₂.snd := by
        have h1 : c ⟨1, by omega⟩ ∈ d₂.edge := by rw [hed₂]; simp
        rcases d₂ with ⟨⟨a', b'⟩, _⟩
        simpa [SimpleGraph.Dart.edge] using h1
      rcases this with h | h <;> rw [h]
      · exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts w₂ hd₂_w2
      · exact SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts w₂ hd₂_w2
    have hc1_rev : c ⟨1, by omega⟩ ∈ w₂_rev.support := by
      dsimp [w₂] at hc1_mem
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_copy] at hc1_mem
      exact hc1_mem
    obtain ⟨s, hs, hsu⟩ := hw₂_supp (c ⟨1, by omega⟩) hc1_rev
    have hidx_eq := hc.2.1 hsu
    simp only [Fin.ext_iff] at hidx_eq
    have : 1 = (m + s) % k := hidx_eq
    by_cases hms : m + s < k
    · rw [Nat.mod_eq_of_lt hms] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  · have hk_odd : k = 2 * m + 1 := by omega
    let u : Fin n := c ⟨m + 1, by omega⟩
    let v : Fin n := c ⟨m + 2, by omega⟩
    have huv : G.Adj u v := by
      have hstep := hc.2.2 ⟨m + 1, by omega⟩
      have hidx : (⟨(m + 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨m + 2, by omega⟩ :=
        Fin.ext (by dsimp; rw [show m + 1 + 1 = m + 2 by omega, Nat.mod_eq_of_lt (by omega)])
      rwa [hidx] at hstep
    have hdx_u : G.dist x u = m := by
      rw [hdist_eq ⟨0, by omega⟩ ⟨m + 1, by omega⟩]
      dsimp [cycleDist]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show 0 + Nat.find hex - (m + 1) = m by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    have hdx_v : G.dist x v = m - 1 := by
      rw [hdist_eq ⟨0, by omega⟩ ⟨m + 2, by omega⟩]
      dsimp [cycleDist]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show 0 + Nat.find hex - (m + 2) = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      omega
    have hdy_u : G.dist y u = 1 := by
      rw [hdist_eq ⟨m, by omega⟩ ⟨m + 1, by omega⟩]
      dsimp [cycleDist]
      rw [show m + 1 + Nat.find hex - m = 1 + Nat.find hex by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show m + Nat.find hex - (m + 1) = 2 * m by omega,
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hdy_v : G.dist y v = 2 := by
      rw [hdist_eq ⟨m, by omega⟩ ⟨m + 2, by omega⟩]
      dsimp [cycleDist]
      rw [show m + 2 + Nat.find hex - m = 2 + Nat.find hex by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), show m + Nat.find hex - (m + 2) = 2 * m - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hedge : s(u, v) ∈ w₁'.darts.map SimpleGraph.Dart.edge := by
      rcases lt_trichotomy x y with hxy | hxy | hyx
      · rcases lt_or_gt_of_ne huv.ne with huv_lt | hvu_lt
        · have he : (u, v) ∈ separatingEdges G x y := by
            rw [separatingEdges, Finset.mem_filter]
            dsimp only
            exact ⟨Finset.mem_univ _, ⟨huv_lt, huv⟩, Or.inr ⟨by omega, by omega⟩⟩
          exact mem_walk_edges_of_separating_eq G hG heq hxy w₁' hw₁'_len he
        · have he : (v, u) ∈ separatingEdges G x y := by
            rw [separatingEdges, Finset.mem_filter]
            dsimp only
            exact ⟨Finset.mem_univ _, ⟨hvu_lt, huv.symm⟩, Or.inl ⟨by omega, by omega⟩⟩
          have hm := mem_walk_edges_of_separating_eq G hG heq hxy w₁' hw₁'_len he
          rwa [Sym2.eq_swap] at hm
      · exact absurd (hc.2.1 hxy) (by simp [Fin.ext_iff]; omega)
      · have hw₁'_rev : w₁'.reverse.length = G.dist y x := by
          rw [SimpleGraph.Walk.length_reverse, G.dist_comm]; exact hw₁'_len
        have hm_rev : s(u, v) ∈ w₁'.reverse.darts.map SimpleGraph.Dart.edge := by
          rcases lt_or_gt_of_ne huv.ne with huv_lt | hvu_lt
          · have he : (u, v) ∈ separatingEdges G y x := by
              rw [separatingEdges, Finset.mem_filter]
              dsimp only
              exact ⟨Finset.mem_univ _, ⟨huv_lt, huv⟩, Or.inl ⟨by omega, by omega⟩⟩
            exact mem_walk_edges_of_separating_eq G hG heq hyx w₁'.reverse hw₁'_rev he
          · have he : (v, u) ∈ separatingEdges G y x := by
              rw [separatingEdges, Finset.mem_filter]
              dsimp only
              exact ⟨Finset.mem_univ _, ⟨hvu_lt, huv.symm⟩, Or.inr ⟨by omega, by omega⟩⟩
            have hm := mem_walk_edges_of_separating_eq G hG heq hyx w₁'.reverse hw₁'_rev he
            rwa [Sym2.eq_swap] at hm
        rw [SimpleGraph.Walk.darts_reverse, List.mem_map] at hm_rev
        obtain ⟨d', hd', hed'⟩ := hm_rev
        rw [List.mem_reverse, List.mem_map] at hd'
        obtain ⟨d'', hd'', rfl⟩ := hd'
        rw [← hed', SimpleGraph.Dart.edge_symm]
        exact List.mem_map_of_mem hd''
    rw [List.mem_map] at hedge
    obtain ⟨d, hd_w1, hed⟩ := hedge
    have hu_mem : u ∈ w₁'.support := by
      have : u = d.fst ∨ u = d.snd := by
        have h1 : u ∈ d.edge := by rw [hed]; simp
        rcases d with ⟨⟨a', b'⟩, _⟩
        simpa [SimpleGraph.Dart.edge] using h1
      rcases this with h | h <;> rw [h]
      · exact SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts w₁' hd_w1
      · exact SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts w₁' hd_w1
    have hu_mem' : u ∈ w₁.support := by
      simpa [w₁'] using hu_mem
    obtain ⟨s, hs, hsu⟩ := hw₁_supp u hu_mem'
    have hidx_eq := hc.2.1 hsu
    simp only [Fin.ext_iff] at hidx_eq
    have hmod : (0 + s) % k = s := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hidx_eq
    omega

/-- **Klavžar–Rajapakse–Gutman Szeged–Wiener theorem.** Let $G$ be a finite connected simple
graph on the vertex set $\{0, \dots, n - 1\}$, so that $n \ge 1$, with path distance $d$. For an
edge $uv$ let $n_u(uv)$ be the number of vertices $w$ with $d(w, u) < d(w, v)$, so that vertices
at equal distance from $u$ and $v$ are counted in neither $n_u(uv)$ nor $n_v(uv)$. Then the
Szeged index $\operatorname{Sz}(G) = \sum_{uv \in E(G)} n_u(uv)\, n_v(uv)$ and the Wiener index
$W(G) = \sum_{\{x, y\}} d(x, y)$, the sum over unordered pairs of distinct vertices, satisfy
$\operatorname{Sz}(G) \ge W(G)$, with equality if and only if every block of $G$ is a complete
graph.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 11, p. 345), crediting the inequality to S. Klavžar, A. Rajapakse and I. Gutman (1996)
and the characterization of equality to A. A. Dobrynin and I. Gutman (1995). -/
public theorem wienerIndex_le_szegedIndexOfGraph (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.Connected) :
    wienerIndex G Finset.univ ≤ szegedIndexOfGraph G ∧
      (szegedIndexOfGraph G = wienerIndex G Finset.univ ↔
        ∀ B : Set (Fin n), IsBlockVertexSet G B → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) := by
  refine ⟨wienerIndex_le_szegedIndexOfGraph_aux G hG, ?_⟩
  exact ⟨clique_blocks_of_szegedIndexOfGraph_eq_wienerIndex G hG,
         szegedIndexOfGraph_eq_wienerIndex_of_clique_blocks G hG⟩

/-- **Szeged and Wiener indices agree on trees.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, the Szeged index $\operatorname{Sz}(T)$ equals the Wiener index $W(T)$.

Source: M. Knor, R. Škrekovski and A. Tepeh, *Mathematical aspects of Wiener index*, Ars
Mathematica Contemporanea 11 (2016) 327–352, https://doi.org/10.26493/1855-3974.795.ebf
(Section 2, p. 329). -/
public theorem szegedIndexOfGraph_eq_wienerIndex_of_isTree (n : ℕ)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree) :
    szegedIndexOfGraph T = wienerIndex T Finset.univ := by
  refine (wienerIndex_le_szegedIndexOfGraph n T hT.connected).2.mpr ?_
  intro B hB x hx y hy hxy
  by_contra hnadj
  obtain ⟨p, hp⟩ := (hT.connected x y).exists_isPath
  rcases p with _ | ⟨h1, p₁⟩
  · exact hxy rfl
  rcases p₁ with _ | ⟨h2, p₂⟩
  · exact hnadj h1
  rename_i z w
  have hz_supp : z ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 p₂)).support := by simp
  have hzB : z ∈ B :=
    walk_mem_block hB hx hy (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 p₂)) hp z hz_supp
  have hxz : x ≠ z := h1.ne
  have hyz : y ≠ z := by
    intro h
    have hmem : z ∈ p₂.support := h ▸ p₂.end_mem_support
    have hnd := hp.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.2.1 hmem
  have hBz_conn := hB.1.2 z hzB ⟨x, hx, hxz⟩
  obtain ⟨q⟩ := hBz_conn ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  let toT : T.induce (B \ {z}) →g T := ⟨Subtype.val, fun h => h⟩
  let q' : T.Walk x y := q.map toT
  let qp := q'.toPath
  have hqp_ne : qp.val ≠ SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 p₂) := by
    intro heq_p
    have hz_qp : z ∈ qp.val.support := by rw [heq_p]; exact hz_supp
    have hz_q' : z ∈ q'.support := q'.support_toPath_subset_support hz_qp
    rw [SimpleGraph.Walk.support_map] at hz_q'
    rcases List.mem_map.mp hz_q' with ⟨u, _, hu_eq⟩
    exact u.2.2 hu_eq
  exact hqp_ne (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path x y).elim qp ⟨_, hp⟩))

end BlockGraphEquality

end WantedExt.Chemistry.ChemicalGraphTheory
