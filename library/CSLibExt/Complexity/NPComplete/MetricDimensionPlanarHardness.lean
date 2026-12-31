/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricDimensionPlanarMemNP
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CubicTile.DenseGrid
import CSLibExt.Complexity.NPComplete.CubicTile.GridGraph
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.TreeResolvingSet
import MathlibExt.GraphTheory.HamiltonianBook.Drawing

/-!
# SAT reduces to METRIC DIMENSION on planar graphs

This module proves `satDec_polyManyOneRed_metricDimensionPlanar`: a polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`) to METRIC DIMENSION on planar graphs
(`metricDimensionPlanarDec`). The reduction and its proof are formalized here.

* **Source graph.** `CubicTile` writes a formula as a cubic graph with `N` vertices: a cycle and a
  perfect matching whose chords are drawn on two pages. The graph has an independent set reaching
  a fixed threshold exactly when the formula is satisfiable.
* **Output graph.** Each vertex of the cubic graph is replaced by a cluster of 16 vertices: a
  center and, for each of its three edges, an arm, a tip, a hub and two leaves. `Rule` lists the
  edges. The output graph has a resolving set of at most `3 * N + c` vertices exactly when the
  cubic graph has a vertex cover of at most `c` vertices (`resolving_iff`).
* **Planarity.** In the order of their numbers, the vertices of the output graph form the spine of
  a two-page book (`no_cross`), so `HamiltonianBook.planar_of_book` applies.
* **Running time.** Two nested loops write the edge list, with a polynomial-time test for each pair
  of vertex numbers (`polyLink`).

For the underlying NP-hardness result in the literature:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT61] METRIC DIMENSION;
J. Díaz, O. Pottonen, M. Serna and E. J. van Leeuwen, "Complexity of metric dimension on planar
graphs", Journal of Computer and System Sciences 83(1) (2017), 132-158,
doi:10.1016/j.jcss.2016.06.006 (arXiv:1107.2256), Theorem 3.6.
This module makes no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar

open SimpleGraph Finset CubicTile

/-! ### The web of a cubic graph

This part is about any cubic graph with a cyclic order of the edges at each vertex. It is given by
its half-edges `(v, k)` with `k : Fin 3`, where `k + 1` follows `k` in the order at `v`, and by the
relation `Opp` between the two halves of each edge. -/

/-- The sixteen kinds of vertices that replace one vertex of a cubic graph. -/
private inductive Piece
  | center
  | arm (k : Fin 3)
  | tip (k : Fin 3)
  | hub (k : Fin 3)
  | leaf (b : Bool) (k : Fin 3)
  deriving DecidableEq

open Piece

/-- Adjacency from a piece at `v` to a piece at `w`, in one of the two directions: `same` says that
`v = w`, and `opp k l` says that `(v, k)` and `(w, l)` are the two halves of an edge. -/
private def Rule (same : Prop) (opp : Fin 3 → Fin 3 → Prop) : Piece → Piece → Prop
  | center, arm _ => same
  | arm k, tip l => same ∧ k = l
  | hub k, arm l => same ∧ (l = k ∨ l = k + 1)
  | hub k, tip l => (same ∧ k = l) ∨ opp k l
  | hub k, hub l => opp (k + 1) l
  | hub k, leaf _ l => same ∧ k = l
  | _, _ => False

private theorem turns : ∀ j k : Fin 3, k + 2 + 1 = k ∧ k + 1 + 2 = k ∧ k ≠ k + 2 ∧
    (j ≠ k → j = k + 1 ∨ j = k + 2) ∧
    ((k = j ∨ k = j + 2) → (k + 2 = j ∨ k + 2 = j + 2) → j = k) := by decide

section Web

variable {V : Type} {Opp : V × Fin 3 → V × Fin 3 → Prop}

private def Link (Opp : V × Fin 3 → V × Fin 3 → Prop) (x y : V × Piece) : Prop :=
  Rule (x.1 = y.1) (fun k l => Opp (x.1, k) (y.1, l)) x.2 y.2

/-- `Opp` is a perfect matching of the half-edges that joins no vertex to itself. -/
private structure Paired (Opp : V × Fin 3 → V × Fin 3 → Prop) : Prop where
  total : ∀ d, ∃ e, Opp d e
  symm : ∀ {d e}, Opp d e → Opp e d
  unique : ∀ {d e f}, Opp d e → Opp d f → e = f
  apart : ∀ {d e}, Opp d e → d.1 ≠ e.1

private abbrev web (Opp : V × Fin 3 → V × Fin 3 → Prop) : SimpleGraph (V × Piece) :=
  fromRel (Link Opp)

variable {v w : V} {k l : Fin 3} {b : Bool} {x y z : V × Piece} {S : Finset (V × Piece)}

private theorem adj_center : (web Opp).Adj (v, center) y ↔ ∃ k, y = (v, arm k) := by
  rcases y with ⟨w, _ | l | l | l | ⟨b, l⟩⟩ <;> simp [web, Link, Rule, eq_comm]

private theorem adj_arm : (web Opp).Adj (v, arm k) y ↔
    y = (v, center) ∨ y = (v, tip k) ∨ y = (v, hub k) ∨ y = (v, hub (k + 2)) := by
  have h (l : Fin 3) : (k = l ∨ k = l + 1) ↔ (k = l ∨ k + 2 = l) := by revert k l; decide
  rcases y with ⟨w, _ | l | l | l | ⟨b, l⟩⟩ <;> simp [web, Link, Rule, eq_comm, h, and_or_left]

private theorem adj_tip (hp : Paired Opp) : (web Opp).Adj (v, tip k) y ↔
    y = (v, arm k) ∨ y = (v, hub k) ∨ ∃ e, Opp (v, k) e ∧ y = (e.1, hub e.2) := by
  have hs {d e} : Opp d e ↔ Opp e d := ⟨hp.symm, hp.symm⟩
  rcases y with ⟨w, _ | l | l | l | ⟨b, l⟩⟩ <;>
    simp [web, Link, Rule, eq_comm, hs (d := (w, _))]

private theorem adj_leaf : (web Opp).Adj (v, leaf b k) y ↔ y = (v, hub k) := by
  rcases y with ⟨w, _ | l | l | l | ⟨b, l⟩⟩ <;> simp [web, Link, Rule, eq_comm]

private theorem tip_hub (hp : Paired Opp) : (web Opp).Adj (v, tip k) (w, hub l) ↔
    (v = w ∧ k = l) ∨ Opp (v, k) (w, l) := by
  simp only [adj_tip hp, Prod.mk.injEq, reduceCtorEq, and_false, false_or, hub.injEq]
  refine or_congr (by simp only [eq_comm]) ⟨?_, fun h => ⟨_, h, rfl, rfl⟩⟩
  rintro ⟨⟨_, _⟩, h, rfl, rfl⟩
  exact h

private theorem hub_tip (hp : Paired Opp) (ho : Opp (v, k) (w, l)) :
    (web Opp).Adj (v, hub k) (w, tip l) :=
  ((tip_hub hp).mpr (.inr (hp.symm ho))).symm

private theorem hub_hub (hp : Paired Opp) (ho : Opp (v, k) (w, l)) :
    (web Opp).Adj (v, hub (k + 2)) (w, hub l) := by
  simp only [web, fromRel_adj, Link, Rule, (turns k k).1, ho, true_or, and_true]
  exact fun h => hp.apart ho (Prod.mk.inj h).1

private theorem dist_step (hc : (web Opp).Connected) {n : ℕ} (h : (web Opp).Adj x z)
    (hd : (web Opp).dist z y ≤ n) : (web Opp).dist x y ≤ n + 1 := by
  have := hc.dist_triangle (u := x) (v := z) (w := y)
  rw [dist_eq_one_iff_adj.mpr h] at this
  omega

/-- In a connected web, a leaf is one step further than its hub from every vertex but itself. -/
private theorem dist_leaf (hc : (web Opp).Connected) (hy : y ≠ (v, leaf b k)) :
    (web Opp).dist y (v, leaf b k) = (web Opp).dist y (v, hub k) + 1 := by
  rw [dist_comm, dist_comm (u := y)]
  apply le_antisymm (dist_step hc (adj_leaf.mpr rfl) le_rfl)
  obtain ⟨p, hl⟩ := hc.exists_walk_length_eq_dist (v, leaf b k) y
  rw [← hl]
  cases p with
  | nil => exact (hy rfl).elim
  | cons h p =>
    obtain rfl := adj_leaf.mp h
    simpa using dist_le p

/-! #### Resolving sets give vertex covers -/

/-- The center, the arm and the tip at the half-edge `(v, k)`. -/
private def Near (v : V) (k : Fin 3) (x : V × Piece) : Prop :=
  x = (v, center) ∨ x = (v, arm k) ∨ x = (v, tip k)

/-- If `Opp` is paired and its web is connected, a vertex outside the two halves of an edge is at
most as far from one tip of the edge as from the other. Exchanging the halves gives equality. -/
private theorem far_le (hp : Paired Opp) (hc : (web Opp).Connected) (ho : Opp (v, k) (w, l))
    (hx : ¬Near v k x) (hx' : ¬Near w l x) :
    (web Opp).dist x (w, tip l) ≤ (web Opp).dist x (v, tip k) := by
  obtain ⟨p, hl⟩ := hc.exists_walk_length_eq_dist x (v, tip k)
  rw [← hl]
  clear hl
  have h₁ := hub_tip hp ho
  have h₂ := hub_hub hp ho
  have h₃ : (web Opp).Adj (w, hub l) (w, tip l) := ((tip_hub hp).mpr (.inl ⟨rfl, rfl⟩)).symm
  have h₄ : (web Opp).Adj (w, arm l) (w, tip l) := adj_arm.mpr (.inr (.inl rfl))
  have h₅ : (web Opp).Adj (w, center) (w, arm l) := adj_center.mpr ⟨l, rfl⟩
  have one {y} (h : (web Opp).Adj y (w, tip l)) : (web Opp).dist y (w, tip l) ≤ 1 :=
    (dist_eq_one_iff_adj.mpr h).le
  generalize hz : (v, tip k) = z at p
  induction p with
  | nil => exact (hx (.inr (.inr hz.symm))).elim
  | @cons x y z h p ih =>
    subst hz
    rw [Walk.length_cons]
    have pos (hn : y ≠ (v, tip k)) : 1 ≤ p.length :=
      (hc.pos_dist_of_ne hn).trans_le (dist_le p)
    have two (hn : y ≠ (v, tip k)) (ha : ¬(web Opp).Adj y (v, tip k)) : 2 ≤ p.length :=
      (hc.one_lt_dist_of_ne_of_not_adj hn ha).trans_le (dist_le p)
    by_cases hy : Near v k y
    · rcases hy with rfl | rfl | rfl
      · obtain ⟨j, rfl⟩ := adj_center.mp h.symm
        have := two (by simp) (fun h => by simpa using adj_center.mp h)
        rcases (turns j k).2.2.2.1 (by rintro rfl; exact hx (.inr (.inl rfl))) with rfl | rfl
        · have := dist_step hc (adj_arm.mpr (.inr (.inr (.inr (by rw [(turns k k).2.1]))))) (one h₁)
          omega
        · have := dist_step hc (adj_arm.mpr (.inr (.inr (.inl rfl)))) (dist_step hc h₂ (one h₃))
          omega
      · have := pos (by simp)
        rcases adj_arm.mp h.symm with rfl | rfl | rfl | rfl
        · exact (hx (.inl rfl)).elim
        · exact (hx (.inr (.inr rfl))).elim
        · have := one h₁
          omega
        · have := dist_step hc h₂ (one h₃)
          omega
      · rcases (adj_tip hp).mp h.symm with rfl | rfl | ⟨e, he, rfl⟩
        · exact (hx (.inr (.inl rfl))).elim
        · exact (one h₁).trans (by omega)
        · obtain rfl := hp.unique ho he
          exact (one h₃).trans (by omega)
    · by_cases hy' : Near w l y
      · rcases hy' with rfl | rfl | rfl
        · obtain ⟨j, rfl⟩ := adj_center.mp h.symm
          have := two (by simp) (fun h => by simpa using adj_center.mp h)
          have := dist_step hc h (dist_step hc h₅ (one h₄))
          omega
        · have := pos (by simp)
          have := dist_step hc h (one h₄)
          omega
        · exact (one h).trans (by omega)
      · exact dist_step hc h (ih hy hy' rfl)

private theorem near_of_resolves (hp : Paired Opp) (hc : (web Opp).Connected)
    (hs : (web Opp).ResolvesByDistance S) {d e : V × Fin 3} (ho : Opp d e) :
    ∃ x ∈ S, Near d.1 d.2 x ∨ Near e.1 e.2 x := by
  obtain ⟨x, hx, hd⟩ := hs (d.1, tip d.2) (e.1, tip e.2) fun h => hp.apart ho (Prod.mk.inj h).1
  refine ⟨x, hx, ?_⟩
  by_contra! hf
  rw [dist_comm, dist_comm (u := (e.1, tip e.2))] at hd
  exact hd (le_antisymm (far_le hp hc (hp.symm ho) hf.2 hf.1) (far_le hp hc ho hf.1 hf.2))

private theorem leaf_of_resolves (hc : (web Opp).Connected) (hs : (web Opp).ResolvesByDistance S)
    (d : V × Fin 3) : ∃ b, (d.1, leaf b d.2) ∈ S := by
  by_contra! hf
  obtain ⟨x, hx, hd⟩ := hs (d.1, leaf false d.2) (d.1, leaf true d.2) (by simp)
  have hn (b) : x ≠ (d.1, leaf b d.2) := fun h => hf b (h ▸ hx)
  rw [dist_comm, dist_comm (u := (d.1, leaf true d.2)), dist_leaf hc (hn _),
    dist_leaf hc (hn _)] at hd
  exact hd rfl

private theorem cover_of_resolves [Fintype V] (hp : Paired Opp)
    (hc : (web Opp).Connected) (hs : (web Opp).ResolvesByDistance S) :
    ∃ C : Finset V, C.card + 3 * Fintype.card V ≤ S.card ∧
      ∀ d e, Opp d e → d.1 ∈ C ∨ e.1 ∈ C := by
  classical
  choose b hb using leaf_of_resolves hc hs
  let L := univ.image fun d : V × Fin 3 => (d.1, leaf (b d) d.2)
  have hL : L.card = 3 * Fintype.card V := by
    rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    rintro ⟨v, k⟩ ⟨w, l⟩ h
    simp only [Prod.mk.injEq, leaf.injEq] at h
    exact Prod.ext h.1 h.2.2
  have hLS : L ⊆ S := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx
    exact hb d
  refine ⟨(S \ L).image Prod.fst, ?_, fun d e ho => ?_⟩
  · have := card_image_le (s := S \ L) (f := Prod.fst)
    have := card_sdiff_add_card_eq_card hLS
    omega
  · have hm {d : V × Fin 3} {x : V × Piece} (hx : x ∈ S) (hn : Near d.1 d.2 x) :
        d.1 ∈ (S \ L).image Prod.fst := by
      refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, fun h => ?_⟩, ?_⟩
      · obtain ⟨_, _, rfl⟩ := mem_image.mp h
        simp [Near] at hn
      · rcases hn with rfl | rfl | rfl <;> rfl
    obtain ⟨x, hx, h | h⟩ := near_of_resolves hp hc hs ho
    · exact .inl (hm hx h)
    · exact .inr (hm hx h)

/-! #### Vertex covers give resolving sets -/

/-- If `Opp` is paired, a vertex that is no hub and has the same adjacent hubs as an arm is that
arm. -/
private theorem eq_arm (hp : Paired Opp) {a : Piece} (ha' : ∀ j, a ≠ hub j)
    (ha : ∀ u j, (web Opp).Adj (v, arm k) (u, hub j) ↔ (web Opp).Adj (w, a) (u, hub j)) :
    (w, a) = (v, arm k) := by
  have h₁ := (ha v k).mp (adj_arm.mpr (by simp))
  have h₂ := (ha v (k + 2)).mp (adj_arm.mpr (by simp))
  have hk := (turns k k).2.2.1
  cases a with
  | center => simpa using adj_center.mp h₁
  | arm l =>
    simp only [adj_arm, Prod.mk.injEq, reduceCtorEq, and_false, false_or, hub.injEq,
      ← and_or_left] at h₁ h₂
    rw [h₁.1, (turns l k).2.2.2.2 h₁.2 h₂.2]
  | tip l =>
    rw [tip_hub hp] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨h, h₂⟩ | h₂
    · exact (hk h₂).elim
    · exact (hp.apart h₂ rfl).elim
    · exact (hp.apart h₁ h).elim
    · exact (hk (Prod.mk.inj (hp.unique h₁ h₂)).2).elim
  | hub l => exact (ha' l rfl).elim
  | leaf b l =>
    simp only [adj_leaf, Prod.mk.injEq, hub.injEq] at h₁ h₂
    exact (hk (h₁.2.trans h₂.2.symm)).elim

/-- If `Opp` is paired, a vertex that is no hub and has the same adjacent hubs as a tip is that tip
or the other tip of its edge. -/
private theorem eq_tip (hp : Paired Opp) {a : Piece} (ha' : ∀ j, a ≠ hub j)
    (ha : ∀ u j, (web Opp).Adj (v, tip k) (u, hub j) ↔ (web Opp).Adj (w, a) (u, hub j)) :
    (w, a) = (v, tip k) ∨ ∃ l, a = tip l ∧ Opp (v, k) (w, l) := by
  obtain ⟨e, he⟩ := hp.total (v, k)
  have h₁ := (ha v k).mp ((tip_hub hp).mpr (.inl ⟨rfl, rfl⟩))
  have h₂ := (ha e.1 e.2).mp ((tip_hub hp).mpr (.inr he))
  cases a with
  | center => simpa using adj_center.mp h₁
  | arm l => simpa using eq_arm hp (by simp) fun u j => (ha u j).symm
  | tip l =>
    rcases (tip_hub hp).mp h₁ with ⟨rfl, rfl⟩ | h
    · exact .inl rfl
    · exact .inr ⟨l, rfl, hp.symm h⟩
  | hub l => exact (ha' l rfl).elim
  | leaf b l =>
    simp only [adj_leaf, Prod.mk.injEq, hub.injEq] at h₁ h₂
    exact (hp.apart he (h₁.1.trans h₂.1.symm)).elim

/-- In a connected web, a vertex at distance at most two from a center lies in the same cluster. -/
private theorem near_center (hc : (web Opp).Connected) (h : (web Opp).dist (v, center) y ≤ 2) :
    y.1 = v := by
  obtain ⟨p, hl⟩ := hc.exists_walk_length_eq_dist (v, center) y
  rw [← hl] at h
  match p, h with
  | .nil, _ => rfl
  | .cons h₁ .nil, _ =>
    obtain ⟨_, rfl⟩ := adj_center.mp h₁
    rfl
  | .cons h₁ (.cons h₂ .nil), _ =>
    obtain ⟨_, rfl⟩ := adj_center.mp h₁
    rcases adj_arm.mp h₂ with rfl | rfl | rfl | rfl <;> rfl

private theorem resolves_of_cover [Fintype V] (hp : Paired Opp)
    (hc : (web Opp).Connected) {C : Finset V} (hC : ∀ d e, Opp d e → d.1 ∈ C ∨ e.1 ∈ C) :
    ∃ S : Finset (V × Piece), S.card ≤ 3 * Fintype.card V + C.card ∧
      (web Opp).ResolvesByDistance S := by
  classical
  let L := univ.image fun d : V × Fin 3 => (d.1, leaf true d.2)
  let M := C.image fun v => (v, center)
  refine ⟨L ∪ M, ?_, fun x y hxy => ?_⟩
  · have h₁ : L.card ≤ _ := card_image_le
    have h₂ : M.card ≤ _ := card_image_le
    have h₃ := card_union_le L M
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm] at h₁
    omega
  by_contra! hf
  have hL (v k) : (v, leaf true k) ∈ L ∪ M :=
    mem_union_left _ (mem_image.mpr ⟨(v, k), mem_univ _, rfl⟩)
  have hM {v} (hv : v ∈ C) : (v, center) ∈ L ∪ M :=
    mem_union_right _ (mem_image.mpr ⟨v, hv, rfl⟩)
  have zero {z} (h : (web Opp).dist x z = (web Opp).dist y z) : x ≠ z ∧ y ≠ z := by
    constructor <;> rintro rfl
    · rw [dist_self, eq_comm, hc.dist_eq_zero_iff] at h
      exact hxy h.symm
    · rw [dist_self, hc.dist_eq_zero_iff] at h
      exact hxy h
  -- Neither vertex is a chosen leaf, so both have the same distance to every hub.
  have hd (v k) : (web Opp).dist x (v, hub k) = (web Opp).dist y (v, hub k) := by
    have h := hf _ (hL v k)
    have hn := zero h
    rw [dist_leaf hc hn.1, dist_leaf hc hn.2] at h
    omega
  have ha (v k) : (web Opp).Adj x (v, hub k) ↔ (web Opp).Adj y (v, hub k) := by
    rw [← dist_eq_one_iff_adj, hd, dist_eq_one_iff_adj]
  have hh (u j) := zero (hd u j)
  have close (v k) {a} (h : (web Opp).Adj (v, arm k) (v, a)) :
      (web Opp).dist (v, center) (v, a) ≤ 2 :=
    dist_step hc (adj_center.mpr ⟨k, rfl⟩) (dist_eq_one_iff_adj.mpr h).le
  obtain ⟨v, a⟩ := x
  obtain ⟨w, b⟩ := y
  have ha' (j) : a ≠ hub j := fun h => (hh v j).1 (by rw [h])
  have hb' (j) : b ≠ hub j := fun h => (hh w j).2 (by rw [h])
  have hs (u j) := (ha u j).symm
  cases a with
  | center =>
    cases b with
    | center =>
      have h := close v 0 (adj_arm.mpr (.inr (.inr (.inl rfl))))
      rw [hd] at h
      obtain rfl : v = w := near_center hc h
      exact hxy rfl
    | arm l => simpa using eq_arm hp ha' hs
    | tip l => simpa using eq_tip hp ha' hs
    | hub l => exact hb' l rfl
    | leaf c l => simpa using adj_center.mp ((ha w l).mpr (adj_leaf.mpr rfl))
  | arm k => exact hxy (eq_arm hp hb' ha).symm
  | tip k =>
    rcases eq_tip hp hb' ha with h | ⟨l, rfl, ho⟩
    · exact hxy h.symm
    -- The two tips of an edge: the center at a covered end is close to only one of them.
    have hn := hp.apart ho
    rcases hC _ _ ho with h | h
    · have hv := close v k (adj_arm.mpr (.inr (.inl rfl)))
      rw [dist_comm, hf _ (hM h), dist_comm] at hv
      exact hn (near_center hc hv).symm
    · have hv := close w l (adj_arm.mpr (.inr (.inl rfl)))
      rw [dist_comm, ← hf _ (hM h), dist_comm] at hv
      exact hn (near_center hc hv)
  | hub k => exact ha' k rfl
  | leaf c k =>
    cases b with
    | center => simpa using adj_center.mp ((ha v k).mp (adj_leaf.mpr rfl))
    | arm l => simpa using eq_arm hp ha' hs
    | tip l => simpa using eq_tip hp ha' hs
    | hub l => exact hb' l rfl
    | leaf c' l =>
      have h := adj_leaf.mp ((ha v k).mp (adj_leaf.mpr rfl))
      simp only [Prod.mk.injEq, hub.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hn := zero (hf _ (hL v k))
      cases c <;> cases c' <;> simp_all

/-- If `V` is finite, `Opp` is paired and its web is connected, then the web has a resolving set of
at most `3 * |V| + c` vertices exactly when some set of at most `c` vertices of `V` meets every
edge. -/
private theorem resolving_iff [Fintype V] (hp : Paired Opp)
    (hc : (web Opp).Connected) (c : ℕ) :
    (∃ S : Finset (V × Piece), S.card ≤ 3 * Fintype.card V + c ∧ (web Opp).ResolvesByDistance S) ↔
      ∃ C : Finset V, C.card ≤ c ∧ ∀ d e, Opp d e → d.1 ∈ C ∨ e.1 ∈ C := by
  constructor
  · rintro ⟨S, hS, hr⟩
    obtain ⟨C, hC, h⟩ := cover_of_resolves hp hc hr
    exact ⟨C, by omega, h⟩
  · rintro ⟨C, hC, h⟩
    obtain ⟨S, hS, hr⟩ := resolves_of_cover hp hc h
    exact ⟨S, by omega, hr⟩

end Web

/-! ### The half-edges of the grid graph

At a vertex of `CubicTile.gridGraph`, half-edge `0` goes to the preceding vertex of the cycle. The
other two are numbered so that `0, 1, 2` is their clockwise order when the vertices of the cycle lie
in order on a horizontal line: if the chord is on the upper page, `1` is the chord and `2` goes to
the following vertex, and otherwise `1` goes to the following vertex and `2` is the chord. -/

/-- With the chord above (`P`) or below, half-edge `k` goes to the following vertex. -/
private def Ahead (P : Prop) (k : Fin 3) : Prop := (P ∧ k = 2) ∨ (¬P ∧ k = 1)

/-- Half-edges `k` at `v` and `l` at `w` form an edge. The propositions say, in this order, that `w`
follows `v`, that `v` follows `w`, that the chords at `v` and at `w` are above, and that `v` and `w`
are joined by a chord above or below. -/
private def Cross (fwd bwd uv uw above below : Prop) (k l : Fin 3) : Prop :=
  (fwd ∧ Ahead uv k ∧ l = 0) ∨ (bwd ∧ Ahead uw l ∧ k = 0) ∨
    (above ∧ k = 1 ∧ l = 1) ∨ (below ∧ k = 2 ∧ l = 2)

/-- For `v` and `w` below `N`, `w` follows `v` on the cycle through `0, …, N - 1`. -/
private def Step (N v w : ℕ) : Prop := v + 1 = w ∨ (v + 1 = N ∧ w = 0)

section Wiring

variable {m n : ℕ} {bits : List Bool} {v w : ℕ} {k l : Fin 3} {p : Bool} {P : Prop}
  {d e f : ℕ × Fin 3}

/-- The chord at `v` is on the upper page. -/
private def Up (m n : ℕ) (bits : List Bool) (v : ℕ) : Prop := ∃ w, Chord m n bits true v w

/-- For vertex numbers below `order m n`, two half-edges form an edge of the grid graph. -/
private def Across (m n : ℕ) (bits : List Bool) (d e : ℕ × Fin 3) : Prop :=
  Cross (Step (order m n) d.1 e.1) (Step (order m n) e.1 d.1) (Up m n bits d.1)
    (Up m n bits e.1) (Chord m n bits true d.1 e.1) (Chord m n bits false d.1 e.1) d.2 e.2

private theorem up_iff (h : Chord m n bits p v w) : Up m n bits v ↔ p = true :=
  ⟨fun ⟨_, h'⟩ => (h.unique h').1, fun hp => ⟨w, hp ▸ h⟩⟩

private theorem ahead_unique (h : Ahead P k) (h' : Ahead P l) : k = l := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
    first | rfl | contradiction

private theorem ahead_exists (P : Prop) : ∃ k, Ahead P k := by
  by_cases h : P
  · exact ⟨2, .inl ⟨h, rfl⟩⟩
  · exact ⟨1, .inr ⟨h, rfl⟩⟩

private theorem Across.symm (h : Across m n bits d e) : Across m n bits e d := by
  rcases h with h | h | ⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl ⟨h.symm, h₂, h₁⟩))
  · exact .inr (.inr (.inr ⟨h.symm, h₂, h₁⟩))

private theorem across_unique (h : Across m n bits d e) (h' : Across m n bits d f)
    (he : e.1 < order m n) (hf : f.1 < order m n) : e = f := by
  obtain ⟨v, k⟩ := d
  obtain ⟨w, l⟩ := e
  obtain ⟨w', l'⟩ := f
  have ht {w} (h : Chord m n bits true v w) : Up m n bits v := ⟨w, h⟩
  have hn {w} (h : Chord m n bits false v w) : ¬Up m n bits v := by simp [up_iff h]
  simp only [Across, Cross, Step, Ahead] at h h' he hf
  rw [Prod.mk.injEq]
  rcases h with ⟨h, ha, rfl⟩ | ⟨h, ha, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;>
    rcases h' with ⟨h', ha', hl⟩ | ⟨h', ha', hl⟩ | ⟨h', hk, rfl⟩ | ⟨h', hk, rfl⟩
  · exact ⟨by omega, hl.symm⟩
  · simp [hl] at ha
  · simp [hk, ht h'] at ha
  · simp [hk, hn h'] at ha
  · simp at ha'
  · exact ⟨by omega, ahead_unique (P := Up m n bits w) ha
      (by rwa [show w' = w by omega] at ha')⟩
  · simp at hk
  · simp at hk
  · simp [ht h] at ha'
  · simp at hl
  · exact ⟨(h.unique h').2, rfl⟩
  · simp at hk
  · simp [hn h] at ha'
  · simp at hl
  · simp at hk
  · exact ⟨(h.unique h').2, rfl⟩

private theorem across_ne (hN : 2 ≤ order m n) (h : Across m n bits d e) : d.1 ≠ e.1 := by
  simp only [Across, Cross, Step] at h
  rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩
  · omega
  · omega
  · exact h.bounds.2.2
  · exact h.bounds.2.2

private theorem across_exists (bits : List Bool) (hv : v < order m n) (k : Fin 3) :
    ∃ e : ℕ × Fin 3, e.1 < order m n ∧ Across m n bits (v, k) e := by
  have next (hk : Ahead (Up m n bits v) k) :
      ∃ e : ℕ × Fin 3, e.1 < order m n ∧ Across m n bits (v, k) e := by
    by_cases h : v + 1 = order m n
    · exact ⟨(0, 0), by omega, .inl ⟨.inr ⟨h, rfl⟩, hk, rfl⟩⟩
    · exact ⟨(v + 1, 0), by dsimp only; omega, .inl ⟨.inl rfl, hk, rfl⟩⟩
  obtain ⟨p, w, hw⟩ := chord_exists bits hv
  have hu := up_iff hw
  fin_cases k
  · let u := if v = 0 then order m n - 1 else v - 1
    obtain ⟨l, hl⟩ := ahead_exists (Up m n bits u)
    refine ⟨(u, l), ?_, .inr (.inl ⟨?_, hl, rfl⟩)⟩
    · dsimp only [u]; split <;> omega
    · dsimp only [u, Step]; split <;> omega
  · cases p
    · exact next (.inr ⟨by simp [hu], rfl⟩)
    · exact ⟨(w, 1), hw.bounds.2.1, .inr (.inr (.inl ⟨hw, rfl, rfl⟩))⟩
  · cases p
    · exact ⟨(w, 2), hw.bounds.2.1, .inr (.inr (.inr ⟨hw, rfl, rfl⟩))⟩
    · exact next (.inl ⟨by simp [hu], rfl⟩)

/-- `Across` on the vertices of the grid graph. -/
private def Opp (m n : ℕ) (bits : List Bool) (d e : Fin (order m n) × Fin 3) : Prop :=
  Across m n bits (d.1.val, d.2) (e.1.val, e.2)

private theorem paired (hN : 2 ≤ order m n) (bits : List Bool) : Paired (Opp m n bits) where
  total d := by
    obtain ⟨⟨w, l⟩, hw, h⟩ := across_exists bits d.1.isLt d.2
    exact ⟨(⟨w, hw⟩, l), h⟩
  symm h := Across.symm h
  unique h h' := by
    have := Prod.mk.inj (across_unique h h' (Fin.isLt _) (Fin.isLt _))
    exact Prod.ext (Fin.ext this.1) this.2
  apart h := fun he => across_ne hN h (congrArg Fin.val he)

private theorem connected (hN : 2 ≤ order m n) (bits : List Bool) :
    (web (Opp m n bits)).Connected := by
  have hp := paired hN bits
  have home (x : Fin (order m n) × Piece) :
      (web (Opp m n bits)).Reachable x (x.1, center) := by
    obtain ⟨v, a⟩ := x
    have arm (k) : (web (Opp m n bits)).Adj (v, arm k) (v, center) := adj_arm.mpr (.inl rfl)
    have hub (k) : (web (Opp m n bits)).Reachable (v, hub k) (v, center) :=
      (adj_arm.mpr (.inr (.inr (.inl rfl)))).symm.reachable.trans (arm k).reachable
    cases a with
    | center => rfl
    | arm k => exact (arm k).reachable
    | tip k => exact ((adj_tip hp).mpr (.inl rfl)).reachable.trans (arm k).reachable
    | hub k => exact hub k
    | leaf b k => exact (adj_leaf.mpr rfl).reachable.trans (hub k)
  have start (v : ℕ) (hv : v < order m n) :
      (web (Opp m n bits)).Reachable (⟨v, hv⟩, center) (⟨0, by omega⟩, center) := by
    induction v with
    | zero => rfl
    | succ v ih =>
      obtain ⟨k, hk⟩ := ahead_exists (Up m n bits v)
      have ho : Opp m n bits (⟨v + 1, hv⟩, 0) (⟨v, by omega⟩, k) :=
        .inr (.inl ⟨.inl rfl, hk, rfl⟩)
      exact ((home (_, hub 0)).symm.trans (hub_tip hp ho).reachable).trans
        ((home (_, tip k)).trans (ih _))
  have : Nonempty (Fin (order m n) × Piece) := ⟨(⟨0, by omega⟩, center)⟩
  exact ⟨fun x y => ((home x).trans (start _ x.1.isLt)).trans
    ((home y).trans (start _ y.1.isLt)).symm⟩

private theorem adj_iff (bits : List Bool) (i j : Fin (order m n)) :
    CubicTile.Adj m n bits i j ↔ ∃ k l, Opp m n bits (i, k) (j, l) := by
  constructor
  · rintro (h | ⟨p, h⟩)
    · have h : Step (order m n) i j ∨ Step (order m n) j i := by
        unfold Consecutive at h
        unfold Step
        omega
      rcases h with h | h
      · obtain ⟨k, hk⟩ := ahead_exists (Up m n bits i)
        exact ⟨k, 0, .inl ⟨h, hk, rfl⟩⟩
      · obtain ⟨l, hl⟩ := ahead_exists (Up m n bits j)
        exact ⟨0, l, .inr (.inl ⟨h, hl, rfl⟩)⟩
    · cases p
      · exact ⟨2, 2, .inr (.inr (.inr ⟨h, rfl, rfl⟩))⟩
      · exact ⟨1, 1, .inr (.inr (.inl ⟨h, rfl, rfl⟩))⟩
  · rintro ⟨k, l, h⟩
    simp only [Opp, Across, Cross, Step] at h
    unfold CubicTile.Adj Consecutive
    rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩
    · left; omega
    · left; omega
    · exact .inr ⟨_, h⟩
    · exact .inr ⟨_, h⟩

/-- For a grid of positive height and width, the grid graph has a vertex cover of at most
`m * n * 17197` vertices exactly when the grid admits consistent signals. -/
private theorem cover_iff (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (∃ C : Finset (Fin (order m n)), C.card ≤ m * n * 17197 ∧
      ∀ d e, Opp m n bits d e → d.1 ∈ C ∨ e.1 ∈ C) ↔ GridSat m n bits := by
  have hN : 2 ≤ order m n := le_trans (by decide) (order_lower hm hn)
  have hc (C : Finset (Fin (order m n))) : C.card + Cᶜ.card = m * n * 26376 := by
    rw [card_add_card_compl, Fintype.card_fin, order, mul_comm]
  have hi (C : Finset (Fin (order m n))) : (gridGraph m n bits).IsIndepSet (Cᶜ : Finset _) ↔
      ∀ d e, Opp m n bits d e → d.1 ∈ C ∨ e.1 ∈ C := by
    rw [coe_compl, isIndepSet_compl_iff_isVertexCover]
    constructor
    · exact fun h d e he => h ((graph_adj hN _ _).mpr ((adj_iff bits _ _).mpr ⟨_, _, he⟩))
    · intro h i j he
      obtain ⟨k, l, ho⟩ := (adj_iff bits _ _).mp ((graph_adj hN _ _).mp he)
      exact h _ _ ho
  rw [← feasible_iff hm hn bits]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨Cᶜ, ?_, (hi C).mpr h⟩
    have := hc C
    omega
  · rintro ⟨s, hs, h⟩
    refine ⟨sᶜ, ?_, (hi sᶜ).mp (by rwa [compl_compl])⟩
    have := hc s
    omega

end Wiring

/-! ### Two pages

Vertex `16 * v + r` of the output graph is the piece with number `r` at `v`, and the edges are drawn
as arcs over the line of vertex numbers, on an upper page `true` and a lower page `false`. The three
tables list the arcs by the numbers of their ends. -/

/-- Arcs within a cluster. -/
private def inner : Bool → List (ℕ × ℕ)
  | true => [(4, 5), (3, 4), (0, 3), (0, 4), (0, 11), (5, 11), (11, 12), (12, 13), (5, 10),
      (9, 10), (6, 9), (6, 10), (0, 1), (0, 2), (6, 7), (6, 8), (13, 14), (13, 15)]
  | false => [(11, 13), (10, 13), (4, 6)]

/-- Arcs on page `q` from the cluster of `v` to that of the following vertex, where `t` says whether
the chord at `v` is above. -/
private def links (q t : Bool) : List (ℕ × ℕ) :=
  match q, t with
  | true, true => []
  | true, false => [(12, 0), (0, 0)]
  | false, true => [(9, 0), (13, 0), (6, 3), (6, 6)]
  | false, false => [(13, 3), (13, 6)]

/-- Arcs between the clusters at the two ends of a chord. -/
private def rungs : Bool → List (ℕ × ℕ)
  | true => [(0, 13), (12, 13), (13, 12), (13, 0)]
  | false => [(6, 13), (6, 9), (9, 6), (13, 6)]

section Drawing

variable {q t t' : Bool} {r s r' s' : ℕ}

private theorem inner_lt (h : (r, s) ∈ inner q) : r < s ∧ s < 16 :=
  (by decide : ∀ q, ∀ e ∈ inner q, e.1 < e.2 ∧ e.2 < 16) q _ h

private theorem links_lt (h : (r, s) ∈ links q t) : r < 16 ∧ s < 16 :=
  (by decide : ∀ q t, ∀ e ∈ links q t, e.1 < 16 ∧ e.2 < 16) q t _ h

private theorem rungs_lt (h : (r, s) ∈ rungs q) : r < 16 ∧ s < 16 :=
  (by decide : ∀ q, ∀ e ∈ rungs q, e.1 < 16 ∧ e.2 < 16) q _ h

private theorem inner_inner (h : (r, s) ∈ inner q) (h' : (r', s') ∈ inner q) :
    r < r' → r' < s → s' ≤ s :=
  (by decide : ∀ q, ∀ e ∈ inner q, ∀ f ∈ inner q, e.1 < f.1 → f.1 < e.2 → f.2 ≤ e.2) q _ h _ h'

private theorem inner_links (h : (r, s) ∈ inner q) (h' : (r', s') ∈ links q t) :
    (r' ≤ r ∨ s ≤ r') ∧ (s' ≤ r ∨ s ≤ s') :=
  (by decide : ∀ q t, ∀ e ∈ inner q, ∀ f ∈ links q t,
    (f.1 ≤ e.1 ∨ e.2 ≤ f.1) ∧ (f.2 ≤ e.1 ∨ e.2 ≤ f.2)) q t _ h _ h'

private theorem inner_rungs (h : (r, s) ∈ inner q) (h' : (r', s') ∈ rungs q) :
    (r' ≤ r ∨ s ≤ r') ∧ (s' ≤ r ∨ s ≤ s') :=
  (by decide : ∀ q, ∀ e ∈ inner q, ∀ f ∈ rungs q,
    (f.1 ≤ e.1 ∨ e.2 ≤ f.1) ∧ (f.2 ≤ e.1 ∨ e.2 ≤ f.2)) q _ h _ h'

private theorem links_links (h : (r, s) ∈ links q t) (h' : (r', s') ∈ links q t') :
    s ≤ r' ∧ s' ≤ r ∧ (t = t' → r < r' → s' ≤ s) :=
  (by decide : ∀ q t t', ∀ e ∈ links q t, ∀ f ∈ links q t',
    e.2 ≤ f.1 ∧ f.2 ≤ e.1 ∧ (t = t' → e.1 < f.1 → f.2 ≤ e.2)) q t t' _ h _ h'

private theorem links_rungs (h : (r, s) ∈ links q t) (h' : (r', s') ∈ rungs q) :
    s ≤ r' ∧ s ≤ s' ∧ (t = q → r' ≤ r ∧ s' ≤ r) :=
  (by decide : ∀ q t, ∀ e ∈ links q t, ∀ f ∈ rungs q,
    e.2 ≤ f.1 ∧ e.2 ≤ f.2 ∧ (t = q → f.1 ≤ e.1 ∧ f.2 ≤ e.1)) q t _ h _ h'

private theorem rungs_rungs (h : (r, s) ∈ rungs q) (h' : (r', s') ∈ rungs q) :
    r < r' → s' ≤ s :=
  (by decide : ∀ q, ∀ e ∈ rungs q, ∀ f ∈ rungs q, e.1 < f.1 → f.2 ≤ e.2) q _ h _ h'

variable {m n : ℕ} {bits : List Bool} {v a b c d : ℕ}

/-- The arcs on page `q`, where `inner` allows any vertex number `v`. A link from the last cluster
to the first one starts at the first one. -/
private inductive Arc (m n : ℕ) (bits : List Bool) (q : Bool) : ℕ → ℕ → Prop
  | inner {v r s : ℕ} (h : (r, s) ∈ inner q) : Arc m n bits q (16 * v + r) (16 * v + s)
  | link {v r s : ℕ} {t : Bool} (hv : v + 1 < order m n) (ht : Up m n bits v ↔ t = true)
      (h : (r, s) ∈ links q t) : Arc m n bits q (16 * v + r) (16 * (v + 1) + s)
  | close {v r s : ℕ} {t : Bool} (hv : v + 1 = order m n) (ht : Up m n bits v ↔ t = true)
      (h : (r, s) ∈ links q t) : Arc m n bits q s (16 * v + r)
  | chord {v w r s : ℕ} (hc : Chord m n bits q v w) (hl : v < w) (h : (r, s) ∈ rungs q) :
      Arc m n bits q (16 * v + r) (16 * w + s)

private theorem Arc.lt (hN : 2 ≤ order m n) (h : Arc m n bits q a b) : a < b := by
  cases h with
  | inner h => have := inner_lt h; omega
  | link _ _ h => have := links_lt h; omega
  | close _ _ h => have := links_lt h; omega
  | chord _ _ h => have := rungs_lt h; omega

private theorem same_side (h : Up m n bits v ↔ t = true) (h' : Up m n bits v ↔ t' = true) :
    t = t' :=
  Bool.eq_iff_iff.mpr (h.symm.trans h')

/-- Two arcs on one page do not cross. -/
private theorem no_cross (h : Arc m n bits q a b) (h' : Arc m n bits q c d) (h₁ : a < c)
    (h₂ : c < b) (h₃ : b < d) : False := by
  cases h with
  | @inner v r s h =>
    have hr := inner_lt h
    cases h' with
    | @inner v' r' s' h' =>
      have := inner_lt h'
      have := inner_inner h h'
      omega
    | @link v' r' s' t hv ht h' =>
      have := links_lt h'
      have := inner_links h h'
      omega
    | @close v' r' s' t hv ht h' =>
      have := links_lt h'
      have := inner_links h h'
      omega
    | @chord v' w' r' s' hc hl h' =>
      have := rungs_lt h'
      have := inner_rungs h h'
      omega
  | @link v r s t hv ht h =>
    have hr := links_lt h
    cases h' with
    | @inner v' r' s' h' =>
      have := inner_lt h'
      have := inner_links h' h
      omega
    | @link v' r' s' t' hv' ht' h' =>
      have := links_lt h'
      obtain ⟨h₄, h₅, h₆⟩ := links_links h h'
      by_cases he : v = v'
      · subst he
        have := h₆ (same_side ht ht')
        omega
      · omega
    | @close v' r' s' t' hv' ht' h' =>
      have := links_lt h'
      have := links_links h h'
      omega
    | @chord v' w' r' s' hc hl h' =>
      have := rungs_lt h'
      obtain ⟨h₄, h₅, h₆⟩ := links_rungs h h'
      by_cases he : v = v'
      · subst he
        have := h₆ (same_side ht (up_iff hc))
        omega
      · omega
  | @close v r s t hv ht h =>
    have hr := links_lt h
    cases h' with
    | @inner v' r' s' h' =>
      have := inner_lt h'
      have := inner_links h' h
      omega
    | @link v' r' s' t' hv' ht' h' =>
      have := links_lt h'
      have := links_links h h'
      omega
    | @close v' r' s' t' hv' ht' h' =>
      have := links_lt h'
      obtain rfl : v = v' := by omega
      have := (links_links h h').2.2 (same_side ht ht')
      omega
    | @chord v' w' r' s' hc hl h' =>
      have := rungs_lt h'
      have hw := hc.bounds.2.1
      obtain rfl : w' = v := by omega
      have := (links_rungs h h').2.2 (same_side ht (up_iff hc.symm))
      omega
  | @chord v w r s hc hl h =>
    have hr := rungs_lt h
    cases h' with
    | @inner v' r' s' h' =>
      have := inner_lt h'
      have := inner_rungs h' h
      omega
    | @link v' r' s' t' hv' ht' h' =>
      have := links_lt h'
      obtain ⟨h₄, h₅, h₆⟩ := links_rungs h' h
      by_cases he : v' = w
      · subst he
        have := h₆ (same_side ht' (up_iff hc.symm))
        omega
      · omega
    | @close v' r' s' t' hv' ht' h' =>
      have := links_lt h'
      have := links_rungs h' h
      omega
    | @chord v' w' r' s' hc' hl' h' =>
      have := rungs_lt h'
      by_cases he : v = v'
      · subst he
        obtain rfl := (hc.unique hc').2
        have := rungs_rungs h h'
        omega
      · by_cases he' : v' = w
        · subst he'
          have := (hc.symm.unique hc').2
          omega
        · have := hc.nested hc' hl hl' (by omega) (by omega)
          obtain rfl : w = w' := by omega
          exact he (hc.symm.unique hc'.symm).2

end Drawing

/-! ### The output graph -/

/-- The number of a piece within its cluster. -/
private def code : Piece → Fin 16
  | center => 5
  | arm k => ![4, 11, 10] k
  | tip k => ![3, 12, 9] k
  | hub k => ![0, 13, 6] k
  | leaf b k => ![0, 13, 6] k + if b then 1 else 2

private def piece : Fin 16 → Piece :=
  ![hub 0, leaf true 0, leaf false 0, tip 0, arm 0, center, hub 2, leaf true 2, leaf false 2,
    tip 2, arm 2, arm 1, tip 1, hub 1, leaf true 1, leaf false 1]

private theorem code_piece : ∀ i, code (piece i) = i := by decide

private theorem piece_code (a : Piece) : piece (code a) = a := by
  rcases a with _ | k | k | k | ⟨b, k⟩
  · rfl
  all_goals fin_cases k
  all_goals first | rfl | (cases b <;> rfl)

private theorem link_coe {V W : Type} {i : V → W} (hi : Function.Injective i)
    (R : W × Fin 3 → W × Fin 3 → Prop) (x y : V × Piece) :
    Link (fun d e => R (i d.1, d.2) (i e.1, e.2)) x y ↔ Link R (i x.1, x.2) (i y.1, y.2) := by
  simp only [Link, hi.eq_iff]

section Output

variable {m n : ℕ} {bits : List Bool} {v w x y : ℕ} {k l : Fin 3} {a b : Piece}

/-- For a vertex number of the output graph, the vertex of the grid graph and the piece that it
encodes. -/
private def read (x : ℕ) : ℕ × Piece := (x / 16, piece ⟨x % 16, Nat.mod_lt x (by decide)⟩)

private theorem read_code (v : ℕ) (a : Piece) : read (code a + 16 * v) = (v, a) := by
  have h : (code a + 16 * v) % 16 = code a := by omega
  have h' : (code a + 16 * v) / 16 = v := by omega
  simp only [read, h, h', Fin.eta, piece_code]

private theorem code_read (x : ℕ) : 16 * (read x).1 + code (read x).2 = x := by
  simp only [read, code_piece]
  exact Nat.div_add_mod x 16

/-- For vertex numbers below `order m n * 16`, adjacency in the output graph. -/
private def Joined (m n : ℕ) (bits : List Bool) (x y : ℕ) : Prop :=
  Link (Across m n bits) (read x) (read y) ∨ Link (Across m n bits) (read y) (read x)

open Classical in
private noncomputable def edgeList (m n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  let vs := List.range (order m n * 16)
  (vs ×ˢ vs).filter fun e => decide (e.1 < e.2 ∧ Joined m n bits e.1 e.2)

private theorem mem_edgeList : (x, y) ∈ edgeList m n bits ↔
    x < order m n * 16 ∧ y < order m n * 16 ∧ x < y ∧ Joined m n bits x y := by
  simp [edgeList, List.mem_product, and_assoc]

/-- The output instance for a grid of height `m`, width `n` and payload `bits`. -/
private noncomputable def output (m n : ℕ) (bits : List Bool) :
    MetricDimension.MetricDimensionInstance :=
  (order m n * 16, edgeList m n bits, m * n * 96325)

private theorem joined_ne (hN : 2 ≤ order m n) (h : Joined m n bits x y) : x ≠ y := by
  rintro rfl
  have h : Link (Across m n bits) (read x) (read x) := or_self_iff.mp h
  generalize read x = z at h
  obtain ⟨v, _ | k | k | k | ⟨b, k⟩⟩ := z
  all_goals simp only [Link, Rule] at h
  exact across_ne hN h rfl

private theorem output_adj (hN : 2 ≤ order m n) (i j : Fin (order m n * 16)) :
    (MetricDimension.Graph (output m n bits)).Adj i j ↔ Joined m n bits i j := by
  change (Cslib.Complexity.Karp.edgeGraph (order m n * 16) (edgeList m n bits)).Adj i j ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, fromRel_adj, mem_edgeList, mem_edgeList]
  constructor
  · rintro ⟨_, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
    · exact h
    · exact Or.symm h
  · intro h
    have he := joined_ne hN h
    refine ⟨fun e => he (congrArg Fin.val e), ?_⟩
    rcases lt_or_gt_of_ne he with hl | hl
    · exact .inl ⟨i.isLt, j.isLt, hl, h⟩
    · exact .inr ⟨j.isLt, i.isLt, hl, Or.symm h⟩

/-- If the grid graph has at least two vertices, numbering the pieces identifies its web with the
output graph. -/
private noncomputable def numbering (hN : 2 ≤ order m n) (bits : List Bool) :
    web (Opp m n bits) ≃g MetricDimension.Graph (output m n bits) where
  toEquiv := (Equiv.prodCongr (Equiv.refl _) ⟨code, piece, piece_code, code_piece⟩).trans
    finProdFinEquiv
  map_rel_iff' := by
    rintro ⟨v, a⟩ ⟨w, b⟩
    have hl := link_coe (i := Fin.val) (Fin.val_injective (n := order m n)) (Across m n bits)
    have h : Joined m n bits (code a + 16 * v.val) (code b + 16 * w.val) ↔
        Link (Opp m n bits) (v, a) (w, b) ∨ Link (Opp m n bits) (w, b) (v, a) := by
      rw [Joined, read_code, read_code]
      exact or_congr (hl (v, a) (w, b)).symm (hl (w, b) (v, a)).symm
    refine (output_adj hN (finProdFinEquiv (v, code a)) (finProdFinEquiv (w, code b))).trans
      (h.trans ⟨fun h' => (fromRel_adj ..).mpr ⟨?_, h'⟩, fun h' => ((fromRel_adj ..).mp h').2⟩)
    intro he
    refine joined_ne hN (h.mpr h') ?_
    rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]

/-! ### Planarity -/

/-- The table entries that `arc_of_across` needs: for each edge between half-edge `k` at `v` and
half-edge `l` at `w`, an arc between the piece numbered `f k` at `v` and that numbered `g l` at
`w`. -/
private def Fits (f g : Fin 3 → Fin 16) : Prop :=
  (∀ t, ∃ q, ((f (if t then 2 else 1)).val, (g 0).val) ∈ links q t) ∧
  (∀ t, ∃ q, ((g (if t then 2 else 1)).val, (f 0).val) ∈ links q t) ∧
  (((f 1).val, (g 1).val) ∈ rungs true ∧ ((g 1).val, (f 1).val) ∈ rungs true) ∧
  ((f 2).val, (g 2).val) ∈ rungs false ∧ ((g 2).val, (f 2).val) ∈ rungs false

private instance instDecidableFits (f g : Fin 3 → Fin 16) : Decidable (Fits f g) := by
  unfold Fits
  infer_instance

private theorem arc_of_step {f : Fin 3 → Fin 16} {g : Fin 16} (hw : w < order m n)
    (hs : Step (order m n) v w) (hk : Ahead (Up m n bits v) k)
    (hf : ∀ t, ∃ q, ((f (if t then 2 else 1)).val, g.val) ∈ links q t) :
    ∃ q, Arc m n bits q (16 * v + f k) (16 * w + g) ∨
      Arc m n bits q (16 * w + g) (16 * v + f k) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, (Up m n bits v ↔ t = true) ∧ k = if t then 2 else 1 := by
    rcases hk with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact ⟨true, by simpa using h, rfl⟩
    · exact ⟨false, by simpa using h, rfl⟩
  obtain ⟨q, hq⟩ := hf t
  refine ⟨q, ?_⟩
  rcases hs with rfl | ⟨h, rfl⟩
  · exact .inl (.link hw ht hq)
  · exact .inr (by simpa using Arc.close h ht hq)

private theorem arc_of_across {f g : Fin 3 → Fin 16} (hf : Fits f g) (hv : v < order m n)
    (hw : w < order m n) (h : Across m n bits (v, k) (w, l)) :
    ∃ q, Arc m n bits q (16 * v + f k) (16 * w + g l) ∨
      Arc m n bits q (16 * w + g l) (16 * v + f k) := by
  obtain ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅, h₆⟩ := hf
  rcases h with ⟨hs, hk, rfl⟩ | ⟨hs, hl, rfl⟩ | ⟨hc, rfl, rfl⟩ | ⟨hc, rfl, rfl⟩
  · exact arc_of_step hw hs hk h₁
  · obtain ⟨q, h⟩ := arc_of_step hv hs hl h₂
    exact ⟨q, h.symm⟩
  · rcases lt_or_gt_of_ne hc.bounds.2.2 with hl | hl
    · exact ⟨true, .inl (.chord hc hl h₃)⟩
    · exact ⟨true, .inr (.chord hc.symm hl h₄)⟩
  · rcases lt_or_gt_of_ne hc.bounds.2.2 with hl | hl
    · exact ⟨false, .inl (.chord hc hl h₅)⟩
    · exact ⟨false, .inr (.chord hc.symm hl h₆)⟩

private theorem arc_of_link (hv : v < order m n) (hw : w < order m n)
    (h : Link (Across m n bits) (v, a) (w, b)) :
    ∃ q, Arc m n bits q (16 * v + code a) (16 * w + code b) ∨
      Arc m n bits q (16 * w + code b) (16 * v + code a) := by
  have same {r s : ℕ} (h : ∃ q, (r, s) ∈ inner q ∨ (s, r) ∈ inner q) :
      ∃ q, Arc m n bits q (16 * v + r) (16 * v + s) ∨
        Arc m n bits q (16 * v + s) (16 * v + r) :=
    h.imp fun q h => h.imp .inner .inner
  rcases a with _ | k | k | k | ⟨b, k⟩ <;> rcases b with _ | l | l | l | ⟨c, l⟩ <;>
    simp only [Link, Rule] at h
  · subst h
    exact same (by revert l; decide)
  · obtain ⟨rfl, rfl⟩ := h
    exact same (by revert k; decide)
  · obtain ⟨rfl, rfl | rfl⟩ := h
    · exact same (by revert l; decide)
    · exact same (by revert k; decide)
  · rcases h with ⟨rfl, rfl⟩ | h
    · exact same (by revert k; decide)
    · exact arc_of_across (f := fun k => code (hub k)) (g := fun l => code (tip l))
        (by decide) hv hw h
  · have := arc_of_across (f := fun k => code (hub (k + 2))) (g := fun l => code (hub l))
      (by decide) hv hw h
    simpa only [(turns k k).2.1] using this
  · obtain ⟨rfl, rfl⟩ := h
    exact same (by revert c k; decide)

private theorem arc_of_joined (hN : 2 ≤ order m n) (hx : x < order m n * 16)
    (hy : y < order m n * 16) (h : Joined m n bits x y) (hl : x < y) :
    ∃ q, Arc m n bits q x y := by
  have key {x y : ℕ} (hx : x < order m n * 16) (hy : y < order m n * 16)
      (h : Link (Across m n bits) (read x) (read y)) :
      ∃ q, Arc m n bits q x y ∨ Arc m n bits q y x := by
    have := arc_of_link (v := (read x).1) (a := (read x).2) (w := (read y).1) (b := (read y).2)
      (Nat.div_lt_of_lt_mul (by omega)) (Nat.div_lt_of_lt_mul (by omega)) h
    rwa [code_read, code_read] at this
  rcases h with h | h
  · obtain ⟨q, h | h⟩ := key hx hy h
    · exact ⟨q, h⟩
    · exact (hl.asymm (h.lt hN)).elim
  · obtain ⟨q, h | h⟩ := key hy hx h
    · exact (hl.asymm (h.lt hN)).elim
    · exact ⟨q, h⟩

open Classical in
/-- If the grid graph has at least two vertices, the output graph is planar, by
`HamiltonianBook.planar_of_book` with the vertices in the order of their numbers and each edge on
the page of its arc. -/
private theorem planar (hN : 2 ≤ order m n) (bits : List Bool) :
    (MetricDimension.Graph (output m n bits)).IsPlanar := by
  let G := MetricDimension.Graph (output m n bits)
  let color (e : G.edgeSet) : Fin 2 :=
    if ∃ i j : Fin (order m n * 16), e.val = s(i, j) ∧ Arc m n bits true i j then 0 else 1
  have hue {e : G.edgeSet} {i j : Fin (order m n * 16)} (he : e.val = s(i, j))
      (hl : i.val < j.val) : ∃ q, Arc m n bits q i j ∧ (q = true ↔ color e = 0) := by
    have hj := (output_adj hN i j).mp (G.mem_edgeSet.mp (he ▸ e.property))
    obtain ⟨q, h⟩ := arc_of_joined hN i.isLt j.isLt hj hl
    by_cases ht : Arc m n bits true i j
    · exact ⟨true, ht, by simpa [color] using ⟨i, j, he, ht⟩⟩
    · refine ⟨q, h, fun hq => (ht (hq ▸ h)).elim, fun hc => ?_⟩
      have hc : ∃ i' j' : Fin (order m n * 16), e.val = s(i', j') ∧
          Arc m n bits true i' j' := by
        by_contra hn
        rw [show color e = 1 from ite_eq_right hn] at hc
        exact absurd hc (by decide)
      obtain ⟨i', j', he', h'⟩ := hc
      rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ht h').elim
      · exact (hl.asymm (h'.lt hN)).elim
  refine MathlibExt.GraphTheory.HamiltonianBook.planar_of_book
    ⟨Fin.val, Fin.val_injective, color, ?_⟩
  rintro e f ⟨a, b, c, d, ha, hb, hab, hc, hd, hcd, h⟩ he
  have hs := (Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩
  have ht := (Sym2.mem_and_mem_iff hcd).mp ⟨hc, hd⟩
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · obtain ⟨p, hp, hp'⟩ := hue hs (h₁.trans h₂)
    obtain ⟨q, hq, hq'⟩ := hue ht (h₂.trans h₃)
    obtain rfl : p = q := Bool.eq_iff_iff.mpr (by rw [hp', hq', he])
    exact no_cross hp hq h₁ h₂ h₃
  · obtain ⟨p, hp, hp'⟩ := hue hs (h₂.trans h₃)
    obtain ⟨q, hq, hq'⟩ := hue ht (h₁.trans h₂)
    obtain rfl : p = q := Bool.eq_iff_iff.mpr (by rw [hp', hq', he])
    exact no_cross hq hp h₁ h₂ h₃

end Output

/-! ### Polynomial time

`CubicTile.polyAdj` decides adjacency in the grid graph, whatever the page of a chord. The output
graph also depends on the page, so `polyChord` decides whether two vertices are joined by a chord on
a given page, from the finite data in `CubicTile.Address.chord_iff`. -/

section Emission

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense

section Finite

variable {α β : Type} [DecidableEq α] [DecidableEq β] {f : List Bool → α} {g : List Bool → β}

/-- Every value of `f` can be tested in polynomial time. -/
private def Readable (f : List Bool → α) : Prop := ∀ i, IsPolyTime fun w => decide (f w = i)

private theorem Readable.test [Finite α] (hf : Readable f) (t : α → Bool) :
    IsPolyTime fun w => t (f w) := by
  have := Fintype.ofFinite α
  have h (s : Finset α) : IsPolyTime fun w => decide (f w ∈ s) := by
    induction s using Finset.induction_on with
    | empty => simpa using polyHead (polyConst [false])
    | insert i s _ ih =>
      simpa only [mem_insert, Bool.decide_or] using IsPolyTime.combine Bool.or (hf i) ih
  simpa using h (univ.filter fun i => t i = true)

private theorem Readable.map [Finite α] (hf : Readable f) (t : α → β) :
    Readable fun w => t (f w) :=
  fun j => hf.test fun i => decide (t i = j)

private theorem Readable.pair (hf : Readable f) (hg : Readable g) :
    Readable fun w => (f w, g w) := by
  rintro ⟨i, j⟩
  simpa only [Prod.mk.injEq, Bool.decide_and] using IsPolyTime.combine Bool.and (hf i) (hg j)

private theorem readable_bool {b : List Bool → Bool} (hb : IsPolyTime b) : Readable b := by
  rintro (_ | _)
  · simpa using polyNotB hb
  · simpa using hb

private theorem readable_fin {k : ℕ} {u : List Bool → Fin k}
    (hu : PolyCount fun w => (u w).val) : Readable u := fun i => by
  simpa only [Fin.ext_iff] using hu.eq (PolyCount.const i.val)

end Finite

variable {m n a b : List Bool → ℕ} {bits : List Bool → List Bool}

private theorem polyColumn (hn : PolyCount n) (ha : PolyCount a) :
    PolyCount fun w => Address.column (n w) (a w) :=
  PolyCount.ite (((ha.div hn).mod (PolyCount.const 2)).eq (PolyCount.const 1))
    (hn.sub ((ha.mod hn).add (PolyCount.const 1))) (ha.mod hn)

private theorem readable_layout (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits)
    (ha : PolyCount a) :
    Readable fun w => Address.layout (m w) (n w) (bits w) (a w) := by
  have hi := ha.div hn
  have hj := polyColumn hn ha
  have hr := hi.mul ((PolyCount.const 2).mul hn)
  have hc := (PolyCount.const 2).mul hj
  have ho := readable_bool ((hi.mod (PolyCount.const 2)).eq (PolyCount.const 1))
  have hw := readable_bool (hj.eq (PolyCount.const 0))
  have he := readable_bool ((hj.add (PolyCount.const 1)).eq hn)
  have h₁ := readable_bool ((hr.add hc).bit hf)
  have h₂ := readable_bool ((hr.add (hc.add (PolyCount.const 1))).bit hf)
  have h₃ := readable_bool ((PolyCount.const 1).le hi)
  have h₄ := readable_bool ((hi.add (PolyCount.const 2)).le hm)
  exact (ho.pair (hw.pair (he.pair ((h₁.pair h₂).pair (h₃.pair h₄))))).map
    fun (o, west, east, mask, above, below) =>
      Mode.mk o west east mask (if o then above else below) (if o then below else above)

private theorem readable_directions (hn : PolyCount n) (ha : PolyCount a) (hb : PolyCount b) :
    Readable fun w => Address.directions (n w) (a w) (b w) := by
  have h₁ := (ha.div hn).eq (hb.div hn)
  have h₂ := (ha.add (PolyCount.const 1)).eq hb
  have h₃ := ((ha.div hn).add (PolyCount.const 1)).eq (hb.div hn)
  have h₄ := (polyColumn hn ha).eq (polyColumn hn hb)
  exact (readable_bool (IsPolyTime.combine Bool.and h₁ h₂)).pair
    (readable_bool (IsPolyTime.combine Bool.and h₃ h₄))

private theorem polyOrder (hm : PolyCount m) (hn : PolyCount n) :
    PolyCount fun w => order (m w) (n w) :=
  (PolyCount.const 26376).mul (hm.mul hn)

open Classical in
private theorem polyChord (p : Bool) (hm : PolyCount m) (hn : PolyCount n)
    (hf : IsPolyTime bits) (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun w => decide (Chord (m w) (n w) (bits w) p (a w) (b w)) := by
  have hr := ha.div (PolyCount.const 26376)
  have ht := hb.div (PolyCount.const 26376)
  have hu : Readable fun w => Address.offset (a w) :=
    readable_fin (ha.mod (PolyCount.const 26376))
  have hv : Readable fun w => Address.offset (b w) :=
    readable_fin (hb.mod (PolyCount.const 26376))
  have h := (((readable_layout hm hn hf hr).pair (readable_layout hm hn hf ht)).pair
    (hu.pair hv)).pair ((readable_bool (hr.eq ht)).pair
      ((readable_directions hn hr ht).pair (readable_directions hn ht hr)))
  have htest := h.test fun (((z, w), u, v), same, d, e) =>
    decide (Address.Test z w u v same d e p)
  have bound {x : List Bool → ℕ} (hx : PolyCount x) :=
    (hx.add (PolyCount.const 1)).le (polyOrder hm hn)
  convert IsPolyTime.combine Bool.and (bound ha)
    (IsPolyTime.combine Bool.and (bound hb) htest) using 2 with w
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Address.chord_iff, Nat.lt_iff_add_one_le]

open Classical in
private theorem polyUp (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits)
    (ha : PolyCount a) : IsPolyTime fun w => decide (Up (m w) (n w) (bits w) (a w)) := by
  have hs := polyFlatMapRange (polyOrder hm hn)
    (f := fun w i => if decide (Chord (m w) (n w) (bits w) true (a w) i) then [true] else [])
    (polyIte (polyChord true (hm.precomp polyAfterFrame) (hn.precomp polyAfterFrame)
      (polyAfterFrame.comp hf) (ha.precomp polyAfterFrame) (PolyCount.length polyFirstFrame))
      (polyConst [true]) (polyConst []))
  convert polyNotB (hs.comp polyIsEmpty) using 2 with w
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ne_eq, List.flatMap_eq_nil_iff, List.mem_range, not_forall]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, hv.bounds.2.1, by simp [hv]⟩
  · rintro ⟨v, _, hv⟩
    exact ⟨v, by by_contra h; simp [h] at hv⟩

open Classical in
private theorem polyStep {N : List Bool → ℕ} (hN : PolyCount N) (ha : PolyCount a)
    (hb : PolyCount b) : IsPolyTime fun w => decide (Step (N w) (a w) (b w)) := by
  have hs := ha.add (PolyCount.const 1)
  convert IsPolyTime.combine Bool.or (hs.eq hb)
    (IsPolyTime.combine Bool.and (hs.eq hN) (hb.eq (PolyCount.const 0))) using 2 with w
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rfl

open Classical in
private theorem polyLink (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits)
    (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun w =>
      decide (Link (Across (m w) (n w) (bits w)) (read (a w)) (read (b w))) := by
  have hN := polyOrder hm hn
  have hv := ha.div (PolyCount.const 16)
  have hw := hb.div (PolyCount.const 16)
  have hr : Readable fun w => (⟨a w % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) :=
    readable_fin (ha.mod (PolyCount.const 16))
  have hs : Readable fun w => (⟨b w % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) :=
    readable_fin (hb.mod (PolyCount.const 16))
  have h := (hr.pair hs).pair ((readable_bool (hv.eq hw)).pair
    (((readable_bool (polyStep hN hv hw)).pair (readable_bool (polyStep hN hw hv))).pair
      (((readable_bool (polyUp hm hn hf hv)).pair (readable_bool (polyUp hm hn hf hw))).pair
        ((readable_bool (polyChord true hm hn hf hv hw)).pair
          (readable_bool (polyChord false hm hn hf hv hw))))))
  convert h.test fun ((r, s), same, (fwd, bwd), (uv, uw), above, below) =>
    decide (Rule (same = true) (Cross (fwd = true) (bwd = true) (uv = true) (uw = true)
      (above = true) (below = true)) (piece r) (piece s)) using 2 with w
  simp only [decide_eq_true_eq]
  rfl

open Classical in
private theorem encode_edgeList (m n : ℕ) (bits : List Bool) :
    bitEncode (edgeList m n bits) = (List.range (order m n * 16)).flatMap fun a =>
      (List.range (order m n * 16)).flatMap fun b =>
        if a < b ∧ Joined m n bits a b then delimit (bitEncode (a, b)) else [] := by
  let p := fun e : ℕ × ℕ => decide (e.1 < e.2 ∧ Joined m n bits e.1 e.2)
  have enc (l : List (ℕ × ℕ)) :
      bitEncode (l.filter p) = l.flatMap fun e => if p e then delimit (bitEncode e) else [] := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      cases he : p e
      · simp [he, ih]
      · simp only [List.filter_cons, he, List.flatMap_cons, ite_true, ← ih]
        rfl
  let vs := List.range (order m n * 16)
  change bitEncode ((vs.flatMap (fun a => vs.map (Prod.mk a))).filter p) = _
  rw [enc, List.flatMap_assoc]
  simp only [List.flatMap_map, p, decide_eq_true_eq, vs]

private theorem polyOutput (hm : PolyCount m) (hn : PolyCount n) (hf : IsPolyTime bits) :
    IsPolyTime fun w => bitEncode (output (m w) (n w) (bits w)) := by
  classical
  have hN := (polyOrder hm hn).mul (PolyCount.const 16)
  have he : IsPolyTime fun w => bitEncode (edgeList (m w) (n w) (bits w)) := by
    simp only [encode_edgeList]
    apply polyFlatMapRange hN
    apply polyFlatMapRange (hN.precomp polyAfterFrame)
    have ht := polyAfterFrame.comp polyAfterFrame
    have hj := PolyCount.length polyFirstFrame
    have hi := hj.precomp polyAfterFrame
    have hl := polyLink (hm.precomp ht) (hn.precomp ht) (ht.comp hf) hi hj
    have hl' := polyLink (hm.precomp ht) (hn.precomp ht) (ht.comp hf) hj hi
    have hg := IsPolyTime.combine Bool.and ((hi.add (PolyCount.const 1)).le hj)
      (IsPolyTime.combine Bool.or hl hl')
    have hp : IsPolyTime fun s =>
        bitEncode ((firstFrame (afterFrame s)).length, (firstFrame s).length) :=
      polyPack hi.binary hj.binary
    convert polyIte hg (hp.comp polyDelimit) (polyConst []) using 2 with s
    simp only [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact if_congr Iff.rfl rfl rfl
  exact polyPack hN.binary (polyPack he ((hm.mul hn).mul (PolyCount.const 96325)).binary)

private theorem length_paddedBits {φ : CNF} {k : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ k) :
    (paddedBits k φ).length = φ.length * (2 * k) := by
  induction φ with
  | nil => simp [paddedBits]
  | cons c φ ih =>
    have hc := length_padClause (hφ c (by simp))
    have hi := ih fun d hd => hφ d (by simp [hd])
    simp only [paddedBits, List.flatMap_cons, List.length_append, List.length_cons,
      Nat.succ_mul] at hi ⊢
    omega

/-- The map from dense SAT is polynomial-time. For a nonempty formula, `padDense w` consists of the
width `n` and the height `m` in unary, each followed by one bit, and of `2 * m * n` payload bits, so
its length together with `n = w.length / 2` determines `m`. -/
private theorem polyMap : IsPolyTime fun w =>
    bitEncode (output (denseGrid w).1 (denseGrid w).2.1 (denseGrid w).2.2) := by
  have hs : IsPolyTime fun w : List Bool => (decodeCNF w).isEmpty := by
    convert isPolyTime_padDense.comp polyIsEmpty using 2 with w
    simp only [Function.comp_apply, padDense]
    cases h : (decodeCNF w).isEmpty <;> simp
  have hl : PolyCount fun w : List Bool => w.length / 2 :=
    (PolyCount.length (polyDecode polyEncode)).div (PolyCount.const 2)
  have hrows : PolyCount fun w => (denseGrid w).1 := by
    convert PolyCount.ite hs (PolyCount.const 1)
      (((PolyCount.length isPolyTime_padDense).sub (hl.add (PolyCount.const 2))).div
        (((PolyCount.const 2).mul hl).add (PolyCount.const 1))) using 2 with w
    cases h : (decodeCNF w).isEmpty
    · have he := length_paddedBits (decodeCNF_clause_length_le w)
      simp only [denseGrid, padDense, h, Bool.false_eq_true, ite_false, List.length_append,
        List.length_cons, List.length_replicate, he]
      symm
      apply Nat.div_eq_of_eq_mul_left (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [denseGrid, h, ite_true]
  have hcols : PolyCount fun w => (denseGrid w).2.1 := by
    convert PolyCount.ite hs (PolyCount.const 1) hl using 2 with w
    unfold denseGrid
    dsimp only
    split <;> rfl
  have hbits : IsPolyTime fun w => (denseGrid w).2.2 := by
    convert polyIte hs (polyConst [true, false])
      (((hl.add hrows).add (PolyCount.const 2)).drop isPolyTime_padDense) using 2 with w
    cases h : (decodeCNF w).isEmpty
    · simp only [denseGrid, padDense, h, Bool.false_eq_true, ite_false]
      generalize paddedBits _ _ = l
      rw [show ∀ a b : List Bool, a ++ false :: (b ++ false :: l) =
        (a ++ false :: (b ++ [false])) ++ l by simp, List.drop_left' (by simp; omega)]
    · simp only [denseGrid, h, ite_true]
  exact polyOutput hrows hcols hbits

end Emission

/-! ### The reduction -/

section Reduction

variable {m n : ℕ}

private theorem output_wellFormed (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    WellFormed (output m n bits) := by
  have hN : 2 ≤ order m n := le_trans (by decide) (order_lower hm hn)
  rw [wellFormed_iff_metricDimension_and_planar]
  refine ⟨⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ?_, ?_, ?_⟩, planar hN bits⟩
  · rintro ⟨x, y⟩ he
    obtain ⟨hx, hy, hl, _⟩ := mem_edgeList.mp he
    exact ⟨hx, hy, hl.ne, fun h => hl.asymm (mem_edgeList.mp h).2.2.1⟩
  · exact (numbering hN bits).connected_iff.mp (connected hN bits)
  · exact Nat.mul_pos (Nat.mul_pos hm hn) (by decide)
  · change m * n * 96325 ≤ 26376 * (m * n) * 16
    omega

private theorem output_feasible (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    MetricDimension.MetricDimensionFeasible (output m n bits) ↔ GridSat m n bits := by
  have hN : 2 ≤ order m n := le_trans (by decide) (order_lower hm hn)
  let e := numbering hN bits
  have hK : 3 * Fintype.card (Fin (order m n)) + m * n * 17197 = m * n * 96325 := by
    rw [Fintype.card_fin, order]
    omega
  rw [← cover_iff hm hn bits, ← resolving_iff (paired hN bits) (connected hN bits), hK]
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S.map e.symm.toEquiv.toEmbedding, by rwa [card_map], fun x y hxy => ?_⟩
    obtain ⟨z, hz, hd⟩ := h (e x) (e y) (e.injective.ne hxy)
    refine ⟨e.symm z, mem_map_of_mem _ hz, ?_⟩
    rwa [← e.dist_eq, ← e.dist_eq, e.apply_symm_apply, dist_comm (u := e y)]
  · rintro ⟨S, hS, h⟩
    refine ⟨S.map e.toEquiv.toEmbedding, by rwa [card_map], fun x y hxy => ?_⟩
    obtain ⟨z, hz, hd⟩ := h (e.symm x) (e.symm y) (e.symm.injective.ne hxy)
    refine ⟨e z, mem_map_of_mem _ hz, ?_⟩
    rwa [← e.dist_eq, ← e.dist_eq, e.apply_symm_apply, e.apply_symm_apply, dist_comm (u := y)] at hd

open MetaMathlibExt BitstringEncoding Cslib.Complexity DenseSAT in
/-- **SAT reduces to METRIC DIMENSION on planar graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT61]; Díaz, Pottonen, Serna and
van Leeuwen (2017), Theorem 3.6. -/
public theorem satDec_polyManyOneRed_metricDimensionPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec metricDimensionPlanarDec := by
  refine (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, polyMap, fun w => ?_⟩
  obtain ⟨hm, hn, hs⟩ := denseGrid_spec w
  rw [Bool.eq_iff_iff, denseSatDec, metricDimensionPlanarDec_bitEncode_iff]
  simp only [decide_eq_true_eq, and_iff_right (output_wellFormed hm hn _)]
  exact hs.symm.trans (output_feasible hm hn _).symm

end Reduction

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionPlanar
