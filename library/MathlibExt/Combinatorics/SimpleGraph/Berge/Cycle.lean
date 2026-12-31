/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import MathlibExt.Combinatorics.SimpleGraph.Berge.InducedSeq
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Cycles in Berge graphs

This file studies cycles in finite Berge graphs. A shortest closed walk of odd length gives an
induced cycle of the same length. In a Berge graph this can only be a triangle, so every finite
Berge graph without triangles is bipartite. The colouring arguments for two-joins and for dominant
pairs use this. The first two lemmas give the indices of the next and the previous vertex on a
cycle.
-/

@[expose] public section

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

/- The vertex after `u` on the cycle. -/
theorem Internal.exists_after {k : ℕ} (u : Fin k) :
    ∃ v : Fin k, v.val = u.val + 1 ∨ u.val + 1 = k ∧ v.val = 0 := by
  have lu := u.isLt
  by_cases h : u.val + 1 < k
  · exact ⟨⟨u.val + 1, h⟩, Or.inl rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩

/- The vertex before `u` on the cycle. -/
theorem Internal.exists_before {k : ℕ} (u : Fin k) :
    ∃ v : Fin k, u.val = v.val + 1 ∨ v.val + 1 = k ∧ u.val = 0 := by
  have lu := u.isLt
  by_cases h : 0 < u.val
  · refine ⟨⟨u.val - 1, by omega⟩, Or.inl ?_⟩
    change u.val = u.val - 1 + 1
    omega
  · refine ⟨⟨k - 1, by omega⟩, Or.inr ⟨?_, by omega⟩⟩
    change k - 1 + 1 = k
    omega

/-- If a closed walk of odd length is at most as long as every other closed walk of odd length in
the graph, then the graph has an induced cycle of the same length, a triangle when this length is
three. -/
theorem _root_.SimpleGraph.shortest_odd_embedding {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v)
    (ho : Odd p.length)
    (hmin : ∀ u : V, ∀ q : G.Walk u u, q.length < p.length → Even q.length) :
    Nonempty (cycleGraph p.length ↪g G) := by
  have ho' := Nat.odd_iff.mp ho
  have h1 := p.length_ne_one
  have hn : 3 ≤ p.length := by omega
  have bound (i j : Fin p.length) (hij : i < j)
      (q : G.Walk (p.getVert i) (p.getVert j)) :
      j.val - i.val ≤ q.length ∨ p.length - (j.val - i.val) ≤ q.length := by
    have hlt : i.val < j.val := hij
    let a := ((p.take j.val).drop i.val).copy (by
      rw [Walk.take_getVert, inf_eq_right.mpr hlt.le]) rfl
    let b := (p.drop j.val).append (p.take i.val)
    have ha : a.length = j.val - i.val := by
      simp [a]
    have hb : b.length = p.length - j.val + i.val := by
      simp [b]
    by_contra! h
    have ea := Nat.even_iff.mp (hmin _ (q.reverse.append a) (by
      rw [Walk.length_append, Walk.length_reverse, ha]; omega))
    have eb := Nat.even_iff.mp (hmin _ (q.append b) (by rw [Walk.length_append, hb]; omega))
    rw [Walk.length_append, Walk.length_reverse, ha] at ea
    rw [Walk.length_append, hb] at eb
    omega
  have sep (i j : Fin p.length) (hij : i < j) : p.getVert i ≠ p.getVert j := by
    intro e
    have h := bound i j hij ((Walk.nil (u := p.getVert i)).copy rfl e)
    rw [Walk.length_copy, Walk.length_nil] at h
    omega
  have forward (i j : Fin p.length) (hij : i < j) (h : G.Adj (p.getVert i) (p.getVert j)) :
      (cycleGraph p.length).Adj i j := by
    have hb := bound i j hij h.toWalk
    rw [Adj.length_toWalk] at hb
    rw [cycleGraph_adj', Fin.val_sub, Fin.val_sub]
    rcases hb with h | h
    · right
      rw [show p.length - i.val + j.val = 1 + p.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · left
      rw [show p.length - j.val + i.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨⟨fun i => p.getVert i, ?_⟩, ?_⟩⟩
  · intro i j e
    exact le_antisymm (le_of_not_gt fun h => sep _ _ h e.symm) (le_of_not_gt fun h => sep _ _ h e)
  · intro i j
    change G.Adj (p.getVert i) (p.getVert j) ↔ _
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact forward _ _ hij h
      · exact (h.ne rfl).elim
      · exact (forward _ _ hij h.symm).symm
    intro h
    have he := p.adj_getVert_succ (i := p.length - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at he
    rcases cycleGraph_adj_val h with heq | heq | ⟨h₀, hl⟩ | ⟨h₀, hl⟩
    · rw [heq]
      exact (p.adj_getVert_succ j.isLt).symm
    · rw [heq]
      exact p.adj_getVert_succ i.isLt
    · rw [h₀, hl, Walk.getVert_zero]
      exact he.symm
    · rw [h₀, hl, Walk.getVert_zero]
      exact he

/-- A finite Berge graph is bipartite or has clique number at least three. A shortest odd closed
walk, if one exists, gives an induced cycle. -/
theorem _root_.SimpleGraph.IsBerge.bipartite_or_triangle {V : Type*} {G : SimpleGraph V}
    (h : IsBerge G) [Finite V] :
    G.IsBipartite ∨ 3 ≤ G.cliqueNum := by
  classical
  by_cases hb : G.IsBipartite
  · exact Or.inl hb
  right
  rw [isBipartite_iff_forall_walk_even_length] at hb
  push Not at hb
  let P (n : ℕ) := ∃ (v : V) (p : G.Walk v v), p.length = n ∧ Odd n
  have hex : ∃ n, P n := by
    obtain ⟨v, p, h⟩ := hb
    exact ⟨_, v, p, rfl, h⟩
  obtain ⟨v, p, hp, ho⟩ := Nat.find_spec hex
  have hp' : Odd p.length := hp.symm ▸ ho
  have hmin : ∀ u : V, ∀ q : G.Walk u u, q.length < p.length → Even q.length := by
    intro u q hq
    rw [hp] at hq
    exact Nat.not_odd_iff_even.mp fun h => Nat.find_min hex hq ⟨u, q, rfl, h⟩
  obtain ⟨e⟩ := shortest_odd_embedding p hp' hmin
  have hn : p.length = 3 := by
    have hlt : ¬5 ≤ p.length := fun h5 => (h p.length h5 hp').1.false e
    have h1 := p.length_ne_one
    have ho' := Nat.odd_iff.mp hp'
    omega
  have hQ : G.IsClique (Finset.univ.map e.toEmbedding : Set V) := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    apply e.map_adj_iff.mpr
    rw [cycleGraph_eq_top_iff.mpr hn.le]
    exact fun h => hxy (congrArg _ h)
  simpa [hn] using hQ.card_le_cliqueNum

end SimpleGraph.Berge
