/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Induced cycles and the components outside a closed neighborhood

This module characterizes the simple graphs without induced cycles of length at least four by the
components of the graph outside the closed neighborhood of each vertex.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

-- In `Fin (n + 2)`, `u - v = 1` when `u` follows `v`, or `u = 0` and `v` is last.
private theorem sub_eq_one_iff {n : ℕ} (u v : Fin (n + 2)) :
    u - v = 1 ↔ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = n + 1) := by
  have hu := u.isLt
  have hv := v.isLt
  rw [Fin.ext_iff, Fin.val_sub, Fin.val_one]
  rcases le_or_gt v.val u.val with h | h
  · rw [show n + 2 - v.val + u.val = (u.val - v.val) + (n + 2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

-- Components of `G - N[b]` meeting two non-adjacent neighbors: if `a` and `c` are distinct
-- non-adjacent neighbors of `b`, and some vertices `x` and `y` outside `b` and its neighbors,
-- adjacent to `a` and to `c` respectively, lie in one component of the graph induced on the
-- vertices outside `b` and its neighbors, then `G` contains an induced cycle with at least four
-- vertices: `b` closes a shortest walk from `a` to `c` in the graph induced on `a`, `c` and the
-- vertices outside `b` and its neighbors.
private theorem exists_cycleGraph_isIndContained_of_reachable {b a c : V} (hba : G.Adj b a)
    (hbc : G.Adj b c) (hac : ¬ G.Adj a c) (hne : a ≠ c)
    {x y : {v | v ≠ b ∧ ¬ G.Adj b v}} (hax : G.Adj a x) (hcy : G.Adj c y)
    (hxy : (G.induce {v | v ≠ b ∧ ¬ G.Adj b v}).Reachable x y) :
    ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  let S : Set V := {v | v ≠ b ∧ ¬ G.Adj b v} ∪ {a, c}
  have hS : {v | v ≠ b ∧ ¬ G.Adj b v} ⊆ S := Set.subset_union_left
  let a' : S := ⟨a, by simp [S]⟩
  let c' : S := ⟨c, by simp [S]⟩
  have hreach : (G.induce S).Reachable a' c' :=
    (show (G.induce S).Adj a' (Set.inclusion hS x) from hax).reachable.trans <|
      (hxy.map (G.induceHomOfLE hS).toHom).trans
        (show (G.induce S).Adj c' (Set.inclusion hS y) from hcy).symm.reachable
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hm2 : 1 < p.length := hp ▸ hreach.one_lt_dist_of_ne_of_not_adj
    (fun h => hne (congrArg Subtype.val h)) hac
  -- The vertex at position `i` is at distance `i` from `a`, so distinct positions carry distinct
  -- vertices, and only consecutive ones are adjacent.
  have hd {i : ℕ} (hi : i ≤ p.length) : (G.induce S).dist a' (p.getVert i) = i := by
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take i), Walk.take_length, min_eq_left hi]
  have hinj {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
      (h : (p.getVert i : V) = p.getVert j) : i = j := by
    rw [← hd hi, ← hd hj, Subtype.ext h]
  have hadjw {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
      G.Adj (p.getVert i) (p.getVert j) ↔ i = j + 1 ∨ j = i + 1 := by
    constructor
    · intro h
      have hij : i ≠ j := fun e => h.ne (by rw [e])
      have := Adj.diff_dist_adj (G := G.induce S) (u := a') h
      rw [hd hi, hd hj] at this
      omega
    · rintro (rfl | rfl)
      · exact (p.adj_getVert_succ hi).symm
      · exact p.adj_getVert_succ hj
  -- The vertices of the walk are not `b`, and only its ends are adjacent to `b`.
  have hnb (i : ℕ) : (p.getVert i : V) ≠ b := fun h =>
    absurd (h ▸ (p.getVert i).2) (by simp [S, hba.ne, hbc.ne])
  have hadjb {i : ℕ} (hi : i ≤ p.length) : G.Adj (p.getVert i) b ↔ i = 0 ∨ i = p.length := by
    constructor
    · intro h
      rcases (p.getVert i).2 with h' | h' | h'
      · exact absurd h.symm h'.2
      · exact .inl (hinj hi (Nat.zero_le _) (by rw [h', p.getVert_zero]))
      · exact .inr (hinj hi le_rfl (by rw [h', p.getVert_length]))
    · rintro (rfl | rfl)
      · rw [p.getVert_zero]
        exact hba.symm
      · rw [p.getVert_length]
        exact hbc.symm
  -- The cycle formed by the walk and `b`.
  let f : Fin (p.length + 2) → V := fun i => if (i : ℕ) ≤ p.length then p.getVert i else b
  have hf_inj : Function.Injective f := by
    intro i j hij
    simp only [f] at hij
    split_ifs at hij with h1 h2 h2
    · exact Fin.ext (hinj h1 h2 hij)
    · exact absurd hij (hnb _)
    · exact absurd hij.symm (hnb _)
    · exact Fin.ext (by omega)
  have hf_adj (i j : Fin (p.length + 2)) :
      G.Adj (f i) (f j) ↔ (cycleGraph (p.length + 2)).Adj i j := by
    rw [cycleGraph_adj, sub_eq_one_iff, sub_eq_one_iff]
    simp only [f]
    split_ifs with h1 h2 h2
    · rw [hadjw h1 h2]
      omega
    · rw [hadjb h1]
      omega
    · rw [G.adj_comm, hadjb h2]
      omega
    · simp only [SimpleGraph.irrefl, false_iff]
      omega
  exact ⟨p.length + 2, by omega, ⟨⟨⟨f, hf_inj⟩, fun {i j} => hf_adj i j⟩⟩⟩

-- An induced cycle with at least four vertices gives a vertex `b`, two distinct non-adjacent
-- neighbors `a` and `c` of `b`, and neighbors of `a` and of `c` joined around the cycle outside
-- `b` and its neighbors.
private theorem exists_reachable_of_isIndContained {k : ℕ} (hk : 4 ≤ k)
    (h : (cycleGraph k).IsIndContained G) :
    ∃ b a c, G.Adj b a ∧ G.Adj b c ∧ ¬ G.Adj a c ∧ a ≠ c ∧
      ∃ x y : {v | v ≠ b ∧ ¬ G.Adj b v}, G.Adj a x ∧ G.Adj c y ∧
        (G.induce {v | v ≠ b ∧ ¬ G.Adj b v}).Reachable x y := by
  obtain ⟨f⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 + 2 := ⟨k - 4, by omega⟩
  let p : ℕ → Fin (m + 2 + 2) := fun i => ⟨i % (m + 2 + 2), Nat.mod_lt _ (by omega)⟩
  have hp {i : ℕ} (hi : i < m + 2 + 2) : (p i).val = i := Nat.mod_eq_of_lt hi
  have adj {i j : ℕ} (hi : i < m + 2 + 2) (hj : j < m + 2 + 2) :
      G.Adj (f (p i)) (f (p j)) ↔
        (i = j + 1 ∨ (i = 0 ∧ j = m + 2 + 1)) ∨ (j = i + 1 ∨ (j = 0 ∧ i = m + 2 + 1)) := by
    rw [f.map_adj_iff, cycleGraph_adj, sub_eq_one_iff, sub_eq_one_iff, hp hi, hp hj]
  have ne {i j : ℕ} (hi : i < m + 2 + 2) (hj : j < m + 2 + 2) (hij : i ≠ j) :
      f (p i) ≠ f (p j) := fun h =>
    hij (by simpa [hp hi, hp hj] using congrArg Fin.val (f.injective h))
  have mem {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ m + 2) :
      f (p j) ∈ {v | v ≠ f (p 0) ∧ ¬ G.Adj (f (p 0)) v} :=
    ⟨ne (by omega) (by omega) (by omega), fun h => by
      rw [adj (by omega) (by omega)] at h
      omega⟩
  -- The vertices at positions `2, …, j` are joined outside `f (p 0)` and its neighbors.
  have reach : ∀ j (h2 : 2 ≤ j) (hj : j ≤ m + 2),
      (G.induce {v | v ≠ f (p 0) ∧ ¬ G.Adj (f (p 0)) v}).Reachable
        ⟨f (p 2), mem le_rfl (by omega)⟩ ⟨f (p j), mem h2 hj⟩ := by
    intro j h2
    induction j, h2 using Nat.le_induction with
    | base => exact fun _ => Reachable.refl _
    | succ j h2 ih =>
      intro hj
      refine (ih (by omega)).trans (Adj.reachable ?_)
      change G.Adj (f (p j)) (f (p (j + 1)))
      rw [adj (by omega) (by omega)]
      omega
  refine ⟨f (p 0), f (p 1), f (p (m + 2 + 1)), ?_, ?_, ?_,
    ne (by omega) (by omega) (by omega), ⟨f (p 2), mem le_rfl (by omega)⟩,
    ⟨f (p (m + 2)), mem (by omega) le_rfl⟩, ?_, ?_, reach _ (by omega) le_rfl⟩
  · rw [adj (by omega) (by omega)]
    omega
  · rw [adj (by omega) (by omega)]
    omega
  · rw [adj (by omega) (by omega)]
    omega
  · change G.Adj (f (p 1)) (f (p 2))
    rw [adj (by omega) (by omega)]
    omega
  · change G.Adj (f (p (m + 2 + 1))) (f (p (m + 2)))
    rw [adj (by omega) (by omega)]
    omega

/-- **Induced cycles of length at least four and the components outside a closed
neighborhood.** Let $G$ be a simple graph with vertex set $V$, finite or infinite. For a vertex
$b$, write $N[b]$ for the set made of $b$ and its neighbors, and $G - N[b]$ for the subgraph of
$G$ induced on $V \setminus N[b]$. For $k \ge 3$, write $C_k$ for the cycle with vertices
$0, 1, \dots, k - 1$, in which $i$ and $j$ are adjacent exactly when $j \equiv i \pm 1 \pmod k$.
Then the following are equivalent:

1. for every $k \ge 4$, the cycle $C_k$ is not an induced subgraph of $G$, that is, there is no
   injective map $f$ from the vertices of $C_k$ to $V$ such that $f(i)$ and $f(j)$ are adjacent in
   $G$ exactly when $i$ and $j$ are adjacent in $C_k$;

2. for every vertex $b$ and all distinct non-adjacent neighbors $a$ and $c$ of $b$, no connected
   component of $G - N[b]$ contains both a neighbor of $a$ and a neighbor of $c$: whenever
   $x, y \in V \setminus N[b]$ with $x$ adjacent to $a$ and $y$ adjacent to $c$, there is no walk
   from $x$ to $y$ in $G - N[b]$.

Condition 2 holds vacuously when no vertex has two distinct non-adjacent neighbors, for instance
when $G$ is complete; it also covers $x = y$, which rules out a common neighbor of $a$ and $c$
outside $N[b]$.

Source: derived here. -/
theorem forall_not_isIndContained_cycleGraph_iff (G : SimpleGraph V) :
    (∀ k, 4 ≤ k → ¬ (cycleGraph k).IsIndContained G) ↔
      ∀ ⦃b a c : V⦄, G.Adj b a → G.Adj b c → ¬ G.Adj a c → a ≠ c →
        ∀ ⦃x y : {v | v ≠ b ∧ ¬ G.Adj b v}⦄, G.Adj a x → G.Adj c y →
          ¬ (G.induce {v | v ≠ b ∧ ¬ G.Adj b v}).Reachable x y := by
  constructor
  · intro hG b a c hba hbc hac hne x y hax hcy hxy
    obtain ⟨k, hk, hind⟩ :=
      exists_cycleGraph_isIndContained_of_reachable hba hbc hac hne hax hcy hxy
    exact hG k hk hind
  · intro h k hk hind
    obtain ⟨b, a, c, hba, hbc, hac, hne, x, y, hax, hcy, hxy⟩ :=
      exists_reachable_of_isIndContained hk hind
    exact h hba hbc hac hne hax hcy hxy

end SimpleGraph
