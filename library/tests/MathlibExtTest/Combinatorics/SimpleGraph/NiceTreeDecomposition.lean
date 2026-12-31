/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.NiceTreeDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for nice tree-decompositions

* The one-node decomposition of the graph on no vertices, rooted at its node, is nice: its root
  has no children and an empty bag, so it is a leaf node.
* The one-node decomposition of the graph on one vertex, with bag `{0}`, is not nice: its root
  bag is not empty.
* The graph on one vertex has a nice tree-decomposition on the path `0 — 1 — 2` rooted at `0`,
  with bags `∅`, `{0}`, `∅`: node `2` is a leaf node, node `1` an introduce node and the root `0`
  a forget node.
* The graph on no vertices has a nice tree-decomposition on the path `0 — 1 — 2` rooted at `1`,
  with all bags empty: the root `1` is a join node with children `0` and `2`, which are leaf
  nodes.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.SimpleGraph.NiceTreeDecomposition

open _root_.SimpleGraph

/-- The one-node decomposition of a graph with bag `B` covering every vertex, rooted at its
node. -/
abbrev oneNode {V : Type} (G : SimpleGraph V) (B : Set V) (hB : ∀ v, v ∈ B) :
    G.RootedTreeDecomposition where
  ι := Fin 1
  T := pathGraph 1
  isTree := isTree_pathGraph.mpr (by decide)
  bag _ := B
  cover v := ⟨0, hB v⟩
  edge_mem u v _ := ⟨0, hB u, hB v⟩
  coherent _ _ _ _ _ _ := fun _ h => h.1
  root := 0

-- The one-node decomposition of the graph on no vertices is nice.
example : (oneNode (⊥ : SimpleGraph (Fin 0)) ∅ (fun v => v.elim0)).IsNice := by
  refine ⟨fun t => Or.inl ⟨?_, rfl⟩, rfl⟩
  ext s
  simp [RootedTreeDecomposition.children, Fin.fin_one_eq_zero s, Fin.fin_one_eq_zero t]

-- The one-node decomposition of the graph on one vertex is not nice: its root bag is `{0}`.
example :
    ¬(oneNode (⊥ : SimpleGraph (Fin 1)) {0} (fun v => by simp [Fin.fin_one_eq_zero v])).IsNice :=
  fun h => by simpa [oneNode] using h.2

/-- The bags `∅`, `{0}`, `∅` on the path `0 — 1 — 2`. -/
def pathBag (t : Fin 3) : Set (Fin 1) := if t = 1 then {0} else ∅

/-- A nice tree-decomposition of the graph on one vertex: the path `0 — 1 — 2`, rooted at `0`,
with bags `∅`, `{0}`, `∅`. -/
abbrev pathDecomp : (⊥ : SimpleGraph (Fin 1)).RootedTreeDecomposition where
  ι := Fin 3
  T := pathGraph 3
  isTree := isTree_pathGraph.mpr (by decide)
  bag := pathBag
  cover v := ⟨1, by simp [pathBag, Fin.fin_one_eq_zero v]⟩
  edge_mem u v h := absurd h (by simp)
  coherent t₁ t₃ t₂ p hp ht₂ := by
    intro v ⟨h₁, h₃⟩
    have e₁ : t₁ = 1 := by by_contra h; simp [pathBag, h] at h₁
    have e₃ : t₃ = 1 := by by_contra h; simp [pathBag, h] at h₃
    subst e₁ e₃
    rw [Walk.isPath_iff_nil, Walk.nil_iff_support_eq] at hp
    rw [hp, List.mem_singleton] at ht₂
    subst ht₂
    exact h₁
  root := 0

private theorem dist_pathGraph_three (t : Fin 3) : (pathGraph 3).dist 0 t = t.val := by
  have hc : (pathGraph 3).Connected := (isTree_pathGraph.mpr (by decide)).connected
  have a01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have a12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  fin_cases t
  · simp
  · simpa using dist_eq_one_iff_adj.mpr a01
  · show (pathGraph 3).dist 0 2 = 2
    have hle : (pathGraph 3).dist 0 2 ≤ 2 :=
      dist_le (Walk.cons a01 (Walk.cons a12 Walk.nil))
    have h0 : (pathGraph 3).dist 0 2 ≠ 0 := by
      rw [Ne, hc.dist_eq_zero_iff]; decide
    have h1 : (pathGraph 3).dist 0 2 ≠ 1 := by
      rw [Ne, dist_eq_one_iff_adj]; simp [pathGraph_adj]
    omega

private theorem children_pathDecomp (t : Fin 3) :
    pathDecomp.children t = {s | s.val = t.val + 1} := by
  ext s
  change (pathGraph 3).Adj t s ∧ (pathGraph 3).dist 0 t < (pathGraph 3).dist 0 s ↔ s.val = t.val + 1
  rw [dist_pathGraph_three, dist_pathGraph_three, pathGraph_adj]
  fin_cases t <;> fin_cases s <;> simp

-- The graph on one vertex has a nice tree-decomposition with a leaf, an introduce and a
-- forget node.
example : pathDecomp.IsNice := by
  refine ⟨fun t => ?_, by simp [pathBag]⟩
  fin_cases t
  · -- the root `0` forgets the vertex `0` of its child `1`
    refine Or.inr (Or.inr (Or.inl ⟨1, ?_, 0, by simp [pathBag], ?_⟩))
    · rw [children_pathDecomp]; ext s; fin_cases s <;> simp
    · simp [pathBag]
  · -- node `1` introduces the vertex `0` above its child `2`
    refine Or.inr (Or.inl ⟨2, ?_, 0, by simp [pathBag], ?_⟩)
    · rw [children_pathDecomp]; ext s; fin_cases s <;> simp
    · simp [pathBag]
  · -- node `2` is a leaf node
    refine Or.inl ⟨?_, by simp [pathBag]⟩
    rw [children_pathDecomp]; ext s; fin_cases s <;> simp

/-- A tree-decomposition of the graph on no vertices: the path `0 — 1 — 2`, rooted at `1`, with
empty bags. -/
abbrev joinDecomp : (⊥ : SimpleGraph (Fin 0)).RootedTreeDecomposition where
  ι := Fin 3
  T := pathGraph 3
  isTree := isTree_pathGraph.mpr (by decide)
  bag _ := ∅
  cover v := v.elim0
  edge_mem u _ _ := u.elim0
  coherent _ _ _ _ _ _ := fun _ h => h.1
  root := 1

private theorem dist_pathGraph_three_one (t : Fin 3) :
    (pathGraph 3).dist 1 t = if t = 1 then 0 else 1 := by
  fin_cases t
  · simpa using dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 0)
  · simp
  · simpa using dist_eq_one_iff_adj.mpr (by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2)

private theorem children_joinDecomp (t : Fin 3) :
    joinDecomp.children t = if t = 1 then {0, 2} else ∅ := by
  ext s
  change (pathGraph 3).Adj t s ∧ (pathGraph 3).dist 1 t < (pathGraph 3).dist 1 s ↔ _
  rw [dist_pathGraph_three_one, dist_pathGraph_three_one, pathGraph_adj]
  fin_cases t <;> fin_cases s <;> simp

-- The graph on no vertices has a nice tree-decomposition whose root is a join node.
example : joinDecomp.IsNice := by
  refine ⟨fun t => ?_, rfl⟩
  fin_cases t
  · exact Or.inl ⟨by simpa using children_joinDecomp 0, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨0, 2, by decide, by simpa using children_joinDecomp 1,
      rfl, rfl⟩))
  · exact Or.inl ⟨by simpa using children_joinDecomp 2, rfl⟩

end MathlibExtTest.Combinatorics.SimpleGraph.NiceTreeDecomposition
