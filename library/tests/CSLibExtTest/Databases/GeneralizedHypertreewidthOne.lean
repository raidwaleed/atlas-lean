/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.GeneralizedHypertreewidthOne

/-!
# Tests for generalized hypertreewidth at most one

The queries have the relations `R` and `S` (relations `0` and `1`) and the variables `x, y, z`
(variables `0, 1, 2`).

* The triangle query `Q() ← R(x, y), R(y, z), R(z, x)` is not acyclic, so it does not lie in
  `GHW(1)`.
* The query `Q() ← S(x, y, z), R(x, y), R(y, z), R(z, x)` has a decomposition with one node, the
  bag `{x, y, z}` and the hyperedge of the atom `S(x, y, z)`, so it lies in `GHW(1)` and is acyclic.
* The query `Q() ← R(7)`, whose atom has no variable, has generalized hypertreewidth zero and is
  acyclic.
* The query `Q() ←` with an empty body has generalized hypertreewidth zero, so it lies in `GHW(1)`,
  but it is not acyclic: the equivalence needs an atom.
-/

namespace CSLibExtTest.Databases.GeneralizedHypertreewidthOne

open Cslib.Databases.GeneralizedHypertreewidth
open Cslib.Databases.ConjunctiveQueries.WithConstants
open Cslib.Databases.AcyclicSchema (HasJoinTree)

/-- A family of sets with at least three indices has no join tree if, for any three distinct indices
`i, j, k`, some element shared by the sets at `i` and `j` is missing from the set at `k`: any two
distinct nodes would then be adjacent, and a tree has no triangle. -/
private theorem not_hasJoinTree_of_triangle {N : Type*} {a b c : N} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {sch : N → Finset ℕ}
    (h : ∀ i j k : N, i ≠ j → k ≠ i → k ≠ j → ¬ sch i ∩ sch j ⊆ sch k) : ¬ HasJoinTree sch := by
  classical
  rintro ⟨T, hT, hp⟩
  have hadj (i j : N) (hij : i ≠ j) : T.Adj i j := by
    obtain ⟨p, hpath⟩ := (hT.connected i j).exists_isPath
    cases p with
    | nil => exact absurd rfl hij
    | @cons _ k _ hik q =>
      by_cases hkj : k = j
      · exact hkj ▸ hik
      · exact absurd (hp i j _ hpath k (by simp)) (h i j k hij hik.ne' hkj)
  exact hT.isAcyclic.cliqueFree_three {a, b, c}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hadj a b hab, hadj a c hac, hadj b c hbc⟩)

/-- `Q() ← R(x, y), R(y, z), R(z, x)`. -/
private def triangleQuery : Query :=
  ⟨[], [(0, [.var 0, .var 1]), (0, [.var 1, .var 2]), (0, [.var 2, .var 0])]⟩

private theorem not_isAcyclic_triangleQuery : ¬ triangleQuery.IsAcyclic := by
  have ha : (0, [.var 0, .var 1]) ∈ triangleQuery.atoms := by decide
  have hb : (0, [.var 1, .var 2]) ∈ triangleQuery.atoms := by decide
  have hc : (0, [.var 2, .var 0]) ∈ triangleQuery.atoms := by decide
  exact not_hasJoinTree_of_triangle (a := ⟨_, ha⟩) (b := ⟨_, hb⟩) (c := ⟨_, hc⟩)
    (by simp) (by simp) (by simp) (by decide)

example : triangleQuery ∉ GHW 1 := fun h =>
  not_isAcyclic_triangleQuery ((Query.mem_GHW_one_iff_isAcyclic (by decide)).mp h)

/-- `Q() ← S(x, y, z), R(x, y), R(y, z), R(z, x)`. -/
private def coveredTriangleQuery : Query :=
  ⟨[], (1, [.var 0, .var 1, .var 2]) :: triangleQuery.body⟩

private theorem coveredTriangleQuery_mem_GHW_one : coveredTriangleQuery ∈ GHW 1 := by
  let e : Finset ℕ := ([Term.var 0, .var 1, .var 2].flatMap Term.vars).toFinset
  have he : (e : Set ℕ) ∈ coveredTriangleQuery.hypergraph.edgeSet :=
    ⟨(1, [.var 0, .var 1, .var 2]), by decide, rfl⟩
  have hle : ∀ a ∈ coveredTriangleQuery.body, (a.2.flatMap Term.vars).toFinset ⊆ e := by decide
  let D : GeneralizedHypertreeDecomposition coveredTriangleQuery.hypergraph :=
    { nodeCount := 1
      tree := ⊥
      isTree := .of_subsingleton
      bag := fun _ => e
      bag_subset_vertexSet := fun _ => Hypergraph.subset_vertexSet_of_mem_edgeSet he
      edgeCover := fun _ => {(e : Set ℕ)}
      edgeCover_subset_edgeSet := fun _ => by simpa using he
      edge_subset_bag := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨0, Finset.coe_subset.mpr (hle a ha)⟩
      connected := fun _ _ => .of_subsingleton
      bag_subset_sUnion_edgeCover := fun _ => by simp }
  exact Nat.sInf_le (show 1 ∈ widthValues coveredTriangleQuery.hypergraph from
    ⟨D, by simp [GeneralizedHypertreeDecomposition.width, D]⟩)

example : coveredTriangleQuery.IsAcyclic :=
  (Query.mem_GHW_one_iff_isAcyclic (by decide)).mp coveredTriangleQuery_mem_GHW_one

/-- `Q() ← R(7)`. -/
private def groundQuery : Query := ⟨[], [(0, [.const 7])]⟩

private theorem generalizedHypertreewidth_groundQuery :
    groundQuery.generalizedHypertreewidth = 0 :=
  groundQuery.GHW_one_characterization.2.2.1 (by decide)

example : groundQuery.IsAcyclic :=
  (groundQuery.GHW_one_characterization.1 (by decide)).mp
    (generalizedHypertreewidth_groundQuery.trans_le zero_le_one)

example : (⟨[], []⟩ : Query) ∈ GHW 1 ∧ ¬ (⟨[], []⟩ : Query).IsAcyclic :=
  have h := (⟨[], []⟩ : Query).GHW_one_characterization.2.2.2 rfl
  ⟨h.1.trans_le zero_le_one, h.2.2⟩

end CSLibExtTest.Databases.GeneralizedHypertreewidthOne
