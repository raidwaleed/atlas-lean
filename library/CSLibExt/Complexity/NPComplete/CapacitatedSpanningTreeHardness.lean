/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Partition
public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to CAPACITATED SPANNING TREE

`satDec_polyManyOneRed_capacitatedSpanningTree` composes the library's reductions from SAT to
CLIQUE, INDEPENDENT SET, VERTEX COVER, SUBSET SUM and PARTITION with a reduction from PARTITION to
CAPACITATED SPANNING TREE. An instance of PARTITION is a list `l` of natural numbers, the sizes.
With the total `T`, it asks for a sublist with a sum `r` such that `2 r = T`. The map has two
cases.

* The bit string decodes to a list `l`. The graph has a root `0`, two hubs `1` and `2`, and one
  item for each position in `l`. The root is joined to both hubs, and every item is joined to both
  hubs. All edges have capacity `T` and length `0`. The root and the hubs have the requirement `0`,
  the item of a size `a` has the requirement `2 a`, and the bound on the length is `0`. This
  instance is always well formed.
* The bit string does not decode. It goes to the graph without vertices with `v₀ = 0`, which is
  malformed.

Let a sublist have a sum `r` with `2 r = T`. Join both hubs to the root, the items of the sublist
to the hub `1` and all other items to the hub `2`. In this tree the requirements below the edge
from a hub to the root sum to `T`. An edge between a hub and an item has only that item below it,
and its requirement is at most `T`, since it is one of the terms of such a sum.

Conversely, let a spanning tree respect the capacities. The path from an item to the root ends
with one of the two edges of the graph between a hub and the root, since the root has no other
neighbours. For each of these two edges take the sum of the sizes of the items whose path uses it.
The sums `r` and `r'` satisfy `T ≤ r + r'`. A used edge has capacity `T`, and for an unused one
the sum is `0`, so `2 r ≤ T` and `2 r' ≤ T`. Hence `2 r = T`.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND5] CAPACITATED SPANNING TREE (not read;
unverified); C. H. Papadimitriou, "The complexity of the capacitated tree problem", Networks 8
(1978), 217-230, doi:10.1002/net.3230080306 (not read; unverified), for the hardness of the
problem. The reduction from PARTITION is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Partition (PartitionInstance PartitionFeasible partitionDec)

/-! ### The map -/

-- The root `0`, the hubs `1` and `2`, and one vertex `j + 3` for each size, joined to both hubs.
private def network (l : PartitionInstance) : CapacitatedSpanningTreeInstance :=
  (l.length + 3, [(0, 1, l.sum, 0), (0, 2, l.sum, 0)] ++
    ((List.range l.length).map (fun j => (1, j + 3, l.sum, 0)) ++
      (List.range l.length).map fun j => (2, j + 3, l.sum, 0)),
    0, [0, 0, 0] ++ l.map (fun a => 2 * a), 0)

private def rejected : CapacitatedSpanningTreeInstance := (0, [], 0, [], 0)

private theorem polyNetwork : PolyRaw network := by
  have h3 {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) :
      PolyRaw (fun a => f a + 3) := ((hf.comp PolyRaw.succ).comp PolyRaw.succ).comp PolyRaw.succ
  have hs : PolyRaw (fun l : PartitionInstance => l.sum) := PolyRaw.sum
  have hrow (c : ℕ) : PolyRaw (fun l : PartitionInstance =>
      (List.range l.length).map fun j => (c, j + 3, l.sum, 0)) :=
    PolyRaw.listMap (f := fun (l : PartitionInstance) j => ((c, j + 3, l.sum, 0) : ℕ × ℕ × ℕ × ℕ))
      PolyRaw.rangeLength ((PolyRaw.const c).pair ((h3 PolyRaw.snd).pair
        ((PolyRaw.fst.comp hs).pair (PolyRaw.const 0))))
  have hedge (c : ℕ) : PolyRaw (fun l : PartitionInstance => (0, c, l.sum, 0)) :=
    (PolyRaw.const 0).pair ((PolyRaw.const c).pair (hs.pair (PolyRaw.const 0)))
  unfold network
  exact (h3 PolyRaw.length).pair ((((hedge 1).cons (hedge 2).singleton).append
    ((hrow 1).append (hrow 2))).pair ((PolyRaw.const 0).pair
      (((PolyRaw.const [0, 0, 0]).append (by fun_prop)).pair (PolyRaw.const 0))))

/-! ### The network -/

section Network

variable {l : PartitionInstance}

private theorem mem_links {e : ℕ × ℕ × ℕ × ℕ} : e ∈ (network l).2.1 ↔
    e = (0, 1, l.sum, 0) ∨ e = (0, 2, l.sum, 0) ∨
      ∃ j < l.length, e = (1, j + 3, l.sum, 0) ∨ e = (2, j + 3, l.sum, 0) := by
  simp only [network, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range, or_assoc]
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, hj, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr rfl⟩
  · rintro ⟨j, hj, rfl | rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩

private theorem mem_endpoints {a b : ℕ} : (a, b) ∈ endpoints (network l) ↔
    (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ ∃ j < l.length, b = j + 3) := by
  simp only [endpoints, List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩
    rcases mem_links.mp he with rfl | rfl | ⟨j, hj, rfl | rfl⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr ⟨Or.inl rfl, j, hj, rfl⟩
    · exact Or.inr ⟨Or.inr rfl, j, hj, rfl⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, j, hj, rfl⟩)
    · exact ⟨_, mem_links.mpr (Or.inl rfl), rfl⟩
    · exact ⟨_, mem_links.mpr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, mem_links.mpr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩)), rfl⟩
    · exact ⟨_, mem_links.mpr (Or.inr (Or.inr ⟨j, hj, Or.inr rfl⟩)), rfl⟩

private theorem wellFormed_network (l : PartitionInstance) : WellFormed (network l) := by
  refine ⟨⟨?_, fun e he => ?_⟩, Nat.succ_pos _, ?_⟩
  · simp only [endpoints, network, List.map_append, List.map_cons, List.map_nil, List.map_map]
    refine List.Nodup.append (by decide) (List.Nodup.append
      (List.nodup_range.map fun a b h => by simpa using h)
      (List.nodup_range.map fun a b h => by simpa using h) ?_) ?_
    · intro p hp hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, -, h⟩ := List.mem_map.mp hq
      simp at h
    · intro p hp hq
      rcases List.mem_append.mp hq with hq | hq <;> obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq <;>
        simp at hp
  · obtain ⟨a, b⟩ := e
    have h := mem_endpoints.mp he
    have hab : a < b ∧ b < l.length + 3 := by
      rcases h with ⟨rfl, h⟩ | ⟨h, j, hj, rfl⟩ <;> omega
    refine ⟨hab.1.trans hab.2, hab.2, hab.1.ne, fun h' => ?_⟩
    rcases mem_endpoints.mp h' with ⟨h1, h2⟩ | ⟨h1, j, hj, h2⟩ <;> simp only at h1 h2 hab <;>
      rcases h with ⟨h3, h4⟩ | ⟨h3, i, hi, h4⟩ <;> omega
  · simp only [network, List.length_append, List.length_cons, List.length_nil, List.length_map]
    omega

private theorem edgeLength_eq_zero (s : Sym2 (Fin (network l).1)) :
    edgeLength (network l) s = 0 := by
  unfold edgeLength
  cases h : entry (network l) s with
  | none => rfl
  | some e =>
    rcases mem_links.mp (List.mem_of_find?_eq_some h) with rfl | rfl | ⟨j, -, rfl | rfl⟩ <;> rfl

private theorem capacity_le (s : Sym2 (Fin (network l).1)) :
    capacity (network l) s ≤ l.sum := by
  unfold capacity
  cases h : entry (network l) s with
  | none => exact Nat.zero_le _
  | some e =>
    rcases mem_links.mp (List.mem_of_find?_eq_some h) with rfl | rfl | ⟨j, -, rfl | rfl⟩ <;>
      exact le_rfl

private theorem capacity_eq {s : Sym2 (Fin (network l).1)} (hs : s ∈ (Graph (network l)).edgeSet) :
    capacity (network l) s = l.sum := by
  have hne : entry (network l) s ≠ none := by
    intro h
    have h := List.find?_eq_none.mp h
    induction s with
    | _ u v =>
      obtain ⟨-, hE⟩ := (SimpleGraph.fromRel_adj _ _ _).mp ((SimpleGraph.mem_edgeSet _).mp hs)
      rcases hE with hE | hE
      · obtain ⟨e, he, h'⟩ := List.mem_map.mp hE
        simp only [Prod.mk.injEq] at h'
        exact h e he (by simp [h'.1, h'.2])
      · obtain ⟨e, he, h'⟩ := List.mem_map.mp hE
        simp only [Prod.mk.injEq] at h'
        exact h e he (by simp [h'.1, h'.2, Sym2.eq_swap])
  unfold capacity
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne
  rw [he]
  rcases mem_links.mp (List.mem_of_find?_eq_some he) with rfl | rfl | ⟨j, -, rfl | rfl⟩ <;> rfl

-- The vertex of the size at position `j`.
private def item (j : Fin l.length) : Fin (network l).1 :=
  ⟨j.val + 3, Nat.add_lt_add_right j.isLt 3⟩

private theorem requirement_item (j : Fin l.length) :
    (network l).2.2.2.1.getD (item j) 0 = 2 * l[j] := by
  change ([0, 0, 0] ++ l.map fun a => 2 * a).getD (j.val + 3) 0 = _
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem requirement_low {u : Fin (network l).1} (hu : u.val < 3) :
    (network l).2.2.2.1.getD u 0 = 0 := by
  change ([0, 0, 0] ++ l.map fun a => 2 * a).getD u.val 0 = _
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hu)]
  have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 := by omega
  rcases this with h | h | h <;> simp [h]

-- The requirements of a set of vertices come from the sizes in it.
private theorem sum_requirements (P : Fin (network l).1 → Prop) [DecidablePred P] :
    ∑ u ∈ Finset.univ.filter P, (network l).2.2.2.1.getD u 0 =
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin l.length => P (item j)), l[j] := by
  classical
  have hinj : Function.Injective (item (l := l)) := fun a b h =>
    Fin.ext (by simpa [item] using congrArg Fin.val h)
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun j _ => requirement_item j,
    ← Finset.sum_image (f := fun u => (network l).2.2.2.1.getD (u : Fin (network l).1).val 0)
      (g := item) fun a _ b _ h => hinj h]
  symm
  refine Finset.sum_subset (fun u hu => ?_) fun u hu hu' => ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · by_cases h3 : u.val < 3
    · exact requirement_low h3
    · have hj : u.val - 3 < l.length := by
        have : u.val < l.length + 3 := u.isLt
        omega
      have he : item ⟨u.val - 3, hj⟩ = u := Fin.ext (by simp only [item]; omega)
      exact absurd (Finset.mem_image.mpr ⟨⟨u.val - 3, hj⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he.symm ▸ (Finset.mem_filter.mp hu).2⟩, he⟩) hu'

-- A partition is a set of positions that holds half of the total.
private theorem partition_iff :
    PartitionFeasible l ↔ ∃ S : Finset (Fin l.length), 2 * ∑ j ∈ S, l[j] = l.sum := by
  have h (z : ℕ) := List.exists_sublist_map_sum_eq_iff (List.finRange l.length)
    (List.nodup_finRange _) l.get z
  simp only [List.map_get_finRange, List.mem_finRange, implies_true, true_and] at h
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨S, hS⟩ := (h _).mp ⟨s, hs, rfl⟩
    exact ⟨S, by rw [show ∑ j ∈ S, l[j] = s.sum from hS]; omega⟩
  · rintro ⟨S, hS⟩
    obtain ⟨s, hs, hsum⟩ := (h _).mpr ⟨S, rfl⟩
    have : s.sum = ∑ j ∈ S, l[j] := hsum
    exact ⟨s, hs, by omega⟩

private theorem partition_of_tree (h : CapacitatedSpanningTreeFeasible (network l)) :
    PartitionFeasible l := by
  classical
  obtain ⟨hv, T, hT, htree, -, hcap⟩ := h
  let root : Fin (network l).1 := ⟨(network l).2.2.1, hv⟩
  have hroot : root.val = 0 := rfl
  let hub (c : ℕ) (hc : c < 3) : Fin (network l).1 := ⟨c, hc.trans_le (Nat.le_add_left 3 _)⟩
  let U (c : ℕ) (hc : c < 3) (u : Fin (network l).1) : Prop :=
    ∃ p : T.Walk u root, p.IsPath ∧ s(root, hub c hc) ∈ p.edges
  have hload (c : ℕ) (hc : c < 3) :
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin l.length => U c hc (item j)), l[j] ≤ l.sum := by
    refine (sum_requirements (U c hc)).symm.trans_le ?_
    by_cases he : s(root, hub c hc) ∈ T.edgeSet
    · exact (hcap _ he).trans (capacity_le _)
    · rw [Finset.sum_eq_zero fun u hu => ?_]
      · exact Nat.zero_le _
      · obtain ⟨p, -, hp⟩ := (Finset.mem_filter.mp hu).2
        exact absurd (p.edges_subset_edgeSet hp) he
  -- The path of every item to the root ends with one of the two edges of the graph between a hub
  -- and the root.
  have hlast (j : Fin l.length) : U 1 (by omega) (item j) ∨ U 2 (by omega) (item j) := by
    obtain ⟨p, hp, -⟩ := htree.existsUnique_path (item j) root
    have key {a b : Fin (network l).1} (q : T.Walk a b) (ha : a = root) (hab : a ≠ b) :
        s(root, hub 1 (by omega)) ∈ q.edges ∨ s(root, hub 2 (by omega)) ∈ q.edges := by
      cases q with
      | nil => exact absurd rfl hab
      | @cons _ v _ hadj q =>
        subst ha
        obtain ⟨-, hE⟩ := (SimpleGraph.fromRel_adj _ _ _).mp (hT hadj)
        have hv : v.val = 1 ∨ v.val = 2 := by
          rcases hE with hE | hE <;> rcases mem_endpoints.mp hE with ⟨h1, h2⟩ | ⟨h1, i, -, h2⟩ <;>
            omega
        rw [SimpleGraph.Walk.edges_cons]
        rcases hv with hv | hv
        · have : v = hub 1 (by omega) := Fin.ext hv
          exact Or.inl (this ▸ List.mem_cons_self)
        · have : v = hub 2 (by omega) := Fin.ext hv
          exact Or.inr (this ▸ List.mem_cons_self)
    have hne : root ≠ item j := fun h => by
      have := congrArg Fin.val h
      simp only [item] at this
      omega
    rcases key p.reverse rfl hne with h | h
    · exact Or.inl ⟨p, hp, by simpa using h⟩
    · exact Or.inr ⟨p, hp, by simpa using h⟩
  have h1 := hload 1 (by omega)
  have h2 := hload 2 (by omega)
  have h3 : l.sum ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin l.length => U 1 (by omega) (item j)), l[j] +
      ∑ j ∈ Finset.univ.filter (fun j : Fin l.length => U 2 (by omega) (item j)), l[j] := by
    rw [← Fin.sum_univ_getElem, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases hlast j with h | h
    · rw [ite_eq_left h]
      exact Nat.le_add_right _ _
    · exact (ite_eq_left h).ge.trans (Nat.le_add_left _ _)
  exact partition_iff.mpr ⟨Finset.univ.filter fun j => U 1 (by omega) (item j), by omega⟩

private theorem tree_of_partition (h : PartitionFeasible l) :
    CapacitatedSpanningTreeFeasible (network l) := by
  classical
  obtain ⟨S, hS⟩ := partition_iff.mp h
  have h3 : 3 ≤ (network l).1 := Nat.le_add_left 3 _
  let root : Fin (network l).1 := ⟨0, by omega⟩
  -- The hub of an item: `1` for the chosen positions and `2` for the others.
  let hub (j : Fin l.length) : Fin (network l).1 := if j ∈ S then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hhub (j : Fin l.length) : (hub j).val = if j ∈ S then 1 else 2 := by
    simp only [hub]
    split_ifs <;> rfl
  have hpos (u : Fin (network l).1) (hu : ¬ u.val < 3) : u.val - 3 < l.length := by
    have : u.val < l.length + 3 := u.isLt
    omega
  let parent (u : Fin (network l).1) : Fin (network l).1 :=
    if hu : u.val < 3 then root else hub ⟨u.val - 3, hpos u hu⟩
  have hitem (j : Fin l.length) : parent (item j) = hub j := by
    have h : ¬ (item j).val < 3 := by simp [item]
    simp only [parent, h, ↓reduceDIte]
    exact congrArg hub (Fin.ext (by simp [item]))
  have hlow {u : Fin (network l).1} (hu : u.val < 3) : parent u = root := by simp [parent, hu]
  have hhub3 (j : Fin l.length) : (hub j).val < 3 ∧ (hub j).val ≠ 0 := by
    rw [hhub]
    split_ifs <;> omega
  have hcase (u : Fin (network l).1) : u.val < 3 ∨ ∃ j, u = item j := by
    by_cases hu : u.val < 3
    · exact Or.inl hu
    · exact Or.inr ⟨⟨u.val - 3, hpos u hu⟩, Fin.ext (by simp only [item]; omega)⟩
  let F : MetaMathlibExt.TreewidthDuality.ParentTree := {
    Node := Fin (network l).1
    root := root
    parent := parent
    depth := fun u => if u.val = 0 then 0 else if u.val < 3 then 1 else 2
    fixed := hlow (by simp [root])
    down := by
      intro u hu
      have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
      rcases hcase u with h | ⟨j, rfl⟩
      · simp [hlow h, root, hu0, h]
      · have := hhub3 j
        rw [hitem, ite_eq_right this.2, ite_eq_left this.1, ite_eq_right hu0]
        simp [item] }
  have htree : F.graph.IsTree := F.isTree
  have hadj1 (j : Fin l.length) : F.graph.Adj (item j) (hub j) := by
    have h := F.adj_parent (t := item j) fun h => by
      have := congrArg Fin.val h
      simp [item, F, root] at this
    rwa [show F.parent (item j) = hub j from hitem j] at h
  have hadj0 (j : Fin l.length) : F.graph.Adj (hub j) root := by
    have h := F.adj_parent (t := hub j) fun h => (hhub3 j).2 (congrArg Fin.val h)
    rwa [show F.parent (hub j) = root from hlow (hhub3 j).1] at h
  -- The path of an item to the root goes through its hub.
  have hpath (j : Fin l.length) {e : Sym2 (Fin (network l).1)}
      (h : ∃ p : F.graph.Walk (item j) root, p.IsPath ∧ e ∈ p.edges) :
      e = s(item j, hub j) ∨ e = s(hub j, root) := by
    obtain ⟨p, hp, he⟩ := h
    have hne : item j ≠ root := fun h => by
      have := congrArg Fin.val h
      simp [item, root] at this
    have hq : (SimpleGraph.Walk.cons (hadj1 j) (.cons (hadj0 j) .nil)).IsPath := by
      simp [SimpleGraph.Walk.cons_isPath_iff, (hadj1 j).ne, (hadj0 j).ne, hne]
    rw [(htree.existsUnique_path _ _).unique hp hq] at he
    simpa using he
  have hsub : F.graph ≤ Graph (network l) := by
    have key {u v : Fin (network l).1} (huv : u ≠ v) (h : parent u = v) :
        (v.val, u.val) ∈ endpoints (network l) := by
      subst h
      rcases hcase u with h | ⟨j, rfl⟩
      · rw [hlow h] at huv ⊢
        have : u.val ≠ 0 := fun h => huv (Fin.ext h)
        exact mem_endpoints.mpr (Or.inl ⟨rfl, by omega⟩)
      · rw [hitem]
        have := hhub3 j
        exact mem_endpoints.mpr (Or.inr ⟨by omega, j.val, j.isLt, rfl⟩)
    intro u v h
    obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, ?_⟩
    rcases h with h | h
    · exact Or.inr (key hne h)
    · exact Or.inl (key hne.symm h)
  refine ⟨Nat.succ_pos _, F.graph, hsub, htree, ?_, fun e he => ?_⟩
  · rw [Finset.sum_eq_zero fun e _ => edgeLength_eq_zero e]
    exact Nat.zero_le _
  · rw [capacity_eq (SimpleGraph.edgeSet_mono hsub he)]
    refine (sum_requirements fun u => ∃ p : F.graph.Walk u root, p.IsPath ∧ e ∈ p.edges).trans_le ?_
    -- All items below one edge have the same hub.
    have hside (i j : Fin l.length) (hi : e = s(item i, hub i) ∨ e = s(hub i, root))
        (hj : e = s(item j, hub j) ∨ e = s(hub j, root)) : i ∈ S ↔ j ∈ S := by
      have h : i = j ∨ (hub i).val = (hub j).val := by
        have hi' := hhub3 i
        have hj' := hhub3 j
        have hi3 : (item i).val = i.val + 3 := rfl
        have hj3 : (item j).val = j.val + 3 := rfl
        have h0 : root.val = 0 := rfl
        rcases hi with rfl | rfl <;> rcases hj with hj | hj <;>
          rcases Sym2.eq_iff.mp hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          have h1 := congrArg Fin.val h1 <;> have h2 := congrArg Fin.val h2 <;>
          first
            | exact Or.inl (Fin.ext (by omega))
            | exact Or.inr (by omega)
      rcases h with rfl | h
      · exact Iff.rfl
      · rw [hhub, hhub] at h
        by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2] at h ⊢
    have hcompl : ∑ j ∈ S, l[j] + ∑ j ∈ Sᶜ, l[j] = l.sum := by
      rw [Finset.sum_add_sum_compl]
      exact Fin.sum_univ_getElem l
    rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun j : Fin l.length =>
      ∃ p : F.graph.Walk (item j) root, p.IsPath ∧ e ∈ p.edges) with h0 | ⟨i, hi⟩
    · rw [h0]
      simp
    · have hi := hpath i (Finset.mem_filter.mp hi).2
      by_cases hiS : i ∈ S
      · have := Finset.sum_le_sum_of_subset (f := fun j : Fin l.length => l[j])
          (s := Finset.univ.filter fun j : Fin l.length =>
            ∃ p : F.graph.Walk (item j) root, p.IsPath ∧ e ∈ p.edges) (t := S)
          fun j hj => (hside i j hi (hpath j (Finset.mem_filter.mp hj).2)).mp hiS
        omega
      · have := Finset.sum_le_sum_of_subset (f := fun j : Fin l.length => l[j])
          (s := Finset.univ.filter fun j : Fin l.length =>
            ∃ p : F.graph.Walk (item j) root, p.IsPath ∧ e ∈ p.edges) (t := Sᶜ)
          fun j hj => Finset.mem_compl.mpr
            (mt (hside i j hi (hpath j (Finset.mem_filter.mp hj).2)).mpr hiS)
        omega

end Network

private theorem not_wellFormed_rejected : ¬ WellFormed rejected := fun h =>
  absurd h.2.1 (lt_irrefl 0)

private theorem partitionReduction :
    Cslib.Complexity.PolyManyOneRed partitionDec capacitatedSpanningTreeDec := by
  have h := PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) polyNetwork rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have target_iff (j : CapacitatedSpanningTreeInstance) :
      capacitatedSpanningTreeDec (bitEncode j) = true ↔
        WellFormed j ∧ CapacitatedSpanningTreeFeasible j := by
    simp [capacitatedSpanningTreeDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, target_iff]
  unfold partitionDec
  cases hx : bitDecode (α := PartitionInstance) x with
  | none => simp [not_wellFormed_rejected]
  | some l =>
    simp only [Option.elim_some, decide_eq_true_eq]
    rw [and_iff_right (wellFormed_network l)]
    exact ⟨tree_of_partition, partition_of_tree⟩

/-- **SAT reduces to CAPACITATED SPANNING TREE.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND5]; Papadimitriou (1978). -/
public theorem satDec_polyManyOneRed_capacitatedSpanningTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec capacitatedSpanningTreeDec :=
  ((((Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
    Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec).trans
    Cslib.Complexity.Karp.vertexCoverDec_polyManyOneRed_subsetSumDec).trans
    Partition.subsetSum_polyManyOneRed_partition).trans partitionReduction

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree
