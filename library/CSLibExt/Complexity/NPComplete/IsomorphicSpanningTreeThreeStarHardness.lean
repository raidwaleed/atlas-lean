/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PartitionIntoP3sHardness
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to ISOMORPHIC SPANNING TREE for 3-stars

The reduction goes through PARTITION INTO PATHS OF LENGTH 2, to which SAT reduces by
`PartitionIntoP3s.satDec_polyManyOneRed_partitionIntoP3s`. Let `(n, E)` be a well-formed instance
with `n` divisible by `3` and `n ≤ 2 * E.length`, and let `k = n / 3 + 1`. The new instance
(`target`) has the graph on the vertices `0, …, n + 3` with the edges `E`, an edge from each of
`0, …, n - 1` to `n`, and the path `n, n + 1, n + 2, n + 3`; its tree is the 3-star with `k` legs
(`threeStar k`), on the same `n + 4` vertices.

* A partition of `0, …, n - 1` into triples, each containing a path `x, y, z` of two edges of `E`,
  gives a spanning tree isomorphic to the 3-star: the centre `n`, the leg `n + 1, n + 2, n + 3`, and
  a leg `x, y, z` for each triple (`feasible_target`).
* Conversely, in a spanning tree isomorphic to the 3-star, the vertex `n + 3` has only the neighbour
  `n + 2` in the graph. If `n ≥ 3`, the 3-star has at least two legs, so the image of `n + 3` is the
  end of a leg, and the images of `n + 2`, `n + 1` and `n` are the other vertices of that leg and
  the centre (`star_end`). The other legs consist of the vertices `0, …, n - 1`, and each of them is
  a path of two edges of `E` (`paths_of_feasible`).

For `n = 0` both instances are yes-instances: the graph is the path `0, 1, 2, 3`, which is itself
the 3-star with one leg. A partition into paths of length 2 needs `n` divisible by `3` and each
vertex at an edge, so `n ≤ 2 * E.length` (`size_of_feasible`); the bound keeps the list of edges at
`n` of polynomial length, since `n` is written in binary. Every other decoded instance, and a
bitstring that does not decode to an instance, become `(0, [(0, 0)], 0, [])`, which is malformed
because its edge is not between vertices of the graph.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND8] ISOMORPHIC SPANNING TREE, comment (c) (not
read; unverified). The construction and the proof are derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

open BitstringEncoding ComplexityTheory SimpleGraph
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open IsomorphicSpanningTree (IsomorphicSpanningTreeInstance IsomorphicSpanningTreeFeasible)
open PartitionIntoP3s (PartitionIntoP3sInstance PartitionIntoP3sFeasible partitionIntoP3sDec
  satDec_polyManyOneRed_partitionIntoP3s)

/-! ### The 3-star -/

private theorem mem_star {k a b : ℕ} : (a, b) ∈ threeStarEdges k ↔
    (a = 0 ∧ b % 3 = 1 ∧ b < 3 * k) ∨ (a % 3 ≠ 0 ∧ b = a + 1 ∧ b ≤ 3 * k) := by
  simp only [threeStarEdges, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, h⟩
    omega
  · intro h
    rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, rfl, h2⟩
    · exact ⟨(b - 1) / 3, by omega, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨(a - 1) / 3, by omega, by omega⟩

private theorem star_adj {k : ℕ} (a b : Fin (3 * k + 1)) : (threeStar k).Adj a b ↔
    ((a : ℕ) = 0 ∧ (b : ℕ) % 3 = 1) ∨ ((b : ℕ) = 0 ∧ (a : ℕ) % 3 = 1) ∨
      ((a : ℕ) % 3 ≠ 0 ∧ (b : ℕ) = a + 1) ∨ ((b : ℕ) % 3 ≠ 0 ∧ (a : ℕ) = b + 1) := by
  change a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ threeStarEdges k ∨ ((b : ℕ), (a : ℕ)) ∈ threeStarEdges k) ↔ _
  rw [mem_star, mem_star, Ne, Fin.ext_iff]
  have := a.isLt
  have := b.isLt
  omega

private theorem simple_star (k : ℕ) : (threeStarEdges k).Nodup ∧ ∀ e ∈ threeStarEdges k,
    e.1 < 3 * k + 1 ∧ e.2 < 3 * k + 1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ threeStarEdges k := by
  refine ⟨?_, fun ⟨a, b⟩ he => ?_⟩
  · unfold threeStarEdges
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
    · simp [List.nodup_cons, Prod.ext_iff]
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hij => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
      rintro e (rfl | rfl | rfl) <;> simp only [Prod.mk.injEq] <;> omega
  · have h := mem_star.mp he
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    have := mem_star.mp h'
    omega

private theorem star_connected (k : ℕ) : (threeStar k).Connected := by
  have hr : ∀ a : Fin (3 * k + 1), (threeStar k).Reachable 0 a := by
    intro a
    obtain ⟨a, ha⟩ := a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      by_cases h0 : a = 0
      · subst h0; exact Reachable.rfl
      by_cases h1 : a % 3 = 1
      · exact ((star_adj 0 ⟨a, ha⟩).mpr (Or.inl ⟨rfl, h1⟩)).reachable
      · refine (ih (a - 1) (by omega) (by omega)).trans
          ((star_adj ⟨a - 1, by omega⟩ ⟨a, ha⟩).mpr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))).reachable
        · change (a - 1) % 3 ≠ 0; omega
        · change a = a - 1 + 1; omega
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

private theorem star_isTree (k : ℕ) : (threeStar k).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨star_connected k, ?_⟩
  rw [threeStar, TreeMinorContainment.card_edgeSet_edgeGraph (simple_star k).1 (simple_star k).2,
    Nat.card_fin]
  simp [threeStarEdges]
  ring

/-! ### The graph -/

section Graph

variable (n : ℕ) (E : List (ℕ × ℕ))

/-- The list `E`, then the pairs `(v, n)` for `v < n`, then the pairs of the path
`n, n + 1, n + 2, n + 3`. -/
private def gEdges : List (ℕ × ℕ) :=
  E ++ (List.range n).map (fun v => (v, n)) ++ [(n, n + 1), (n + 1, n + 2), (n + 2, n + 3)]

/-- The number `n / 3 + 1` of legs of the 3-star in `target n E`. -/
private abbrev legs : ℕ := n / 3 + 1

/-- The instance with the edge list `gEdges n E` and the edge list of the 3-star with `legs n` legs,
both for `3 * legs n + 1` vertices. This number is `n + 4` when `3` divides `n`. -/
private def target : IsomorphicSpanningTreeInstance :=
  (3 * legs n + 1, gEdges n E, 3 * legs n + 1, threeStarEdges (legs n))

variable {n E}

private theorem mem_gEdges {a b : ℕ} : (a, b) ∈ gEdges n E ↔ (a, b) ∈ E ∨ (a < n ∧ b = n) ∨
    (a = n ∧ b = n + 1) ∨ (a = n + 1 ∧ b = n + 2) ∨ (a = n + 2 ∧ b = n + 3) := by
  simp only [gEdges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false]
  constructor
  · rintro ((h | ⟨v, hv, rfl, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hv, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨h1, rfl⟩ | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a, h1, rfl, rfl⟩)
    · exact Or.inr h

private theorem g_adj (a b : Fin (3 * legs n + 1)) :
    (IsomorphicSpanningTree.Graph (target n E)).Adj a b ↔ a ≠ b ∧
      (((a : ℕ), (b : ℕ)) ∈ gEdges n E ∨ ((b : ℕ), (a : ℕ)) ∈ gEdges n E) := Iff.rfl

private theorem simple_gEdges (hw : PartitionIntoP3s.WellFormed (n, E)) (h3 : n % 3 = 0) :
    (gEdges n E).Nodup ∧ ∀ e ∈ gEdges n E, e.1 < 3 * legs n + 1 ∧ e.2 < 3 * legs n + 1 ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ gEdges n E := by
  obtain ⟨hd, he⟩ := hw
  refine ⟨?_, fun ⟨a, b⟩ hab => ?_⟩
  · unfold gEdges
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hd,
      List.nodup_range.map fun a b h => congrArg Prod.fst h, ?_⟩, by simp, ?_⟩
    · simp only [List.mem_map, List.mem_range]
      rintro e h1 _ ⟨v, -, rfl⟩ rfl
      exact absurd (he _ h1).2.1 (by simp)
    · rintro e h1 f h2 rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rw [List.mem_append, List.mem_map] at h1
      simp only [List.mem_range] at h1
      rcases h1 with h1 | ⟨v, hv, rfl⟩
      · have := (he _ h1).1
        rcases h2 with rfl | rfl | rfl <;> simp at this
      · rcases h2 with h | h | h <;> simp [Prod.ext_iff] at h
  · have hl : 3 * legs n + 1 = n + 4 := by unfold legs; omega
    rw [hl]
    rcases mem_gEdges.mp hab with h | ⟨h1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := he _ h
      refine ⟨by simp only; omega, by simp only; omega, h3, fun h' => ?_⟩
      rcases mem_gEdges.mp h' with h' | h' | h' | h' | h' <;> first | exact h4 h' | omega
    all_goals refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, fun h' => ?_⟩
    all_goals rcases mem_gEdges.mp h' with h' | h' | h' | h' | h' <;>
      first | exact absurd (he _ h').1 (by simp) | omega

private theorem wellFormed_target (hw : PartitionIntoP3s.WellFormed (n, E)) (h3 : n % 3 = 0) :
    WellFormed (target n E) :=
  ⟨⟨simple_gEdges hw h3, simple_star (legs n), star_isTree (legs n)⟩, legs n, ⟨Iso.refl⟩⟩

/-! ### From a partition into paths to a spanning 3-star -/

private theorem mem_three {n : ℕ} {t : List (Fin n)} (ht : t.length = 3 ∧ t.Nodup)
    {x y z v : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hv : v ∈ t) : v = x ∨ v = y ∨ v = z := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp ht.1
  have hd := ht.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.nodup_cons] at *
  simp only [Fin.ext_iff, ne_eq] at *
  omega

private theorem g_adj_of_edge {a b : Fin (3 * legs n + 1)} (hne : a ≠ b)
    (h : ((a : ℕ), (b : ℕ)) ∈ gEdges n E ∨ ((b : ℕ), (a : ℕ)) ∈ gEdges n E) :
    (IsomorphicSpanningTree.Graph (target n E)).Adj a b := (g_adj a b).mpr ⟨hne, h⟩

private theorem feasible_target (h3 : n % 3 = 0) (hn : 0 < n)
    (hp : PartitionIntoP3sFeasible (n, E)) : IsomorphicSpanningTreeFeasible (target n E) := by
  obtain ⟨T, hT, hlen, hpath⟩ := hp
  have : NeZero n := ⟨by omega⟩
  set m := T.length
  have hnm : n = 3 * m := by
    have h1 := hT.length_eq
    rw [List.length_flatten, List.length_finRange] at h1
    change (List.map List.length T).sum = n at h1
    have hr : T.map List.length = List.replicate m 3 := List.eq_replicate_iff.mpr
      ⟨by simp [m], fun b hb => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb; exact (hlen t ht).1⟩
    rw [hr, List.sum_replicate, smul_eq_mul] at h1
    omega
  have hd := hT.nodup_iff.mpr (List.nodup_finRange n)
  -- the path in each triple
  have hxyz : ∀ j, j < m → ∃ x y z : Fin n, x ∈ T.getD j [] ∧ y ∈ T.getD j [] ∧
      z ∈ T.getD j [] ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ (PartitionIntoP3s.Graph (n, E)).Adj x y ∧
        (PartitionIntoP3s.Graph (n, E)).Adj y z := by
    intro j hj
    have hm : T.getD j [] ∈ T := List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := hpath _ hm
    exact ⟨x, y, z, hx, hy, hz, h⟩
  choose! X Y Z hX hY hZ hXY hYZ hXZ hA hB using hxyz
  -- the vertex of the graph for each vertex of the star
  let q : ℕ → ℕ := fun s => if s = 0 then n else if s ≤ 3 then n + s else
    if (s - 1) % 3 = 0 then X ((s - 1) / 3 - 1) else
      if (s - 1) % 3 = 1 then Y ((s - 1) / 3 - 1) else Z ((s - 1) / 3 - 1)
  have hq0 : q 0 = n := rfl
  have hqs (s : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ 3) : q s = n + s := by
    simp only [q]; rw [ite_eq_right (by omega), ite_eq_left h2]
  have hqx (j : ℕ) : q (3 * j + 4) = X j := by
    simp only [q]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  have hqy (j : ℕ) : q (3 * j + 5) = Y j := by
    simp only [q]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 2; omega
  have hqz (j : ℕ) : q (3 * j + 6) = Z j := by
    simp only [q]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    congr 2; omega
  have hk : 3 * legs n + 1 = n + 4 := by unfold legs; omega
  have hq : ∀ s < 3 * legs n + 1, q s < 3 * legs n + 1 := by
    intro s hs
    rw [hk] at *
    by_cases h0 : s = 0
    · rw [h0, hq0]; omega
    by_cases h1 : s ≤ 3
    · rw [hqs s (by omega) h1]; omega
    obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ s = 3 * j + 4 + r :=
      ⟨(s - 4) / 3, (s - 4) % 3, by omega, by omega⟩
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · rw [Nat.add_zero, hqx]; have := (X j).isLt; omega
    · rw [hqy]; have := (Y j).isLt; omega
    · rw [hqz]; have := (Z j).isLt; omega
  let f : Fin (3 * legs n + 1) → Fin (3 * legs n + 1) := fun s => ⟨q s, hq s s.isLt⟩
  have hfs : Function.Surjective f := by
    intro w
    by_cases hw : (w : ℕ) < n
    · obtain ⟨t, ht, hv⟩ := List.mem_flatten.mp (hT.mem_iff.mpr (List.mem_finRange ⟨w, hw⟩))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
      have hg : T.getD j [] = T[j] := List.getD_eq_getElem _ _ hj
      have hlt (r : ℕ) (hr : r < 3) : 3 * j + 4 + r < 3 * legs n + 1 := by
        rw [hk, hnm]; omega
      rcases mem_three (hlen _ ht) (hg ▸ hX j hj) (hg ▸ hY j hj) (hg ▸ hZ j hj) (hXY j hj)
        (hYZ j hj) (hXZ j hj) hv with h | h | h
      · exact ⟨⟨3 * j + 4, by simpa using hlt 0 (by omega)⟩, Fin.ext (by
          change q (3 * j + 4) = (w : ℕ); rw [hqx]; exact (congrArg Fin.val h).symm)⟩
      · exact ⟨⟨3 * j + 5, hlt 1 (by omega)⟩, Fin.ext (by
          change q (3 * j + 5) = (w : ℕ); rw [hqy]; exact (congrArg Fin.val h).symm)⟩
      · exact ⟨⟨3 * j + 6, hlt 2 (by omega)⟩, Fin.ext (by
          change q (3 * j + 6) = (w : ℕ); rw [hqz]; exact (congrArg Fin.val h).symm)⟩
    · have := w.isLt
      by_cases h0 : (w : ℕ) = n
      · exact ⟨⟨0, by omega⟩, Fin.ext (by change q 0 = (w : ℕ); rw [hq0, h0])⟩
      · exact ⟨⟨(w : ℕ) - n, by omega⟩, Fin.ext (by
          change q ((w : ℕ) - n) = (w : ℕ); rw [hqs _ (by omega) (by omega)]; omega)⟩
  have hfi : Function.Injective f := Finite.injective_iff_surjective.mpr hfs
  let p : Fin (3 * legs n + 1) ≃ Fin (3 * legs n + 1) := Equiv.ofBijective f ⟨hfi, hfs⟩
  refine ⟨(threeStar (legs n)).map p.toEmbedding, ?_, (Iso.map p _).symm.isTree_iff.mpr
    (star_isTree _), ⟨(Iso.map p _).symm⟩⟩
  intro u v huv
  obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp huv
  have hE (x y : Fin n) (h : (PartitionIntoP3s.Graph (n, E)).Adj x y) :
      ((x : ℕ), (y : ℕ)) ∈ gEdges n E ∨ ((y : ℕ), (x : ℕ)) ∈ gEdges n E :=
    ((fromRel_adj _ _ _).mp h).2.imp (fun h => mem_gEdges.mpr (Or.inl h))
      fun h => mem_gEdges.mpr (Or.inl h)
  have key (a b : ℕ) (hb : b < 3 * legs n + 1)
      (h : (a = 0 ∧ b % 3 = 1) ∨ (a % 3 ≠ 0 ∧ b = a + 1)) :
      (q a, q b) ∈ gEdges n E ∨ (q b, q a) ∈ gEdges n E := by
    rw [hk] at hb
    rcases h with ⟨rfl, h1⟩ | ⟨h1, rfl⟩
    · by_cases hb1 : b = 1
      · subst hb1; rw [hq0, hqs 1 le_rfl (by omega)]
        exact Or.inl (mem_gEdges.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · obtain ⟨j, rfl⟩ : ∃ j, b = 3 * j + 4 := ⟨(b - 4) / 3, by omega⟩
        rw [hq0, hqx]
        exact Or.inr (mem_gEdges.mpr (Or.inr (Or.inl ⟨(X j).isLt, rfl⟩)))
    · by_cases ha : a ≤ 3
      · rw [hqs a (by omega) (by omega), hqs (a + 1) (by omega) (by omega)]
        refine Or.inl (mem_gEdges.mpr (Or.inr (Or.inr (Or.inr ?_))))
        omega
      · have hj : (a - 4) / 3 < m := by omega
        by_cases h2 : a % 3 = 1
        · obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j + 4 := ⟨(a - 4) / 3, by omega⟩
          rw [hqx, show 3 * j + 4 + 1 = 3 * j + 5 by omega, hqy]
          exact hE _ _ (hA j (by omega))
        · obtain ⟨j, rfl⟩ : ∃ j, a = 3 * j + 5 := ⟨(a - 5) / 3, by omega⟩
          rw [hqy, show 3 * j + 5 + 1 = 3 * j + 6 by omega, hqz]
          exact hE _ _ (hB j (by omega))
  refine g_adj_of_edge (hfi.ne hab.ne) ?_
  change (q a, q b) ∈ gEdges n E ∨ (q b, q a) ∈ gEdges n E
  rcases (star_adj a b).mp hab with h | h | h | h
  · exact key a b b.isLt (Or.inl h)
  · exact (key b a a.isLt (Or.inl h)).symm
  · exact key a b b.isLt (Or.inr h)
  · exact (key b a a.isLt (Or.inr h)).symm

/-! ### From a spanning 3-star to a partition into paths -/

/-- A vertex of the 3-star with at least two legs whose neighbours are all equal to `t0` is the end
of a leg, and `t0` is the vertex before it. -/
private theorem star_end {k : ℕ} (hk : 2 ≤ k) {s t0 : Fin (3 * k + 1)}
    (h : ∀ t, (threeStar k).Adj s t → t = t0) :
    (s : ℕ) % 3 = 0 ∧ (s : ℕ) ≠ 0 ∧ (t0 : ℕ) + 1 = s := by
  have hs := s.isLt
  have ht := t0.isLt
  have adj (t : ℕ) (ht : t < 3 * k + 1)
      (hst : ((s : ℕ) = 0 ∧ t % 3 = 1) ∨ (t = 0 ∧ (s : ℕ) % 3 = 1) ∨
      ((s : ℕ) % 3 ≠ 0 ∧ t = s + 1) ∨ (t % 3 ≠ 0 ∧ (s : ℕ) = t + 1)) : t = t0 :=
    congrArg Fin.val (h ⟨t, ht⟩ ((star_adj s ⟨t, ht⟩).mpr hst))
  by_cases h0 : (s : ℕ) = 0
  · have := adj 1 (by omega) (by omega)
    have := adj 4 (by omega) (by omega)
    omega
  by_cases h1 : (s : ℕ) % 3 = 1
  · have := adj 0 (by omega) (by omega)
    have := adj (s + 1) (by omega) (by omega)
    omega
  by_cases h2 : (s : ℕ) % 3 = 2
  · have := adj (s - 1) (by omega) (by omega)
    have := adj (s + 1) (by omega) (by omega)
    omega
  have := adj (s - 1) (by omega) (by omega)
  omega

private theorem paths_of_feasible (h3 : n % 3 = 0) (hn : 3 ≤ n)
    (hwE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (hf : IsomorphicSpanningTreeFeasible (target n E)) :
    PartitionIntoP3sFeasible (n, E) := by
  have hf' : ∃ H : SimpleGraph (Fin (3 * legs n + 1)),
      H ≤ IsomorphicSpanningTree.Graph (target n E) ∧
      H.IsTree ∧ Nonempty (H ≃g threeStar (legs n)) := hf
  obtain ⟨H, hle, -, ⟨φ⟩⟩ := hf'
  have hk : 3 * legs n + 1 = n + 4 := by unfold legs; omega
  have hk2 : 2 ≤ legs n := by unfold legs; omega
  -- neighbours in the graph
  have gadj {u v : Fin (3 * legs n + 1)} (h : H.Adj u v) :
      ((u : ℕ), (v : ℕ)) ∈ gEdges n E ∨ ((v : ℕ), (u : ℕ)) ∈ gEdges n E :=
    ((g_adj u v).mp (hle h)).2
  have hEn (a b : ℕ) (h : (a, b) ∈ E) : a < n ∧ b < n := hwE _ h
  let V (s : ℕ) (hs : s < n + 4) : Fin (3 * legs n + 1) := ⟨s, by omega⟩
  set C := V n (by omega)
  set A1 := V (n + 1) (by omega)
  set A2 := V (n + 2) (by omega)
  set A3 := V (n + 3) (by omega)
  have nbr {x y : Fin (3 * legs n + 1)} (h : (threeStar (legs n)).Adj (φ x) y) :
      H.Adj x (φ.symm y) := by
    rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact h
  have nbl (a b : ℕ) (h : (a, b) ∈ gEdges n E ∨ (b, a) ∈ gEdges n E) :
      (b = n + 3 → a = n + 2) ∧ (b = n + 2 → a = n + 1 ∨ a = n + 3) ∧
        (b = n + 1 → a = n ∨ a = n + 2) ∧ (a < n → b < n → (a, b) ∈ E ∨ (b, a) ∈ E) := by
    rcases h with h | h <;> rcases mem_gEdges.mp h with h' | h' | h' | h' | h'
    all_goals first
      | (have := hEn _ _ h'
         exact ⟨by omega, by omega, by omega, fun _ _ => by
           first | exact Or.inl h' | exact Or.inr h'⟩)
      | exact ⟨by omega, by omega, by omega, by omega⟩
  have nbv {x y : Fin (3 * legs n + 1)} (h : H.Adj x y) := nbl (y : ℕ) (x : ℕ) (gadj h).symm
  -- the end of the leg of `A3`
  have hA3 : ∀ t, (threeStar (legs n)).Adj (φ A3) t → t = φ A2 := by
    intro t ht
    have h := (nbv (nbr ht)).1 rfl
    rw [show t = φ (φ.symm t) by simp]
    exact congrArg φ (Fin.ext h)
  obtain ⟨hs3, hs0, hs2⟩ := star_end hk2 hA3
  set s := (φ A3 : ℕ)
  have hsl : s < 3 * legs n + 1 := (φ A3).isLt
  -- the vertex before it
  have hA1 : (φ A1 : ℕ) + 2 = s := by
    have hadj : (threeStar (legs n)).Adj (φ A2) ⟨s - 2, by omega⟩ :=
      (star_adj _ _).mpr (Or.inr (Or.inr (Or.inr ⟨by simp only; omega, by simp only; omega⟩)))
    have h := (nbv (nbr hadj)).2.1 rfl
    have hne : (φ.symm ⟨s - 2, by omega⟩ : ℕ) ≠ n + 3 := by
      intro he
      have := congrArg (fun x => (φ x : ℕ)) (Fin.ext (a := φ.symm ⟨s - 2, by omega⟩) (b := A3) he)
      simp only [φ.apply_symm_apply] at this
      omega
    have : φ.symm ⟨s - 2, by omega⟩ = A1 := Fin.ext (by change _ = n + 1; omega)
    rw [← this, φ.apply_symm_apply]; simp only; omega
  -- the centre
  have hC : (φ C : ℕ) = 0 := by
    have hadj : (threeStar (legs n)).Adj (φ A1) 0 :=
      (star_adj _ _).mpr (Or.inr (Or.inl ⟨rfl, by omega⟩))
    have h := (nbv (nbr hadj)).2.2.1 rfl
    have hne : (φ.symm 0 : ℕ) ≠ n + 2 := by
      intro he
      have := congrArg (fun x => (φ x : ℕ)) (Fin.ext (a := φ.symm 0) (b := A2) he)
      simp only [φ.apply_symm_apply, Fin.val_zero] at this
      omega
    have : φ.symm 0 = C := Fin.ext (by change _ = n; omega)
    rw [← this, φ.apply_symm_apply]; rfl
  -- the other legs give the paths
  have hφ (x : Fin (3 * legs n + 1)) (hx : n ≤ (x : ℕ)) :
      (φ x : ℕ) = 0 ∨ (φ x : ℕ) + 2 = s ∨ (φ x : ℕ) + 1 = s ∨ (φ x : ℕ) = s := by
    have := x.isLt
    rcases (by omega : (x : ℕ) = n ∨ (x : ℕ) = n + 1 ∨ (x : ℕ) = n + 2 ∨ (x : ℕ) = n + 3)
      with h | h | h | h
    · rw [show x = C from Fin.ext h]; exact Or.inl hC
    · rw [show x = A1 from Fin.ext h]; exact Or.inr (Or.inl hA1)
    · rw [show x = A2 from Fin.ext h]; exact Or.inr (Or.inr (Or.inl hs2))
    · rw [show x = A3 from Fin.ext h]; exact Or.inr (Or.inr (Or.inr rfl))
  have hsmall (r : ℕ) (hr : r < 3 * legs n + 1) (h0 : r ≠ 0) (h1 : (r - 1) / 3 ≠ s / 3 - 1) :
      (φ.symm ⟨r, hr⟩ : ℕ) < n := by
    by_contra h
    have := hφ (φ.symm ⟨r, hr⟩) (by omega)
    rw [φ.apply_symm_apply] at this
    simp only at this
    omega
  let L := (List.range (legs n)).filter fun j => j ≠ s / 3 - 1
  let SV := L.flatMap fun j => [3 * j + 1, 3 * j + 2, 3 * j + 3]
  have mem_SV {r : ℕ} (hr : r ∈ SV) :
      r < 3 * legs n + 1 ∧ r ≠ 0 ∧ (r - 1) / 3 ≠ s / 3 - 1 := by
    simp only [SV, L, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hr
    omega
  let g : ℕ → Fin n := fun r =>
    ⟨((φ.symm ⟨r % (3 * legs n + 1), Nat.mod_lt _ (by omega)⟩ : Fin _) : ℕ) % n,
      Nat.mod_lt _ (by omega)⟩
  have hg {r : ℕ} (hr : r ∈ SV) :
      (g r : ℕ) = (φ.symm ⟨r, (mem_SV hr).1⟩ : ℕ) ∧ (φ.symm ⟨r, (mem_SV hr).1⟩ : ℕ) < n := by
    obtain ⟨h1, h2, h3⟩ := mem_SV hr
    have hl := hsmall r h1 h2 h3
    have e : (⟨r % (3 * legs n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (3 * legs n + 1)) =
        ⟨r, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
    simp only [g, e]
    exact ⟨Nat.mod_eq_of_lt hl, hl⟩
  have hginj {r r' : ℕ} (hr : r ∈ SV) (hr' : r' ∈ SV) (h : g r = g r') : r = r' := by
    have := congrArg Fin.val h
    rw [(hg hr).1, (hg hr').1] at this
    exact congrArg Fin.val (φ.symm.injective (Fin.ext this))
  have hSVnd : SV.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · simp [List.nodup_cons]
    · refine (List.nodup_range.filter _).pairwise_of_forall_ne fun i _ j _ hij => ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
      omega
  have hmemL {j : ℕ} (hj : j ∈ L) (r : ℕ) (hr : r = 3 * j + 1 ∨ r = 3 * j + 2 ∨ r = 3 * j + 3) :
      r ∈ SV := by
    refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hr
  refine ⟨L.map fun j => [g (3 * j + 1), g (3 * j + 2), g (3 * j + 3)], ?_, ?_, ?_⟩
  · have he : (L.map fun j => [g (3 * j + 1), g (3 * j + 2), g (3 * j + 3)]).flatten =
        SV.map g := by
      simp only [SV, List.flatMap, List.map_flatten, List.map_map, Function.comp_def,
        List.map_cons, List.map_nil]
    rw [he]
    refine (List.perm_ext_iff_of_nodup (hSVnd.map_on fun r hr r' hr' h => hginj hr hr' h)
      (List.nodup_finRange n)).mpr fun v => ⟨fun _ => List.mem_finRange v, fun _ => ?_⟩
    let x : Fin (3 * legs n + 1) := ⟨v, by omega⟩
    have hx : (φ x : ℕ) ∈ SV := by
      have h1 := (φ x).isLt
      have h0 : (φ x : ℕ) ≠ 0 := fun h => by
        have := congrArg Fin.val (φ.injective (Fin.ext (h.trans hC.symm) : φ x = φ C))
        simp [x, C, V] at this; omega
      have hne (y : Fin (3 * legs n + 1)) (hy : n ≤ (y : ℕ)) : φ x ≠ φ y := fun h => by
        have := congrArg Fin.val (φ.injective h); simp [x] at this; omega
      have hA1' := hne A1 (by simp [A1, V])
      have hA2' := hne A2 (by simp [A2, V])
      have hA3' := hne A3 (by simp [A3, V])
      simp only [Ne, Fin.ext_iff] at hA1' hA2' hA3'
      simp only [SV, L, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, decide_eq_true_eq]
      refine ⟨((φ x : ℕ) - 1) / 3, ⟨by omega, by omega⟩, by omega⟩
    refine List.mem_map.mpr ⟨_, hx, Fin.ext ?_⟩
    rw [(hg hx).1]
    simp only [Fin.eta, φ.symm_apply_apply, x]
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    refine ⟨rfl, ?_⟩
    change ([3 * j + 1, 3 * j + 2, 3 * j + 3].map g).Nodup
    refine (show [3 * j + 1, 3 * j + 2, 3 * j + 3].Nodup by simp [List.nodup_cons]).map_on
      fun r hr r' hr' h => hginj (hmemL hj r ?_) (hmemL hj r' ?_) h
    · simpa using hr
    · simpa using hr'
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    have h1 := hmemL hj (3 * j + 1) (by omega)
    have h2 := hmemL hj (3 * j + 2) (by omega)
    have h3 := hmemL hj (3 * j + 3) (by omega)
    have edge (a b : ℕ) (ha : a ∈ SV) (hb : b ∈ SV) (hab : a ≠ b) (hs : (a - 1) % 3 ≠ 2)
        (hba : b = a + 1) : (PartitionIntoP3s.Graph (n, E)).Adj (g a) (g b) := by
      have hadj : (threeStar (legs n)).Adj ⟨a, (mem_SV ha).1⟩ ⟨b, (mem_SV hb).1⟩ :=
        (star_adj _ _).mpr (Or.inr (Or.inr (Or.inl ⟨by simp only; have := (mem_SV ha).2.1; omega,
          by simp only; omega⟩)))
      have h := (nbv (nbr (x := φ.symm ⟨a, (mem_SV ha).1⟩)
        (by rw [φ.apply_symm_apply]; exact hadj))).2.2.2
        (hg hb).2 (hg ha).2
      refine (fromRel_adj _ _ _).mpr ⟨fun he => hab (hginj ha hb he), ?_⟩
      change ((g a : ℕ), (g b : ℕ)) ∈ E ∨ ((g b : ℕ), (g a : ℕ)) ∈ E
      rw [(hg ha).1, (hg hb).1]
      exact h.symm
    refine ⟨g (3 * j + 1), by simp, g (3 * j + 2), by simp, g (3 * j + 3), by simp, ?_, ?_, ?_,
      edge _ _ h1 h2 (by omega) (by omega) rfl, edge _ _ h2 h3 (by omega) (by omega) rfl⟩ <;>
      intro h <;> have := hginj (by assumption) (by assumption) h <;> omega

end Graph

/-! ### The map on encoded instances -/

/-- If an instance has a partition into paths of length 2, then its number `n` of vertices is
divisible by `3` and at most twice the length of the edge list. -/
private theorem size_of_feasible {i : PartitionIntoP3sInstance} (hp : PartitionIntoP3sFeasible i) :
    i.1 % 3 = 0 ∧ i.1 ≤ i.2.length + i.2.length := by
  obtain ⟨n, E⟩ := i
  obtain ⟨T, hT, hlen, hpath⟩ := hp
  have h1 := hT.length_eq
  rw [List.length_flatten, List.length_finRange] at h1
  change (List.map List.length T).sum = n at h1
  have hr : T.map List.length = List.replicate T.length 3 := List.eq_replicate_iff.mpr
    ⟨by simp, fun b hb => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb; exact (hlen t ht).1⟩
  rw [hr, List.sum_replicate, smul_eq_mul] at h1
  refine ⟨by omega, ?_⟩
  have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro v hv
    have hv' : (⟨v, List.mem_range.mp hv⟩ : Fin n) ∈ T.flatten :=
      hT.mem_iff.mpr (List.mem_finRange _)
    obtain ⟨t, ht, hvt⟩ := List.mem_flatten.mp hv'
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hA, hB⟩ := hpath t ht
    have hend (a b : Fin n) (h : (PartitionIntoP3s.Graph (n, E)).Adj a b) :
        (a : ℕ) ∈ E.map Prod.fst ++ E.map Prod.snd ∧
          (b : ℕ) ∈ E.map Prod.fst ++ E.map Prod.snd := by
      rcases ((fromRel_adj _ _ _).mp h).2 with h | h
      · exact ⟨List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h),
          List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)⟩
      · exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h),
          List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)⟩
    rcases mem_three (hlen t ht) hx hy hz hxy hyz hxz hvt with h | h | h
    · have := (hend x y hA).1; rwa [← h] at this
    · have := (hend x y hA).2; rwa [← h] at this
    · have := (hend y z hB).2; rwa [← h] at this
  simpa using (List.nodup_range.subperm hsub).length_le

/-- The test that an instance is well formed, that its number `n` of vertices is divisible by `3`,
and that `n` is at most twice the length of the edge list (`ready_iff`). -/
private def ready (i : PartitionIntoP3sInstance) : Bool :=
  decide (i.2.dedup = i.2 ∧ 3 * (i.1 / 3) = i.1) && decide (i.1 < (i.2 ++ i.2).length + 1) &&
    i.2.all fun e => decide (e.1 < i.1 ∧ e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2)

private theorem ready_iff (i : PartitionIntoP3sInstance) : ready i = true ↔
    PartitionIntoP3s.WellFormed i ∧ i.1 % 3 = 0 ∧ i.1 ≤ i.2.length + i.2.length := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.dedup_eq_self, List.length_append, PartitionIntoP3s.WellFormed]
  constructor
  · rintro ⟨⟨⟨hd, h3⟩, hl⟩, h⟩
    exact ⟨⟨hd, fun e he => ⟨(h e he).1.1.1, (h e he).1.1.2, (h e he).1.2, (h e he).2⟩⟩,
      by omega, by omega⟩
  · rintro ⟨⟨hd, h⟩, h3, hl⟩
    exact ⟨⟨⟨hd, by omega⟩, by omega⟩, fun e he =>
      ⟨⟨⟨(h e he).1, (h e he).2.1⟩, (h e he).2.2.1⟩, (h e he).2.2.2⟩⟩

/-- A malformed instance: an edge at a vertex of a graph without vertices. -/
private def rejected : IsomorphicSpanningTreeInstance := (0, [(0, 0)], 0, [])

/-- The instance `target` for an instance that passes the test `ready`, and `rejected` otherwise. -/
private def toStar (i : PartitionIntoP3sInstance) : IsomorphicSpanningTreeInstance :=
  if ready i then target i.1 i.2 else rejected

private theorem not_wellFormed_rejected : ¬ WellFormed rejected := fun h =>
  absurd (h.1.1.2 (0, 0) (by simp [rejected])).1 (by simp [rejected])

private theorem toStar_iff (i : PartitionIntoP3sInstance) :
    (WellFormed (toStar i) ∧ IsomorphicSpanningTreeFeasible (toStar i)) ↔
      PartitionIntoP3s.WellFormed i ∧ PartitionIntoP3sFeasible i := by
  obtain ⟨n, E⟩ := i
  by_cases hr : ready (n, E) = true
  · obtain ⟨hw, h3, hl⟩ := (ready_iff _).mp hr
    rw [toStar, ite_eq_left hr, and_iff_right (wellFormed_target hw h3), and_iff_right hw]
    by_cases hn : n = 0
    · subst hn
      have hE : E = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
        have := (hw.2 e he).1; omega
      subst hE
      refine iff_of_true ⟨threeStar 1, fun u v h => h, star_isTree 1, ⟨Iso.refl⟩⟩
        ⟨[], by simp, by simp, by simp⟩
    · exact ⟨fun h => paths_of_feasible h3 (by omega)
        (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩) h,
        fun h => feasible_target h3 (by omega) h⟩
  · rw [toStar, ite_eq_right hr]
    refine iff_of_false (fun h => not_wellFormed_rejected h.1) fun ⟨hw, hp⟩ => hr ?_
    exact (ready_iff _).mpr ⟨hw, size_of_feasible hp⟩

/-! ### Polynomial time and the reduction -/

/-- `toStar` with the two ranges cut off at bounds that hold for instances that pass `ready`. -/
private def toStarB (i : PartitionIntoP3sInstance) : IsomorphicSpanningTreeInstance :=
  if ready i then
    (3 * (i.1 / 3 + 1) + 1,
      i.2 ++ (List.range (if i.1 < i.2.length + i.2.length + 1 then i.1
        else i.2.length + i.2.length)).map (fun v => (v, i.1)) ++
        [(i.1, i.1 + 1), (i.1 + 1, i.1 + 2), (i.1 + 2, i.1 + 3)],
      3 * (i.1 / 3 + 1) + 1,
      (List.range (if i.1 / 3 + 1 < i.2.length + 2 then i.1 / 3 + 1 else i.2.length + 1)).flatMap
        fun j => [(0, 3 * j + 1), (3 * j + 1, 3 * j + 2), (3 * j + 2, 3 * j + 3)])
  else rejected

private theorem toStarB_eq : toStarB = toStar := by
  funext i
  unfold toStarB toStar
  by_cases hr : ready i = true
  · obtain ⟨-, -, hl⟩ := (ready_iff i).mp hr
    rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left (by omega), ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right hr, ite_eq_right hr]

private theorem polyToStar : PolyRaw toStar := by
  rw [← toStarB_eq]
  have hlen (i : PartitionIntoP3sInstance) : i.2.length ≤ (bitEncode i).length := by
    have h := PolyRaw.length_le_encode_list i.2
    simp only [PolyRaw.encode_prod, List.length_append]
    omega
  have hr1 : PolyRaw fun i : PartitionIntoP3sInstance => List.range
      (if i.1 < i.2.length + i.2.length + 1 then i.1 else i.2.length + i.2.length) := by
    refine PolyRaw.range (by fun_prop) (Polynomial.C 2 * Polynomial.X) fun i => ?_
    have := hlen i
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    split_ifs <;> omega
  have hr2 : PolyRaw fun i : PartitionIntoP3sInstance => List.range
      (if i.1 / 3 + 1 < i.2.length + 2 then i.1 / 3 + 1 else i.2.length + 1) := by
    refine PolyRaw.range (by fun_prop) (Polynomial.X + 1) fun i => ?_
    have := hlen i
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    split_ifs <;> omega
  have hready : PolyRaw ready := by
    unfold ready
    fun_prop
  unfold toStarB
  refine PolyRaw.ite hready ((by fun_prop : PolyRaw fun i : PartitionIntoP3sInstance =>
    3 * (i.1 / 3 + 1) + 1).pair (((PolyRaw.snd.append (PolyRaw.listMap
      (f := fun (i : PartitionIntoP3sInstance) (v : ℕ) => (v, i.1)) hr1 (by fun_prop))).append
      (by fun_prop)).pair ((by fun_prop : PolyRaw fun i : PartitionIntoP3sInstance =>
        3 * (i.1 / 3 + 1) + 1).pair (PolyRaw.listFlatMap
          (f := fun (_ : PartitionIntoP3sInstance) (j : ℕ) =>
            [(0, 3 * j + 1), (3 * j + 1, 3 * j + 2), (3 * j + 2, 3 * j + 3)]) hr2
          (by fun_prop))))) (PolyRaw.const _)

private theorem paths_reduces :
    PolyManyOneRed partitionIntoP3sDec isomorphicSpanningTreeThreeStarDec := by
  have hp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hq := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have h := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat hp)
    (polyDecodable_prod polyDecodable_nat hq) polyToStar rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold partitionIntoP3sDec isomorphicSpanningTreeThreeStarDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := PartitionIntoP3sInstance) x with
  | none => simp [not_wellFormed_rejected]
  | some i =>
    classical
    change decide (_ ∧ _) = true ↔ decide (_ ∧ _) = true
    rw [decide_eq_true_iff, decide_eq_true_iff, Option.elim_some, toStar_iff]

/-- **SAT reduces to ISOMORPHIC SPANNING TREE for 3-stars.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND8], comment (c) (Garey and
Johnson, unpublished). -/
public theorem satDec_polyManyOneRed_isomorphicSpanningTreeThreeStar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec isomorphicSpanningTreeThreeStarDec :=
  satDec_polyManyOneRed_partitionIntoP3s.trans paths_reduces

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar
