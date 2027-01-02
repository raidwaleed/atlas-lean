/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphDefs
import CSLibExt.Complexity.NPComplete.HittingSetSatDecPolyManyOneRedHittingSet
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MAXIMUM WEIGHT CONNECTED SUBGRAPH

`satDec_polyManyOneRed_maximumWeightConnectedSubgraph` composes the reduction from SAT to HITTING
SET with a reduction from HITTING SET to MAXIMUM WEIGHT CONNECTED SUBGRAPH. An instance of HITTING
SET is a size `n` of the ground set `{0, …, n - 1}`, a list `C` of subsets, each a list of elements,
and a bound `K`. The map has three cases.

* The instance is well formed, `C` is not empty and no subset in `C` is empty. The vertices are
  the entries of the concatenation of `C` and the subsets in `C`. Two entries at different
  positions are adjacent, an entry and a subset are adjacent when the element of the entry belongs
  to the subset, and two subsets are not adjacent. An entry has weight `-1` and a subset has weight
  `K + 1`. The bound is `(K + 1) |C| - K`.
* The instance is well formed and `C` is empty. It is a yes-instance of HITTING SET, and it goes to
  one vertex of weight `0` with the bound `0`, a yes-instance.
* In all other cases, that is, if the bit string does not decode, or the instance is malformed or
  has an empty subset in `C`, the bit string is a no-instance of HITTING SET. It goes to the graph
  without vertices, with the bound `0`, which is well formed and infeasible, since a connected
  subgraph has a vertex.

In the first case, let `S` be a hitting set with at most `K` elements. The subsets in `C` and the
first entries of the elements of `S` that lie in some subset induce a connected subgraph, and its
weight is at least the bound. Conversely, a set of vertices whose weight is at least the bound
contains every subset in `C` and at most `K` entries. If it induces a connected subgraph and `C`
has at least two subsets, each subset is adjacent to an entry in the set, so the elements of these
entries form a hitting set. If `C` has only one subset, one element of it is a hitting set, since
`K` is positive.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6
(1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem [5] (not read; unverified), for the
hardness of the problem, which is credited there to a transformation from STEINER TREE IN GRAPHS.
The reduction from HITTING SET is derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open HittingSet (HittingSetInstance HittingSetFeasible hittingSetDec
  satDec_polyManyOneRed_hittingSet)

/-! ### The map -/

-- One weight `-1` for each entry of the concatenation of `C`, then `K + 1` for each subset.
private def weights (C : List (List ℕ)) (K : ℕ) : List (ℕ × ℕ) :=
  (C.flatten.map fun _ => (0, 1)) ++ C.map fun _ => (K + 1, 0)

-- The test for an edge `(u, v)`: `u` is an entry and `v` a later entry or a subset that contains
-- the element at `u`.
private def joined (C : List (List ℕ)) (u v : ℕ) : Bool :=
  decide (u < v) && (decide (u < C.flatten.length) && (decide (v < C.flatten.length) ||
    decide (C.flatten.getD u 0 ∈ C.getD (v - C.flatten.length) [])))

private def edges (C : List (List ℕ)) (W : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range W.length).flatMap fun u => (List.range W.length).map fun v => (u, v)).filter
    fun e => joined C e.1 e.2

private def rejected : MaximumWeightConnectedSubgraphInstance := (0, [], [], (0, 0))

-- The test of well-formedness of an instance of HITTING SET without empty subsets.
private def ready (i : HittingSetInstance) : Bool :=
  i.2.1.all (fun c => decide (c.dedup = c) && (!c.isEmpty && c.all fun x => decide (x < i.1))) &&
    (decide (0 < i.2.2) && !decide (i.1 < i.2.2))

private def convert (i : HittingSetInstance) : MaximumWeightConnectedSubgraphInstance :=
  if ready i = true then
    if i.2.1.isEmpty = true then (1, [], [(0, 0)], (0, 0))
    else ((weights i.2.1 i.2.2).length, edges i.2.1 (weights i.2.1 i.2.2), weights i.2.1 i.2.2,
      ((i.2.2 + 1) * i.2.1.length, i.2.2))
  else rejected

private theorem ready_iff (i : HittingSetInstance) :
    ready i = true ↔ HittingSet.WellFormed i ∧ ∀ c ∈ i.2.1, c ≠ [] := by
  simp only [ready, HittingSet.WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_false_iff_not,
    not_lt]
  constructor
  · rintro ⟨h, hK, hn⟩
    exact ⟨⟨fun c hc => ⟨(h c hc).1, (h c hc).2.2⟩, hK, hn⟩, fun c hc => (h c hc).2.1⟩
  · rintro ⟨⟨h, hK, hn⟩, hne⟩
    exact ⟨fun c hc => ⟨(h c hc).1, hne c hc, (h c hc).2⟩, hK, hn⟩

private theorem polyConvert : PolyRaw convert := by
  have hW : PolyRaw (fun i : HittingSetInstance => weights i.2.1 i.2.2) := by
    unfold weights
    refine PolyRaw.append (by fun_prop) (PolyRaw.listMap
      (h := fun i : HittingSetInstance => i.2.1) (f := fun i _ => ((i.2.2 + 1, 0) : ℕ × ℕ))
      (by fun_prop) (PolyRaw.pair (PolyRaw.comp (f := fun p : HittingSetInstance × List ℕ =>
        p.1.2.2) (by fun_prop) PolyRaw.succ) (PolyRaw.const 0)))
  have hE : PolyRaw (fun p : List (List ℕ) × List (ℕ × ℕ) => edges p.1 p.2) := by
    unfold edges joined
    fun_prop
  have hC : PolyRaw (fun i : HittingSetInstance => i.2.1) := by fun_prop
  have hK : PolyRaw (fun i : HittingSetInstance => i.2.2) := by fun_prop
  have hr : PolyRaw ready := by
    unfold ready
    fun_prop
  exact PolyRaw.ite hr (PolyRaw.ite (by fun_prop) (PolyRaw.const _)
    ((PolyRaw.length_comp hW).pair (((hC.pair hW).comp hE).pair (hW.pair
      (((hK.comp PolyRaw.succ).natMul (PolyRaw.length_comp hC)).pair hK)))))
    (PolyRaw.const rejected)

/-! ### The graph -/

-- A vertex that reaches another vertex has a neighbour.
private theorem exists_adj {V : Type} {G : SimpleGraph V} {a b : V} (h : G.Reachable a b)
    (hab : a ≠ b) : ∃ y, G.Adj a y := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => exact absurd rfl hab
  | cons h _ => exact ⟨_, h⟩

section Graph

variable {C : List (List ℕ)} {K : ℕ}

private theorem weights_length : (weights C K).length = C.flatten.length + C.length := by
  simp only [weights, List.length_append, List.length_map]

private theorem mem_edges {W : List (ℕ × ℕ)} {u v : ℕ} :
    (u, v) ∈ edges C W ↔ u < W.length ∧ v < W.length ∧ joined C u v = true := by
  simp only [edges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, h⟩
    exact ⟨ha, hb, h⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨⟨u, hu, v, hv, rfl, rfl⟩, h⟩

private theorem joined_iff {u v : ℕ} : joined C u v = true ↔ u < v ∧ u < C.flatten.length ∧
    (v < C.flatten.length ∨ C.flatten.getD u 0 ∈ C.getD (v - C.flatten.length) []) := by
  simp only [joined, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private theorem edges_nodup (W : List (ℕ × ℕ)) : (edges C W).Nodup :=
  (List.Nodup.product List.nodup_range List.nodup_range).filter _

-- The instance of a collection.
private abbrev built (C : List (List ℕ)) (K : ℕ) : MaximumWeightConnectedSubgraphInstance :=
  ((weights C K).length, edges C (weights C K), weights C K, ((K + 1) * C.length, K))

private theorem wellFormed_built : WellFormed (built C K) := by
  refine ⟨⟨edges_nodup _, ?_⟩, rfl⟩
  rintro ⟨u, v⟩ he
  obtain ⟨hu, hv, h⟩ := mem_edges.mp he
  have huv := (joined_iff.mp h).1
  refine ⟨hu, hv, huv.ne, fun h' => ?_⟩
  have := (joined_iff.mp (mem_edges.mp h').2.2).1
  omega

private theorem adj_of_joined {u v : Fin (weights C K).length} (h : joined C u v = true) :
    (Graph (built C K)).Adj u v :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => (joined_iff.mp h).1.ne (congrArg Fin.val e),
    Or.inl (mem_edges.mpr ⟨u.isLt, v.isLt, h⟩)⟩

private theorem weight_entry {v : Fin (weights C K).length} (hv : v.val < C.flatten.length) :
    weight (built C K) v = -1 := by
  have h : (weights C K).getD v (0, 0) = (0, 1) := by
    rw [List.getD_eq_getElem _ _ v.isLt]
    simp only [weights]
    rw [List.getElem_append_left (by rwa [List.length_map]), List.getElem_map]
  change ((((weights C K).getD v (0, 0)).1 : ℕ) : ℤ) - (((weights C K).getD v (0, 0)).2 : ℕ) = -1
  rw [h]
  rfl

private theorem weight_subset {v : Fin (weights C K).length} (hv : ¬ v.val < C.flatten.length) :
    weight (built C K) v = K + 1 := by
  have h : (weights C K).getD v (0, 0) = (K + 1, 0) := by
    rw [List.getD_eq_getElem _ _ v.isLt]
    simp only [weights]
    rw [List.getElem_append_right (by rw [List.length_map]; omega), List.getElem_map]
  change ((((weights C K).getD v (0, 0)).1 : ℕ) : ℤ) - (((weights C K).getD v (0, 0)).2 : ℕ) = _
  rw [h]
  simp

-- The weight of a set of vertices, from the numbers of its entries and of its subsets.
private theorem sum_weight (S : Finset (Fin (weights C K).length)) :
    ∑ v ∈ S, weight (built C K) v = (K + 1) * (S.filter fun v =>
      ¬ v.val < C.flatten.length).card - (S.filter fun v => v.val < C.flatten.length).card := by
  rw [← Finset.sum_filter_add_sum_filter_not S fun v => v.val < C.flatten.length,
    Finset.sum_congr rfl fun v hv => weight_entry (Finset.mem_filter.mp hv).2,
    Finset.sum_congr (s₁ := S.filter fun v => ¬ v.val < C.flatten.length) rfl
      fun v hv => weight_subset (Finset.mem_filter.mp hv).2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem card_subsets : ((Finset.univ : Finset (Fin (weights C K).length)).filter fun v =>
    ¬ v.val < C.flatten.length).card = C.length := by
  have hl := weights_length (C := C) (K := K)
  apply le_antisymm
  · have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun v :
      Fin (weights C K).length => ¬ v.val < C.flatten.length) (t := Finset.range C.length)
      (fun v => v.val - C.flatten.length)
      (fun v hv => by
        have := (Finset.mem_filter.mp hv).2
        have := v.isLt
        refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
        change v.val - C.flatten.length < C.length
        omega)
      (fun a ha b hb hab => by
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        simp only at hab
        exact Fin.ext (by omega))
    rwa [Finset.card_range] at h
  · have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin C.length)))
      (t := Finset.univ.filter fun v : Fin (weights C K).length => ¬ v.val < C.flatten.length)
      (fun j => ⟨C.flatten.length + j, by omega⟩)
      (fun j _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
    rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem bound_built : bound (built C K) = (K + 1) * C.length - K := by
  change (((K + 1) * C.length : ℕ) : ℤ) - (K : ℕ) = _
  push_cast
  ring

/-! ### The map preserves the answer -/

private theorem feasible_iff {n : ℕ} (hC : ∀ c ∈ C, ∀ x ∈ c, x < n) (hne : ∀ c ∈ C, c ≠ [])
    (h0 : 0 < C.length) (hK : 0 < K) :
    HittingSetFeasible (n, C, K) ↔ MaximumWeightConnectedSubgraphFeasible (built C K) := by
  classical
  have hl := weights_length (C := C) (K := K)
  constructor
  · rintro ⟨S, hS, hit⟩
    change S.card ≤ K at hS
    change ∀ c ∈ C, _ at hit
    have hpick : ∀ j : ℕ, ∃ x : ℕ, ∀ hj : j < C.length, x ∈ S.image Fin.val ∧ x ∈ C[j] := by
      intro j
      by_cases hj : j < C.length
      · obtain ⟨x, hx, hxc⟩ := hit _ (List.getElem_mem hj)
        exact ⟨x, fun _ => ⟨Finset.mem_image_of_mem _ hx, hxc⟩⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose x hx using hpick
    have hmem {j : ℕ} (hj : j < C.length) : x j ∈ C.flatten :=
      List.mem_flatten.mpr ⟨_, List.getElem_mem hj, (hx j hj).2⟩
    let T := (S.image Fin.val).image C.flatten.idxOf
    have hxT {j : ℕ} (hj : j < C.length) : C.flatten.idxOf (x j) ∈ T :=
      Finset.mem_image_of_mem _ (hx j hj).1
    have hTK : T.card ≤ K := Finset.card_image_le.trans (Finset.card_image_le.trans hS)
    let e (j : ℕ) (hj : j < C.length) : Fin (weights C K).length :=
      ⟨C.flatten.idxOf (x j), by have := List.idxOf_lt_length_iff.mpr (hmem hj); omega⟩
    have he (j : ℕ) (hj : j < C.length) : (e j hj).val < C.flatten.length :=
      List.idxOf_lt_length_iff.mpr (hmem hj)
    let U : Finset (Fin (weights C K).length) :=
      Finset.univ.filter fun v => v.val < C.flatten.length → v.val ∈ T
    have heU (j : ℕ) (hj : j < C.length) : e j hj ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => hxT hj⟩
    refine ⟨U, ?_, ?_⟩
    · -- Every vertex is joined to the entry for the first subset, directly or in two steps.
      have hroot {v : Fin (weights C K).length} (hv : v ∈ U) (hlt : v.val < C.flatten.length) :
          ((Graph (built C K)).induce (U : Set (Fin (weights C K).length))).Reachable
            ⟨e 0 h0, heU 0 h0⟩ ⟨v, hv⟩ := by
        by_cases h : e 0 h0 = v
        · subst h
          exact .refl _
        · apply SimpleGraph.Adj.reachable
          change (Graph (built C K)).Adj (e 0 h0) v
          rcases lt_or_gt_of_ne (fun h' => h (Fin.ext h')) with h' | h'
          · exact adj_of_joined (joined_iff.mpr ⟨h', he 0 h0, Or.inl hlt⟩)
          · exact (adj_of_joined (joined_iff.mpr ⟨h', hlt, Or.inl (he 0 h0)⟩)).symm
      refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
        ⟨⟨e 0 h0, heU 0 h0⟩, fun ⟨v, hv⟩ => ?_⟩
      by_cases hlt : v.val < C.flatten.length
      · exact hroot hv hlt
      · have hj : v.val - C.flatten.length < C.length := by
          have h : v.val < (weights C K).length := v.isLt
          omega
        refine (hroot (heU _ hj) (he _ hj)).trans (SimpleGraph.Adj.reachable ?_)
        change (Graph (built C K)).Adj (e _ hj) v
        refine adj_of_joined (joined_iff.mpr ⟨by have := he _ hj; omega, he _ hj, Or.inr ?_⟩)
        rw [List.getD_eq_getElem _ _ (he _ hj), List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
        exact (hx _ hj).2
    · rw [bound_built, sum_weight]
      have h1 : (U.filter fun v => ¬ v.val < C.flatten.length) = Finset.univ.filter fun v :
          Fin (weights C K).length => ¬ v.val < C.flatten.length := by
        ext v
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun h' => absurd h' h, h⟩⟩
      have h2 : (U.filter fun v => v.val < C.flatten.length).card ≤ K := by
        refine (Finset.card_le_card_of_injOn (t := T) Fin.val (fun v hv => ?_)
          fun a _ b _ h => Fin.ext h).trans hTK
        obtain ⟨hvU, hlt⟩ := Finset.mem_filter.mp hv
        exact (Finset.mem_filter.mp hvU).2 hlt
      rw [h1, card_subsets]
      have : ((U.filter fun v => v.val < C.flatten.length).card : ℤ) ≤ K := by exact_mod_cast h2
      linarith
  · rintro ⟨U, hconn, hsum⟩
    change Finset (Fin (weights C K).length) at U
    rw [bound_built] at hsum
    change _ ≤ ∑ v ∈ U, weight (built C K) v at hsum
    rw [sum_weight] at hsum
    set a := (U.filter fun v => v.val < C.flatten.length).card with ha
    set b := (U.filter fun v => ¬ v.val < C.flatten.length).card with hb
    have hbC : b ≤ C.length := by
      rw [hb, ← card_subsets (C := C) (K := K)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hbC' : C.length ≤ b := by
      by_contra h
      have h1 : (K + 1) * (b + 1) ≤ (K + 1) * C.length := Nat.mul_le_mul_left _ (by omega)
      have h2 : ((K : ℤ) + 1) * (b + 1) ≤ (K + 1) * C.length := by exact_mod_cast h1
      nlinarith
    have haK : a ≤ K := by
      have h1 : b = C.length := le_antisymm hbC hbC'
      rw [h1] at hsum
      have : (a : ℤ) ≤ K := by linarith
      exact_mod_cast this
    have hall : ∀ v : Fin (weights C K).length, ¬ v.val < C.flatten.length → v ∈ U := by
      have h := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset_filter (fun v : Fin (weights C K).length =>
          ¬ v.val < C.flatten.length) (Finset.subset_univ U)) (by rw [card_subsets]; exact hbC')
      intro v hv
      have : v ∈ Finset.univ.filter fun v : Fin (weights C K).length =>
        ¬ v.val < C.flatten.length := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [← h] at this
      exact (Finset.mem_filter.mp this).1
    by_cases hone : C.length = 1
    · -- A single subset is hit by its first element.
      have hc := List.getElem_mem h0
      obtain ⟨y, t, ht⟩ := List.exists_cons_of_ne_nil (hne _ hc)
      refine ⟨{⟨y, hC _ hc y (by rw [ht]; exact List.mem_cons_self)⟩}, ?_, fun c hcC => ?_⟩
      · rw [Finset.card_singleton]
        exact hK
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcC
        change j < C.length at hj
        obtain rfl : j = 0 := by omega
        exact ⟨_, Finset.mem_singleton_self _, by
          change y ∈ C[0]
          rw [ht]; exact List.mem_cons_self⟩
    · let T := (U.filter fun v : Fin (weights C K).length => v.val < C.flatten.length).image
        fun v => C.flatten.getD v.val 0
      refine ⟨Finset.univ.filter fun x : Fin n => x.val ∈ T, ?_, fun c hc => ?_⟩
      · change _ ≤ K
        have h : (Finset.univ.filter fun x : Fin n => x.val ∈ T).card ≤ T.card :=
          Finset.card_le_card_of_injOn Fin.val (fun x hx => (Finset.mem_filter.mp hx).2)
            fun _ _ _ _ h => Fin.ext h
        exact h.trans (Finset.card_image_le.trans haK)
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        change j < C.length at hj
        -- The vertex of this subset has a neighbour among the chosen vertices.
        let j' := if j = 0 then 1 else 0
        have hj' : j' < C.length := by unfold j'; split <;> omega
        have hjj' : j ≠ j' := by unfold j'; split <;> omega
        let p : Fin (weights C K).length := ⟨C.flatten.length + j, by omega⟩
        let q : Fin (weights C K).length := ⟨C.flatten.length + j', by omega⟩
        have hp : p ∈ U := hall p (by simp [p])
        have hq : q ∈ U := hall q (by simp [q])
        obtain ⟨y, hy⟩ := exists_adj (hconn.preconnected ⟨p, hp⟩ ⟨q, hq⟩) fun h => hjj' (by
          have := congrArg (fun v => v.val.val) h
          simp only [p, q] at this
          omega)
        change (Graph (built C K)).Adj p y at hy
        obtain ⟨-, hE⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hy
        have hj2 : joined C y.val.val (C.flatten.length + j) = true := by
          rcases hE with hE | hE
          · have := (joined_iff.mp (mem_edges.mp hE).2.2).2.1
            exact absurd this (by simp [p])
          · exact (mem_edges.mp hE).2.2
        obtain ⟨-, hyF, hyj⟩ := joined_iff.mp hj2
        rcases hyj with hyj | hyj
        · omega
        rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hj] at hyj
        exact ⟨⟨_, hC _ (List.getElem_mem hj) _ hyj⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_image.mpr
            ⟨y.val, Finset.mem_filter.mpr ⟨y.property, hyF⟩, rfl⟩⟩, hyj⟩

end Graph

private theorem not_feasible_rejected : ¬ MaximumWeightConnectedSubgraphFeasible rejected := by
  rintro ⟨S, hS, -⟩
  obtain ⟨⟨v, -⟩⟩ := hS.nonempty
  exact Fin.elim0 v

private theorem yes_of_empty : WellFormed (1, [], [(0, 0)], (0, 0)) ∧
    MaximumWeightConnectedSubgraphFeasible (1, [], [(0, 0)], (0, 0)) := by
  refine ⟨by simp [WellFormed], Finset.univ, ?_, by simp [bound, weight]⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨(0 : Fin 1), by simp⟩, fun ⟨v, hv⟩ => ?_⟩
  obtain rfl : v = (0 : Fin 1) := Subsingleton.elim _ _
  exact .refl _

private theorem hittingSetReduction :
    Cslib.Complexity.PolyManyOneRed hittingSetDec maximumWeightConnectedSubgraphDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat)
  have h := PolyRaw.decodeElim hc hd polyConvert rejected
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have target_iff (j : MaximumWeightConnectedSubgraphInstance) :
      maximumWeightConnectedSubgraphDec (bitEncode j) = true ↔
        WellFormed j ∧ MaximumWeightConnectedSubgraphFeasible j := by
    simp [maximumWeightConnectedSubgraphDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, target_iff]
  unfold hittingSetDec
  cases hx : bitDecode (α := HittingSetInstance) x with
  | none => simp [not_feasible_rejected]
  | some i =>
    obtain ⟨n, C, K⟩ := i
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases hall : HittingSet.WellFormed (n, C, K) ∧ ∀ c ∈ C, c ≠ []
    swap
    · rw [convert, ite_eq_right (mt (ready_iff _).mp hall)]
      refine iff_of_false ?_ fun h => not_feasible_rejected h.2
      rintro ⟨hw, S, -, hS⟩
      refine hall ⟨hw, fun c hc h => ?_⟩
      obtain ⟨y, -, hy⟩ := hS c hc
      simp [h] at hy
    obtain ⟨hw, hne⟩ := hall
    rw [convert, ite_eq_left ((ready_iff _).mpr ⟨hw, hne⟩), and_iff_right hw]
    cases C with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact iff_of_true ⟨∅, by simp, by simp⟩ yes_of_empty
    | cons c C' =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [and_iff_right wellFormed_built]
      exact feasible_iff (fun c hc => (hw.1 c hc).2) hne (by simp) hw.2.1

/-- **SAT reduces to MAXIMUM WEIGHT CONNECTED SUBGRAPH.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson (1985), NP-completeness column, problem [5]
(Vergis). -/
public theorem satDec_polyManyOneRed_maximumWeightConnectedSubgraph :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumWeightConnectedSubgraphDec :=
  satDec_polyManyOneRed_hittingSet.trans hittingSetReduction

end MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
