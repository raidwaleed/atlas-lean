/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChordalBipartiteHamiltonianCircuitHardness
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.Abel
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to HAMILTONIAN PATH on chordal bipartite graphs

This module proves `satDec_polyManyOneRed_hamiltonianPathChordalBipartite`: SAT has a
polynomial-time many-one reduction to HAMILTONIAN PATH restricted to chordal bipartite graphs.
The problem and its sources are described in
`CSLibExt.Complexity.NPComplete.HamiltonianPathChordalBipartiteDefs`.

The reduction starts from HAMILTONIAN CIRCUIT on chordal bipartite graphs
(`ChordalBipartiteHamiltonianCircuit.satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit`).
Given a graph on `0, ..., n - 1` with `n ≥ 3`, vertex `v` gets the label `v + 3`, the new vertex
`2` is a second copy of the old vertex `0`, joined to the same old vertices, and the new vertices
`0` and `1` are leaves attached to the two copies, `3` and `2`. A graph with fewer than three
vertices has no Hamiltonian circuit and goes to a malformed instance.

* The leaves are the ends of every Hamiltonian path of the new graph, so such a path runs from one
  copy to the other through all other old vertices. Identifying the copies closes it to a
  Hamiltonian circuit of the old graph, and every Hamiltonian circuit arises in this way.
* A leaf lies on no cycle, and no two vertices of an induced cycle of length at least `6` have the
  same neighbours on it, so the cycle does not contain both copies. So an induced cycle of length
  at least `6` in the new graph gives one of the same length in the old graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite

open SimpleGraph
open HamiltonianPathUndirected (HamiltonianPathUndirectedInstance Graph
  HamiltonianPathUndirectedFeasible)
open HamiltonianPathUndirected.Internal (near feasible_iff orient_path)

variable {n : ℕ} {E : List (ℕ × ℕ)}

/-! ### The graph -/

-- The labels on the second copy of an edge at the old vertex `0`, which becomes `2` there.
private def copy (v : ℕ) : ℕ := if v = 0 then 2 else v + 3

private def edges (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (0, 3) :: (1, 2) :: (E.map (fun e => (e.1 + 3, e.2 + 3)) ++
    (E.filter fun e => decide (e.1 = 0) || decide (e.2 = 0)).map fun e => (copy e.1, copy e.2))

private def extend (i : HamiltonianPathUndirectedInstance) : HamiltonianPathUndirectedInstance :=
  (i.1 + 3, edges i.2)

private theorem mem_edges (h0 : (0, 0) ∉ E) {u v : ℕ} : (u, v) ∈ edges E ↔
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (2 ≤ u ∧ 2 ≤ v ∧ (u - 3, v - 3) ∈ E) := by
  simp only [edges, List.mem_cons, Prod.mk.injEq, List.mem_append, List.mem_map, List.mem_filter,
    Bool.or_eq_true, decide_eq_true_eq, Prod.exists]
  refine or_congr_right (or_congr_right ⟨?_, fun ⟨hu, hv, h⟩ => ?_⟩)
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, ⟨h, h'⟩, rfl, rfl⟩)
    · exact ⟨by omega, by omega, by simpa using h⟩
    · have e (c : ℕ) : 2 ≤ copy c ∧ copy c - 3 = c := by unfold copy; split <;> omega
      exact ⟨(e a).1, (e b).1, by rwa [(e a).2, (e b).2]⟩
  · by_cases hc : 3 ≤ u ∧ 3 ≤ v
    · exact .inl ⟨_, _, h, by omega, by omega⟩
    · have hne : ¬(u - 3 = 0 ∧ v - 3 = 0) := fun ⟨hu', hv'⟩ => h0 (by rwa [hu', hv'] at h)
      refine .inr ⟨_, _, ⟨h, by omega⟩, ?_, ?_⟩ <;> unfold copy <;> split <;> omega

private theorem near_edges (h0 : (0, 0) ∉ E) {u v : ℕ} : near (edges E) u v ↔
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (2 ≤ u ∧ 2 ≤ v ∧ near E (u - 3) (v - 3)) := by
  simp only [near, mem_edges h0]
  tauto

private theorem not_loop (hw : HamiltonianPathUndirected.WellFormed (n, E)) (v : ℕ) :
    (v, v) ∉ E := fun h => (hw.2.2 _ h).2.2.1 rfl

private theorem adj_iff (hw : HamiltonianPathUndirected.WellFormed (n, E)) {u v : Fin n} :
    (Graph (n, E)).Adj u v ↔ near E u v := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans (and_iff_right_of_imp ?_)
  rintro h rfl
  exact not_loop hw u (h.elim id id)

private theorem copy_injective : Function.Injective copy := fun a b h => by
  unfold copy at h; split at h <;> split at h <;> omega

private theorem extend_wellFormed_iff (hn : 0 < n) :
    HamiltonianPathUndirected.WellFormed (extend (n, E)) ↔
      HamiltonianPathUndirected.WellFormed (n, E) := by
  constructor
  · rintro ⟨-, hd, hb⟩
    have hs : ∀ e ∈ E, (e.1 + 3, e.2 + 3) ∈ edges E := fun e he => by
      simp only [edges, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inl (List.mem_map_of_mem he)))
    refine ⟨hn, ?_, fun e he => ?_⟩
    · exact (List.nodup_append.mp (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2).1.of_map
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hb _ (hs e he)
      simp only [extend] at h₁ h₂ h₃ h₄
      exact ⟨by omega, by omega, by omega, fun h => h₄ (hs _ h)⟩
  · intro hw
    have h0 := not_loop hw 0
    refine ⟨Nat.succ_pos _, ?_, ?_⟩
    · have hs : Function.Injective fun e : ℕ × ℕ => (e.1 + 3, e.2 + 3) := fun a b h => by
        simpa [Prod.ext_iff] using h
      have hc : Function.Injective fun e : ℕ × ℕ => (copy e.1, copy e.2) := fun a b h => by
        simpa [Prod.ext_iff, copy_injective.eq_iff] using h
      simp only [extend, edges, List.nodup_cons, List.nodup_append]
      refine ⟨?_, ?_, hw.2.1.map hs, (hw.2.1.filter _).map hc, ?_⟩
      · simp only [List.mem_cons, List.mem_append, List.mem_map, Prod.mk.injEq]
        rintro (h | ⟨e, -, h, -⟩ | ⟨e, -, h, -⟩)
        · omega
        · omega
        · unfold copy at h; split at h <;> omega
      · simp only [List.mem_append, List.mem_map, Prod.mk.injEq]
        rintro (⟨e, -, h, -⟩ | ⟨e, -, h, -⟩)
        · omega
        · unfold copy at h; split at h <;> omega
      · rintro a ha b hb rfl
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨f, hf, h⟩ := List.mem_map.mp hb
        have hf := (List.mem_filter.mp hf).2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hf
        simp only [Prod.mk.injEq, copy] at h
        rcases hf with hf | hf <;> simp only [hf, ite_true] at h <;> omega
    · rintro ⟨u, v⟩ h
      simp only [extend] at h ⊢
      rw [mem_edges h0] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv, h⟩
      · omega
      · omega
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.2.2 _ h
        simp only at h₁ h₂ h₃ h₄
        refine ⟨by omega, by omega, by omega, ?_⟩
        rintro (h | h | ⟨-, -, h⟩)
        · omega
        · omega
        · exact h₄ h

/-! ### The class of the graph -/

-- The old graph is an induced subgraph of the new one.
private def inclusion (hw : HamiltonianPathUndirected.WellFormed (n, E))
    (hw' : HamiltonianPathUndirected.WellFormed (n + 3, edges E)) :
    Graph (n, E) ↪g Graph (n + 3, edges E) where
  toFun v := ⟨v.val + 3, Nat.add_lt_add_right v.isLt 3⟩
  inj' u v h := Fin.ext (by simpa using h)
  map_rel_iff' {u v} := by
    have h : near (edges E) (u.val + 3) (v.val + 3) ↔ near E u v := by
      rw [near_edges (not_loop hw 0)]
      simp
    exact (adj_iff hw').trans (h.trans (adj_iff hw).symm)

private theorem extend_bipartite
    (hw : HamiltonianPathUndirected.WellFormed (n, E))
    (hw' : HamiltonianPathUndirected.WellFormed (n + 3, edges E))
    (h : (Graph (n, E)).IsBipartite) : (Graph (n + 3, edges E)).IsBipartite := by
  obtain ⟨c⟩ := h
  let d (v : ℕ) : Fin 2 := if h : v < n then c ⟨v, h⟩ else 0
  have hd {u v : ℕ} (h : near E u v) : d u ≠ d v := by
    have hb : u < n ∧ v < n :=
      h.elim (fun h => ⟨(hw.2.2 _ h).1, (hw.2.2 _ h).2.1⟩) fun h =>
        ⟨(hw.2.2 _ h).2.1, (hw.2.2 _ h).1⟩
    simp only [d, hb.1, hb.2, dite_true]
    exact c.valid ((adj_iff hw).mpr h)
  refine ⟨Coloring.mk (fun v => if 2 ≤ v.val then d (v.val - 3) else d 0 + 1) fun {u v} h => ?_⟩
  rw [adj_iff hw', near_edges (not_loop hw 0)] at h
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, h⟩
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simp [hu, hv]
  · simpa only [hu, hv, ite_true] using hd h

-- Two vertices of a cycle of length at least `5` with the same neighbours are equal.
private theorem cycle_twin_free {k : ℕ} (hk : 3 ≤ k) {a b : Fin (k + 2)}
    (h : ∀ c, (cycleGraph (k + 2)).Adj a c → (cycleGraph (k + 2)).Adj b c) : a = b := by
  have h₁ := h (a + 1) (cycleGraph_adj.mpr (.inr (by abel)))
  have h₂ := h (a - 1) (cycleGraph_adj.mpr (.inl (by abel)))
  rw [cycleGraph_adj] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · rcases h₂ with h₂ | h₂
    · calc a = a - 1 + 1 := by abel
        _ = a - 1 + (b - (a - 1)) := by rw [h₂]
        _ = b := by abel
    · exfalso
      have h4 : (1 + 1 + (1 + 1) : Fin (k + 2)) = 0 := by
        calc (1 + 1 + (1 + 1) : Fin (k + 2)) = b - (a + 1) + (a - 1 - b) + (1 + 1) := by
              rw [h₁, h₂]
          _ = 0 := by abel
      have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
      have h2 : ((1 + 1 : Fin (k + 2)) : ℕ) = 2 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      have := congrArg Fin.val h4
      rw [Fin.val_add, h2, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
  · calc a = a + 1 - b + b - 1 := by abel
      _ = b := by rw [h₁]; abel

private theorem inclusion_cycle (hn : 0 < n)
    (hw : HamiltonianPathUndirected.WellFormed (n, E))
    (hw' : HamiltonianPathUndirected.WellFormed (n + 3, edges E)) {k : ℕ} (hk : 6 ≤ k)
    (h : (cycleGraph k).IsIndContained (Graph (n + 3, edges E))) :
    (cycleGraph k).IsIndContained (Graph (n, E)) := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
  obtain ⟨f⟩ := h
  have h0 := not_loop hw 0
  have hf {a b : Fin (k + 2)} : (cycleGraph (k + 2)).Adj a b ↔ near (edges E) (f a) (f b) :=
    f.map_rel_iff.symm.trans (adj_iff hw')
  -- The leaves are not on the cycle, since a vertex of the cycle has two neighbours.
  have h2 (a : Fin (k + 2)) : 2 ≤ (f a).val := by
    by_contra hlt
    have h₁ := hf.mp (cycleGraph_adj.mpr (.inr (show a + 1 - a = 1 by abel)))
    have h₂ := hf.mp (cycleGraph_adj.mpr (.inl (show a - (a - 1) = 1 by abel)))
    rw [near_edges h0] at h₁ h₂
    have he : a + 1 = a - 1 := f.injective (Fin.ext (by omega))
    have h3 : (1 + 1 : Fin (k + 2)) = 0 := by
      calc (1 + 1 : Fin (k + 2)) = a + 1 - (a - 1) := by abel
        _ = 0 := by rw [he]; abel
    have := congrArg Fin.val h3
    rw [Fin.val_add, show ((1 : Fin (k + 2)) : ℕ) = 1 by simp, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  let g (a : Fin (k + 2)) : Fin n := ⟨(f a).val - 3, by have := (f a).isLt; simp at this; omega⟩
  have hg {a b : Fin (k + 2)} : (Graph (n, E)).Adj (g a) (g b) ↔ (cycleGraph (k + 2)).Adj a b := by
    rw [hf, adj_iff hw, near_edges h0]
    have ha := h2 a
    have hb := h2 b
    refine ⟨fun h => .inr (.inr (.inr (.inr ⟨ha, hb, h⟩))), ?_⟩
    rintro (h | h | h | h | h)
    any_goals omega
    exact h.2.2
  exact ⟨⟨⟨g, fun a b hab => cycle_twin_free (by omega) fun c hc => hg.mp (hab ▸ hg.mpr hc)⟩, hg⟩⟩

private theorem extend_class_iff (hn : 0 < n) :
    WellFormed (extend (n, E)) ↔ WellFormed (n, E) := by
  unfold WellFormed
  rw [extend_wellFormed_iff hn]
  refine and_congr_right fun hw => ?_
  have hw' := (extend_wellFormed_iff hn).mpr hw
  exact and_congr ⟨fun h => .of_hom (inclusion hw hw').toHom h, extend_bipartite hw hw'⟩
    (forall₂_congr fun k hk => not_congr
      ⟨inclusion_cycle hn hw hw' hk, fun h => h.trans ⟨inclusion hw hw'⟩⟩)

/-! ### Hamiltonian circuits and Hamiltonian paths -/

-- A list of `n` numbers in which each number below `n` occurs is an ordering of these numbers.
private theorem perm_range {l : List ℕ} (hl : l.length = n) (hm : ∀ v < n, v ∈ l) :
    (List.range n).Perm l :=
  (List.nodup_range.subperm fun _ h => hm _ (List.mem_range.mp h)).perm_of_length_le (by simp [hl])

-- A Hamiltonian circuit as an ordering of the vertices that starts at `0` and closes up.
private theorem isHamiltonian_iff (hn : 3 ≤ n)
    (hw : HamiltonianPathUndirected.WellFormed (n, E)) :
    (Graph (n, E)).IsHamiltonian ↔ ∃ l : List ℕ, (0 :: l).length = n ∧ (∀ v < n, v ∈ 0 :: l) ∧
      (0 :: l ++ [0]).IsChain (near E) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let z : Fin n := ⟨0, by omega⟩
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h.exists_isHamiltonianCycle z
    have hne : p.support.tail ≠ [] := by
      rw [← List.length_pos_iff, List.length_tail, p.length_support]
      have := hp.isCycle.three_le_length
      omega
    obtain ⟨l, hl⟩ : ∃ l, p.support.tail = l ++ [z] := by
      refine ⟨p.support.tail.dropLast, ?_⟩
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [List.getLast_tail, p.getLast_support]
    have hs : p.support = z :: l ++ [z] := by
      rw [List.cons_append, ← hl, p.cons_tail_support]
    refine ⟨l.map Fin.val, ?_, fun v hv => ?_, ?_⟩
    · have := congrArg List.length hs
      rw [p.length_support, hp.length_eq, Fintype.card_fin] at this
      simpa using this.symm
    · have := hp.mem_support ⟨v, hv⟩
      rw [hs, List.mem_append, List.mem_cons, List.mem_singleton] at this
      rcases this with (h | h) | h
      · have h : v = 0 := congrArg Fin.val h
        simp [h]
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, rfl⟩)
      · have h : v = 0 := congrArg Fin.val h
        simp [h]
    · have := p.isChain_adj_support
      rw [hs] at this
      have hc := (List.isChain_map Fin.val (R := near E)).mpr (this.imp fun _ _ => (adj_iff hw).mp)
      simpa [z] using hc
  · rintro ⟨l, hl, hm, hc⟩
    have hp := perm_range hl hm
    have hb : ∀ v ∈ 0 :: l, v < n := fun v hv => List.mem_range.mp (hp.mem_iff.mpr hv)
    lift l to List (Fin n) using fun v hv => hb v (List.mem_cons_of_mem _ hv)
    have hs : (0 :: l.map Fin.val ++ [0]) = (z :: l ++ [z]).map Fin.val := by simp [z]
    have hd : (z :: l).Nodup := .of_map Fin.val (by simpa [z] using hp.nodup List.nodup_range)
    rw [hs, List.isChain_map] at hc
    have hc := hc.imp fun a b h => (adj_iff hw).mpr h
    obtain ⟨hc, -, ha⟩ := List.isChain_append.mp hc
    let p := Walk.ofSupport (z :: l) (by simp) hc
    have hs : p.support = z :: l := Walk.support_ofSupport _ _
    have hp : p.length + 1 = n := by
      rw [← p.length_support, hs]
      simpa using hl
    refine Walk.IsHamiltonian.isHamiltonian_of_adj (p := p) ?_ ?_ (by omega)
    · rw [Walk.isHamiltonian_iff_isPath_and_length_eq, Walk.isPath_def, hs]
      exact ⟨hd, by rw [Fintype.card_fin]; omega⟩
    · exact (ha _ (List.getLast_mem_getLast? _) _ (by simp)).symm

private theorem feasible_extend_iff (hn : 3 ≤ n)
    (hw : HamiltonianPathUndirected.WellFormed (n, E)) :
    HamiltonianPathUndirectedFeasible (extend (n, E)) ↔ (Graph (n, E)).IsHamiltonian := by
  have h0 := not_loop hw 0
  rw [isHamiltonian_iff hn hw, feasible_iff ((extend_wellFormed_iff (by omega)).mpr hw)]
  simp only [extend]
  constructor
  · rintro ⟨p, hd, hl, hm, hc⟩
    obtain ⟨q, hd, hl, hm, hc, hh, ht⟩ := orient_path (a := 0) (b := 1) (wa := 3) (wb := 2)
      (by omega) (by omega) (by omega) hd hl hm hc
      (fun u h => by rw [near_edges h0] at h; omega) (fun u h => by rw [near_edges h0] at h; omega)
    -- Peel the leaves and the two copies off the ends of the path.
    obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hh
    obtain _ | ⟨x, q⟩ := q
    · simp at ht
    obtain rfl : x = 3 := by
      have := (List.isChain_cons_cons.mp hc).1
      rw [near_edges h0] at this
      omega
    obtain rfl | ⟨q, y, rfl⟩ := q.eq_nil_or_concat
    · simp at ht
    obtain rfl : y = 1 := by simpa [List.getLast?_cons] using ht
    obtain rfl | ⟨q, x, rfl⟩ := q.eq_nil_or_concat
    · have := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      rw [near_edges h0] at this
      omega
    have hc' : (3 :: (q ++ [x])).IsChain (near (edges E)) ∧ near (edges E) x 1 := by
      have h := (List.isChain_cons_cons.mp hc).2
      rw [List.concat_eq_append, List.concat_eq_append, ← List.cons_append,
        List.isChain_append] at h
      exact ⟨h.1, h.2.2 x (by simp [List.getLast?_cons]) 1 (by simp)⟩
    obtain rfl : x = 2 := by
      have := hc'.2
      rw [near_edges h0] at this
      omega
    have hq : ∀ v ∈ q, 4 ≤ v := fun v hv => by
      simp only [List.concat_eq_append, List.nodup_cons, List.mem_cons, List.mem_append,
        List.nodup_append, List.not_mem_nil, or_false, not_or] at hd
      obtain ⟨⟨-, ⟨h₁, -⟩, -⟩, ⟨⟨h₂, -⟩, -⟩, ⟨-, -, h₃⟩, -, h₄⟩ := hd
      have h₁ : v ≠ 0 := fun h => h₁ (h ▸ hv)
      have h₂ : v ≠ 3 := fun h => h₂ (h ▸ hv)
      have h₃ := h₃ v hv 2 rfl
      have h₄ := h₄ v (.inl hv) 1 rfl
      omega
    refine ⟨q.map (· - 3), by simpa using hl, fun v hv => ?_, ?_⟩
    · have := hm (v + 3) (by omega)
      simp only [List.concat_eq_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at this
      rcases this with h | h | (h | h) | h
      · omega
      · exact List.mem_cons.mpr (.inl (by omega))
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h, by omega⟩)
      · omega
      · omega
    · have h : ((3 :: (q ++ [2])).map (· - 3)).IsChain (near E) := by
        rw [List.isChain_map]
        have h2 : ∀ v ∈ 3 :: (q ++ [2]), 2 ≤ v := fun v hv => by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
          rcases hv with h | h | h
          · omega
          · have := hq v h
            omega
          · omega
        refine hc'.1.imp_of_mem_imp fun u v hu hv h => ?_
        have hu := h2 u hu
        have hv := h2 v hv
        rw [near_edges h0] at h
        rcases h with h | h | h | h | h
        any_goals omega
        exact h.2.2
      simpa using h
  · rintro ⟨l, hl, hm, hc⟩
    let q := 0 :: ((0 :: l).map (· + 3) ++ [2, 1])
    have hql : q.length = n + 3 := by simp only [q, List.length_cons, List.length_append,
      List.length_map, List.length_nil, ← hl]
    have hqm : ∀ v < n + 3, v ∈ q := fun v hv => by
      simp only [q, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
      by_cases h3 : 3 ≤ v
      · exact .inr (.inl ⟨v - 3, by simpa using hm (v - 3) (by omega), by omega⟩)
      · omega
    refine ⟨q, (perm_range hql hqm).nodup List.nodup_range, hql, hqm, ?_⟩
    obtain ⟨hc, -, ha⟩ := List.isChain_append.mp hc
    have h03 : near (edges E) 0 3 := (near_edges h0).mpr (by omega)
    have h21 : near (edges E) 2 1 := (near_edges h0).mpr (by omega)
    suffices h : ((0 :: l).map (· + 3) ++ [2, 1]).IsChain (near (edges E)) from
      List.isChain_cons_cons.mpr ⟨h03, h⟩
    refine List.isChain_append.mpr ⟨?_, List.isChain_pair.mpr h21, ?_⟩
    · refine (List.isChain_map _).mpr (hc.imp fun u v h => (near_edges h0).mpr ?_)
      exact .inr (.inr (.inr (.inr ⟨by omega, by omega, by simpa using h⟩)))
    · intro x hx y hy
      obtain rfl : 2 = y := by simpa using hy
      rw [List.getLast?_map, Option.mem_map] at hx
      obtain ⟨x, hx, rfl⟩ := hx
      have := ha x hx 0 (by simp)
      refine (near_edges h0).mpr (.inr (.inr (.inr (.inr ⟨by omega, by omega, ?_⟩))))
      simpa using this

/-! ### The reduction -/

open Cslib.Complexity.PolynomialEncoding BitstringEncoding
open FrameLoop (polyDecodable_list polyDecodable_nat polyDecodable_prod)
open PolyRaw (fst snd pair const natAdd)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedFeasible)
open ChordalBipartiteHamiltonianCircuit (chordalBipartiteHamiltonianCircuitDec
  satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit)

-- A graph with fewer than three vertices goes to a malformed graph.
private def reduce (i : HamiltonianPathUndirectedInstance) : HamiltonianPathUndirectedInstance :=
  if decide (2 < i.1) then extend i else (0, [])

private theorem reduce_correct (i : HamiltonianPathUndirectedInstance) :
    ChordalBipartiteHamiltonianCircuit.WellFormed i ∧ HamiltonianCycleUndirectedFeasible i ↔
      WellFormed (reduce i) ∧ HamiltonianPathUndirectedFeasible (reduce i) := by
  obtain ⟨n, E⟩ := i
  change WellFormed (n, E) ∧ 3 ≤ n ∧ (Graph (n, E)).IsHamiltonian ↔ _
  by_cases hn : 2 < n
  · simp only [reduce, hn, decide_true, ite_true, extend_class_iff (E := E) (Nat.zero_lt_of_lt hn)]
    refine and_congr_right fun hw => ?_
    rw [feasible_extend_iff hn hw.1]
    exact and_iff_right hn
  · simp only [reduce, hn, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨fun h => absurd h.2.1 (by omega), fun h => absurd h.1.1.1 (lt_irrefl 0)⟩

private theorem polyCopy : PolyRaw copy :=
  (PolyRaw.ite (PolyRaw.eqNat PolyRaw.id (const 0)) (const 2)
    (natAdd PolyRaw.id (const 3))).congr fun v => by simp [copy]

private theorem polyExtend : PolyRaw extend := by
  refine pair (natAdd fst (const 3)) (PolyRaw.cons (const _) (PolyRaw.cons (const _)
    (PolyRaw.append ?_ ?_)))
  · exact PolyRaw.listMap (h := fun i : HamiltonianPathUndirectedInstance => i.2)
      (f := fun _ e => (e.1 + 3, e.2 + 3)) snd
      (pair (natAdd (snd.comp fst) (const 3)) (natAdd (snd.comp snd) (const 3)))
  · refine PolyRaw.listMap (h := fun i : HamiltonianPathUndirectedInstance =>
      i.2.filter fun e => decide (e.1 = 0) || decide (e.2 = 0))
      (f := fun _ e => (copy e.1, copy e.2)) ?_
      (pair ((snd.comp fst).comp polyCopy) ((snd.comp snd).comp polyCopy))
    exact PolyRaw.filter_comp (l := fun i : HamiltonianPathUndirectedInstance => i.2)
      (p := fun _ e => decide (e.1 = 0) || decide (e.2 = 0)) snd
      (PolyRaw.boolOp or (PolyRaw.eqNat (snd.comp fst) (const 0))
        (PolyRaw.eqNat (snd.comp snd) (const 0)))

private theorem polyReduce : PolyRaw reduce :=
  PolyRaw.ite (PolyRaw.lt (const 2) fst) polyExtend (const _)

/-- **SAT reduces to HAMILTONIAN PATH on chordal bipartite graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Müller (1996). -/
public theorem satDec_polyManyOneRed_hamiltonianPathChordalBipartite :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec hamiltonianPathChordalBipartiteDec := by
  refine satDec_polyManyOneRed_chordalBipartiteHamiltonianCircuit.trans
    ⟨fun x => bitEncode
        ((bitDecode (α := HamiltonianPathUndirectedInstance) x).elim (0, []) reduce),
      (PolyRaw.decodeElim ?_ ?_ polyReduce _).comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  · exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · rw [Bool.eq_iff_iff]
    cases h : bitDecode (α := HamiltonianPathUndirectedInstance) x <;>
      simp only [chordalBipartiteHamiltonianCircuitDec, h, hamiltonianPathChordalBipartiteDec,
        bitDecode_bitEncode, Option.elim_none, Option.elim_some, decide_eq_true_eq,
        Bool.false_eq_true, false_iff]
    · exact fun hw => absurd hw.1.1.1 (lt_irrefl 0)
    · exact reduce_correct _

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathChordalBipartite
