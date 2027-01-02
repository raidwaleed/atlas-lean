/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP

The verifier checks that the decoded instance `(n, E)` is well formed with `n ≥ 3` and that
its proposed cyclic order lists all `n` vertices exactly once. Zipping the list with its rotation
by one lets the same edge test cover both consecutive vertices and the last-to-first step.

For a well-formed instance with `n ≥ 3` whose graph has a Hamiltonian cycle, `check_complete`
constructs a passing vertex list. The cycle uses `n` distinct edges, so `n` is at most the length
of `E`. The constructed list takes at most the square of the canonical instance encoding length
in bits. `mem_NP_of_polyRaw` lifts the polynomial-time check to bit strings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Check well-formedness, at least three vertices, and a cyclic ordering of all vertices
with every consecutive pair listed as an edge in either direction. -/
private def check (i : HamiltonianCycleUndirectedInstance) (c : List ℕ) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i ∧ 3 ≤ i.1 ∧ c.length = i.1 ∧ (∀ v ∈ c, v < i.1) ∧ c.Nodup ∧
    ∀ p ∈ c.zip (c.rotate 1), p ∈ i.2 ∨ (p.2, p.1) ∈ i.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private theorem polyCheck :
    PolyRaw (fun z : HamiltonianCycleUndirectedInstance × List ℕ => check z.1 z.2) := by
  have rot (l : List ℕ) : l.rotate 1 = l.drop 1 ++ l.take 1 := by
    cases l <;> simp [List.rotate_cons_succ]
  unfold check WellFormed
  simp only [Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not, Bool.decide_or,
    ← List.dedup_eq_self, rot]
  fun_prop

private theorem isChain_iff_zip {X : Type} (R : X → X → Prop) :
    ∀ l : List X, l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    rw [List.isChain_cons_cons, isChain_iff_zip R (y :: l)]
    simp

/-- A relation holds on every pair in the zip of `a :: t` with its rotation by one exactly
when it holds on consecutive entries of `(a :: t) ++ [a]`. -/
private theorem forall_zip_rotate_iff {X : Type} (R : X → X → Prop) (a : X) (t : List X) :
    (∀ p ∈ (a :: t).zip ((a :: t).rotate 1), R p.1 p.2) ↔ ((a :: t) ++ [a]).IsChain R := by
  have hz : (a :: (t ++ [a])).zip (t ++ [a]) = (a :: t).zip (t ++ [a]) := by
    simpa using List.zip_append (l₁ := a :: t) (r₁ := [a]) (l₂ := t ++ [a]) (r₂ := [])
      (by simp)
  rw [isChain_iff_zip, List.cons_append, List.tail_cons, hz, List.rotate_cons_succ,
    List.rotate_zero]

private theorem graph_adj_iff {i : HamiltonianCycleUndirectedInstance} (a b : Fin i.1) :
    (Graph i).Adj a b ↔ a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ i.2 ∨ ((b : ℕ), (a : ℕ)) ∈ i.2) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- **Soundness.** A passing certificate gives a well-formed instance with at least three vertices
whose graph has a Hamiltonian cycle. -/
private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : List ℕ}
    (h : check i c = true) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hw, hn, hlen, hlt, hc, hcyc⟩ := h
  refine ⟨hw, hn, ?_⟩
  -- The certificate as a list of vertices of the graph.
  let l : List (Fin i.1) := c.pmap (fun v hv => ⟨v, hv⟩) hlt
  have hl : l.map Fin.val = c := by simp [l, List.map_pmap]
  have hll : l.length = i.1 := by simp [l, hlen]
  have hlnodup : l.Nodup := by
    rw [← List.nodup_map_iff Fin.val_injective, hl]
    exact hc
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (l := l) (by omega))
  have hmem : ∀ v : Fin i.1, v ∈ l := by
    have hcard : l.toFinset.card = Fintype.card (Fin i.1) := by
      rw [List.toFinset_card_of_nodup hlnodup, hll, Fintype.card_fin]
    intro v
    rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ v
  have hchain : ((a :: t) ++ [a]).IsChain (Graph i).Adj := by
    rw [← hl, ← List.map_rotate, List.zip_map, hat] at hcyc
    refine (forall_zip_rotate_iff _ _ _).mp fun p hp => ?_
    have he := hcyc _ (List.mem_map_of_mem hp)
    rw [graph_adj_iff]
    refine ⟨fun heq => ?_, he⟩
    rcases he with he | he <;> exact (hw.2.2 _ he).2.2.1 (by simp [heq])
  have htail : ((a :: t) ++ [a]).tail = l.rotate 1 := by simp [hat, List.rotate_cons_succ]
  refine SimpleGraph.IsHamiltonian.of_cyclic_list (Graph i) ((a :: t) ++ [a])
    (by simp) (by simp) hchain ?_ ?_ ?_
  · rwa [htail, List.nodup_rotate]
  · simpa only [htail, List.mem_rotate] using hmem
  · rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, ← hat, hll]
    exact hn

/-- If a walk in the graph of `(n, E)` is a Hamiltonian cycle, its `n` distinct edges give
`n ≤ E.length`. -/
private theorem card_le_length_of_isHamiltonianCycle {i : HamiltonianCycleUndirectedInstance}
    {a : Fin i.1} {p : (Graph i).Walk a a} (hp : p.IsHamiltonianCycle) : i.1 ≤ i.2.length := by
  classical
  have hlen : p.edges.length = i.1 := by
    rw [SimpleGraph.Walk.length_edges, hp.length_eq, Fintype.card_fin]
  have hnodup : (p.edges.map (Sym2.map Fin.val)).Nodup :=
    hp.isCycle.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  have hsub : p.edges.map (Sym2.map Fin.val) ⊆ i.2.map fun e => s(e.1, e.2) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    induction d using Sym2.ind with
    | _ u v =>
      have hadj := p.edges_subset_edgeSet hd
      rw [SimpleGraph.mem_edgeSet, graph_adj_iff] at hadj
      obtain ⟨-, huv | hvu⟩ := hadj
      · exact List.mem_map.mpr ⟨_, huv, by simp⟩
      · exact List.mem_map.mpr ⟨_, hvu, by simp [Sym2.eq_swap]⟩
  have := (hnodup.subperm hsub).length_le
  simp only [List.length_map] at this
  omega

/-- A well-formed instance with at least three vertices whose graph has a Hamiltonian cycle
has a passing vertex list of encoded length at most the square of the instance encoding length. -/
private theorem check_complete (i : HamiltonianCycleUndirectedInstance)
    (hi : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨hw, hn, hham⟩ := hi
  obtain ⟨a, p, hp⟩ := hham (by rw [Fintype.card_fin]; omega)
  cases p with
  | nil => exact absurd hp.isCycle.not_nil (by simp)
  | cons h q =>
    have hsupp : q.support.Nodup := by
      have hh := hp.isHamiltonian_tail.isPath.support_nodup
      rw [SimpleGraph.Walk.support_tail_of_not_nil _ hp.isCycle.not_nil,
        SimpleGraph.Walk.support_cons, List.tail_cons] at hh
      exact hh
    have hlen : q.support.length = i.1 := by
      rw [SimpleGraph.Walk.length_support]
      simpa only [SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
    refine ⟨q.support.map Fin.val, ?_, ?_⟩
    · simp only [check, decide_eq_true_eq, List.length_map]
      refine ⟨hw, hn, hlen, ?_, hsupp.map Fin.val_injective, ?_⟩
      · intro v hv
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
        exact u.isLt
      · obtain ⟨x, s, hxs⟩ := List.exists_cons_of_ne_nil q.support_ne_nil
        have hx := q.head_support
        simp only [hxs, List.head_cons] at hx
        have hchain := (q.concat h).isChain_adj_support
        rw [SimpleGraph.Walk.support_concat, hxs, ← hx] at hchain
        have hzip := (forall_zip_rotate_iff (Graph i).Adj x s).mpr hchain
        rw [← List.map_rotate, List.zip_map, hxs]
        intro p hp
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hp
        exact ((graph_adj_iff u v).mp (hzip _ huv)).2
    · refine (PolyRaw.length_encode_list_le _ (bitEncode i.1).length ?_).trans ?_
      · intro v hv
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
        exact PolyRaw.length_encode_nat_mono u.isLt.le
      · rw [List.length_map, hlen, pow_two]
        refine Nat.mul_le_mul ((card_le_length_of_isHamiltonianCycle hp).trans
          ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_snd_le i))) ?_
        rw [PolyRaw.length_encode_prod]
        exact Nat.le_add_right _ _

/-- **HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hamiltonianCycleUndirected_mem_NP :
    hamiltonianCycleUndirectedDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ HamiltonianCycleUndirectedFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x <;>
      simp [hamiltonianCycleUndirectedDec, hx]
  · intro i hi
    simpa using check_complete i hi

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
