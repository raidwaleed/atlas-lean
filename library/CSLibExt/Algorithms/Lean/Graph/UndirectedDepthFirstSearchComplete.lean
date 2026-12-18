/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.UndirectedDepthFirstSearch
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Finset.Card
import Std.Data.HashSet.Lemmas

/-!
# Correctness of Hopcroft–Tarjan undirected depth-first search

Proves `exists_isSearchResult_and_eq_dfs`: for a connected simple graph `G`, an adjacency
structure `adj` of `G`, and a start vertex `s`, `IsSearchResult adj s τ` holds for a unique
`τ`, and `τ` numbers every vertex in the discovery order of `DepthFirstSearch.dfs adj [s]`
and records the exact same `(child, parent)` list.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.UndirectedDepthFirstSearch

universe u

open DepthFirstSearch

private lemma call_determ_aux {V : Type u} [DecidableEq V] (adj : DirectedAdjacency V) :
    ∀ (v : V) (u : Option V) (σ τ₁ : SearchState V), Call adj v u σ τ₁ →
      ∀ τ₂, Call adj v u σ τ₂ → τ₁ = τ₂ := by
  refine @Call.rec V _ adj
    (fun v u σ τ₁ _ => ∀ τ₂, Call adj v u σ τ₂ → τ₁ = τ₂)
    (fun v u L σ τ₁ _ => ∀ τ₂, Scan adj v u L σ τ₂ → τ₁ = τ₂)
    ?_ ?_ ?_ ?_ ?_
  · intro v u σ τ₁ _ ih τ₂ h₂
    cases h₂ with | intro s₂ => exact ih τ₂ s₂
  · intro v u σ τ₂ h₂
    cases h₂; rfl
  · intro v u w rest σ ρ τ₁ hun₁ _ _ ihc ihs τ₂ h₂
    cases h₂ with
    | tree _ hcall₂ hscan₂ =>
      have hρ := ihc _ hcall₂
      subst hρ
      exact ihs _ hscan₂
    | frond hnum₂ => exact absurd hun₁ hnum₂
    | skip hnum₂ => exact absurd hun₁ hnum₂
  · intro v u w rest σ τ₁ hnum₁ hlt₁ hnf₁ _ ihs τ₂ h₂
    cases h₂ with
    | tree hun₂ => exact absurd hun₂ hnum₁
    | frond _ _ _ hscan₂ => exact ihs _ hscan₂
    | skip _ hno₂ => exact absurd ⟨hlt₁, hnf₁⟩ hno₂
  · intro v u w rest σ τ₁ hnum₁ hno₁ _ ihs τ₂ h₂
    cases h₂ with
    | tree hun₂ => exact absurd hun₂ hnum₁
    | frond _ hlt₂ hnf₂ => exact absurd ⟨hlt₂, hnf₂⟩ hno₁
    | skip _ _ hscan₂ => exact ihs _ hscan₂

private lemma call_determ {V : Type u} [DecidableEq V] {adj : DirectedAdjacency V}
    {v : V} {u : Option V} {σ τ₁ τ₂ : SearchState V}
    (h₁ : Call adj v u σ τ₁) (h₂ : Call adj v u σ τ₂) : τ₁ = τ₂ :=
  call_determ_aux adj v u σ τ₁ h₁ τ₂ h₂

private structure StateRel {V : Type u} [DecidableEq V] [Hashable V]
    (adj : DirectedAdjacency V) (σ : SearchState V) (m : Internal.Machine V) : Prop where
  visited_iff : ∀ x, x ∈ m.visited ↔ x ∈ m.preorderRev
  nodup : m.preorderRev.Nodup
  num_nz : ∀ x, σ.number x ≠ 0 ↔ x ∈ m.visited
  num_eq : ∀ x ∈ m.preorderRev, σ.number x = m.preorderRev.reverse.idxOf x + 1
  counter_eq : σ.counter = m.preorderRev.length
  parents_eq : σ.parents = m.parentsRev.reverse

private lemma loop_append_aux {V : Type u} [DecidableEq V] [Hashable V]
    (adj : DirectedAdjacency V) (roots : List V) (s : Internal.Machine V) :
    ∀ (w₂ : List (Internal.Frame V)),
      Internal.loop adj roots { s with work := s.work ++ w₂ } =
        Internal.loop adj roots { Internal.loop adj roots s with work := w₂ } := by
  fun_induction Internal.loop adj roots s with
  | case1 s hw =>
    intro w₂
    rw [hw]
    rfl
  | case2 s v work hw ih =>
    intro w₂
    rw [hw, List.cons_append]
    conv_lhs => rw [Internal.loop]
    simp only
    exact ih w₂
  | case3 s parent v work hw hv ih =>
    intro w₂
    rw [hw, List.cons_append]
    conv_lhs => rw [Internal.loop]
    simp only [hv, ↓reduceDIte]
    exact ih w₂
  | case4 s parent v work hw hv parentsRev ih =>
    intro w₂
    rw [hw, List.cons_append]
    cases parent
    · conv_lhs => rw [Internal.loop]
      simp only [hv, ↓reduceDIte]
      simpa [parentsRev] using ih w₂
    · conv_lhs => rw [Internal.loop]
      simp only [hv, ↓reduceDIte]
      simpa [parentsRev] using ih w₂

private lemma loop_append {V : Type u} [DecidableEq V] [Hashable V]
    (adj : DirectedAdjacency V) (roots : List V)
    (w₁ w₂ : List (Internal.Frame V)) (m : Internal.Machine V) :
    Internal.loop adj roots { m with work := w₁ ++ w₂ } =
      Internal.loop adj roots
        { Internal.loop adj roots { m with work := w₁ } with work := w₂ } :=
  loop_append_aux adj roots { m with work := w₁ } w₂

private lemma stateRel_discover {V : Type u} [DecidableEq V] [Hashable V]
    {adj : DirectedAdjacency V} {σ : SearchState V} {m : Internal.Machine V}
    (hrel : StateRel adj σ m) (w : V) (hw : w ∉ m.visited) (u : Option V) :
    let σ₁ := match u with
      | none => σ
      | some p => { σ with parents := σ.parents ++ [(w, p)] }
    let σ₂ := { σ₁ with
      number := Function.update σ₁.number w (σ₁.counter + 1)
      counter := σ₁.counter + 1 }
    let m₁ : Internal.Machine V := {
      work := Internal.enterFrames (some w) (adj.adjacency w) ++ [Internal.Frame.exit w]
      visited := m.visited.insert w
      preorderRev := w :: m.preorderRev
      postorderRev := m.postorderRev
      parentsRev := match u with
        | none => m.parentsRev
        | some p => (w, p) :: m.parentsRev }
    StateRel adj σ₂ m₁ := by
  intro σ₁ σ₂ m₁
  have hw_pre : w ∉ m.preorderRev := fun h => hw ((hrel.visited_iff w).mpr h)
  have hnodup' : (w :: m.preorderRev).Nodup := List.nodup_cons.mpr ⟨hw_pre, hrel.nodup⟩
  have hvis : ∀ x, x ∈ m₁.visited ↔ x ∈ m₁.preorderRev := by
    intro x
    simp only [m₁, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr ((hrel.visited_iff x).mp hx)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr ((hrel.visited_iff x).mpr hx)
  have hnum_nz : ∀ x, σ₂.number x ≠ 0 ↔ x ∈ m₁.visited := by
    intro x
    by_cases hxw : x = w
    · subst hxw
      have hx_in : x ∈ m₁.visited := (hvis x).mpr (by simp [m₁])
      simp [σ₂, Function.update_self, hx_in]
    · have hne : x ∈ m₁.visited ↔ x ∈ m.visited := by
        simp only [m₁, Std.HashSet.mem_insert, beq_iff_eq, Ne.symm hxw, false_or]
      have hupd : σ₂.number x = σ.number x := by
        simp only [σ₂, Function.update_of_ne hxw]
        cases u <;> rfl
      rw [hupd, hne]
      exact hrel.num_nz x
  have hnum_eq : ∀ x ∈ m₁.preorderRev, σ₂.number x = m₁.preorderRev.reverse.idxOf x + 1 := by
    intro x hx
    simp only [m₁, List.reverse_cons]
    by_cases hxw : x = w
    · subst hxw
      have hnotin : x ∉ m.preorderRev.reverse := by simpa using hw_pre
      have hcnt : σ₁.counter = m.preorderRev.length := by
        rw [← hrel.counter_eq]
        cases u <;> rfl
      rw [List.idxOf_append_of_notMem hnotin]
      simp only [σ₂, Function.update_self, hcnt, List.idxOf_cons_self, List.length_reverse,
        Nat.add_zero]
    · have hx_mem : x ∈ m.preorderRev := by
        rcases List.mem_cons.mp (by simpa [m₁] using hx) with rfl | hmem
        · exact absurd rfl hxw
        · exact hmem
      have hupd : σ₂.number x = σ.number x := by
        simp only [σ₂, Function.update_of_ne hxw]
        cases u <;> rfl
      rw [hupd, hrel.num_eq x hx_mem, List.idxOf_append_of_mem (by simpa using hx_mem)]
  have hcnt_eq : σ₂.counter = m₁.preorderRev.length := by
    have hc : σ₁.counter = m.preorderRev.length := by
      rw [← hrel.counter_eq]
      cases u <;> rfl
    simp [σ₂, m₁, hc]
  have hpar_eq : σ₂.parents = m₁.parentsRev.reverse := by
    cases u with
    | none => simpa [σ₂, σ₁, m₁] using hrel.parents_eq
    | some p => simp [σ₂, σ₁, m₁, hrel.parents_eq]
  exact ⟨hvis, hnodup', hnum_nz, hnum_eq, hcnt_eq, hpar_eq⟩

private lemma sim_call_scan {V : Type u} [DecidableEq V] [Hashable V]
    (adj : DirectedAdjacency V) (roots : List V) :
    ∀ (k : ℕ) (m : Internal.Machine V) (σ : SearchState V) (w : V) (u : Option V),
      adj.vertices.length - m.visited.size ≤ k →
      StateRel adj σ m →
      w ∉ m.visited →
      ∃ τ, Call adj w u
        (match u with
          | none => σ
          | some p => { σ with parents := σ.parents ++ [(w, p)] }) τ ∧
        StateRel adj τ (Internal.loop adj roots { m with work := [Internal.Frame.enter u w] }) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m σ w u hk hrel hw
    let σ₁ := match u with
      | none => σ
      | some p => { σ with parents := σ.parents ++ [(w, p)] }
    let σ₂ := { σ₁ with
      number := Function.update σ₁.number w (σ₁.counter + 1)
      counter := σ₁.counter + 1 }
    let m₁ : Internal.Machine V := {
      work := Internal.enterFrames (some w) (adj.adjacency w) ++ [Internal.Frame.exit w]
      visited := m.visited.insert w
      preorderRev := w :: m.preorderRev
      postorderRev := m.postorderRev
      parentsRev := match u with
        | none => m.parentsRev
        | some p => (w, p) :: m.parentsRev }
    have hrel₁ : StateRel adj σ₂ m₁ := stateRel_discover hrel w hw u
    have hcard : m.visited.size < adj.vertices.length := by
      have hsub : m.visited.toList.toFinset ⊂ adj.vertices.toFinset :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x _ => List.mem_toFinset.mpr (adj.vertices_complete x),
          fun h => hw (by
            have : w ∈ m.visited.toList.toFinset := by
              rw [h]; exact List.mem_toFinset.mpr (adj.vertices_complete w)
            exact Std.HashSet.mem_toList.mp (List.mem_toFinset.mp this))⟩
      have hnd : m.visited.toList.Nodup := by
        apply List.nodup_iff_pairwise_ne.mpr
        simpa only [beq_eq_false_iff_ne] using m.visited.distinct_toList
      rw [← Std.HashSet.length_toList, ← List.toFinset_card_of_nodup hnd,
        ← List.toFinset_card_of_nodup adj.vertices_nodup]
      exact Finset.card_lt_card hsub
    have hsize₁ : m₁.visited.size = m.visited.size + 1 := by
      simp only [m₁, Std.HashSet.size_insert, hw, ↓reduceIte]
    have hk₁ : adj.vertices.length - m₁.visited.size < k := by omega
    have hscan : ∀ (L : List V) (m' : Internal.Machine V) (σ' : SearchState V),
        adj.vertices.length - m'.visited.size < k →
        StateRel adj σ' m' →
        ∃ τ, Scan adj w u L σ' τ ∧
          StateRel adj τ (Internal.loop adj roots
            { m' with work := Internal.enterFrames (some w) L }) := by
      intro L
      induction L with
      | nil =>
        intro m' σ' _ hrel'
        refine ⟨σ', .nil, ?_⟩
        have hnil : Internal.loop adj roots { m' with work := Internal.enterFrames (some w) [] } =
            { m' with work := [] } := by
          simp only [Internal.enterFrames, List.map_nil]
          rw [Internal.loop]
        rw [hnil]
        exact ⟨hrel'.visited_iff, hrel'.nodup, hrel'.num_nz, hrel'.num_eq, hrel'.counter_eq,
          hrel'.parents_eq⟩
      | cons x xs ihL =>
        intro m' σ' hm' hrel'
        have hloop_step : Internal.loop adj roots
            { m' with work := Internal.enterFrames (some w) (x :: xs) } =
            Internal.loop adj roots
              { Internal.loop adj roots { m' with work := [Internal.Frame.enter (some w) x] } with
                work := Internal.enterFrames (some w) xs } :=
          loop_append adj roots [Internal.Frame.enter (some w) x] (Internal.enterFrames (some w) xs)
            m'
        rw [hloop_step]
        by_cases hx : x ∈ m'.visited
        · have hnum : σ'.number x ≠ 0 := (hrel'.num_nz x).mpr hx
          have hstep1 : Internal.loop adj roots
              { m' with work := [Internal.Frame.enter (some w) x] } = { m' with work := [] } := by
            conv_lhs => rw [Internal.loop]
            simp only [hx, ↓reduceDIte]
            conv_lhs => rw [Internal.loop]
          rw [hstep1]
          by_cases hcond : σ'.number x < σ'.number w ∧ some x ≠ u
          · let σ'' := { σ' with fronds := σ'.fronds ++ [(w, x)] }
            have hrel'' : StateRel adj σ'' m' :=
              ⟨hrel'.visited_iff, hrel'.nodup, hrel'.num_nz, hrel'.num_eq, hrel'.counter_eq,
                hrel'.parents_eq⟩
            obtain ⟨τ, hsc, hrel_τ⟩ := ihL m' σ'' hm' hrel''
            exact ⟨τ, .frond hnum hcond.1 hcond.2 hsc, hrel_τ⟩
          · obtain ⟨τ, hsc, hrel_τ⟩ := ihL m' σ' hm' hrel'
            exact ⟨τ, .skip hnum hcond hsc, hrel_τ⟩
        · have hun : σ'.number x = 0 := by
            by_contra hnz
            exact hx ((hrel'.num_nz x).mp hnz)
          obtain ⟨ρ, hcall, hrel_ρ⟩ :=
            ih (adj.vertices.length - m'.visited.size) hm' m' σ' x (some w) le_rfl hrel' hx
          let m'' := Internal.loop adj roots { m' with work := [Internal.Frame.enter (some w) x] }
          have hsub_size : m'.visited.size ≤ m''.visited.size := by
            -- `m''.visited` is a superset of `m'.visited` since `loop` never shrinks `visited`
            have hmono : ∀ (s : Internal.Machine V), s.visited.size ≤
                (Internal.loop adj roots s).visited.size := by
              intro s
              fun_induction Internal.loop adj roots s with
              | case1 s _ => exact le_rfl
              | case2 s _ _ _ ihs => exact ihs
              | case3 s _ _ _ _ _ ihs => exact ihs
              | case4 s _ v_s _ _ _ _ ihs =>
                have : s.visited.size ≤ (s.visited.insert v_s).size := by
                  rw [Std.HashSet.size_insert]
                  split_ifs
                  omega
                exact this.trans ihs
            exact hmono { m' with work := [Internal.Frame.enter (some w) x] }
          have hm'' : adj.vertices.length - m''.visited.size < k := by omega
          obtain ⟨τ, hsc, hrel_τ⟩ := ihL m'' ρ hm'' hrel_ρ
          exact ⟨τ, .tree hun hcall hsc, hrel_τ⟩
    obtain ⟨τ, hsc, hrel_τ⟩ := hscan (adj.adjacency w) m₁ σ₂ hk₁ hrel₁
    have hloop_w : Internal.loop adj roots { m with work := [Internal.Frame.enter u w] } =
        Internal.loop adj roots
          { Internal.loop adj roots
              { m₁ with work := Internal.enterFrames (some w) (adj.adjacency w) }
            with work := [Internal.Frame.exit w] } := by
      conv_lhs => rw [Internal.loop]
      simp only [hw, ↓reduceDIte]
      cases u with
      | none =>
        exact loop_append adj roots (Internal.enterFrames (some w) (adj.adjacency w))
          [Internal.Frame.exit w] m₁
      | some p =>
        exact loop_append adj roots (Internal.enterFrames (some w) (adj.adjacency w))
          [Internal.Frame.exit w] m₁
    have hloop_exit : ∀ m_e : Internal.Machine V,
        (Internal.loop adj roots
          { m_e with work := [Internal.Frame.exit w] }).visited =
          m_e.visited ∧
        (Internal.loop adj roots
          { m_e with work := [Internal.Frame.exit w] }).preorderRev =
          m_e.preorderRev ∧
        (Internal.loop adj roots
          { m_e with work := [Internal.Frame.exit w] }).parentsRev =
          m_e.parentsRev := by
      intro m_e
      have he : Internal.loop adj roots { m_e with work := [Internal.Frame.exit w] } =
          { m_e with work := [], postorderRev := w :: m_e.postorderRev } := by
        rw [Internal.loop]
        simp only
        rw [Internal.loop]
      rw [he]
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨τ, .intro hsc, ?_⟩
    rw [hloop_w]
    obtain ⟨hv_eq, hp_eq, hpar_eq⟩ := hloop_exit (Internal.loop adj roots
      { m₁ with work := Internal.enterFrames (some w) (adj.adjacency w) })
    exact ⟨fun x => by rw [hv_eq, hp_eq]; exact hrel_τ.visited_iff x,
      by rw [hp_eq]; exact hrel_τ.nodup,
      fun x => by rw [hv_eq]; exact hrel_τ.num_nz x,
      fun x hx => by rw [hp_eq] at hx ⊢; exact hrel_τ.num_eq x hx,
      by rw [hp_eq]; exact hrel_τ.counter_eq,
      by rw [hpar_eq]; exact hrel_τ.parents_eq⟩

/-- **The procedure DFS and left-first depth-first search.** Hopcroft and Tarjan state that the
procedure DFS performs a depth-first search of any undirected graph, and that on a connected
undirected graph with $n$ vertices it numbers the vertices $1, 2, \dots, n$ in the order in which
the search reaches them; in the form stated here: let $V$ be a set with decidable equality and a
hash function, let $G$ be a connected simple graph on $V$, let $A$ be a directed adjacency graph on
$V$ that is an adjacency structure of $G$, and let $s \in V$; then the depth-first search of $A$
from $s$ has a result, and every result $\tau$ satisfies the following two conditions, in which
the left-first search is the left-first depth-first search of $A$ from the list of roots
consisting of $s$ alone.

1. Every $v \in V$ occurs in the list of the vertices in the order in which the left-first search
   discovers them, and $\mathrm{NUMBER}(v) = k + 1$ for the numbering $\mathrm{NUMBER}$ of
   $\tau$, where $k$ is the position of the first occurrence of $v$ in that list, counted from
   $0$.
2. The list of tree arcs of $\tau$, in which each tree arc $v \to w$ is recorded as the pair
   $(w, v)$ and the arcs appear in the order in which they were built, equals the list of
   (child, parent) pairs that the left-first search records, in the order in which it records
   them.

Source: [J. Hopcroft and R. Tarjan, *Efficient Planarity Testing*, Cornell University TR 73-165,
April 1973 (§3, pp. 10–12)][hopcroft1973planarity]. The report gives the procedure DFS, which
numbers the vertices from $1$ in the order in which the search reaches them (p. 11), and states as
its Lemma 3 that the procedure carries out a depth-first search, referring the proof to Tarjan's
article on depth-first search, its reference [6] (p. 12). The source does not prove the form
stated here, which compares the procedure with the left-first depth-first search of the adjacency
structure and with the (child, parent) pairs that this search records. -/
public theorem exists_isSearchResult_and_eq_dfs {V : Type u} [DecidableEq V] [Hashable V]
    (G : SimpleGraph V) (hG : G.Connected) (adj : DirectedAdjacency V)
    (hadj : IsAdjacencyStructure G adj) (s : V) :
    (∃ τ, IsSearchResult adj s τ) ∧
      ∀ τ, IsSearchResult adj s τ →
        (∀ v, v ∈ (DepthFirstSearch.dfs adj [s]).preorder ∧
          τ.number v = (DepthFirstSearch.dfs adj [s]).preorder.idxOf v + 1) ∧
        τ.parents = (DepthFirstSearch.dfs adj [s]).parents := by
  let m₀ : Internal.Machine V := Internal.initial [s]
  let σ₀ : SearchState V := { number := fun _ => 0, counter := 0, parents := [], fronds := [] }
  have hrel₀ : StateRel adj σ₀ m₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp [m₀, Internal.initial]
    · simp [m₀, Internal.initial]
    · intro x; simp [σ₀, m₀, Internal.initial]
    · intro x hx; simp [m₀, Internal.initial] at hx
    · simp [σ₀, m₀, Internal.initial]
    · simp [σ₀, m₀, Internal.initial]
  have hs_not : s ∉ m₀.visited := by simp [m₀, Internal.initial]
  obtain ⟨τ₀, hcall₀, hrel_τ₀⟩ :=
    sim_call_scan adj [s] (adj.vertices.length - m₀.visited.size) m₀ σ₀ s none le_rfl hrel₀ hs_not
  have hres₀ : IsSearchResult adj s τ₀ := hcall₀
  have hloop_eq : { m₀ with work := [Internal.Frame.enter none s] } = m₀ := by
    simp [m₀, Internal.initial, Internal.enterFrames]
  rw [hloop_eq] at hrel_τ₀
  have hmem_all : ∀ v, v ∈ (DepthFirstSearch.dfs adj [s]).preorder := by
    intro v
    have hreach_G : G.Reachable s v := hG.preconnected s v
    have hreach_adj : ∀ {a b : V}, G.Reachable a b → adj.Reachable a b := by
      intro a b hab
      obtain ⟨w⟩ := hab
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | cons h_edge _ ih =>
        exact Relation.ReflTransGen.head ((hadj.edge_iff _ _).mpr h_edge) ih
    exact (DepthFirstSearch.mem_preorder_iff_reachable adj [s] v).mpr
      ⟨s, by simp, hreach_adj hreach_G⟩
  refine ⟨⟨τ₀, hres₀⟩, ?_⟩
  intro τ hres
  have hτ : τ = τ₀ := call_determ hres hres₀
  subst hτ
  refine ⟨fun v => ⟨hmem_all v, ?_⟩, ?_⟩
  · have hv_rev : v ∈ (Internal.loop adj [s] m₀).preorderRev := by
      have hv := hmem_all v
      simpa [DepthFirstSearch.dfs, Internal.finish, m₀] using hv
    simpa [DepthFirstSearch.dfs, Internal.finish, m₀] using hrel_τ₀.num_eq v hv_rev
  · simpa [DepthFirstSearch.dfs, Internal.finish, m₀] using hrel_τ₀.parents_eq

end Cslib.Algorithms.Lean.UndirectedDepthFirstSearch
