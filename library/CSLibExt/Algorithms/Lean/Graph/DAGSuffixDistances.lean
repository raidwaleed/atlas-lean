/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TopologicalSort
public import Cslib.Algorithms.Lean.TimeM

/-!
# Shortest and longest suffix lengths in a directed acyclic graph

Process a certified topological order from right to left. A vertex other than the designated
terminal gets the joint minimum and maximum of one plus its reachable successors' lengths.
The terminal has lengths zero, and vertices with no path to it get `none`.

Source: van Dijk et al., *Fast and exact gap-affine partial order alignment with POASTA*,
Bioinformatics (2024), btae757, §2.2, preprocessing before Definition 1. This module counts
vertex visits and outgoing adjacency entries inspected, not sorting or full machine time.
-/

public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Cslib.Algorithms.Lean.DAGSuffixDistances

open Relation

/-- Counts in the reverse pass. An adjacency entry is counted even if its target is
unreachable; repeated entries count separately. Sorting, initialization, table access,
allocation and arithmetic are not separate charges. -/
structure Visits where
  /-- Number of vertices processed. -/
  vertices : ℕ
  /-- Number of outgoing adjacency entries inspected. -/
  edges : ℕ
  deriving DecidableEq, Repr

private def merge : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none, b => b
  | some a, none => some a
  | some (a, b), some (c, d) => some (min a c, max b d)

private def plusEdge (bounds : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  bounds.map fun (lo, hi) => (lo + 1, hi + 1)

private def scan {n : ℕ} (table : Vector (Option (ℕ × ℕ)) n) :
    List (Fin n) → TimeM ℕ (Option (ℕ × ℕ))
  | [] => ⟨none, 0⟩
  | v :: vs =>
    let rest := scan table vs
    ⟨merge (plusEdge (table.get v)) rest.ret, rest.time + 1⟩

private def visit {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink v : Fin n)
    (rest : TimeM Visits (Vector (Option (ℕ × ℕ)) n)) :
    TimeM Visits (Vector (Option (ℕ × ℕ)) n) :=
  let row := scan rest.ret (g.adjacency v)
  let value := if v = sink then some (0, 0) else row.ret
  ⟨rest.ret.set v.val value v.isLt, ⟨rest.time.vertices + 1, rest.time.edges + row.time⟩⟩

/-- Compute pairs of shortest and longest edge counts to `sink` in one reverse pass over
`order`. Each visited vertex writes its own slot; unreachable successors do not contribute.
Correctness holds when the order is topological and `sink` has no outgoing edges.
Source: van Dijk et al., btae757, §2.2, the reverse-topological preprocessing pass. -/
def run {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink : Fin n) (order : List (Fin n)) :
    TimeM Visits (Vector (Option (ℕ × ℕ)) n) :=
  order.foldr (visit g sink) ⟨Vector.replicate n none, ⟨0, 0⟩⟩

private theorem scan_count {n : ℕ} (table : Vector (Option (ℕ × ℕ)) n) (row : List (Fin n)) :
    (scan table row).time = row.length := by
  induction row with
  | nil => rfl
  | cons v vs ih => simp [scan, ih]

/-- The reverse pass inspects one row per order entry and one edge per outgoing list entry in
that row. The counts are for the executed pass, not for preparing its input.
Source: van Dijk et al., btae757, §2.2, the vertex and edge scan. -/
theorem run_visits {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink : Fin n) (order : List (Fin n)) :
    (run g sink order).time.vertices = order.length ∧
      (run g sink order).time.edges = (order.map fun v => (g.adjacency v).length).sum := by
  induction order with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    change (run g sink vs).time.vertices + 1 = vs.length + 1 ∧
      (run g sink vs).time.edges + (scan (run g sink vs).ret (g.adjacency v)).time = _
    rw [ih.1, ih.2, scan_count]
    simp [Nat.add_comm]

private def Describes (length : ℕ → Prop) : Option (ℕ × ℕ) → Prop
  | none => ∀ d, ¬length d
  | some (lo, hi) => length lo ∧ length hi ∧ ∀ d, length d → lo ≤ d ∧ d ≤ hi

private theorem describes_congr {P Q : ℕ → Prop} {x : Option (ℕ × ℕ)}
    (h : ∀ d, P d ↔ Q d) (hx : Describes P x) : Describes Q x :=
  (show P = Q from funext fun d => propext (h d)) ▸ hx

private theorem describes_merge {P Q : ℕ → Prop} {x y : Option (ℕ × ℕ)}
    (hx : Describes P x) (hy : Describes Q y) :
    Describes (fun d => P d ∨ Q d) (merge x y) := by
  delta merge
  rcases x with _ | ⟨a, b⟩ <;> rcases y with _ | ⟨c, d⟩ <;> grind [Describes]

private theorem describes_plusEdge {P : ℕ → Prop} {x : Option (ℕ × ℕ)}
    (h : Describes P x) : Describes (fun d => ∃ k, P k ∧ d = k + 1) (plusEdge x) := by
  delta plusEdge
  cases x <;> grind [Describes]

private theorem scan_correct {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink : Fin n)
    (table : Vector (Option (ℕ × ℕ)) n) (row : List (Fin n))
    (ht : ∀ v ∈ row, Describes (RelatesInSteps g.Edge v sink) (table.get v)) :
    Describes (fun d => ∃ v ∈ row, ∃ k, RelatesInSteps g.Edge v sink k ∧ d = k + 1)
      (scan table row).ret := by
  induction row with
  | nil => simp [scan, Describes]
  | cons v vs ih =>
    exact describes_congr (fun d => by simp) (describes_merge (describes_plusEdge (ht v (by simp)))
      (ih fun w hw => ht w (List.mem_cons_of_mem _ hw)))

private theorem walk_from_terminal {n : ℕ} {g : DirectedAdjacency (Fin n)} {sink v : Fin n}
    (hsink : ∀ w, ¬g.Edge sink w) {k : ℕ} (path : RelatesInSteps g.Edge sink v k) :
    v = sink ∧ k = 0 := by
  cases k with
  | zero => exact ⟨path.zero.symm, rfl⟩
  | succ k =>
    obtain ⟨w, e, _⟩ := DirectedAdjacency.walk_succ_iff.mp path
    exact (hsink w e).elim

private theorem walk_iff_successor {n : ℕ} {g : DirectedAdjacency (Fin n)} {sink u : Fin n}
    {d : ℕ} (hu : u ≠ sink) : RelatesInSteps g.Edge u sink d ↔
      ∃ v ∈ g.adjacency u, ∃ k, RelatesInSteps g.Edge v sink k ∧ d = k + 1 := by
  cases d <;> simp [hu, DirectedAdjacency.walk_succ_iff, DirectedAdjacency.Edge]

private def OrderedSuffix {n : ℕ} (g : DirectedAdjacency (Fin n)) : List (Fin n) → Prop
  | [] => True
  | u :: us => u ∉ us ∧ (∀ v ∈ g.adjacency u, v ∈ us) ∧ OrderedSuffix g us

private theorem orderedSuffix_of_forward {n : ℕ} (g : DirectedAdjacency (Fin n))
    (xs : List (Fin n)) (hn : xs.Nodup)
    (hf : ∀ u ∈ xs, ∀ v, g.Edge u v → v ∈ xs ∧ xs.idxOf u < xs.idxOf v) :
    OrderedSuffix g xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    refine ⟨hx, fun v e => ?_, ih hn fun u hu v e => ?_⟩
    · have := hf x (by simp) v e
      grind [List.idxOf_cons_self]
    · have := hf u (List.mem_cons_of_mem _ hu) v e
      grind

private theorem run_suffix_correct {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink : Fin n)
    (hsink : ∀ w, ¬g.Edge sink w) (xs : List (Fin n)) (ho : OrderedSuffix g xs) :
    ∀ v ∈ xs, Describes (RelatesInSteps g.Edge v sink) ((run g sink xs).ret.get v) := by
  induction xs with
  | nil => simp
  | cons u us ih =>
    obtain ⟨_, hs, ho⟩ := ho
    intro v hv
    change Describes _ (((run g sink us).ret.set u.val _ u.isLt)[v.val]'v.isLt)
    by_cases heq : v = u
    · subst v
      rw [Vector.getElem_set_self]
      split_ifs with he
      · subst u
        exact ⟨.refl _, .refl _, fun d hd => by simp [(walk_from_terminal hsink hd).2]⟩
      · exact describes_congr (fun _ => (walk_iff_successor he).symm)
          (scan_correct g sink _ (g.adjacency u) fun w hw => ih ho w (hs w hw))
    · rw [Vector.getElem_set_ne _ _ (Fin.val_ne_of_ne (Ne.symm heq))]
      exact ih ho v ((List.mem_cons.mp hv).resolve_left heq)

/-- For a complete certified topological order and a terminal with no outgoing edges, a table
entry is `none` exactly when no walk to the terminal exists. A populated entry contains the
least and greatest lengths of such walks, and both lengths are realized.
Source: van Dijk et al., btae757, §2.2, shortest and longest edge lengths to the end node. -/
theorem run_spec {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink : Fin n) (order : List (Fin n))
    (ho : TopologicalSort.IsTopologicalOrder g order) (hsink : ∀ w, ¬g.Edge sink w)
    (v : Fin n) :
    ((run g sink order).ret.get v).elim (∀ d, ¬RelatesInSteps g.Edge v sink d) fun p =>
      IsLeast {d | RelatesInSteps g.Edge v sink d} p.1 ∧
        IsGreatest {d | RelatesInSteps g.Edge v sink d} p.2 := by
  have hv (w) := (ho.2.1 w).mpr (g.vertices_complete w)
  have h := run_suffix_correct g sink hsink order
    (orderedSuffix_of_forward g order ho.1 (fun u _ w e => ⟨hv w, ho.2.2 u w e⟩)) v (hv v)
  generalize (run g sink order).ret.get v = bounds at h ⊢
  rcases bounds with _ | ⟨lo, hi⟩
  · exact h
  · obtain ⟨hl, hh, hb⟩ := h
    exact ⟨⟨hl, fun d hd => (hb d hd).1⟩, ⟨hh, fun d hd => (hb d hd).2⟩⟩

/-- The terminal's table entry is the length of its empty walk, not `none`.
Source: van Dijk et al., btae757, §2.2, lengths to the end node. -/
theorem run_sink {n : ℕ} (g : DirectedAdjacency (Fin n)) (sink : Fin n) (order : List (Fin n))
    (ho : TopologicalSort.IsTopologicalOrder g order) (hsink : ∀ w, ¬g.Edge sink w) :
    (run g sink order).ret.get sink = some (0, 0) := by
  have h := run_spec g sink order ho hsink sink
  generalize (run g sink order).ret.get sink = bounds at h ⊢
  rcases bounds with _ | ⟨lo, hi⟩
  · exact (h 0 (.refl sink)).elim
  · exact congrArg some (Prod.ext (walk_from_terminal hsink h.1.1).2
      (walk_from_terminal hsink h.2.1).2)

end Cslib.Algorithms.Lean.DAGSuffixDistances
