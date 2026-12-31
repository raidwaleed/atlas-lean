/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetworkCriticalPath
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.Scheduling.ProjectNetwork

open MathlibExt.Combinatorics.Graph.ArcNetwork

/-!
# Job splitting: a precedence table as an activity-on-arc network

A finite job type `J`, durations `d : J → ℕ` in ticks (zero allowed: a milestone) and a
precedence digraph `G : Digraph J`, where `G.Adj i j` means job `i` must finish before job `j`
starts (finish-to-start, zero lag). Start ticks `s : J → ℕ` are precedence-feasible when
`s i + d i ≤ s j` whenever `G.Adj i j`; job `j` finishes at `s j + d j`, and resources are
unlimited. The project finish is the latest job finish, `Finset.univ.sup fun j => s j + d j`,
which is `0` for an empty job type. A start job has no predecessor and a finish job has no
successor; an isolated job is both. Read `J` as a construction table's jobs for the example.

The split network has the events `source`, `sink`, `input j` and `output j`. Its arcs are the
duration arc of each job `j`, from `input j` to `output j` with duration `d j`; for each
`G.Adj i j` a precedence arc from `output i` to `input j`; for each start job `j` a source arc
from `source` to `input j`; for each finish job `j` a sink arc from `output j` to `sink`; and
the declared source-to-sink arc, present for every table. Every arc other than a duration arc
has duration `0`. Job `j` starts at its input event and finishes at its output event. The job
sequence of an arc list is the list of jobs of its duration arcs in traversal order,
`l.filterMap SplitArc.job?`. Because the declared arc is always present, a critical path may
be the declared arc, with the empty job sequence, exactly when the longest start-to-finish
chain has duration `0`, nonempty tables included; for an empty job type it is the only
source-to-sink walk and the project finish is `0`.

This module proves that finish times and path durations agree between the table and the split
network in both directions, transports the owner critical-path lower bound to job schedules,
and discharges the owner premises for the split network of a finite acyclic table, so
`exists_isFeasibleSchedule_eq_sum` applies to it directly.

References: J. J. Moder, C. R. Phillips and E. W. Davis, *Project Management with CPM, PERT
and Precedence Diagramming*, 3rd edition, Van Nostrand Reinhold, 1983 (activity-on-arrow
networks and dummy activities); J. E. Kelley Jr. and M. R. Walker, Critical-path planning and
scheduling, *Proceedings of the Eastern Joint Computer Conference*, 1959, pp. 160-173.
-/

/-- Events of the job-splitting network of a job table with jobs `J`. -/
inductive SplitEvent (J : Type*) where
  /-- The project source event. -/
  | source
  /-- The project sink event. -/
  | sink
  /-- The input event of job `j`, where the job starts. -/
  | input (j : J)
  /-- The output event of job `j`, where the job has finished. -/
  | output (j : J)
/-- Arcs of the job-splitting network of the precedence digraph `G` on jobs `J`. -/
inductive SplitArc {J : Type*} (G : Digraph J) where
  /-- The duration arc of job `j`, from its input event to its output event. -/
  | job (j : J)
  /-- The zero-lag precedence arc from the output event of `i` to the input event of `j`. -/
  | precedence (i j : J) (h : G.Adj i j)
  /-- The zero-lag source arc into the input event of a start job `j`. -/
  | fromSource (j : J) (h : ∀ i, ¬ G.Adj i j)
  /-- The zero-lag sink arc out of the output event of a finish job `j`. -/
  | toSink (j : J) (h : ∀ k, ¬ G.Adj j k)
  /-- The declared zero-lag source-to-sink arc, present for every table. -/
  | sourceSink
/-- Tail event of an arc of the split network. -/
def splitTail {J : Type*} (G : Digraph J) : SplitArc G → SplitEvent J
  | .job j => .input j
  | .precedence i _ _ => .output i
  | .fromSource _ _ => .source
  | .toSink j _ => .output j
  | .sourceSink => .source
/-- Head event of an arc of the split network. -/
def splitHead {J : Type*} (G : Digraph J) : SplitArc G → SplitEvent J
  | .job j => .output j
  | .precedence _ j _ => .input j
  | .fromSource j _ => .input j
  | .toSink _ _ => .sink
  | .sourceSink => .sink
/-- Duration of an arc of the split network in ticks: `d j` on the duration arc of job `j`,
and `0` on every precedence, source, sink and source-to-sink arc. -/
def splitDuration {J : Type*} (G : Digraph J) (d : J → ℕ) : SplitArc G → ℕ
  | .job j => d j
  | _ => 0
/-- The job of a duration arc; `none` on every zero-lag arc. -/
def SplitArc.job? {J : Type*} {G : Digraph J} : SplitArc G → Option J
  | .job j => some j
  | _ => none
/-- Start ticks `s` are precedence-feasible for the digraph `G` and durations `d`: whenever job
`i` precedes job `j`, job `j` starts no earlier than job `i` finishes (finish-to-start, zero
lag). -/
def IsPrecedenceFeasible {J : Type*} (G : Digraph J) (d s : J → ℕ) : Prop :=
  ∀ ⦃i j⦄, G.Adj i j → s i + d i ≤ s j
/-- Project finish of the start ticks `s` with durations `d`: the latest job finish
`s j + d j`, and `0` for an empty job type. -/
def projectFinish {J : Type*} [Fintype J] (d s : J → ℕ) : ℕ :=
  Finset.univ.sup fun j => s j + d j
/-- Event schedule of the split network induced by start ticks `s`: the source at tick `0`, the
input and output events of each job at its start and finish, and the sink at the project
finish. -/
def embedSchedule {J : Type*} [Fintype J] (d s : J → ℕ) : SplitEvent J → ℕ
  | .source => 0
  | .sink => projectFinish d s
  | .input j => s j
  | .output j => s j + d j
/-- Finish times agree, table to network: precedence-feasible start ticks embed as a feasible
event schedule of the split network, with the source at tick `0`, each job's input and output
events at its start and finish, and the sink at the project finish. -/
theorem isFeasibleSchedule_embedSchedule {J : Type*} [Fintype J] {G : Digraph J}
    {d s : J → ℕ} (hs : IsPrecedenceFeasible G d s) :
    IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) (embedSchedule d s) := by
  intro e
  cases e with
  | job j => exact Nat.le_refl _
  | precedence i j h => exact hs h
  | fromSource j h => exact Nat.zero_le _
  | toSink j h => exact Finset.le_sup (f := fun j => s j + d j) (Finset.mem_univ j)
  | sourceSink => exact Nat.zero_le _
/-- Finish times agree, network to table, precedence part: the input event times of every
feasible event schedule of the split network are precedence-feasible start ticks. -/
theorem isPrecedenceFeasible_input {J : Type*} {G : Digraph J} {d : J → ℕ}
    {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ) :
    IsPrecedenceFeasible G d fun j => τ (.input j) := by
  intro i j h
  have h1 : τ (.input i) + d i ≤ τ (.output i) := hτ (.job i)
  have h2 : τ (.output i) + 0 ≤ τ (.input j) := hτ (.precedence i j h)
  change τ (.input i) + d i ≤ τ (.input j)
  omega

-- It suffices to start at jobs with no predecessors and propagate along a single edge.
private theorem induction_from_start {J : Type*} [Finite J] {G : Digraph J} (hG : G.IsAcyclic)
    {motive : J → Prop} (j : J) (start : ∀ j, (∀ i, ¬ G.Adj i j) → motive j)
    (step : ∀ i j, G.Adj i j → motive i → motive j) : motive j := by
  induction j using (Digraph.isAcyclic_iff_wellFounded.mp hG).induction with
  | h j ih =>
    by_cases hstart : ∀ i, ¬ G.Adj i j
    · exact start j hstart
    · simp only [not_forall, not_not] at hstart
      obtain ⟨i, hij⟩ := hstart
      exact step i j hij (ih i hij)

private theorem induction_from_finish {J : Type*} [Finite J] {G : Digraph J} (hG : G.IsAcyclic)
    {motive : J → Prop} (j : J) (finish : ∀ j, (∀ k, ¬ G.Adj j k) → motive j)
    (step : ∀ j k, G.Adj j k → motive k → motive j) : motive j :=
  induction_from_start (G := ⟨fun k j => G.Adj j k⟩)
    (fun v h => hG v (Relation.transGen_swap.mp h)) j finish (fun k j => step j k)

/-- Finish times agree, network to table, finish part: for a finite acyclic table, the project
finish of the start ticks read off the input events of a feasible event schedule is at most the
sink event time. Acyclicity is needed: a cyclic part of the table that cannot reach the sink
is not bounded by it. -/
theorem projectFinish_input_le_sink {J : Type*} [Fintype J] {G : Digraph J} {d : J → ℕ}
    (hG : G.IsAcyclic) {τ : SplitEvent J → ℕ}
    (hτ : IsFeasibleSchedule (splitTail G) (splitHead G) (splitDuration G d) τ) :
    projectFinish d (fun j => τ (.input j)) ≤ τ .sink := by
  suffices h : ∀ j, τ (.output j) ≤ τ .sink from
    Finset.sup_le fun j _ => Nat.le_trans (hτ (.job j)) (h j)
  intro j
  induction j using induction_from_finish hG with
  | finish j hfin => exact hτ (.toSink j hfin)
  | step j k hjk ih =>
    have hprec : τ (.output j) + 0 ≤ τ (.input k) := hτ (.precedence j k hjk)
    have hjob : τ (.input k) + d k ≤ τ (.output k) := hτ (.job k)
    omega

/-- Path durations agree, accounting: the duration of any list of split arcs is the total
duration of the jobs of its duration arcs, counted with multiplicity; zero-lag arcs add
nothing. -/
theorem sum_map_splitDuration {J : Type*} {G : Digraph J} (d : J → ℕ)
    (l : List (SplitArc G)) :
    (l.map (splitDuration G d)).sum = ((l.filterMap SplitArc.job?).map d).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases e with
    | job j => rfl
    | _ => exact Nat.zero_add _

-- Constraints on the first job of a walk leaving each event.
private def CanStart {J : Type*} (G : Digraph J) : SplitEvent J → J → Prop
  | .source, j => ∀ i, ¬ G.Adj i j
  | .sink, _ => False
  | .input i, j => j = i
  | .output i, j => G.Adj i j

-- Necessary conditions on a walk to the sink that traverses no job arcs.
private def CanEnd {J : Type*} (G : Digraph J) : SplitEvent J → List (SplitArc G) → Prop
  | .source, l => l = [.sourceSink]
  | .sink, l => l = []
  | .input _, _ => False
  | .output i, _ => ∀ k, ¬ G.Adj i k

private theorem walk_jobs_to_sink {J : Type*} {G : Digraph J} {l : List (SplitArc G)}
    {o : SplitEvent J} (hl : IsArcWalk (splitTail G) (splitHead G) o .sink l) :
    (l.filterMap SplitArc.job?).IsChain G.Adj ∧
      (∀ j ∈ (l.filterMap SplitArc.job?).head?, CanStart G o j) ∧
      (∀ j ∈ (l.filterMap SplitArc.job?).getLast?, ∀ k, ¬ G.Adj j k) ∧
      (l.filterMap SplitArc.job? = [] → CanEnd G o l) := by
  induction l generalizing o with
  | nil =>
    obtain rfl := hl.1 rfl
    simp [CanEnd]
  | cons a l ih =>
    obtain ⟨rfl, hl'⟩ := walk_cons_pair hl
    obtain ⟨hc, hh, hf, he⟩ := ih hl'
    cases a <;> simp only [splitHead, splitTail, List.filterMap_cons, SplitArc.job?] at hh he ⊢
    case job j =>
      refine ⟨List.isChain_cons.2 ⟨hh, hc⟩, by simp [CanStart], ?_, by simp⟩
      cases hj : l.filterMap SplitArc.job? with
      | nil => simpa using show ∀ k, ¬ G.Adj j k from he hj
      | cons m c => simpa [hj] using hf
    case precedence i j h | fromSource j h =>
      refine ⟨hc, fun m hm => ?_, hf, fun hj => (he hj).elim⟩
      obtain rfl : m = j := hh m hm
      exact h
    case toSink j h => exact ⟨hc, fun m hm => (hh m hm).elim, hf, fun _ => h⟩
    case sourceSink =>
      exact ⟨hc, fun m hm => (hh m hm).elim, hf, fun hj =>
        congrArg (SplitArc.sourceSink :: ·) (he hj)⟩

private theorem exists_walk_output_of_chain {J : Type*} {G : Digraph J} (c : List J) (i : J)
    (hc : (i :: c).IsChain G.Adj) (hlast : ∀ j ∈ (i :: c).getLast?, ∀ k, ¬ G.Adj j k) :
    ∃ l, IsArcWalk (splitTail G) (splitHead G) (.output i) .sink l ∧
      l.filterMap SplitArc.job? = c := by
  induction c generalizing i with
  | nil => exact ⟨[.toSink i (hlast i rfl)], walk_singleton rfl rfl, rfl⟩
  | cons j c ih =>
    obtain ⟨hij, hc⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨l, hl, hfm⟩ := ih j hc (by simpa using hlast)
    exact ⟨.precedence i j hij :: .job j :: l, walk_cons_mk rfl (walk_cons_mk rfl hl),
      congrArg (j :: ·) hfm⟩
private theorem chain_sum_le_of_head {J : Type*} [Fintype J] {G : Digraph J} {d s : J → ℕ}
    (hs : IsPrecedenceFeasible G d s) (c : List J) (j : J) (hc : (j :: c).IsChain G.Adj) :
    s j + ((j :: c).map d).sum ≤ projectFinish d s := by
  induction c generalizing j with
  | nil => simpa [projectFinish] using Finset.le_sup (f := fun j => s j + d j) (Finset.mem_univ j)
  | cons m c ih =>
    obtain ⟨hjm, hc⟩ := List.isChain_cons_cons.1 hc
    have h₁ := hs hjm
    have h₂ := ih m hc
    rw [List.map_cons, List.sum_cons]
    omega
/-- Path durations agree, network to table: the job sequence of every source-to-sink walk of
the split network is a precedence chain of jobs that begins at a start job and ends at a
finish job, and it is empty exactly when the walk is the declared source-to-sink arc. -/
theorem isChain_filterMap_job?_of_isArcWalk {J : Type*} {G : Digraph J}
    {l : List (SplitArc G)} (hl : IsArcWalk (splitTail G) (splitHead G) .source .sink l) :
    (l.filterMap SplitArc.job?).IsChain G.Adj ∧
      (∀ j ∈ (l.filterMap SplitArc.job?).head?, ∀ i, ¬ G.Adj i j) ∧
      (∀ j ∈ (l.filterMap SplitArc.job?).getLast?, ∀ k, ¬ G.Adj j k) ∧
      (l.filterMap SplitArc.job? = [] ↔ l = [.sourceSink]) := by
  obtain ⟨hc, hs, hf, he⟩ := walk_jobs_to_sink hl
  exact ⟨hc, hs, hf, he, by rintro rfl; rfl⟩
/-- Path durations agree, table to network: every precedence chain of jobs that begins at a
start job and ends at a finish job is the job sequence of a source-to-sink walk of the split
network; the empty chain is the job sequence of the declared source-to-sink arc. -/
theorem exists_isArcWalk_filterMap_job?_eq {J : Type*} {G : Digraph J} {c : List J}
    (hc : c.IsChain G.Adj) (hstart : ∀ j ∈ c.head?, ∀ i, ¬ G.Adj i j)
    (hfinish : ∀ j ∈ c.getLast?, ∀ k, ¬ G.Adj j k) :
    ∃ l, IsArcWalk (splitTail G) (splitHead G) .source .sink l ∧
      l.filterMap SplitArc.job? = c := by
  cases c with
  | nil => exact ⟨[.sourceSink], walk_singleton rfl rfl, rfl⟩
  | cons j c =>
    obtain ⟨l, hl, hfm⟩ := exists_walk_output_of_chain c j hc hfinish
    exact ⟨.fromSource j (hstart j rfl) :: .job j :: l, walk_cons_mk rfl (walk_cons_mk rfl hl),
      congrArg (j :: ·) hfm⟩
/-- Critical-path lower bound for the job table, transported from the owner bound
through the split network: under precedence-feasible start ticks, the project finish is at
least the total duration of every precedence chain of jobs, a critical (longest) chain
included. No acyclicity is assumed. -/
theorem sum_map_le_projectFinish {J : Type*} [Fintype J] {G : Digraph J} {d s : J → ℕ}
    (hs : IsPrecedenceFeasible G d s) {c : List J} (hc : c.IsChain G.Adj) :
    (c.map d).sum ≤ projectFinish d s := by
  cases c with
  | nil => exact Nat.zero_le _
  | cons j c => exact Nat.le_trans (Nat.le_add_left _ _) (chain_sum_le_of_head hs c j hc)
/-- Source/sink reachability of the split network of a finite acyclic table: every event is
reached from the source by a walk and reaches the sink by a walk, so every job lies on a
source-to-sink walk. A finite table with a job unreachable from the source is therefore cyclic,
and it fails this requirement of the owner interface. -/
theorem exists_isArcWalk_source_sink {J : Type*} [Finite J] {G : Digraph J} (hG : G.IsAcyclic)
    (v : SplitEvent J) :
    (∃ l, IsArcWalk (splitTail G) (splitHead G) .source v l) ∧
      ∃ l, IsArcWalk (splitTail G) (splitHead G) v .sink l := by
  have toInput (j : J) : ∃ l, IsArcWalk (splitTail G) (splitHead G) .source (.input j) l := by
    induction j using induction_from_start hG with
    | start j h => exact ⟨[.fromSource j h], walk_singleton rfl rfl⟩
    | step i j hij ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨_, walk_snoc (a := SplitArc.precedence i j hij)
        (walk_snoc (a := SplitArc.job i) hw rfl) rfl⟩
  have fromOutput (j : J) : ∃ l, IsArcWalk (splitTail G) (splitHead G) (.output j) .sink l := by
    induction j using induction_from_finish hG with
    | finish j h => exact ⟨[.toSink j h], walk_singleton rfl rfl⟩
    | step j k hjk ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨.precedence j k hjk :: .job k :: w, walk_cons_mk rfl (walk_cons_mk rfl hw)⟩
  cases v with
  | source => exact ⟨⟨[], walk_nil⟩, [.sourceSink], walk_singleton rfl rfl⟩
  | sink => exact ⟨⟨[.sourceSink], walk_singleton rfl rfl⟩, [], walk_nil⟩
  | input j =>
    obtain ⟨w, hw⟩ := fromOutput j
    exact ⟨toInput j, .job j :: w, walk_cons_mk rfl hw⟩
  | output j =>
    obtain ⟨w, hw⟩ := toInput j
    exact ⟨⟨_, walk_snoc (a := SplitArc.job j) hw rfl⟩, fromOutput j⟩

-- A nonempty walk between job events must cross a precedence edge, except that
-- the duration arc alone can take a job's input to its own output.
private def Advances {J : Type*} (G : Digraph J) : SplitEvent J → SplitEvent J → Prop
  | _, .source => False
  | .sink, _ => False
  | .source, _ => True
  | _, .sink => True
  | .input i, .output j => i = j ∨ Relation.TransGen G.Adj i j
  | .input i, .input j | .output i, .output j | .output i, .input j => Relation.TransGen G.Adj i j

private theorem Advances.prepend {J : Type*} {G : Digraph J} (a : SplitArc G) {v : SplitEvent J}
    (h : Advances G (splitHead G a) v) : Advances G (splitTail G a) v := by
  cases a with
  | job j =>
    cases v with
    | output k => exact Or.inr h
    | _ => exact h
  | precedence i j hij =>
    cases v with
    | input k => exact Relation.TransGen.head hij h
    | output k =>
      change j = k ∨ Relation.TransGen G.Adj j k at h
      rcases h with rfl | h
      · exact .single hij
      · exact Relation.TransGen.head hij h
    | _ => exact h
  | fromSource => cases v <;> trivial
  | toSink | sourceSink => cases v <;> exact h.elim

private theorem advances_of_walk {J : Type*} {G : Digraph J} {u v : SplitEvent J}
    {l : List (SplitArc G)} (hl : IsArcWalk (splitTail G) (splitHead G) u v l) (hne : l ≠ []) :
    Advances G u v := by
  induction l generalizing u with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    obtain ⟨rfl, hl'⟩ := walk_cons_pair hl
    by_cases hnil : l = []
    · rw [← hl'.1 hnil]
      cases a with
      | job j => exact Or.inl rfl
      | precedence i j h => exact .single h
      | _ => trivial
    · exact Advances.prepend a (ih hl' hnil)

/-- The split network of an acyclic table has no nonempty closed walk: such a walk would run
through a cycle of precedences. This is the closed-walk premise of
`exists_isFeasibleSchedule_eq_sum` for the split network; no finiteness is needed. -/
theorem eq_nil_of_isArcWalk_split_self {J : Type*} {G : Digraph J} (hG : G.IsAcyclic) :
    ∀ v (l : List (SplitArc G)), IsArcWalk (splitTail G) (splitHead G) v v l → l = [] := by
  intro v l hl
  by_contra hne
  have h := advances_of_walk hl hne
  cases v with
  | input j => exact hG j h
  | output j => exact hG j h
  | _ => exact h
/-- The split network of a finite table has finitely many arcs: one duration arc per job, at most
one precedence arc per ordered pair of jobs, at most one source arc and one sink arc per job, and
the declared arc. This is the finiteness premise of `exists_isFeasibleSchedule_eq_sum` for the
split network. -/
instance finite_splitArc {J : Type*} [Finite J] (G : Digraph J) : Finite (SplitArc G) := by
  let f : SplitArc G → Option (Fin 4 × J × J)
    | .job j => some (0, j, j)
    | .precedence i j _ => some (1, i, j)
    | .fromSource j _ => some (2, j, j)
    | .toSink j _ => some (3, j, j)
    | .sourceSink => none
  refine Finite.of_injective f fun a b h => ?_
  cases a <;> cases b <;> simp_all [f]

end Cslib.Scheduling.ProjectNetwork
