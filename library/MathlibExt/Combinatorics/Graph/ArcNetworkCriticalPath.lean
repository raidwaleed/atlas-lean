/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetworkWalk
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MathlibExt.Combinatorics.Graph.ArcNetwork

/-!
# Critical-path bounds and earliest event dates on an arc network

An activity-on-arc network has an event type `V`, an arc type `E` with
`tail head : E → V` and arc durations `dur : E → ℕ`. An arc is its element of `E`, so parallel
arcs stay distinct. Event times `τ : V → ℕ` are a feasible schedule when the head event of
every arc occurs no earlier than its tail event plus the arc's duration,
`τ (tail e) + dur e ≤ τ (head e)`. A walk is an arc list (`IsArcWalk`) and its duration is
`(l.map dur).sum`.

- Critical-path lower bound (`IsFeasibleSchedule.add_sum_map_le`): under a feasible schedule
  every walk from `o` to `d` satisfies `τ o + (l.map dur).sum ≤ τ d`, with no acyclicity
  assumption (a cycle of positive duration has no feasible schedule).
- Earliest event dates (`exists_isFeasibleSchedule_eq_sum`): if `E` is finite, the network has
  no nonempty closed walk and every event is reachable from a source event `s` by a walk, then
  some feasible schedule puts `s` at tick `0` and each event at the duration of some walk from
  `s`. With the lower bound this schedule is earliest, and the provided walk to each event has
  maximum duration among walks from `s`. A specification, not an algorithm: no longest-path
  recurrence is stated.

Every time and duration is a natural number of ticks; tick `0` is the start.

Reference: J. E. Kelley Jr. and M. R. Walker, Critical-path planning and scheduling,
*Proceedings of the Eastern Joint Computer Conference*, 1959, pp. 160-173 (earliest event
times as longest path lengths from the source in an activity-on-arc network).
-/

/-- Event times `τ : V → ℕ` are a feasible schedule of the activity-on-arc network
`tail head : E → V` with arc durations `dur : E → ℕ`, all in ticks, when the head event of
every arc occurs no earlier than its tail event plus the arc's duration. -/
def IsFeasibleSchedule {V E : Type*} (tail head : E → V) (dur : E → ℕ) (τ : V → ℕ) : Prop :=
  ∀ e, τ (tail e) + dur e ≤ τ (head e)
/-- Critical-path lower bound: under a feasible schedule of an activity-on-arc network, the
duration of every walk `l` from `o` to `d` fits between the two events,
`τ o + (l.map dur).sum ≤ τ d`. In particular the sink event follows the source event by at least
the duration of every source-to-sink walk, a critical (longest) one included. No acyclicity is
assumed. -/
theorem IsFeasibleSchedule.add_sum_map_le {V E : Type*} {tail head : E → V} {dur : E → ℕ}
    {τ : V → ℕ} (hτ : IsFeasibleSchedule tail head dur τ) {o d : V} {l : List E}
    (hl : IsArcWalk tail head o d l) : τ o + (l.map dur).sum ≤ τ d := by
  revert o hl
  induction l with
  | nil =>
    intro o hl
    obtain ⟨hempty, -, -, -⟩ := hl
    have hod : o = d := hempty rfl
    subst hod
    simp
  | cons a rest ih =>
    intro o hl
    have hl_rest : IsArcWalk tail head (head a) d rest := walk_tail hl
    obtain ⟨-, hhead, -, -⟩ := hl
    have htail : tail a = o := hhead a (by rw [List.head?_cons, Option.mem_def])
    have ih' := ih hl_rest
    have he := hτ a
    rw [htail] at he
    simp only [List.map_cons, List.sum_cons]
    omega
private theorem nodup_of_isArcWalk {V E : Type*} {tail head : E → V}
    (hacyc : ∀ v (l : List E), IsArcWalk tail head v v l → l = [])
    {o d : V} {l : List E} (hl : IsArcWalk tail head o d l) : l.Nodup := by
  induction l generalizing o with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have hrest := walk_tail hl
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih hrest⟩
    obtain ⟨B, C, rfl⟩ := List.append_of_mem hmem
    have hempty := hacyc (head a) (B ++ [a])
      ⟨fun _ => rfl, by simpa using hrest.2.1, (List.isChain_split.1 hrest.2.2.1).1, by simp⟩
    simp at hempty
private theorem length_le_card_of_isArcWalk {V E : Type*} [Fintype E] {tail head : E → V}
    (hacyc : ∀ v (l : List E), IsArcWalk tail head v v l → l = [])
    {o d : V} {l : List E} (hl : IsArcWalk tail head o d l) :
    l.length ≤ Fintype.card E :=
  List.Nodup.length_le_card (nodup_of_isArcWalk hacyc hl)
/-- Earliest event dates exist: in an activity-on-arc network with finitely many arcs, no
nonempty closed walk, and every event reachable from the source event `s`, some feasible
schedule puts `s` at tick `0` and every event `v` at the duration of a walk from `s` to `v`. With
the critical-path lower bound this is the earliest schedule (`τ' s + τ v ≤ τ' v` for every
feasible `τ'`), and the provided walk to each event, a sink in particular, has maximum duration
among walks from `s`. No separate finiteness hypothesis on the events is needed: by reachability
every event other than `s` is the head of an arc, so there are finitely many. A specification,
not an algorithm. -/
theorem exists_isFeasibleSchedule_eq_sum {V E : Type*} [Finite E] {tail head : E → V}
    (dur : E → ℕ) {s : V} (hacyc : ∀ v (l : List E), IsArcWalk tail head v v l → l = [])
    (hreach : ∀ v, ∃ l, IsArcWalk tail head s v l) :
    ∃ τ : V → ℕ, IsFeasibleSchedule tail head dur τ ∧ τ s = 0 ∧
      ∀ v, ∃ l, IsArcWalk tail head s v l ∧ (l.map dur).sum = τ v := by
  let _ : Fintype E := Fintype.ofFinite E
  set Dmax : ℕ := Finset.univ.sup dur with hDmax
  have hdur_le : ∀ e : E, dur e ≤ Dmax := fun e => Finset.le_sup (Finset.mem_univ e)
  have hsum_le : ∀ l : List E, (l.map dur).sum ≤ l.length * Dmax := by
    intro l
    induction l with
    | nil => simp
    | cons a l' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_one_mul, Nat.add_comm (List.length l' * Dmax) Dmax]
      exact Nat.add_le_add (hdur_le a) ih
  have hlen_le : ∀ {o d : V} {l : List E},
      IsArcWalk tail head o d l → l.length ≤ Fintype.card E := by
    intro o d l hl
    exact length_le_card_of_isArcWalk hacyc hl
  have hmax : ∀ v, ∃ m, (∃ l, IsArcWalk tail head s v l ∧ (l.map dur).sum = m) ∧
      ∀ k, (∃ l, IsArcWalk tail head s v l ∧ (l.map dur).sum = k) → k ≤ m := by
    intro v
    have hne : {k : ℕ | ∃ l, IsArcWalk tail head s v l ∧ (l.map dur).sum = k}.Nonempty := by
      obtain ⟨l0, hl0⟩ := hreach v
      exact ⟨(l0.map dur).sum, l0, hl0, rfl⟩
    have hbdd : ∀ k ∈ {k : ℕ | ∃ l, IsArcWalk tail head s v l ∧ (l.map dur).sum = k},
        k ≤ Fintype.card E * Dmax := by
      intro k hk
      obtain ⟨l, hl, rfl⟩ := hk
      have hle := hlen_le hl
      have hmono : l.length * Dmax ≤ Fintype.card E * Dmax := by gcongr
      exact Nat.le_trans (hsum_le l) hmono
    exact ⟨_, Nat.sSup_mem hne ⟨_, hbdd⟩, fun k hk => le_csSup ⟨_, hbdd⟩ hk⟩
  choose τ hτ hmax using hmax
  refine ⟨τ, ?_, ?_, hτ⟩
  · intro e
    obtain ⟨l, hl, hsum⟩ := hτ (tail e)
    have hl' : IsArcWalk tail head s (head e) (l ++ [e]) := walk_snoc hl rfl
    have hle := hmax (head e) ((l.map dur).sum + dur e)
      ⟨l ++ [e], hl', by simp [List.map_append, List.sum_append]⟩
    omega
  · obtain ⟨l, hl, hsum⟩ := hτ s
    have hempty : l = [] := hacyc s l hl
    subst hempty
    simp only [List.map_nil, List.sum_nil] at hsum
    exact hsum.symm

end MathlibExt.Combinatorics.Graph.ArcNetwork
