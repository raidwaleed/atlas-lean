/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preemptive single-machine scheduling and SRPT optimality

This file develops the discrete-time single-machine model `1 | pmtn, r_j | ∑ C_j`
and states the optimality of the shortest-remaining-processing-time (SRPT) rule.

## Sources

* Schrage, "A proof of the optimality of the shortest remaining processing time
  discipline", Operations Research 16(3):687-690, 1968.
* Stein-Mohan, IEOR 8100 lecture 8, Columbia, 2016.

## Model conventions

* Time is discrete: a schedule assigns every unit slot `t : Nat` to at most one
  job (`none` means the machine idles). Preemption and idling are allowed.
* Jobs form a finite linearly ordered type `J`; job data (release time and a
  strictly positive processing time) is given by `Job` pointwise on `J`.
* Service is counted on strict prefixes: `servedBefore sched j t` counts
  the slots `s < t` running `j`. With no earlier service (e.g. in a valid schedule), a job run
  on slots `[r, r + p)` with `r = (jobs j).release`, `p = (jobs j).processing`, has served count
  `p` at time `r + p`; unconditionally, the served count increases by `p` across the block.
* Completion is the least `t` attaining the processing requirement. A job that
  never completes defaults to `0` (see `completionTime`); `Completes` selects
  the jobs whose completion times are genuine rather than the default.
* Flow time is completion minus release with Nat subtraction, which is exact on
  completing valid schedules since release precedes completion there.
* Total flow: `∑ (C_j - r_j) = ∑ C_j - ∑ r_j` holds when every `r_j ≤ C_j`, in
  particular on valid schedules completing every job, so either objective
  yields the same optimal schedules there. With Nat subtraction it can fail
  otherwise (a job that never completes contributes `0 - r_j = 0`).

## Main results

* `srpt_optimal`: the SRPT schedule is valid, completes every job, and has
  least total flow time among all valid schedules completing every job. The
  proof shows SRPT completes at least as many jobs at each integer horizon,
  and summing the numbers still unfinished compares total completion times.
-/

@[expose] public section

universe u

namespace Cslib.Scheduling.SingleMachine.Preemptive

/-- A job: a release time and a strictly positive processing time, both in
discrete unit slots. Job data for a job type `J` is given pointwise as
`jobs : J → Job`, keeping field access direct for later computation. -/
structure Job where
  /-- Release time: the first slot at which the job may run. -/
  release : Nat
  /-- Processing time in unit slots; strictly positive by `pos`. -/
  processing : Nat
  /-- Processing times are strictly positive. -/
  pos : 0 < processing

/-- Number of slots `s < t` in which schedule `sched` runs job `j`.

Counts the slots of `Finset.range t` where `sched` outputs `some j`, so the
count depends only on the strict prefix of the schedule before `t`. With no earlier
service (e.g. in a valid schedule), taking `r = (jobs j).release` and
`p = (jobs j).processing`, a job `j` run on slots `[r, r + p)` has served count `p` at time
`r + p`; unconditionally, the served count increases by `p` across that block.
The count depends only on the schedule, not on the job data. -/
def servedBefore {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (j : J) (t : Nat) : Nat :=
  ((Finset.range t).filter (fun s => sched s = some j)).card

/-- A schedule is valid when every job it runs is already released.

`ValidSchedule jobs sched` holds when `sched t = some j` implies
`(jobs j).release ≤ t` for all slots `t` and jobs `j`. Idling (`none`) and
preemption (leaving a started job and resuming it later) are allowed. -/
def ValidSchedule {J : Type u} (jobs : J → Job) (sched : Nat → Option J) : Prop :=
  ∀ t j, sched t = some j → (jobs j).release ≤ t

/-- Completion time of job `j`: the least `t` with
`(jobs j).processing ≤ servedBefore sched j t`.

Defined noncomputably via `Nat.find` under a classical case split on whether
the job ever completes. Jobs that never complete default to `0`; see
`Completes` for the predicate selecting jobs that really finish. With no earlier
service (e.g. in a valid schedule), taking `r = (jobs j).release` and `p = (jobs j).processing`,
a job run on slots `[r, r + p)` completes at `r + p`, giving flow `p`. -/
noncomputable def completionTime {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) : Nat :=
  haveI := Classical.propDecidable
    (∃ t, (jobs j).processing ≤ servedBefore sched j t)
  if h : ∃ t, (jobs j).processing ≤ servedBefore sched j t then Nat.find h
  else 0

/-- `Completes jobs sched j` holds when job `j` receives its full processing:
some `t` has `(jobs j).processing ≤ servedBefore sched j t`.

This is the hypothesis selecting schedules whose `completionTime` values are
genuine (attaining the processing requirement) rather than the `0` default. -/
def Completes {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) : Prop :=
  ∃ t, (jobs j).processing ≤ servedBefore sched j t

/-- Remaining processing time of job `j` just before slot `t`: the processing
requirement minus the service received on slots `s < t`.

Nat subtraction truncates at zero, so over-served jobs report `0` remaining. -/
def remaining {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) (t : Nat) : Nat :=
  (jobs j).processing - servedBefore sched j t

/-- One-slot greedy choice for SRPT given the strict prefix before slot `t`.

Among the jobs released by `t` (`(jobs j).release ≤ t`) that are unfinished
(`0 < remaining jobs pref j t`, computed from the prefix `pref`), runs one
with least remaining processing time, breaking ties by least `j` in the linear
order. Returns `none` (idle) when no job is released and unfinished. Selection
minimizes the remaining time over the candidate image and then takes the least
job attaining that minimum. -/
def srptChoice {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) (pref : Nat → Option J) (t : Nat) : Option J :=
  let cands := Finset.univ.filter
    (fun j => (jobs j).release ≤ t ∧ 0 < remaining jobs pref j t)
  if h : cands.Nonempty then
    let rems := cands.image (fun j => remaining jobs pref j t)
    let best := rems.min' (h.image (fun j => remaining jobs pref j t))
    let sub := cands.filter (fun j => remaining jobs pref j t = best)
    let hsub : sub.Nonempty := by
      have hmem : best ∈ rems := Finset.min'_mem _ _
      obtain ⟨j, hjc, hjr⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hjc, hjr⟩⟩
    some (sub.min' hsub)
  else none

/-- Prefix schedules for SRPT: `srptPrefix jobs t` agrees with the SRPT
schedule on all slots `s < t` and is idle (`none`) elsewhere.

`srptPrefix jobs 0` is everywhere idle; `srptPrefix jobs (t + 1)` extends the
`t`-prefix with the greedy `srptChoice` at slot `t`. Remaining times at slot
`t` are computed from the `t`-prefix, i.e. from service on slots `s < t`. -/
def srptPrefix {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) : Nat → Nat → Option J
  | 0, _ => none
  | t + 1, s =>
      if s = t then srptChoice jobs (srptPrefix jobs t) t
      else srptPrefix jobs t s

/-- The shortest-remaining-processing-time (SRPT) schedule for `jobs`.

At each slot `t`, among the jobs released by `t` and unfinished before `t`,
runs one with least remaining processing time, breaking ties by least `j`;
idles when no job is released and unfinished. Defined slot by slot from the
prefixes in `srptPrefix`, so slot `t` runs `srptChoice` on the strict prefix
before `t`. It is a total function `Nat → Option J` defined for every slot, but it is a
specification rather than an efficient computation: evaluating a later slot recomputes
all earlier prefixes from scratch, so the cost grows faster than any polynomial in `t`. -/
def srptSchedule {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) : Nat → Option J :=
  fun t => srptPrefix jobs (t + 1) t

/-- Total flow time of a schedule: the sum over all jobs of
`completionTime jobs sched j - (jobs j).release`.

Flow time is completion minus release (Nat subtraction). Total flow satisfies
`∑ (C_j - r_j) = ∑ C_j - ∑ r_j` when every `r_j ≤ C_j`, in particular on valid
schedules completing every job, so minimizing either is equivalent there. With
Nat subtraction it can fail otherwise (a job that never completes contributes
`0 - r_j = 0`). Noncomputable, inheriting the classical case split in
`completionTime`. -/
noncomputable def totalFlowTime {J : Type u} [Fintype J] [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) : Nat :=
  Finset.sum Finset.univ (fun j => completionTime jobs sched j - (jobs j).release)

private theorem srptChoice_mem_min {J : Type u} [instF : Fintype J] [instOrd : LinearOrder J]
    [instDec : DecidableEq J] (jobs : J → Job) (pref : Nat → Option J) (t : Nat)
    (j : J) (h : srptChoice jobs pref t = some j) :
    ((jobs j).release ≤ t ∧ 0 < remaining jobs pref j t) ∧
      ∀ c, (jobs c).release ≤ t ∧ 0 < remaining jobs pref c t →
        remaining jobs pref j t ≤ remaining jobs pref c t := by
  simp only [srptChoice] at h
  split at h
  next heq =>
    let cands := Finset.univ.filter
      (fun j => (jobs j).release ≤ t ∧ 0 < remaining jobs pref j t)
    let rems := cands.image (fun j => remaining jobs pref j t)
    let best := rems.min' (heq.image (fun j => remaining jobs pref j t))
    have hmin : j ∈ cands.filter (fun k => remaining jobs pref k t = best) := by
      cases h
      exact Finset.min'_mem _ _
    obtain ⟨hcand, hj⟩ := Finset.mem_filter.mp hmin
    refine ⟨(Finset.mem_filter.mp hcand).2, fun c hc => ?_⟩
    have hc' : c ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
    exact hj.le.trans (Finset.min'_le rems _ (Finset.mem_image_of_mem _ hc'))
  next => cases h

private theorem srpt_svc_choice_mem {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (pref : Nat → Option J) (t : Nat) (k : J)
    (h : srptChoice jobs pref t = some k) :
    (jobs k).release ≤ t ∧ 0 < remaining jobs pref k t :=
  (srptChoice_mem_min jobs pref t k h).1

private theorem srptSchedule_eq {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) (t : Nat) :
    srptSchedule jobs t = srptChoice jobs (srptPrefix jobs t) t := by
  simp [srptSchedule, srptPrefix]

private theorem srpt_valid {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ValidSchedule jobs (srptSchedule jobs) := by
  intro t j h
  rw [srptSchedule_eq] at h
  exact (srpt_svc_choice_mem jobs (srptPrefix jobs t) t j h).1

private theorem srpt_svc_prefix_agree {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job) (t : Nat) :
    ∀ s, s < t → srptPrefix jobs t s = srptSchedule jobs s := by
  induction t with
  | zero =>
      intro s h
      omega
  | succ t ih =>
      intro s h
      by_cases hs : s = t
      · subst hs
        simp [srptSchedule]
      · have hst : s < t := by omega
        have ihs := ih s hst
        have hpre : srptPrefix jobs (t + 1) s =
            srptPrefix jobs t s := by
          simp [srptPrefix, hs]
        rw [hpre]
        exact ihs

private theorem srpt_svc_served_prefix {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job) (j : J) (t : Nat) :
    servedBefore (srptPrefix jobs t) j t =
      servedBefore (srptSchedule jobs) j t := by
  simp only [servedBefore]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hs : s < t
  · have hag := srpt_svc_prefix_agree jobs t s hs
    simp [hs, hag]
  · simp [hs]

private theorem srpt_scompa_gap_choice_min {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (pref : Nat → Option J) (t : Nat) (a c : J)
    (hch : srptChoice jobs pref t = some a)
    (hcmem : (jobs c).release ≤ t ∧ 0 < remaining jobs pref c t) :
    remaining jobs pref a t ≤ remaining jobs pref c t :=
  (srptChoice_mem_min jobs pref t a hch).2 c hcmem

/-- One more slot adds one unit of service to `j` exactly when `sched` runs `j` in that slot. -/
private theorem servedBefore_succ {J : Type u} [DecidableEq J] (sched : Nat → Option J) (j : J)
    (t : Nat) :
    servedBefore sched j (t + 1) = servedBefore sched j t + if sched t = some j then 1 else 0 := by
  simp only [servedBefore, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

private theorem remaining_succ {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) (t : Nat) :
    remaining jobs sched j (t + 1) =
      remaining jobs sched j t - if sched t = some j then 1 else 0 := by
  rw [remaining, servedBefore_succ, Nat.sub_add_eq, remaining]

private theorem remaining_succ_le {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) (t : Nat) :
    remaining jobs sched j (t + 1) ≤ remaining jobs sched j t := by
  rw [remaining_succ]
  exact Nat.sub_le _ _

/-- One slot of any schedule lowers the total remaining work of a set `S` of jobs by at most one
unit. -/
private theorem sum_remaining_le {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (S : Finset J) (t : Nat) :
    ∑ j ∈ S, remaining jobs sched j t ≤ ∑ j ∈ S, remaining jobs sched j (t + 1) + 1 := by
  calc ∑ j ∈ S, remaining jobs sched j t
      ≤ ∑ j ∈ S, (remaining jobs sched j (t + 1) + if sched t = some j then 1 else 0) :=
        Finset.sum_le_sum fun j _ => by rw [remaining_succ]; omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      cases sched t with
      | none => simp
      | some b => simp only [Option.some.injEq, Finset.sum_ite_eq]; split_ifs <;> simp

/-- If a schedule runs a job `c` of `S` at slot `t` and `c` has work left before that slot, then the
total remaining work of `S` drops in that slot. -/
private theorem sum_remaining_lt {J : Type u} [DecidableEq J] {jobs : J → Job}
    {sched : Nat → Option J} {S : Finset J} {t : Nat} {c : J} (hc : c ∈ S)
    (h : sched t = some c) (hp : 0 < remaining jobs sched c t) :
    ∑ j ∈ S, remaining jobs sched j (t + 1) < ∑ j ∈ S, remaining jobs sched j t :=
  Finset.sum_lt_sum (fun j _ => remaining_succ_le jobs sched j t)
    ⟨c, hc, by rw [remaining_succ, ite_eq_left h]; omega⟩

private theorem remaining_srptPrefix {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) (j : J) (t : Nat) :
    remaining jobs (srptPrefix jobs t) j t = remaining jobs (srptSchedule jobs) j t := by
  rw [remaining, srpt_svc_served_prefix, remaining]

/-- If the SRPT schedule runs `k` at slot `t`, then `k` is released by `t` and unfinished before
`t`, and no job released by `t` and unfinished before `t` has less remaining work than `k`. -/
private theorem srptSchedule_mem_min {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    {jobs : J → Job} {t : Nat} {k : J} (h : srptSchedule jobs t = some k) :
    ((jobs k).release ≤ t ∧ 0 < remaining jobs (srptSchedule jobs) k t) ∧
      ∀ c, (jobs c).release ≤ t ∧ 0 < remaining jobs (srptSchedule jobs) c t →
        remaining jobs (srptSchedule jobs) k t ≤ remaining jobs (srptSchedule jobs) c t := by
  rw [srptSchedule_eq] at h
  simpa only [remaining_srptPrefix] using srptChoice_mem_min jobs _ t k h

/-- The SRPT schedule is busy at every slot `t` at which some job `j` is released and unfinished. -/
private theorem exists_srptSchedule_eq_some {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] {jobs : J → Job} {t : Nat} {j : J} (hr : (jobs j).release ≤ t)
    (hp : 0 < remaining jobs (srptSchedule jobs) j t) : ∃ k, srptSchedule jobs t = some k := by
  rw [srptSchedule_eq, srptChoice, dite_eq_left]
  · exact ⟨_, rfl⟩
  · exact ⟨j, by simpa [remaining_srptPrefix, hr] using hp⟩

private theorem srpt_gap_completes {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ j, Completes jobs (srptSchedule jobs) j := by
  by_contra! ⟨j, hj⟩
  have hp (t : Nat) : 0 < remaining jobs (srptSchedule jobs) j t :=
    Nat.sub_pos_of_lt (Nat.lt_of_not_le fun h => hj ⟨t, h⟩)
  -- From its release on, an unfinished job keeps the machine busy, using up the total work.
  have hw (n : Nat) : ∑ k, remaining jobs (srptSchedule jobs) k ((jobs j).release + n) + n ≤
      ∑ k, remaining jobs (srptSchedule jobs) k (jobs j).release := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨k, hk⟩ := exists_srptSchedule_eq_some (Nat.le_add_right _ n) (hp _)
      have := sum_remaining_lt (Finset.mem_univ k) hk (srptSchedule_mem_min hk).1.2
      simp only [← Nat.add_assoc]
      omega
  have := hw (∑ k, remaining jobs (srptSchedule jobs) k (jobs j).release + 1)
  omega

/-- A valid schedule gives a job no service before its release. -/
private theorem servedBefore_eq_zero {J : Type u} [DecidableEq J] {jobs : J → Job}
    {sched : Nat → Option J} (hvalid : ValidSchedule jobs sched) {j : J} {t : Nat}
    (h : t ≤ (jobs j).release) : servedBefore sched j t = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun s hs hj => ?_)
  exact absurd ((hvalid s j hj).trans_lt (Finset.mem_range.mp hs)) (Nat.not_lt.mpr h)

/-- For a valid schedule, a time `t` and a set `S` of jobs, there is a set `S'` with at most as many
jobs, agreeing with `S` on the jobs released after `t`, such that SRPT leaves at most as much total
work outside `S'` at time `t` as the schedule leaves outside `S`. -/
private theorem srpt_tail_le {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    {jobs : J → Job} {sched : Nat → Option J} (hvalid : ValidSchedule jobs sched) (t : Nat)
    (S : Finset J) :
    ∃ S' : Finset J, S'.card ≤ S.card ∧ (∀ j, t < (jobs j).release → (j ∈ S' ↔ j ∈ S)) ∧
      ∑ j ∈ S'ᶜ, remaining jobs (srptSchedule jobs) j t ≤ ∑ j ∈ Sᶜ, remaining jobs sched j t := by
  induction t with
  | zero => exact ⟨S, le_rfl, fun _ _ => .rfl, by simp [remaining, servedBefore]⟩
  | succ t ih =>
    obtain ⟨S', hcard, hiff, hle⟩ := ih
    have hiff' (j : J) (hj : t + 1 < (jobs j).release) := hiff j (by omega)
    have hdrop := sum_remaining_le jobs sched Sᶜ t
    by_cases hd : ∃ d ∉ S', (jobs d).release ≤ t ∧ 0 < remaining jobs (srptSchedule jobs) d t
    · obtain ⟨d, hdS, hr, hp⟩ := hd
      obtain ⟨c, hc⟩ := exists_srptSchedule_eq_some hr hp
      obtain ⟨⟨hcr, hcp⟩, hmin⟩ := srptSchedule_mem_min hc
      by_cases hcS : c ∈ S'
      · -- SRPT runs a job `c` of `S'`; exchange it for `d`, which has at least as much work left.
        have hcd : c ≠ d := fun h => hdS (h ▸ hcS)
        refine ⟨insert d (S'.erase c), (Finset.card_insert_le _ _).trans
          ((Finset.card_erase_add_one hcS).trans_le hcard), fun j hj => ?_, ?_⟩
        · have h₁ : j ≠ d := by rintro rfl; omega
          have h₂ : j ≠ c := by rintro rfl; omega
          simp [h₁, h₂, hiff' j hj]
        · have hS : (insert d (S'.erase c))ᶜ = insert c (S'ᶜ.erase d) := by
            ext j; by_cases j = c <;> by_cases j = d <;> simp_all
          have h₁ := Finset.add_sum_erase _ (remaining jobs (srptSchedule jobs) · t)
            (Finset.mem_compl.mpr hdS)
          have h₂ : ∑ j ∈ S'ᶜ.erase d, remaining jobs (srptSchedule jobs) j (t + 1) ≤
              ∑ j ∈ S'ᶜ.erase d, remaining jobs (srptSchedule jobs) j t :=
            Finset.sum_le_sum fun j _ => remaining_succ_le jobs _ j t
          have h₃ := hmin d ⟨hr, hp⟩
          rw [hS, Finset.sum_insert (by simp [hcS]), remaining_succ, ite_eq_left hc]
          omega
      · have := sum_remaining_lt (Finset.mem_compl.mpr hcS) hc hcp
        exact ⟨S', hcard, hiff', by omega⟩
    · -- Only jobs released after `t` have work left outside `S'`.
      refine ⟨S', hcard, hiff', ?_⟩
      calc ∑ j ∈ S'ᶜ, remaining jobs (srptSchedule jobs) j (t + 1)
          ≤ ∑ j ∈ S'ᶜ, if t < (jobs j).release then (jobs j).processing else 0 := by
            refine Finset.sum_le_sum fun j hj => ?_
            split_ifs with h
            · exact Nat.sub_le _ _
            · exact (remaining_succ_le jobs _ j t).trans (Nat.le_of_not_lt fun hp =>
                hd ⟨j, Finset.mem_compl.mp hj, Nat.le_of_not_lt h, hp⟩)
        _ = ∑ j ∈ Sᶜ, if t < (jobs j).release then (jobs j).processing else 0 := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
            simp only [Finset.mem_filter, Finset.mem_compl]
            exact and_congr_left fun h => not_congr (hiff j h)
        _ ≤ _ := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with h
            · rw [remaining, servedBefore_eq_zero hvalid h, Nat.sub_zero]
            · exact Nat.zero_le _

/-- At every time `t`, SRPT leaves at most as many jobs unfinished as any valid schedule. -/
private theorem srpt_card_unfinished_le {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    {jobs : J → Job} {sched : Nat → Option J} (hvalid : ValidSchedule jobs sched) (t : Nat) :
    (Finset.univ.filter fun j => 0 < remaining jobs (srptSchedule jobs) j t).card ≤
      (Finset.univ.filter fun j => 0 < remaining jobs sched j t).card := by
  obtain ⟨S', hcard, -, hle⟩ :=
    srpt_tail_le hvalid t (Finset.univ.filter fun j => 0 < remaining jobs sched j t)
  rw [Finset.sum_eq_zero (s := (Finset.univ.filter _)ᶜ) fun j hj => by simpa using hj,
    Nat.le_zero, Finset.sum_eq_zero_iff] at hle
  refine (Finset.card_le_card fun j hj => ?_).trans hcard
  by_contra hjS
  exact (Finset.mem_filter.mp hj).2.ne' (hle j (Finset.mem_compl.mpr hjS))

private theorem srpt_comp_served_mono {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (j : J) {a b : Nat}
    (h : a ≤ b) :
    servedBefore sched j a ≤ servedBefore sched j b := by
  simp only [servedBefore]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ ((Finset.range_subset_range).mpr h))

private theorem srpt_scount_attain {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sch : Nat → Option J) (j : J) (t : Nat)
    (h : Completes jobs sch j) :
    completionTime jobs sch j ≤ t ↔
      (jobs j).processing ≤ servedBefore sch j t := by
  constructor
  · intro hle
    have hatt : (jobs j).processing ≤
        servedBefore sch j (completionTime jobs sch j) := by
      simp only [Completes] at h
      simp only [completionTime, dite_eq_left h]
      exact Nat.find_spec h
    exact le_trans hatt (srpt_comp_served_mono sch j hle)
  · intro hle
    simp only [Completes] at h
    simp only [completionTime, dite_eq_left h]
    exact Nat.find_min' h hle

private theorem srpt_fsum_release_le {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) (j : J)
    (hvalid : ValidSchedule jobs sched)
    (hcomp : Completes jobs sched j) :
    (jobs j).release ≤ completionTime jobs sched j := by
  by_contra h
  have hs := (srpt_scount_attain jobs sched j _ hcomp).mp le_rfl
  rw [servedBefore_eq_zero hvalid (Nat.le_of_not_le h)] at hs
  exact absurd (jobs j).pos (Nat.not_lt.mpr hs)

/-- For a valid schedule that completes every job, with every completion time at most `T`, the total
flow time plus the sum of the release times is the sum over the times `t < T` of the number of jobs
unfinished at `t`. -/
private theorem totalFlowTime_add_sum_release {J : Type u} [Fintype J] [DecidableEq J]
    {jobs : J → Job} {sched : Nat → Option J} (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) {T : Nat} (hT : ∀ j, completionTime jobs sched j ≤ T) :
    totalFlowTime jobs sched + ∑ j, (jobs j).release =
      ∑ t ∈ Finset.range T, (Finset.univ.filter fun j => 0 < remaining jobs sched j t).card := by
  rw [totalFlowTime, ← Finset.sum_add_distrib]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Finset.range T).filter (fun t => 0 < remaining jobs sched j t) =
      Finset.range (completionTime jobs sched j) := by
    ext t
    have h₁ := srpt_scount_attain jobs sched j t (hcomp j)
    have h₂ := hT j
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, remaining]
    omega
  rw [Nat.sub_add_cancel (srpt_fsum_release_le jobs sched j hvalid (hcomp j)),
    ← Finset.card_filter, h, Finset.card_range]

private theorem srpt_gap_optimal {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
      totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  intro sched hvalid hcomp
  let f := fun j => max (completionTime jobs (srptSchedule jobs) j) (completionTime jobs sched j)
  have hf : ∀ j, f j ≤ Finset.univ.sup f := fun j => Finset.le_sup (Finset.mem_univ j)
  have h₁ := totalFlowTime_add_sum_release (srpt_valid jobs) (srpt_gap_completes jobs)
    fun j => (le_max_left _ _).trans (hf j)
  have h₂ := totalFlowTime_add_sum_release hvalid hcomp fun j => (le_max_right _ _).trans (hf j)
  have h₃ := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (Finset.univ.sup f)) =>
    srpt_card_unfinished_le hvalid t
  omega

/-- Unit-slot (discrete-time) SRPT is optimal over a finite linearly ordered
job family with natural release times and strictly positive natural processing
times, using the least-job tie rule, compared against all schedules
`Nat → Option J`: the SRPT schedule is valid and completes every job, and its
total flow time is least among all valid schedules that complete every job.
This is the discrete specialization of the classical `1 | pmtn, r_j | ∑ C_j`
result (Schrage 1968) to integral data and unit slots; schedules switching at
non-integer times are outside its scope. -/
theorem srpt_optimal {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) :
    ValidSchedule jobs (srptSchedule jobs) ∧
      (∀ j, Completes jobs (srptSchedule jobs) j) ∧
      ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
        totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  exact ⟨srpt_valid jobs, srpt_gap_completes jobs, srpt_gap_optimal jobs⟩

/-- Service received before a time grows monotonically with that time. -/
theorem servedBefore_mono {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (j : J) {a b : Nat}
    (h : a ≤ b) :
    servedBefore sched j a ≤ servedBefore sched j b := by
  exact srpt_comp_served_mono sched j h

/-- A completing job finishes by `t` exactly when its service covers processing. -/
theorem completionTime_le_iff {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sch : Nat → Option J) (j : J) (t : Nat)
    (h : Completes jobs sch j) :
    completionTime jobs sch j ≤ t ↔
      (jobs j).processing ≤ servedBefore sch j t := by
  exact srpt_scount_attain jobs sch j t h

/-- On valid schedules, a completing job finishes no earlier than its release. -/
theorem release_le_completionTime {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) (j : J)
    (hvalid : ValidSchedule jobs sched)
    (hcomp : Completes jobs sched j) :
    (jobs j).release ≤ completionTime jobs sched j := by
  exact srpt_fsum_release_le jobs sched j hvalid hcomp

/-- If the SRPT choice at slot `t` is `k`, then `k` is released by `t` and
unfinished, and no job released by `t` and unfinished before `t` has less
remaining time than `k`. -/
theorem srptChoice_spec {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (pref : Nat → Option J) (t : Nat)
    (k : J) (h : srptChoice jobs pref t = some k) :
    (jobs k).release ≤ t ∧ 0 < remaining jobs pref k t ∧
      ∀ c, (jobs c).release ≤ t → 0 < remaining jobs pref c t →
        remaining jobs pref k t ≤ remaining jobs pref c t := by
  obtain ⟨hr, hp⟩ := srpt_svc_choice_mem jobs pref t k h
  exact ⟨hr, hp, fun c hc1 hc2 =>
    srpt_scompa_gap_choice_min jobs pref t k c h ⟨hc1, hc2⟩⟩

/-- The SRPT schedule only runs already released jobs. -/
theorem srptSchedule_valid {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ValidSchedule jobs (srptSchedule jobs) := by
  exact srpt_valid jobs

/-- Every job completes under the SRPT schedule. -/
theorem srptSchedule_completes {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ j, Completes jobs (srptSchedule jobs) j := by
  exact srpt_gap_completes jobs

/-- The SRPT schedule has least total flow time among valid completing schedules. -/
theorem totalFlowTime_srptSchedule_le {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
      totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  exact srpt_gap_optimal jobs

end Cslib.Scheduling.SingleMachine.Preemptive
