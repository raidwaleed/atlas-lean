/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.EarliestDueDate
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic

/-!
# The Moore–Hodgson algorithm for `1 ‖ ∑ Uⱼ`

On a single machine with all jobs available at time `0`, the Moore–Hodgson algorithm finds a
largest set of jobs that can all complete no later than their due dates: it scans the jobs in
earliest-due-date order, keeps them, and whenever the kept set becomes infeasible discards a job
of maximum processing time. Some schedule whose on-time jobs are exactly this set (in a feasible
order) followed by the remaining jobs minimizes the number of tardy jobs, the objective
`1 ‖ ∑ Uⱼ` of Moore 1968 and Hodgson. The theorems below are for a finite job type, processing
times and due dates in a linearly ordered additive commutative group, and nonnegative processing
times.

## Main definitions

* `numTardy`: the number of jobs of the whole job type that are tardy in a list.
* `onTimeSet`: the jobs of the whole job type completed no later than their due dates in a list.
* `FeasibleSet`: the sets of jobs that some list completes on time.
* `eddOrder`: an earliest-due-date ordering of all (finitely many) jobs.
* `mooreHodgsonStep`: one greedy step, inserting a job and dropping a longest job if late.
* `mooreHodgson`: the greedy on-time set of the Moore–Hodgson algorithm.

## Main results

* `mooreHodgson_feasible`: for nonnegative processing times, the greedy set can be scheduled on
  time.
* `mooreHodgson_maximal`: for nonnegative processing times, the greedy set is a largest feasible
  set.
* `mooreHodgson_optimal`: for nonnegative processing times, some schedule attains the fewest
  tardy jobs with the greedy set on time.

## References

* J. M. Moore, "An n job, one machine sequencing algorithm for minimizing the number of late
  jobs", Management Science 15(1), 1968.
-/

@[expose] public section

namespace Cslib.Scheduling.SingleMachine

/-- Number of tardy jobs for `1 ‖ ∑ Uⱼ`: every job of the finite type `J` is classified once
by `completionTime p σ j` (first occurrence if `j` repeats in `σ`, the total duration of `σ`
if `j` is absent). For a full schedule this is its number of tardy jobs. -/
def numTardy {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (σ : List J) : ℕ :=
  (Finset.univ.filter (fun j => d j < completionTime p σ j)).card

/-- On-time jobs for `1 ‖ ∑ Uⱼ`: every job of the finite type `J` is classified once by
`completionTime p σ j` (first occurrence if `j` repeats in `σ`, the total duration of `σ`
if `j` is absent). For a full schedule this is its on-time set. -/
def onTimeSet {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (σ : List J) : Finset J :=
  Finset.univ.filter (fun j => completionTime p σ j ≤ d j)

/-- Sets of jobs that some duplicate-free list of exactly that set completes on time for
`1 ‖ ∑ Uⱼ`. -/
def FeasibleSet {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (S : Finset J) : Prop :=
  ∃ σ : List J, σ.Nodup ∧ (∀ j, j ∈ σ ↔ j ∈ S) ∧ ∀ j ∈ S, completionTime p σ j ≤ d j

/-- An earliest-due-date ordering of all (finitely many) jobs; ties are broken by the chosen
witness, not specified further. -/
noncomputable def eddOrder {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (d : J → R) : List J :=
  Classical.choose (exists_isSchedule_pairwise_dueDate_le d)

/-- The EDD order is a schedule sorted by due date. -/
theorem eddOrder_spec {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (d : J → R) :
    IsSchedule (eddOrder d) ∧ (eddOrder d).Pairwise fun i j => d i ≤ d j :=
  Classical.choose_spec (exists_isSchedule_pairwise_dueDate_le d)

/-- One Moore–Hodgson step: insert `j`; if the enlarged set's total processing time exceeds
`d j`, drop a longest job of the enlarged set. -/
noncomputable def mooreHodgsonStep {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) (S : Finset J) (j : J) : Finset J :=
  if (∑ i ∈ insert j S, p i) ≤ d j then insert j S
  else (insert j S).erase
    (Classical.choose ((insert j S).exists_max_image p ⟨j, Finset.mem_insert_self j S⟩))

/-- The Moore–Hodgson greedy on-time set for `1 ‖ ∑ Uⱼ`. -/
noncomputable def mooreHodgson {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] (p d : J → R) : Finset J :=
  (eddOrder d).foldl (mooreHodgsonStep p d) ∅

private theorem _mh_dueDate_le_of_mem_take {J R : Type*}
    [DecidableEq J] [LinearOrder R] {d : J → R} {τ : List J}
    (hτ : τ.Pairwise fun i j => d i ≤ d j) {j k : J}
    (hj : j ∈ τ) (hk : k ∈ τ.take (τ.idxOf j + 1)) :
    d k ≤ d j := by
  have hlt := List.idxOf_lt_length_of_mem hj
  rw [List.take_succ_eq_append_getElem hlt, List.getElem_idxOf, List.mem_append,
    List.mem_singleton] at hk
  obtain hk | rfl := hk
  · refine hτ.rel_of_mem_take_of_mem_drop hk ?_
    rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf]
    exact List.mem_cons_self
  · exact le_rfl

private theorem _mh_completionTime_eq_sum_toFinset {J R : Type*}
    [DecidableEq J] [AddCommMonoid R] (p : J → R) {σ : List J}
    (hσ : σ.Nodup) (j : J) :
    completionTime p σ j =
      ∑ i ∈ (σ.take (σ.idxOf j + 1)).toFinset, p i :=
  (List.sum_toFinset p (hσ.sublist (List.take_sublist _ _))).symm

/-- Let job equality be decidable, and let times take values in an additive commutative monoid
with a preorder for which addition is monotone. Suppose no job of the finite set `T` has longer
processing time than `m`. If `U ⊆ T` has fewer jobs than `T`, then some `U' ⊆ T.erase m` has as
many jobs as `U` and total processing time at most that of `U`: when `m ∈ U`, exchange `m` for a
job of `T` outside `U`. -/
private theorem _mh_exists_subset_erase_longest {J R : Type*} [DecidableEq J]
    [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] (p : J → R)
    {T U : Finset J} {m : J} (hmax : ∀ x ∈ T, p x ≤ p m) (hUT : U ⊆ T)
    (hcard : U.card < T.card) :
    ∃ U' ⊆ T.erase m, U'.card = U.card ∧ ∑ i ∈ U', p i ≤ ∑ i ∈ U, p i := by
  by_cases hmU : m ∈ U
  · obtain ⟨z, hzT, hzU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hz : z ∉ U.erase m := fun h => hzU (Finset.mem_of_mem_erase h)
    refine ⟨insert z (U.erase m), Finset.insert_subset
      (Finset.mem_erase.2 ⟨fun h => hzU (h ▸ hmU), hzT⟩) (Finset.erase_subset_erase m hUT), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hz, Finset.card_erase_add_one hmU]
    · rw [Finset.sum_insert hz, ← Finset.add_sum_erase U p hmU]
      exact add_le_add_left (hmax z hzT) _
  · exact ⟨U, Finset.subset_erase.2 ⟨hUT, hmU⟩, rfl, le_rfl⟩

/-- For times in an additive commutative monoid with a linear order, the due-date condition on a
finite set `S` of jobs: for every `k ∈ S`, the total processing time of the jobs of `S` due no later
than `k` is at most `d k`. -/
private def DueCond {J R : Type*} [AddCommMonoid R] [LinearOrder R] (p d : J → R)
    (S : Finset J) : Prop :=
  ∀ k ∈ S, ∑ i ∈ S.filter (fun i => d i ≤ d k), p i ≤ d k

/-- Let times take values in a linearly ordered additive commutative monoid. If the nonempty
finite set `S` satisfies `∑_{i ∈ S, d i ≤ d k} p i ≤ d k` for every `k ∈ S`, and every job of `S`
has due date at most `t`, then the total processing time of `S` is at most `t`. -/
private theorem _mh_sum_le_of_D {J R : Type*} [AddCommMonoid R] [LinearOrder R]
    {p d : J → R} {S : Finset J} {t : R} (hS : S.Nonempty) (hmax : ∀ i ∈ S, d i ≤ t)
    (hD : DueCond p d S) : ∑ i ∈ S, p i ≤ t := by
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image d hS
  have h := hD k hkS
  rw [Finset.filter_true_of_mem hkmax] at h
  exact h.trans (hmax k hkS)

/-- Let times take values in a linearly ordered additive commutative group whose order is
compatible with addition. For nonnegative processing times, if a finite set `S` satisfies the
due-date condition, so does every subset `T` of `S`. -/
private theorem DueCond.subset {J R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {p d : J → R} (hp : ∀ j, 0 ≤ p j) {S T : Finset J} (hTS : T ⊆ S)
    (hD : DueCond p d S) : DueCond p d T := fun k hk =>
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hTS)
    fun i _ _ => hp i).trans (hD k (hTS hk))

private theorem _mh_step_D {J R : Type*} [DecidableEq J]
    [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    (p d : J → R) (hp : ∀ j, 0 ≤ p j) (S : Finset J) (j : J)
    (hjS : j ∉ S) (hmax : ∀ i ∈ S, d i ≤ d j) (hD : DueCond p d S) :
    mooreHodgsonStep p d S j ⊆ insert j S ∧ DueCond p d (mooreHodgsonStep p d S j) := by
  have hsub : mooreHodgsonStep p d S j ⊆ insert j S := by
    unfold mooreHodgsonStep
    split_ifs
    exacts [Finset.Subset.rfl, Finset.erase_subset _ _]
  refine ⟨hsub, fun k hk => ?_⟩
  by_cases hd : d j ≤ d k
  · -- The total of the whole step result is at most `d j`.
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => hp i).trans (le_trans ?_ hd)
    unfold mooreHodgsonStep at hk ⊢
    split_ifs at hk ⊢ with h
    · exact h
    obtain ⟨hm, hmmax⟩ := Classical.choose_spec
      ((insert j S).exists_max_image p ⟨j, Finset.mem_insert_self j S⟩)
    set m := Classical.choose
      ((insert j S).exists_max_image p ⟨j, Finset.mem_insert_self j S⟩)
    -- The distinct jobs `k` and `m` are both in `insert j S`, so one of them is in `S`.
    obtain ⟨hkm, hkT⟩ := Finset.mem_erase.1 hk
    have hS : S.Nonempty := (Finset.mem_insert.1 hkT).elim
      (fun hkj => ⟨m, (Finset.mem_insert.1 hm).resolve_left fun hmj => hkm (hkj.trans hmj.symm)⟩)
      fun hkS => ⟨k, hkS⟩
    refine le_trans ?_ (_mh_sum_le_of_D hS hmax hD)
    rw [← add_le_add_iff_left (p m), Finset.add_sum_erase _ p hm, Finset.sum_insert hjS]
    exact add_le_add_left (hmmax j (Finset.mem_insert_self j S)) _
  · -- As `k` is due before `j`, every job of the step result due no later than `k` is in `S`.
    have hmem : ∀ i ∈ mooreHodgsonStep p d S j, d i ≤ d k → i ∈ S := fun i hi hik =>
      (Finset.mem_insert.1 (hsub hi)).resolve_left fun h => hd (h ▸ hik)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hp i).trans
      (hD k (hmem k hk le_rfl))
    obtain ⟨hi, hik⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨hmem i hi hik, hik⟩

private theorem _mh_eddOrder_next {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R] {d : J → R} {done rest : List J} {j : J}
    (heq : eddOrder d = done ++ j :: rest) :
    j ∉ done ∧ (∀ x ∈ done.toFinset, d x ≤ d j) ∧ eddOrder d = (done ++ [j]) ++ rest := by
  obtain ⟨⟨hnod, -⟩, hpair⟩ := eddOrder_spec d
  rw [heq, List.nodup_append] at hnod
  rw [heq, List.pairwise_append] at hpair
  exact ⟨fun hj => hnod.2.2 j hj j List.mem_cons_self rfl,
    fun x hx => hpair.2.2 x (List.mem_toFinset.mp hx) j List.mem_cons_self, by simp [heq]⟩

private theorem _mh_D_implies_Feasible {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (S : Finset J) (hD : DueCond p d S) : FeasibleSet p d S := by
  obtain ⟨⟨hnod, hmem⟩, hpair⟩ := eddOrder_spec d
  have hσ (j : J) : j ∈ (eddOrder d).filter (· ∈ S) ↔ j ∈ S := by simp [hmem j]
  refine ⟨_, hnod.filter _, hσ, fun j hjS => ?_⟩
  rw [_mh_completionTime_eq_sum_toFinset p (hnod.filter _) j]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun i _ _ => hp i).trans
    (hD j hjS)
  have hx := List.mem_toFinset.mp hx
  exact Finset.mem_filter.mpr ⟨(hσ x).mp (List.mem_of_mem_take hx),
    _mh_dueDate_le_of_mem_take (hpair.filter _) ((hσ j).mpr hjS) hx⟩

/-- Let job equality be decidable, and let times take values in a linearly ordered additive
commutative group whose order is compatible with addition. For nonnegative processing times, if
every job of a finite set `S` occurs in a duplicate-free list `σ` and completes in `σ` no later than
its due date, then `S` satisfies the due-date condition. -/
private theorem _mh_D_of_onTime {J R : Type*}
    [DecidableEq J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {p d : J → R} (hp : ∀ j, 0 ≤ p j) {S : Finset J} {σ : List J}
    (hσ : σ.Nodup) (hmem : ∀ x ∈ S, x ∈ σ) (hS : ∀ j ∈ S, completionTime p σ j ≤ d j) :
    DueCond p d S := by
  intro k hkS
  -- Take the last job of `σ` among those due by `d k`.
  obtain ⟨l, hl, hmax⟩ := (S.filter fun i => d i ≤ d k).exists_max_image σ.idxOf
    ⟨k, Finset.mem_filter.mpr ⟨hkS, le_rfl⟩⟩
  obtain ⟨hlS, hlk⟩ := Finset.mem_filter.mp hl
  refine le_trans ?_ ((hS l hlS).trans hlk)
  rw [_mh_completionTime_eq_sum_toFinset p hσ l]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => List.mem_toFinset.mpr
    ((List.mem_take_iff_idxOf_lt (hmem x (Finset.mem_filter.mp hx).1)).mpr
      (Nat.lt_succ_of_le (hmax x hx)))) fun i _ _ => hp i

private theorem _mh_Feasible_implies_D {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (S : Finset J) (hS : FeasibleSet p d S) : DueCond p d S :=
  let ⟨_, hnod, hmem, hwit⟩ := hS
  _mh_D_of_onTime hp hnod (fun x hx => (hmem x).mpr hx) hwit

/-- The invariant of the greedy scan, for a finite job type with decidable equality and times in an
additive commutative group with a linear order: the kept set `S` consists of jobs of the scanned
list `done`, it satisfies the due-date condition, and for every feasible set `F` of jobs of `done`
it has a subset with as many jobs as `F` and total processing time at most that of `F`. -/
private def ScanInv {J R : Type*} [DecidableEq J] [Fintype J] [AddCommGroup R] [LinearOrder R]
    (p d : J → R) (done : List J) (S : Finset J) : Prop :=
  S ⊆ done.toFinset ∧ DueCond p d S ∧ ∀ F : Finset J, FeasibleSet p d F → F ⊆ done.toFinset →
    ∃ S' ⊆ S, S'.card = F.card ∧ ∑ i ∈ S', p i ≤ ∑ i ∈ F, p i

private theorem _mh_step_opt {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (done : List J) (S : Finset J)
    (j : J) (hjdone : j ∉ done) (hle : ∀ x ∈ done.toFinset, d x ≤ d j)
    (hS : ScanInv p d done S) : ScanInv p d (done ++ [j]) (mooreHodgsonStep p d S j) := by
  obtain ⟨hSsub, hD, hopt⟩ := hS
  have hdone : (done ++ [j]).toFinset = insert j done.toFinset := by ext; simp
  have hjS : j ∉ S := fun h => hjdone (List.mem_toFinset.mp (hSsub h))
  obtain ⟨hsub, hD1⟩ := _mh_step_D p d hp S j hjS (fun i hi => hle i (hSsub hi)) hD
  rw [ScanInv, hdone]
  refine ⟨hsub.trans (Finset.insert_subset_insert j hSsub), hD1, fun F hF hFins => ?_⟩
  -- Before any job is dropped, `insert j S` has a subset at least as good as `F`.
  obtain ⟨U, hUsub, hUcard, hUsum⟩ : ∃ U ⊆ insert j S, U.card = F.card ∧
      ∑ i ∈ U, p i ≤ ∑ i ∈ F, p i := by
    by_cases hjF : j ∈ F
    · have hF' : FeasibleSet p d (F.erase j) := _mh_D_implies_Feasible p d hp _
        ((_mh_Feasible_implies_D p d hp F hF).subset hp (Finset.erase_subset j F))
      obtain ⟨S', hsub', hcard', hleS'⟩ := hopt _ hF' (Finset.subset_insert_iff.mp hFins)
      have hjS' : j ∉ S' := fun h => hjS (hsub' h)
      refine ⟨insert j S', Finset.insert_subset_insert j hsub', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hjS', hcard', Finset.card_erase_add_one hjF]
      · rw [Finset.sum_insert hjS', ← Finset.add_sum_erase F p hjF]
        exact add_le_add_right hleS' (p j)
    · obtain ⟨S', hsub', h⟩ := hopt F hF ((Finset.subset_insert_iff_of_notMem hjF).1 hFins)
      exact ⟨S', hsub'.trans (Finset.subset_insert j S), h⟩
  unfold mooreHodgsonStep
  split_ifs with h
  · exact ⟨U, hUsub, hUcard, hUsum⟩
  · have hmmax := (Classical.choose_spec
      ((insert j S).exists_max_image p ⟨j, Finset.mem_insert_self j S⟩)).2
    -- If `U` were all of `insert j S`, its total would be at most that of `F`, hence at most `d j`.
    have hlt : U.card < (insert j S).card := by
      by_contra hge
      have hU := Finset.eq_of_subset_of_card_le hUsub (not_lt.1 hge)
      have hFne : F.Nonempty := by
        rw [← Finset.card_pos, ← hUcard, hU]
        exact Finset.card_pos.2 ⟨j, Finset.mem_insert_self j S⟩
      have hFmax : ∀ x ∈ F, d x ≤ d j := fun x hx =>
        (Finset.mem_insert.1 (hFins hx)).elim (fun hxj => hxj ▸ le_rfl) (hle x)
      rw [hU] at hUsum
      exact h (hUsum.trans (_mh_sum_le_of_D hFne hFmax (_mh_Feasible_implies_D p d hp F hF)))
    obtain ⟨U', hU'sub, hU'card, hU'sum⟩ :=
      _mh_exists_subset_erase_longest p hmmax hUsub hlt
    exact ⟨U', hU'sub, hU'card.trans hUcard, hU'sum.trans hUsum⟩

private theorem _mh_fold_opt {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (done rem : List J) (S : Finset J)
    (heq : eddOrder d = done ++ rem) (hS : ScanInv p d done S) :
    ScanInv p d (eddOrder d) (rem.foldl (mooreHodgsonStep p d) S) := by
  induction rem generalizing done S with
  | nil => rwa [heq, List.append_nil]
  | cons j rest ih =>
    obtain ⟨hjdone, hle, hdone1⟩ := _mh_eddOrder_next heq
    exact ih (done ++ [j]) _ hdone1 (_mh_step_opt p d hp done S j hjdone hle hS)

/-- Let the job type be finite with decidable equality, and let times take values in a linearly
ordered additive commutative group whose order is compatible with addition. For nonnegative
processing times, the Moore–Hodgson greedy set satisfies the scan invariant for the whole
earliest-due-date order. -/
private theorem _mh_mooreHodgson {J R : Type*} [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) :
    ScanInv p d (eddOrder d) (mooreHodgson p d) :=
  _mh_fold_opt p d hp [] (eddOrder d) ∅ rfl (by simp +contextual [ScanInv, DueCond])

/-- For nonnegative processing times (finite job type, times in a linearly ordered additive
commutative group), the Moore–Hodgson greedy set is feasible: some ordering of exactly that
set meets every due date. -/
theorem mooreHodgson_feasible {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) :
    FeasibleSet p d (mooreHodgson p d) :=
  _mh_D_implies_Feasible p d hp _ (_mh_mooreHodgson p d hp).2.1

private theorem _mh_onTimeSet_feasible {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (p d : J → R)
    (hp : ∀ j, 0 ≤ p j) (τ : List J) (hτ : IsSchedule τ) :
    FeasibleSet p d (onTimeSet p d τ) :=
  _mh_D_implies_Feasible p d hp _ (_mh_D_of_onTime hp hτ.1 (fun x _ => hτ.2 x) fun _ hj =>
    (Finset.mem_filter.mp hj).2)

private theorem _mh_card_tardy_add_ontime {J R : Type*}
    [DecidableEq J] [Fintype J] [AddCommGroup R]
    [LinearOrder R] (p d : J → R) (σ : List J) :
    numTardy p d σ + (onTimeSet p d σ).card =
      Fintype.card J := by
  simp only [numTardy, onTimeSet, ← not_le]
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- For nonnegative processing times (finite job type, times in a linearly
    ordered additive commutative group), no feasible set has more jobs than
    the Moore–Hodgson greedy set (which is itself feasible by
    `mooreHodgson_feasible`). -/
theorem mooreHodgson_maximal {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) (S : Finset J)
    (hS : FeasibleSet p d S) : S.card ≤ (mooreHodgson p d).card := by
  obtain ⟨S', hsub, hcard, -⟩ := (_mh_mooreHodgson p d hp).2.2 S hS fun x _ =>
    List.mem_toFinset.mpr ((eddOrder_spec d).1.2 x)
  exact hcard ▸ Finset.card_le_card hsub

/-- For nonnegative processing times (finite job type, times in a linearly
    ordered additive commutative group), there is a schedule in which every
    greedy-set job is on time, whose tardy count is
    `Fintype.card J - (mooreHodgson p d).card`, and no schedule has fewer
    tardy jobs. (The proof schedules a feasible ordering of the greedy set
    first; the statement claims the resulting on-time/tardy counts, not that
    every ordering of the greedy set first is optimal.) -/
theorem mooreHodgson_optimal {J R : Type*} [DecidableEq J] [Fintype J]
    [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (p d : J → R) (hp : ∀ j, 0 ≤ p j) :
    ∃ σ : List J, IsSchedule σ ∧ (∀ j ∈ mooreHodgson p d, completionTime p σ j ≤ d j) ∧
      numTardy p d σ = Fintype.card J - (mooreHodgson p d).card ∧
      ∀ τ : List J, IsSchedule τ → numTardy p d σ ≤ numTardy p d τ := by
  obtain ⟨σG, hnodG, hmemG, hwitG⟩ := mooreHodgson_feasible p d hp
  set σ := σG ++ ((Finset.univ : Finset J) \ mooreHodgson p d).toList
  have hSched : IsSchedule σ := by
    refine ⟨List.nodup_append.mpr ⟨hnodG, Finset.nodup_toList _, ?_⟩, fun j => ?_⟩
    · rintro a ha _ hb rfl
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 ((hmemG a).mp ha)
    · simp [σ, hmemG, em]
  have hOnTime : ∀ j ∈ mooreHodgson p d, completionTime p σ j ≤ d j := fun j hj => by
    rw [completionTime_append_of_mem p _ ((hmemG j).mpr hj)]
    exact hwitG j hj
  have hmax (τ : List J) (hτ : IsSchedule τ) :=
    mooreHodgson_maximal p d hp _ (_mh_onTimeSet_feasible p d hp τ hτ)
  have hOnEq : mooreHodgson p d = onTimeSet p d σ := Finset.eq_of_subset_of_card_le
    (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hOnTime j hj⟩) (hmax σ hSched)
  have hAdd := _mh_card_tardy_add_ontime p d σ
  rw [← hOnEq] at hAdd
  refine ⟨σ, hSched, hOnTime, by omega, fun τ hτ => ?_⟩
  have := hmax τ hτ
  have := _mh_card_tardy_add_ontime p d τ
  omega

end Cslib.Scheduling.SingleMachine
