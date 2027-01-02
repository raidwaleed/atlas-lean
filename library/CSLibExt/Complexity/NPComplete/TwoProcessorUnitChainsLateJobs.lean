/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS `P2|chains;p_i=1|ΣU_i`

This module proves `satDec_polyManyOneRed_twoProcessorUnitChainsLateJobs`, a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to `twoProcessorUnitChainsLateJobsDec`.
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobsMemNP`.

The map is the repository's reduction of SAT to the single-machine problem `1|chains;p_i=1|ΣU_i`
(`TardyTasksUnitChains.satDec_polyManyOneRed_tardyTasksUnitChains`), followed by a reduction of
that problem to two machines, derived here. An instance with `n` jobs and the bound `K ≤ n` keeps
its jobs, its chains and `K`, and a due date above `n` becomes `n`. One more chain has the
`2 * n + 1` filler jobs `0, …, 2 * n`, and filler `a` is due at time `a + 1`. An instance with a due
date `0`, a bound that is `0` or above `n`, or a pair that names no two jobs is malformed for the
single-machine problem, and it goes to a malformed instance.

* From one machine to two: the `n` jobs run without idle time on the first machine, in the order
  of the given schedule, and the fillers run on the second one, all on time.
* From two machines to one: if a filler `a < n` started after time `a`, then it and all later
  fillers would be late, and these are more than `n` jobs. So a filler runs in each of the first `n`
  time slots, and at most one of the `n` jobs does. The jobs that start at time `n` or later are
  late, and they can run one after the other.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs

open TardyTasksUnitChains (TardyTasksUnitChainsInstance Task deadline Prec ImmediatePredecessor
  TardyTasksUnitChainsFeasible)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-! ### The instance -/

-- The jobs of `i` with due dates at most their number `n`, and a chain of `2 * n + 1` fillers.
private def withFillers (i : TardyTasksUnitChainsInstance) : TardyTasksUnitChainsInstance :=
  ((i.1.map fun d => if d < i.1.length then d else i.1.length) ++
      (List.range (2 * i.1.length + 1)).map fun a => a + 1,
    i.2.1 ++ (List.range (2 * i.1.length + 1)).flatMap fun a =>
      (List.range (2 * i.1.length + 1)).flatMap fun b =>
        if a < b then [(i.1.length + a, i.1.length + b)] else [],
    i.2.2)

-- The conditions of the single-machine problem on the numbers of an instance.
private def inRange (i : TardyTasksUnitChainsInstance) : Bool :=
  (i.1.all fun d => decide (0 < d)) && (decide (0 < i.2.2) && (decide (i.2.2 < i.1.length + 1) &&
    i.2.1.all fun p => decide (p.1 < i.1.length) && decide (p.2 < i.1.length)))

-- An instance without jobs that lists a pair.
private def malformed : TardyTasksUnitChainsInstance := ([], [(0, 0)], 0)

private def toTwoMachines (i : TardyTasksUnitChainsInstance) : TardyTasksUnitChainsInstance :=
  if inRange i then withFillers i else malformed

private theorem not_wellFormed_malformed : ¬ WellFormed malformed :=
  fun h => absurd (h.1 (0, 0) (List.mem_singleton_self _)).1 (Nat.not_lt_zero _)

variable {i : TardyTasksUnitChainsInstance}

private theorem inRange_iff : inRange i ↔ (∀ d ∈ i.1, 0 < d) ∧ 0 < i.2.2 ∧
    i.2.2 ≤ i.1.length ∧ ∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length := by
  simp only [inRange, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]

private theorem length_withFillers :
    (withFillers i).1.length = i.1.length + (2 * i.1.length + 1) := by
  simp [withFillers]

private def job (t : Task i) : Task (withFillers i) :=
  ⟨t, by rw [length_withFillers]; omega⟩

private def filler (a : Fin (2 * i.1.length + 1)) : Task (withFillers i) :=
  ⟨i.1.length + a, by rw [length_withFillers]; omega⟩

private theorem job_injective : Function.Injective (job (i := i)) :=
  fun _ _ h => Fin.ext (by simpa only [job, Fin.mk.injEq] using h)

-- Every job of the two-machine instance is a job of `i` or a filler.
private theorem job_or_filler (a : Task (withFillers i)) :
    (∃ t, a = job t) ∨ ∃ b, a = filler b := by
  have ha := a.isLt.trans_eq length_withFillers
  rcases lt_or_ge (a : ℕ) i.1.length with h | h
  · exact .inl ⟨⟨a, h⟩, rfl⟩
  · exact .inr ⟨⟨a - i.1.length, by omega⟩, Fin.ext (by simp only [filler]; omega)⟩

private theorem deadline_job (t : Task i) : deadline (withFillers i) (job t) =
    if deadline i t < i.1.length then deadline i t else i.1.length :=
  (List.getElem_append_left (by simp)).trans (List.getElem_map _)

private theorem deadline_filler (a : Fin (2 * i.1.length + 1)) :
    deadline (withFillers i) (filler a) = a + 1 := by
  simp [deadline, withFillers, filler, List.getElem_append_right]

private theorem prec_iff {a b : Task (withFillers i)} : Prec (withFillers i) a b ↔
    ((a : ℕ), (b : ℕ)) ∈ i.2.1 ∨ i.1.length ≤ a ∧ (a : ℕ) < b := by
  have ha := a.isLt.trans_eq length_withFillers
  have hb := b.isLt.trans_eq length_withFillers
  simp only [Prec, withFillers, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq]
  refine or_congr_right ⟨?_, fun h => ⟨a - i.1.length, by omega, b - i.1.length, by omega,
    by omega, by omega, by omega⟩⟩
  rintro ⟨x, -, y, -, h, h₁, h₂⟩
  omega

private theorem prec_job {s t : Task i} :
    Prec (withFillers i) (job s) (job t) ↔ Prec i s t :=
  prec_iff.trans (or_iff_left fun h => absurd s.isLt h.1.not_gt)

/-! ### Well-formedness -/

section WellFormed

variable (hi : ∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length)

include hi

private theorem prec_filler {a : Fin (2 * i.1.length + 1)} {b : Task (withFillers i)} :
    Prec (withFillers i) (filler a) b ↔ i.1.length + a < b :=
  prec_iff.trans ⟨fun h => h.elim (fun h => absurd (hi _ h).1 (by simp [filler])) And.right,
    fun h => .inr ⟨Nat.le_add_right _ _, h⟩⟩

-- A successor of a job of `i` is a job of `i`.
private theorem exists_of_prec_job {s : Task i} {b : Task (withFillers i)}
    (h : Prec (withFillers i) (job s) b) : ∃ t, b = job t ∧ Prec i s t := by
  rcases prec_iff.mp h with h | h
  · exact ⟨⟨b, (hi _ h).2⟩, rfl, h⟩
  · exact absurd s.isLt h.1.not_gt

private theorem immediatePredecessor_job {s t : Task i} :
    ImmediatePredecessor (withFillers i) (job s) (job t) ↔ ImmediatePredecessor i s t := by
  refine and_congr prec_job ⟨fun h c hc => h (job c) ⟨prec_job.mpr hc.1, prec_job.mpr hc.2⟩, ?_⟩
  rintro h c ⟨h₁, h₂⟩
  obtain ⟨c, rfl, hc⟩ := exists_of_prec_job hi h₁
  exact h c ⟨hc, prec_job.mp h₂⟩

-- A filler comes immediately before the next filler only.
private theorem immediatePredecessor_filler {a : Fin (2 * i.1.length + 1)}
    {b : Task (withFillers i)} (h : ImmediatePredecessor (withFillers i) (filler a) b) :
    (b : ℕ) = i.1.length + a + 1 := by
  have h₁ := (prec_filler hi).mp h.1
  have hb := b.isLt.trans_eq length_withFillers
  by_contra hne
  refine h.2 (filler ⟨a + 1, by omega⟩) ⟨(prec_filler hi).mpr ?_, (prec_filler hi).mpr ?_⟩
  · simp only [filler]
    omega
  · dsimp only
    omega

private theorem wellFormed_withFillers_iff : WellFormed (withFillers i) ↔
    IsStrictOrder (Task i) (Prec i) ∧
      (∀ t a b, ImmediatePredecessor i a t → ImmediatePredecessor i b t → a = b) ∧
      ∀ t a b, ImmediatePredecessor i t a → ImmediatePredecessor i t b → a = b := by
  constructor
  · rintro ⟨-, ho, hp, hs⟩
    refine ⟨{ irrefl := fun a h => ho.irrefl _ (prec_job.mpr h)
              trans := fun a b c h h' =>
                prec_job.mp (ho.trans _ _ _ (prec_job.mpr h) (prec_job.mpr h')) },
      fun t a b ha hb => job_injective (hp _ _ _ ((immediatePredecessor_job hi).mpr ha)
        ((immediatePredecessor_job hi).mpr hb)),
      fun t a b ha hb => job_injective (hs _ _ _ ((immediatePredecessor_job hi).mpr ha)
        ((immediatePredecessor_job hi).mpr hb))⟩
  rintro ⟨ho, hp, hs⟩
  refine ⟨?_, { irrefl := fun a h => ?_, trans := fun a b c h h' => ?_ }, fun t a b ha hb => ?_,
    fun t a b ha hb => ?_⟩
  · rintro ⟨a, b⟩ h
    rw [length_withFillers]
    simp only [withFillers, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | ⟨x, hx, y, hy, -, rfl, rfl⟩
    · exact ⟨(hi _ h).1.trans_le (Nat.le_add_right _ _),
        (hi _ h).2.trans_le (Nat.le_add_right _ _)⟩
    · dsimp only
      omega
  · rcases job_or_filler a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ho.irrefl a (prec_job.mp h)
    · exact lt_irrefl _ ((prec_filler hi).mp h)
  · rcases job_or_filler a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨b, rfl, hab⟩ := exists_of_prec_job hi h
      obtain ⟨c, rfl, hbc⟩ := exists_of_prec_job hi h'
      exact prec_job.mpr (ho.trans _ _ _ hab hbc)
    · have h := (prec_filler hi).mp h
      refine (prec_filler hi).mpr (h.trans ?_)
      rcases job_or_filler b with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact absurd b.isLt ((Nat.le_add_right _ _).trans h.le).not_gt
      · exact (prec_filler hi).mp h'
  · rcases job_or_filler a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases job_or_filler b with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨t, rfl, -⟩ := exists_of_prec_job hi ha.1
      exact congrArg job (hp _ _ _ ((immediatePredecessor_job hi).mp ha)
        ((immediatePredecessor_job hi).mp hb))
    · obtain ⟨t, rfl, -⟩ := exists_of_prec_job hi ha.1
      exact absurd t.isLt ((Nat.le_add_right _ _).trans ((prec_filler hi).mp hb.1).le).not_gt
    · obtain ⟨t, rfl, -⟩ := exists_of_prec_job hi hb.1
      exact absurd t.isLt ((Nat.le_add_right _ _).trans ((prec_filler hi).mp ha.1).le).not_gt
    · have h₁ := immediatePredecessor_filler hi ha
      have h₂ := immediatePredecessor_filler hi hb
      exact congrArg filler (Fin.ext (by omega))
  · rcases job_or_filler t with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨a, rfl, -⟩ := exists_of_prec_job hi ha.1
      obtain ⟨b, rfl, -⟩ := exists_of_prec_job hi hb.1
      exact congrArg job (hs _ _ _ ((immediatePredecessor_job hi).mp ha)
        ((immediatePredecessor_job hi).mp hb))
    · exact Fin.ext ((immediatePredecessor_filler hi ha).trans
        (immediatePredecessor_filler hi hb).symm)

end WellFormed

/-! ### Schedules -/

private theorem feasible_withFillers (hi : ∀ p ∈ i.2.1, p.1 < i.1.length ∧ p.2 < i.1.length)
    (h : TardyTasksUnitChainsFeasible i) :
    TwoProcessorUnitChainsLateJobsFeasible (withFillers i) := by
  obtain ⟨σ, ⟨hinj, -⟩, hprec, hlate⟩ := h
  -- Start each job of `i` at the number of jobs before it, and filler `a` at time `a`.
  let rank (t : Task i) : ℕ := (Finset.univ.filter fun s => σ s < σ t).card
  have rank_mono {s t : Task i} (hst : σ s < σ t) : rank s < rank t :=
    Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.monotone_filter_right _ fun _ _ h => lt_trans h hst) |>.mpr ⟨s, by simp [hst]⟩)
  have rank_inj : Function.Injective rank := fun s t h => by
    rcases lt_trichotomy (σ s) (σ t) with hst | hst | hst
    · exact absurd h (rank_mono hst).ne
    · exact hinj hst
    · exact absurd h (rank_mono hst).ne'
  have rank_lt (t : Task i) : rank t < i.1.length :=
    (Finset.card_lt_univ_of_notMem (x := t) (by simp)).trans_eq (Fintype.card_fin _)
  have rank_le (t : Task i) : rank t ≤ σ t :=
    (Finset.card_le_card_of_injOn σ (t := Finset.range (σ t)) (fun s hs => by simpa using hs)
      hinj.injOn).trans_eq (Finset.card_range _)
  let τ (a : Task (withFillers i)) : ℕ :=
    if h : (a : ℕ) < i.1.length then rank ⟨a, h⟩ else a - i.1.length
  have τ_job (t : Task i) : τ (job t) = rank t := dite_eq_left t.isLt
  have τ_filler (a : Fin (2 * i.1.length + 1)) : τ (filler a) = a :=
    (dite_eq_right (by simp [filler])).trans (Nat.add_sub_cancel_left _ _)
  refine ⟨τ, fun u => ?_, fun a b hab => ?_, ?_⟩
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun t => rank t = u).image job ∪
      (Finset.univ.filter fun a : Fin (2 * i.1.length + 1) => (a : ℕ) = u).image filler)
      fun a ha => ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans (Finset.card_le_one.mpr fun s hs t ht => ?_))
        (Finset.card_image_le.trans (Finset.card_le_one.mpr fun s hs t ht => ?_))))
    · have ha := (Finset.mem_filter.mp ha).2
      rcases job_or_filler a with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simpa [τ_job] using ha))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa [τ_filler] using ha))
    · exact rank_inj ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
    · exact Fin.ext ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
  · rcases job_or_filler a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · obtain ⟨b, rfl, h⟩ := exists_of_prec_job hi hab
      rw [τ_job, τ_job]
      exact rank_mono (hprec a b h)
    · have hab := (prec_filler hi).mp hab
      rcases job_or_filler b with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact absurd b.isLt ((Nat.le_add_right _ _).trans hab.le).not_gt
      · rw [τ_filler, τ_filler]
        exact Nat.lt_of_add_lt_add_left hab
  · refine (Finset.card_le_card_of_surjOn job fun a ha => ?_).trans hlate
    have ha := (Finset.mem_filter.mp ha).2
    rcases job_or_filler a with ⟨t, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [deadline_job, τ_job] at ha
      have h₁ := rank_lt t
      have h₂ := rank_le t
      split_ifs at ha <;> omega
    · rw [deadline_filler, τ_filler] at ha
      exact absurd ha (lt_irrefl _)

private theorem feasible_of_withFillers (hK : i.2.2 ≤ i.1.length)
    (h : TwoProcessorUnitChainsLateJobsFeasible (withFillers i)) :
    TardyTasksUnitChainsFeasible i := by
  obtain ⟨σ, hcap, hprec, hlate⟩ := h
  have step (a k : ℕ) (h : a + k < 2 * i.1.length + 1) :
      σ (filler ⟨a, by omega⟩) + k ≤ σ (filler ⟨a + k, h⟩) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      exact (Nat.add_le_add_right (ih (by omega)) 1).trans (hprec _ _ (prec_iff.mpr
        (.inr ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩)))
  -- The first `n` fillers take one machine up to time `n`.
  have hfill (a : ℕ) (ha : a < i.1.length) : σ (filler ⟨a, by omega⟩) = a := by
    have h₀ := step 0 a (by omega)
    simp only [Nat.zero_add] at h₀
    by_contra hne
    let late (k : Fin (i.1.length + 1)) : Task (withFillers i) := filler ⟨a + k, by omega⟩
    have hc := (Finset.card_le_card_of_injOn (s := Finset.univ) late (fun k _ => ?_)
      fun k _ l _ h => ?_).trans (hlate.trans hK)
    · rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h₁ := step a k (by omega)
      rw [deadline_filler]
      dsimp only [late]
      omega
    · have h := congrArg Fin.val h
      simp only [late, filler] at h
      exact Fin.ext (by omega)
  -- Spread out the jobs that start at time `n` or later.
  let s (t : Task i) : ℕ :=
    if σ (job t) < i.1.length then σ (job t) else i.1.length * (σ (job t) + 1) + t
  have s_mono {t t' : Task i} (h : σ (job t) < σ (job t')) : s t < s t' := by
    have h₁ := Nat.mul_le_mul_left i.1.length (Nat.succ_le_succ h)
    have h₂ := Nat.le_mul_of_pos_right i.1.length (σ (job t')).succ_pos
    have h₃ := t.isLt
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h₁ h₂
    simp only [s, Nat.mul_add, Nat.mul_one]
    split_ifs <;> omega
  have s_inj : Function.Injective s := fun t t' h => by
    rcases lt_trichotomy (σ (job t)) (σ (job t')) with hst | hst | hst
    · exact absurd h (s_mono hst).ne
    · by_cases hn : σ (job t) < i.1.length
      · by_contra hne
        refine absurd (hcap (σ (job t))) (not_le.mpr (Finset.two_lt_card_iff.mpr
          ⟨job t, job t', filler ⟨σ (job t), by omega⟩, by simp, by simp [hst],
            by simp [hfill _ hn], job_injective.ne hne, fun h => ?_, fun h => ?_⟩))
        all_goals
          have h := congrArg Fin.val h
          simp only [job, filler] at h
          omega
      · simp only [s, hn, ← hst, ite_false] at h
        exact Fin.ext (Nat.add_left_cancel h)
    · exact absurd h (s_mono hst).ne'
  refine ⟨s, ⟨s_inj, fun _ _ h => h⟩, fun t t' h => s_mono (hprec _ _ (prec_job.mpr h)),
    (Finset.card_le_card_of_injOn job (fun t ht => ?_) job_injective.injOn).trans hlate⟩
  have ht := (Finset.mem_filter.mp ht).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [deadline_job]
  dsimp only [s] at ht
  split_ifs at ht ⊢ <;> omega

-- The map to the two-machine problem preserves the answer.
private theorem toTwoMachines_iff :
    WellFormed (toTwoMachines i) ∧ TwoProcessorUnitChainsLateJobsFeasible (toTwoMachines i) ↔
      TardyTasksUnitChains.WellFormed i ∧ TardyTasksUnitChainsFeasible i := by
  unfold toTwoMachines
  split_ifs with h
  · obtain ⟨hd, hK₀, hK, hi⟩ := inRange_iff.mp h
    rw [wellFormed_withFillers_iff hi, TardyTasksUnitChains.WellFormed]
    exact and_congr ⟨fun h => ⟨hd, hK₀, hK, hi, h⟩, fun h => h.2.2.2.2⟩
      ⟨feasible_of_withFillers hK, feasible_withFillers hi⟩
  · exact iff_of_false (fun h => not_wellFormed_malformed h.1) fun h' =>
      h (inRange_iff.mpr ⟨h'.1.1, h'.1.2.1, h'.1.2.2.1, h'.1.2.2.2.1⟩)

/-! ### Polynomial time -/

@[local fun_prop]
private theorem polyRange {α : Type} [BitstringEncoding α] {l : α → List ℕ} (hl : PolyRaw l) :
    PolyRaw fun x => List.range (2 * (l x).length + 1) :=
  (PolyRaw.range_length_comp (l := fun x => 0 :: (l x ++ l x)) (by fun_prop)).congr fun x => by
    simp only [List.length_cons, List.length_append, Nat.two_mul]

private theorem polyToTwoMachines : PolyRaw toTwoMachines := by
  have h₁ : PolyRaw inRange := by
    unfold inRange
    fun_prop
  have h₂ : PolyRaw withFillers := by
    unfold withFillers
    fun_prop
  exact h₁.ite h₂ (PolyRaw.const _)

/-- **SAT reduces to TWO PARALLEL MACHINES, UNIT CHAINS, NUMBER OF LATE JOBS
`P2|chains;p_i=1|ΣU_i`.** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Brucker and Knust, *Complexity results for scheduling
problems*; Lenstra and Rinnooy Kan (1980), Theorem 1, for `1|chains, p_j = 1|ΣU_j`. -/
public theorem satDec_polyManyOneRed_twoProcessorUnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitChainsLateJobsDec := by
  have hc := polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)
  have hd := polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)
  refine TardyTasksUnitChains.satDec_polyManyOneRed_tardyTasksUnitChains.trans
    ⟨_, (polyToTwoMachines.decodeElim hc hd malformed).comp polyEncode, fun x => ?_⟩
  simp only [TardyTasksUnitChains.tardyTasksUnitChainsDec, Function.comp_apply,
    twoProcessorUnitChainsLateJobsDec, bitDecode_bitEncode]
  cases bitDecode (α := TardyTasksUnitChainsInstance) x with
  | none => simp [not_wellFormed_malformed]
  | some i => exact decide_eq_decide.2 toTwoMachines_iff.symm

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsLateJobs
