/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeDefs
import CSLibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTimeParallelProcessorTotalFlowTimeMemNP
import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# PARALLEL PROCESSOR TOTAL FLOW TIME is NP-complete

* `satDec_polyManyOneRed_parallelProcessorTotalFlowTime`:
  a polynomial-time many-one reduction from SAT;
* `parallelProcessorTotalFlowTime_npComplete`: with the membership in NP, proved in
  `ParallelProcessorTotalFlowTimeParallelProcessorTotalFlowTimeMemNP`, and the Cook–Levin theorem,
  the problem is NP-complete.

The reduction composes the polynomial-time many-one reduction from SAT to SEQUENCING TO MINIMIZE
TOTAL COMPLETION TIME WITH RELEASE TIMES, a problem with one processor, with the following map. Let
`R` be the sum of the release times and `K` the bound of an instance. If `R < K`, the map takes one
processor, adds `1` to every release time, since the target wants positive release times, and takes
the bound `K - R`. If `K ≤ R`, or if the input is undecodable, it gives the instance with no task,
one processor and bound `0`, which is malformed and so a no-instance.

Let `R < K`. A schedule of the first instance with start times `σ` that respects the release times
corresponds to the schedule of the second one with start times `σ + 1`, and the total flow time of
the second is the total completion time of the first minus `R`. If the first instance is well-formed
and has a schedule that respects the release times and has total completion time at most `K`, then
`R < K`, because the lengths and `K` are positive.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open TotalCompletionTimeWithReleaseTimes (TotalCompletionTimeWithReleaseTimesInstance Task
  taskLength releaseTime totalCompletionTimeWithReleaseTimesDec
  satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes)

private def rejected : ParallelProcessorTotalFlowTimeInstance := ([], 1, 0)

-- The sum of the release times.
private def releaseSum (i : TotalCompletionTimeWithReleaseTimesInstance) : ℕ :=
  (i.1.map fun x => x.2).sum

private def shifted (i : TotalCompletionTimeWithReleaseTimesInstance) :
    ParallelProcessorTotalFlowTimeInstance :=
  (i.1.map fun x => (x.1, x.2 + 1), 1, i.2 - releaseSum i)

private def convert (i : TotalCompletionTimeWithReleaseTimesInstance) :
    ParallelProcessorTotalFlowTimeInstance :=
  if decide (releaseSum i < i.2) then shifted i else rejected

private theorem polyConvert : PolyRaw convert := by
  have hK : PolyRaw (fun i : TotalCompletionTimeWithReleaseTimesInstance => i.2) := PolyRaw.snd
  have hR : PolyRaw releaseSum :=
    (PolyRaw.listMap (α := TotalCompletionTimeWithReleaseTimesInstance) (δ := ℕ × ℕ)
      (f := fun _ x => x.2) PolyRaw.fst (PolyRaw.snd.comp PolyRaw.snd)).comp
      PolyRaw.listSumNat
  have hl : PolyRaw (fun i : TotalCompletionTimeWithReleaseTimesInstance =>
      i.1.map fun x => (x.1, x.2 + 1)) :=
    PolyRaw.listMap (α := TotalCompletionTimeWithReleaseTimesInstance) (δ := ℕ × ℕ)
      (f := fun _ x => (x.1, x.2 + 1)) PolyRaw.fst
      ((PolyRaw.snd.comp PolyRaw.fst).pair ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.succ))
  exact PolyRaw.ite ((hR.pair hK).comp PolyRaw.natLt)
    (hl.pair ((PolyRaw.const 1).pair (PolyRaw.natSub hK hR))) (PolyRaw.const rejected)

private theorem not_wellFormed_rejected : ¬ WellFormed rejected := by
  simp [WellFormed, rejected]

private theorem sum_releaseTime (i : TotalCompletionTimeWithReleaseTimesInstance) :
    ∑ t, releaseTime i t = releaseSum i :=
  Fin.sum_univ_fun_getElem i.1 fun x => x.2

-- The bound of a well-formed yes-instance exceeds the sum of the release times.
private theorem releaseSum_lt {i : TotalCompletionTimeWithReleaseTimesInstance}
    (hw : TotalCompletionTimeWithReleaseTimes.WellFormed i)
    (hf : TotalCompletionTimeWithReleaseTimes.TotalCompletionTimeWithReleaseTimesFeasible i) :
    releaseSum i < i.2 := by
  obtain ⟨σ, -, hr, hK⟩ := hf
  rw [← sum_releaseTime]
  rcases isEmpty_or_nonempty (Task i) with h | h
  · simpa using hw.2
  · refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => ?_) hK
    have hl : 0 < taskLength i t := hw.1 _ (List.get_mem i.1 t)
    have := hr t
    omega

-- The tasks of the two instances are matched by their positions in the lists.
private def taskEquiv (i : TotalCompletionTimeWithReleaseTimesInstance) :
    Task (tasks (shifted i)) ≃ Task i :=
  finCongr (List.length_map _)

private theorem taskLength_shifted (i : TotalCompletionTimeWithReleaseTimesInstance)
    (t : Task (tasks (shifted i))) :
    taskLength (tasks (shifted i)) t = taskLength i (taskEquiv i t) := by
  have h := congrArg Prod.fst (List.getElem_map (h := t.isLt) fun x : ℕ × ℕ => (x.1, x.2 + 1))
  exact h

private theorem releaseTime_shifted (i : TotalCompletionTimeWithReleaseTimesInstance)
    (t : Task (tasks (shifted i))) :
    releaseTime (tasks (shifted i)) t = releaseTime i (taskEquiv i t) + 1 := by
  have h := congrArg Prod.snd (List.getElem_map (h := t.isLt) fun x : ℕ × ℕ => (x.1, x.2 + 1))
  exact h

-- If every task starts no earlier than its release time, then with start times `σ + 1` the total
-- flow time plus the sum of the release times of the first instance is the total completion time.
private theorem sum_flow (i : TotalCompletionTimeWithReleaseTimesInstance) {σ : Task i → ℕ}
    (hr : ∀ t, releaseTime i t ≤ σ t) :
    ∑ t, (σ (taskEquiv i t) + 1 + taskLength (tasks (shifted i)) t -
      releaseTime (tasks (shifted i)) t) + releaseSum i = ∑ t, (σ t + taskLength i t) := by
  rw [← sum_releaseTime, ← (taskEquiv i).sum_comp (releaseTime i),
    ← (taskEquiv i).sum_comp fun t => σ t + taskLength i t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [taskLength_shifted, releaseTime_shifted]
  have := hr (taskEquiv i t)
  omega

private theorem feasible_shifted_iff {i : TotalCompletionTimeWithReleaseTimesInstance}
    (hl : ∀ x ∈ i.1, 0 < x.1) (hR : releaseSum i < i.2) :
    ParallelProcessorTotalFlowTimeFeasible (shifted i) ↔
      TotalCompletionTimeWithReleaseTimes.TotalCompletionTimeWithReleaseTimesFeasible i := by
  constructor
  · rintro ⟨τ, p, hdisj, hr, hK⟩
    have hpos (t) : 1 ≤ τ t := by
      have := hr t
      rw [releaseTime_shifted] at this
      omega
    let σ : Task i → ℕ := fun t => τ ((taskEquiv i).symm t) - 1
    have hσ (t) : τ t = σ (taskEquiv i t) + 1 := by
      have := hpos t
      simp only [σ, Equiv.symm_apply_apply]
      omega
    have hr' (t) : releaseTime i t ≤ σ t := by
      have := hr ((taskEquiv i).symm t)
      rw [releaseTime_shifted, hσ, Equiv.apply_symm_apply] at this
      omega
    have hd (t t' : Task i) (h : t ≠ t') :
        σ t + taskLength i t ≤ σ t' ∨ σ t' + taskLength i t' ≤ σ t := by
      have := hdisj ((taskEquiv i).symm t) ((taskEquiv i).symm t')
        (fun h' => h ((taskEquiv i).symm.injective h')) (Subsingleton.elim (α := Fin 1) _ _)
      rw [taskLength_shifted, taskLength_shifted, hσ, hσ, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at this
      omega
    refine ⟨σ, ⟨fun t t' h => ?_, fun t t' h => ?_⟩, hr', ?_⟩
    · by_contra hne
      have h₁ : 0 < taskLength i t := hl _ (List.get_mem i.1 t)
      have h₂ : 0 < taskLength i t' := hl _ (List.get_mem i.1 t')
      rcases hd t t' hne with h₃ | h₃ <;> omega
    · rcases hd t t' (by rintro rfl; exact lt_irrefl _ h) with h₃ | h₃ <;> omega
    · rw [← sum_flow i hr']
      have h : ∑ t, (σ (taskEquiv i t) + 1 + taskLength (tasks (shifted i)) t -
          releaseTime (tasks (shifted i)) t) ≤ i.2 - releaseSum i := by
        simp only [hσ] at hK
        exact hK
      omega
  · rintro ⟨σ, ⟨hinj, hs⟩, hr, hK⟩
    refine ⟨fun t => σ (taskEquiv i t) + 1, fun _ => (0 : Fin 1), fun t t' h _ => ?_,
      fun t => ?_, ?_⟩
    · rw [taskLength_shifted, taskLength_shifted]
      dsimp only
      have hne : σ (taskEquiv i t) ≠ σ (taskEquiv i t') :=
        fun h' => h ((taskEquiv i).injective (hinj h'))
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · have := hs _ _ h'
        omega
      · have := hs _ _ h'
        omega
    · rw [releaseTime_shifted]
      exact Nat.add_le_add_right (hr _) 1
    · have := sum_flow i hr
      have hle : ∑ t, (σ (taskEquiv i t) + 1 + taskLength (tasks (shifted i)) t -
          releaseTime (tasks (shifted i)) t) ≤ i.2 - releaseSum i := by omega
      exact hle

private theorem convert_correct (i : TotalCompletionTimeWithReleaseTimesInstance) :
    TotalCompletionTimeWithReleaseTimes.WellFormed i ∧
        TotalCompletionTimeWithReleaseTimes.TotalCompletionTimeWithReleaseTimesFeasible i ↔
      WellFormed (convert i) ∧ ParallelProcessorTotalFlowTimeFeasible (convert i) := by
  by_cases hR : releaseSum i < i.2
  · rw [convert, ite_eq_left (by simpa using hR)]
    have hw : WellFormed (shifted i) ↔ TotalCompletionTimeWithReleaseTimes.WellFormed i := by
      simp only [WellFormed, TotalCompletionTimeWithReleaseTimes.WellFormed, shifted,
        List.forall_mem_map, Nat.succ_pos, and_true, true_and]
      exact and_congr_right fun _ => ⟨fun _ => by omega, fun _ => by omega⟩
    rw [hw]
    exact and_congr_right fun h => (feasible_shifted_iff h.1 hR).symm
  · rw [convert, ite_eq_right (by simpa using hR)]
    exact ⟨fun h => absurd (releaseSum_lt h.1 h.2) hR, fun h => absurd h.1 not_wellFormed_rejected⟩

private theorem releaseTimesReduction :
    Cslib.Complexity.PolyManyOneRed totalCompletionTimeWithReleaseTimesDec
      parallelProcessorTotalFlowTimeDec := by
  have hc := polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
    polyCanonical_nat)) polyCanonical_nat
  have hd := polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)) polyDecodable_nat
  refine ⟨_, (PolyRaw.decodeElim hc hd polyConvert rejected).comp
    KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have target_iff (j : ParallelProcessorTotalFlowTimeInstance) :
      parallelProcessorTotalFlowTimeDec (bitEncode j) = true ↔
        WellFormed j ∧ ParallelProcessorTotalFlowTimeFeasible j := by
    simp [parallelProcessorTotalFlowTimeDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, target_iff]
  unfold totalCompletionTimeWithReleaseTimesDec
  cases bitDecode (α := TotalCompletionTimeWithReleaseTimesInstance) x with
  | none => simp [not_wellFormed_rejected]
  | some i => simpa only [Option.elim_some, decide_eq_true_eq] using convert_correct i

/-- **SAT reduces to PARALLEL PROCESSOR TOTAL FLOW TIME.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM PARALLEL PROCESSOR TOTAL FLOW
TIME; Lenstra, Rinnooy Kan and Brucker (1977) for `m = 1`. -/
public theorem satDec_polyManyOneRed_parallelProcessorTotalFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec parallelProcessorTotalFlowTimeDec :=
  satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes.trans releaseTimesReduction

/-- **PARALLEL PROCESSOR TOTAL FLOW TIME is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM PARALLEL PROCESSOR TOTAL FLOW
TIME (not read; unverified); Lenstra, Rinnooy Kan and Brucker (1977) for total completion time on
one machine with release dates (not read; unverified). -/
public theorem parallelProcessorTotalFlowTime_npComplete :
    Cslib.Complexity.NPComplete parallelProcessorTotalFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk parallelProcessorTotalFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_parallelProcessorTotalFlowTime)

end MetaMathlibExt.Complexity.NPComplete.ParallelProcessorTotalFlowTime
