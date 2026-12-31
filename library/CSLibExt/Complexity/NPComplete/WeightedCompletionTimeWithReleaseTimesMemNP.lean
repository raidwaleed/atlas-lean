/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP

The certificate gives one slot per task, in the order of the task list: the running weighted
total after the task, the weighted completion time `w(t) (σ(t) + l(t))` of the task, its start
time `σ(t)` and its finish time `σ(t) + l(t)`. The verifier checks each slot against its task,
each running total against the previous one, and every pair of slots for overlap. The pairwise
check uses the running total as the slot identifier. All numbers stay in binary, and the verifier
never iterates over time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Checks on decoded slots -/

private abbrev Inst := WeightedCompletionTimeWithReleaseTimesInstance

/-- Running total after the task, weighted completion time, start time and finish time. -/
private abbrev Slot := ℕ × (ℕ × ℕ × ℕ)

private def acc (x : Slot) : ℕ := x.1
private def cost (x : Slot) : ℕ := x.2.1
private def start (x : Slot) : ℕ := x.2.2.1
private def stop (x : Slot) : ℕ := x.2.2.2

-- It comes before the first slot and after the last; its finish time `0` marks it.
private def origin : Slot := ⟨0, 0, 0, 0⟩

private def fitsTask (K : ℕ) (job : ℕ × ℕ × ℕ) (x : Slot) : Bool :=
  decide (0 < job.1) && decide (0 < job.2.2) && !decide (start x < job.2.1) &&
    decide (start x + job.1 = stop x) && decide (job.2.2 * stop x = cost x) && !decide (K < acc x)

private def linked (prev x : Slot) : Bool :=
  decide (stop x = 0) || decide (acc prev + cost x = acc x)

-- Either `x` starts first, or `y` finishes by the time `x` starts.
private def before (x y : Slot) : Bool := decide (start x < start y) || !decide (start x < stop y)

private def apart (x y : Slot) : Bool :=
  (!decide (start x = start y) && before x y) || decide (acc x = acc y)

private def verdict (i : Inst) (xs : List Slot) : Bool :=
  decide (0 < i.2 ∧ xs.length = i.1.length) && (List.zipWith (fitsTask i.2) i.1 xs).and &&
    (List.zipWith linked (origin :: xs) (xs ++ [origin])).and && xs.all fun x => xs.all (apart x)

private theorem verdict_ofFn (i : Inst) (s : Task i → Slot) :
    verdict i (List.ofFn s) = true ↔
      0 < i.2 ∧ (∀ t, 0 < taskLength i t ∧ 0 < weight i t ∧ releaseTime i t ≤ start (s t) ∧
        start (s t) + taskLength i t = stop (s t) ∧ weight i t * stop (s t) = cost (s t) ∧
          acc (s t) ≤ i.2) ∧
        (∀ t, linked ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) t.castSucc) (s t) = true) ∧
          ∀ t u, apart (s t) (s u) = true := by
  have hzip {α β : Type} {m : ℕ} (f : α → β → Bool) (a : Fin m → α) (b : Fin m → β) :
      (List.zipWith f (List.ofFn a) (List.ofFn b)).and = true ↔ ∀ t, f (a t) (b t) = true := by
    simp [List.and, List.all_eq_true, List.mem_iff_getElem, Fin.forall_iff]
  have hfit := hzip (fitsTask i.2) i.1.get s
  rw [List.ofFn_get] at hfit
  have hcons :
      origin :: List.ofFn s = List.ofFn (Fin.cons origin s : Fin (i.1.length + 1) → Slot) :=
    (List.ofFn_cons origin s).symm
  have hsnoc : List.ofFn s ++ [origin] =
      List.ofFn (Fin.snoc s origin : Fin (i.1.length + 1) → Slot) := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  have hchain := hzip linked (Fin.cons origin s) (Fin.snoc s origin)
  rw [← hcons, ← hsnoc, Fin.forall_fin_succ'] at hchain
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hchain
  have hend (x : Slot) : linked x origin = true := by simp [linked, origin, stop]
  simp only [verdict, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, hfit, hchain, hend,
    and_true, List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    fitsTask, taskLength, releaseTime, weight, Bool.not_eq_true', decide_eq_false_iff_not,
    Nat.not_lt, and_assoc]

private theorem verdict_sound {i : Inst} (s : Task i → Slot) (h : verdict i (List.ofFn s) = true) :
    WellFormed i ∧ WeightedCompletionTimeWithReleaseTimesFeasible i := by
  obtain ⟨hK, hfit, hlink, hpair⟩ := (verdict_ofFn i s).mp h
  set prev : Fin (i.1.length + 1) → Slot := Fin.cons origin s with hprev
  have step (t : Task i) : acc (s t) = acc (prev t.castSucc) + cost (s t) := by
    obtain ⟨hl, -, -, hst, -, -⟩ := hfit t
    have hne : stop (s t) ≠ 0 := by omega
    simpa [linked, hne, eq_comm] using hlink t
  have hcost (t : Task i) : 0 < cost (s t) := by
    obtain ⟨hl, hw, -, hst, hc, -⟩ := hfit t
    rw [← hc]
    exact Nat.mul_pos hw (by omega)
  have mono : StrictMono fun j => acc (prev j) := Fin.strictMono_iff_lt_succ.mpr fun t => by
    simp only [hprev, Fin.cons_succ]
    rw [step t]
    exact Nat.lt_add_of_pos_right (hcost t)
  have hinj (t u : Task i) (hne : t ≠ u) : acc (s t) ≠ acc (s u) := by
    have := mono.injective.ne (show t.succ ≠ u.succ from fun he => hne (Fin.succ_inj.mp he))
    simpa [hprev] using this
  have hsep (t u : Task i) (hne : t ≠ u) :
      start (s t) ≠ start (s u) ∧ (start (s t) < start (s u) ∨ stop (s u) ≤ start (s t)) := by
    simpa [apart, before, hinj t u hne] using hpair t u
  refine ⟨⟨fun x hx => ?_, hK⟩, fun t => start (s t), ⟨fun t u he => ?_, fun t u hlt => ?_⟩,
    fun t => (hfit t).2.2.1, ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨(hfit t).1, (hfit t).2.1⟩
  · by_contra hne
    exact (hsep t u hne).1 he
  · have hne : u ≠ t := fun he => (lt_irrefl _ (he ▸ hlt))
    have := (hsep t u hne.symm).2
    have hst := (hfit u).2.2.2.1
    dsimp only at hlt ⊢
    omega
  · have running (j : Fin (i.1.length + 1)) :
        acc (prev j) = Fin.partialSum (fun t => cost (s t)) j := by
      induction j using Fin.induction with
      | zero => simp [hprev, origin, acc]
      | succ t ih => rw [hprev, Fin.cons_succ, step, ih, Fin.partialSum_succ]
    have bound (j : Fin (i.1.length + 1)) : acc (prev j) ≤ i.2 := by
      cases j using Fin.cases with
      | zero => simp [hprev, origin, acc]
      | succ t => simpa [hprev] using (hfit t).2.2.2.2.2
    have hb := bound (Fin.last _)
    rw [running, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp),
      List.sum_ofFn] at hb
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_)) hb
    obtain ⟨-, -, -, hst, hc, -⟩ := hfit t
    rw [← hc, ← hst]

private theorem verdict_complete {i : Inst} (hw : WellFormed i)
    (hf : WeightedCompletionTimeWithReleaseTimesFeasible i) :
    ∃ s : Task i → Slot, verdict i (List.ofFn s) = true := by
  obtain ⟨σ, ⟨hinj, hgap⟩, hrel, hsum⟩ := hf
  let c : Task i → ℕ := fun t => weight i t * (σ t + taskLength i t)
  let s : Task i → Slot := fun t => (Fin.partialSum c t.succ, c t, σ t, σ t + taskLength i t)
  have hprev (j : Fin (i.1.length + 1)) :
      acc ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) j) = Fin.partialSum c j := by
    cases j using Fin.cases with
    | zero => simp [origin, acc]
    | succ t => simp [s, acc]
  refine ⟨s, (verdict_ofFn i s).mpr ⟨hw.2, fun t => ?_, fun t => ?_, fun t u => ?_⟩⟩
  · obtain ⟨hl, hwt⟩ := hw.1 _ (List.get_mem i.1 t)
    refine ⟨hl, hwt, hrel t, rfl, rfl, ?_⟩
    calc Fin.partialSum c t.succ ≤ (List.ofFn c).sum := by
          rw [Fin.partialSum, ← List.sum_take_add_sum_drop (List.ofFn c) t.succ]
          exact Nat.le_add_right _ _
      _ = ∑ t, c t := List.sum_ofFn
      _ ≤ i.2 := hsum
  · have he : acc (s t) = acc ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) t.castSucc) +
        cost (s t) := by
      rw [hprev]
      exact Fin.partialSum_succ c t
    simp [linked, he]
  · by_cases htu : t = u
    · simp [apart, htu]
    have hne : σ t ≠ σ u := fun he => htu (hinj he)
    have hord : σ t < σ u ∨ σ u + taskLength i u ≤ σ t := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl hlt
      · exact Or.inr (hgap t u hlt)
    simp only [apart, before, s, acc, start, stop, hne, decide_false, Bool.not_false,
      Bool.true_and]
    rcases hord with h | h
    · simp [h]
    · simp [Nat.not_lt.mpr h]

/-! ### Polynomial time and size of the certificate -/

attribute [local fun_prop] PolyRaw.zip in
private theorem polyVerdict : PolyRaw fun z : Inst × List Slot => verdict z.1 z.2 := by
  unfold verdict fitsTask linked apart before acc cost start stop
  simp only [← List.map_uncurry_zip_eq_zipWith, List.and, List.all_map, Function.comp_def,
    Function.uncurry_def, id_eq]
  fun_prop

open PolyRaw in
private theorem certificate_short {i : Inst} (s : Task i → Slot)
    (h : verdict i (List.ofFn s) = true) :
    (bitEncode (List.ofFn s)).length ≤
      (bitEncode i).length * (14 * (bitEncode i).length + 7) := by
  have hn : i.1.length ≤ (bitEncode i).length :=
    (length_le_encode_list i.1).trans (length_encode_fst_le i)
  have hk := length_encode_snd_le i
  refine (length_encode_list_le _ (7 * (bitEncode i).length + 3) fun y hy => ?_).trans
    (Nat.mul_le_mul (by simpa using hn) (by omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hy
  obtain ⟨-, hfit, hlink, -⟩ := (verdict_ofFn i s).mp h
  obtain ⟨hl, hw, -, hst, hc, ha⟩ := hfit t
  have hne : stop (s t) ≠ 0 := by omega
  have hl' : acc ((Fin.cons origin s : Fin (i.1.length + 1) → Slot) t.castSucc) + cost (s t) =
      acc (s t) := by simpa [linked, hne] using hlink t
  have hstop : stop (s t) ≤ cost (s t) := by
    rw [← hc]
    exact Nat.le_mul_of_pos_left _ hw
  have ha' := length_encode_nat_mono ha
  have hc' := length_encode_nat_mono (show cost (s t) ≤ i.2 by omega)
  have hs' := length_encode_nat_mono (show start (s t) ≤ i.2 by omega)
  have hf' := length_encode_nat_mono (show stop (s t) ≤ i.2 by omega)
  simp only [acc, cost, start, stop] at ha' hc' hs' hf'
  simp only [length_encode_prod]
  omega

/-- **SEQUENCING WITH RELEASE TIMES TO MINIMIZE WEIGHTED COMPLETION TIME belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedCompletionTimeWithReleaseTimes_mem_NP :
    weightedCompletionTimeWithReleaseTimesDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc₃ := polyCanonical_prod hc (polyCanonical_prod hc hc)
  have hd₃ := polyDecodable_prod hd (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw
    (P := fun i : Inst => WellFormed i ∧ WeightedCompletionTimeWithReleaseTimesFeasible i)
    (polyCanonical_prod (polyCanonical_list hc₃) hc)
    (polyDecodable_prod (polyDecodable_list hd₃) hd)
    (polyCanonical_list (polyCanonical_prod hc hc₃))
    (polyDecodable_list (polyDecodable_prod hd hd₃)) (fun x => ?_) polyVerdict (fun i xs h => ?_)
    (Polynomial.X * (Polynomial.C 14 * Polynomial.X + Polynomial.C 7)) ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [weightedCompletionTimeWithReleaseTimesDec, hx]
  · have hlen : xs.length = i.1.length := by
      simp only [verdict, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1.2
    obtain ⟨s, rfl⟩ : ∃ s : Task i → Slot, xs = List.ofFn s :=
      ⟨fun t => xs.get (Fin.cast hlen.symm t),
        List.ext_getElem (by simpa using hlen) fun _ _ _ => by simp⟩
    exact verdict_sound s h
  · rintro i ⟨hw, hf⟩
    obtain ⟨s, hs⟩ := verdict_complete hw hf
    exact ⟨List.ofFn s, hs, by simpa using certificate_short s hs⟩

end MetaMathlibExt.Complexity.NPComplete.WeightedCompletionTimeWithReleaseTimes
