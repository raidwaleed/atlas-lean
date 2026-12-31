/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Enum
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Floor

/-!
# Weighted late jobs on identical parallel machines belong to NP

For a fixed number of identical machines (including zero), the verifier checks a decoded
instance and one entry per job in input order. It checks the list lengths, positivity of
processing times, due dates, weights and budget, and that all speeds are `(1, 1)`.

Strictly increasing tags distinguish jobs in pairwise checks. Each entry gives a machine,
start and finish times, and the budget spent before and after the job. Uncharged jobs must
run for their processing times and finish by their due dates. Charged jobs can instead run
one at a time starting no earlier than the last due date. For a feasible well-formed instance,
rounding down the starts of on-time jobs preserves non-overlap because durations are integers
and speeds are one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open UniformMachinesWeightedLateJobs (UniformMachinesWeightedLateJobsInstance
  UniformMachinesWeightedLateJobsFeasible dueDate weight)
open UniformMachinesReleaseMakespan (completion)

open MultiprocessorSchedulingSpeedFactors (toMultiprocessorScheduling)

private abbrev Job (i : UniformMachinesWeightedLateJobsInstance) :=
  MultiprocessorScheduling.Task (toMultiprocessorScheduling i.1.1)

private abbrev processing (i : UniformMachinesWeightedLateJobsInstance) :=
  MultiprocessorScheduling.taskLength (toMultiprocessorScheduling i.1.1)

-- ((tag, machine), (start, finish), spent before, spent after)
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ

private def Compatible (e f : Entry) : Prop :=
  (e.1.1 < f.1.1 → e.2.2.2 ≤ f.2.2.1) ∧
    (e.1.1 ≠ f.1.1 → e.1.2 = f.1.2 → e.2.1.2 ≤ f.2.1.1 ∨ f.2.1.2 ≤ e.2.1.1)

private structure Valid (i : UniformMachinesWeightedLateJobsInstance) (e : Job i → Entry) :
    Prop where
  tags : StrictMono fun t => (e t).1.1
  machine : ∀ t, (e t).1.2 < i.1.1.2.1.length
  budget : ∀ t, (e t).2.2.2 ≤ i.1.1.2.2
  duration : ∀ t, (e t).2.2.1 = (e t).2.2.2 →
    (e t).2.1.1 + processing i t = (e t).2.1.2
  deadline : ∀ t, (e t).2.1.2 ≤ dueDate i t
  charge : ∀ t, (e t).2.2.1 = (e t).2.2.2 ∨ (e t).2.2.1 + weight i t = (e t).2.2.2
  pairs : ∀ t u, Compatible (e t) (e u)

private theorem unit_time {m : ℕ} {i : UniformMachinesWeightedLateJobsInstance}
    (hw : WellFormed m i) (μ : Job i → Fin i.1.1.2.1.length) (S : Job i → ℚ) (t : Job i) :
    completion i.1.1 μ S t = S t + processing i t := by
  have h := hw.2 _ (List.get_mem i.1.1.2.1 (μ t))
  rw [completion, MultiprocessorSchedulingSpeedFactors.speed, h]
  simp [MultiprocessorScheduling.taskLength,
    MultiprocessorSchedulingSpeedFactors.toMultiprocessorScheduling]

-- The intervals charged to a set of jobs are ordered and fit in its budget.
private theorem paid_le {i : UniformMachinesWeightedLateJobsInstance} {e : Job i → Entry}
    (v : Valid i e) (s : Finset (Job i)) (paid : ∀ t ∈ s, (e t).2.2.1 ≠ (e t).2.2.2)
    (k : ℕ) (bound : ∀ t ∈ s, (e t).2.2.2 ≤ k) : ∑ t ∈ s, weight i t ≤ k := by
  induction s using Finset.induction_on_max generalizing k with
  | empty => simp
  | insert t s ht ih =>
    have hnot : t ∉ s := fun h => lt_irrefl _ (ht t h)
    have hs := ih (fun u hu => paid u (Finset.mem_insert_of_mem hu)) (e t).2.2.1
      fun u hu => (v.pairs u t).1 (v.tags (ht u hu))
    have hpay := (v.charge t).resolve_left (paid t (Finset.mem_insert_self _ _))
    rw [Finset.sum_insert hnot, add_comm]
    exact (Nat.add_le_add_right hs _).trans (hpay.le.trans (bound t (Finset.mem_insert_self _ _)))

private theorem sound {m : ℕ} {i : UniformMachinesWeightedLateJobsInstance}
    (hw : WellFormed m i) {e : Job i → Entry} (v : Valid i e) :
    UniformMachinesWeightedLateJobsFeasible i := by
  let μ : Job i → Fin i.1.1.2.1.length := fun t => ⟨(e t).1.2, v.machine t⟩
  let free (t : Job i) := (e t).2.2.1 = (e t).2.2.2
  let D := i.1.2.sum
  let P := i.1.1.1.sum
  let S (t : Job i) := if (e t).2.2.1 = (e t).2.2.2 then (e t).2.1.1 else D + t.val * P
  have onTime (t : Job i) (ht : free t) : S t + processing i t ≤ dueDate i t := by
    rw [show S t = (e t).2.1.1 from ite_eq_left ht, v.duration t ht]
    exact v.deadline t
  have before (t u : Job i) (ht : free t) (hu : ¬free u) : S t + processing i t ≤ S u := by
    have hd : dueDate i t ≤ D := by
      unfold dueDate
      rw [List.getD_eq_getElem _ _ (show t.val < i.1.2.length by rw [hw.1.1.2.2.2]; exact t.isLt)]
      exact List.le_sum_of_mem (List.getElem_mem _)
    rw [show S u = D + u.val * P from ite_eq_right hu]
    exact ((onTime t ht).trans hd).trans (Nat.le_add_right _ _)
  have later (t u : Job i) (ht : ¬free t) (hu : ¬free u) (hlt : t < u) :
      S t + processing i t ≤ S u := by
    have hp : processing i t ≤ P := List.le_sum_of_mem (List.get_mem _ _)
    rw [show S t = D + t.val * P from ite_eq_right ht,
      show S u = D + u.val * P from ite_eq_right hu, add_assoc]
    apply Nat.add_le_add_left
    exact (Nat.add_le_add_left hp _).trans (by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt)
  let R (t : Job i) := (S t : ℚ)
  refine ⟨μ, R, ?_, fun t => Nat.cast_nonneg _, ?_⟩
  · intro t u hne heq
    rw [unit_time hw, unit_time hw]
    have sep : S t + processing i t ≤ S u ∨ S u + processing i u ≤ S t := by
      by_cases ht : free t <;> by_cases hu : free u
      · have h := (v.pairs t u).2 (v.tags.injective.ne hne) (congrArg Fin.val heq)
        rw [show S t = (e t).2.1.1 from ite_eq_left ht, show S u = (e u).2.1.1 from ite_eq_left hu,
          v.duration t ht, v.duration u hu]
        exact h
      · exact .inl (before t u ht hu)
      · exact .inr (before u t hu ht)
      · exact (lt_or_gt_of_ne hne).imp (later t u ht hu) (later u t hu ht)
    unfold R
    exact_mod_cast sep
  · refine paid_le v _ ?_ _ (fun t _ => v.budget t)
    intro t ht hfree
    have hlt := (Finset.mem_filter.mp ht).2
    rw [unit_time hw] at hlt
    exact hlt.not_ge (by unfold R; exact_mod_cast onTime t hfree)

-- The witness constructed here has both time endpoints at most the job's due date.
private theorem complete {m : ℕ} {i : UniformMachinesWeightedLateJobsInstance}
    (hw : WellFormed m i) (hf : UniformMachinesWeightedLateJobsFeasible i) :
    ∃ e : Job i → Entry, Valid i e ∧ ∀ t, (e t).1.1 = t.val ∧ (e t).2.1.1 ≤ dueDate i t ∧
      (e t).2.2.1 ≤ i.1.1.2.2 := by
  obtain ⟨μ, S, hsep, hpos, hk⟩ := hf
  let late (t : Job i) := (dueDate i t : ℚ) < completion i.1.1 μ S t
  let cost (t : Job i) := if (dueDate i t : ℚ) < completion i.1.1 μ S t then weight i t else 0
  let pre (t : Job i) := ∑ u ∈ Finset.Iio t, cost u
  let post (t : Job i) := ∑ u ∈ Finset.Iic t, cost u
  have step (t : Job i) : post t = pre t + cost t := by
    unfold pre post
    rw [← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
  have limit (t : Job i) : post t ≤ i.1.1.2.2 := by
    rw [Finset.sum_filter] at hk
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hk
  let start (t : Job i) := if (dueDate i t : ℚ) < completion i.1.1 μ S t then 0 else ⌊S t⌋₊
  let stop (t : Job i) := if (dueDate i t : ℚ) < completion i.1.1 μ S t then 0
    else ⌊S t⌋₊ + processing i t
  have rounded (t : Job i) : ((⌊S t⌋₊ + processing i t : ℕ) : ℚ) ≤ completion i.1.1 μ S t := by
    rw [unit_time hw, Nat.cast_add]
    exact add_le_add_left (Nat.floor_le (hpos t)) _
  have deadline (t : Job i) : stop t ≤ dueDate i t := by
    by_cases ht : late t
    · rw [show stop t = 0 from ite_eq_left ht]; exact Nat.zero_le _
    rw [show stop t = ⌊S t⌋₊ + processing i t from ite_eq_right ht]
    exact_mod_cast (rounded t).trans (le_of_not_gt ht)
  let e (t : Job i) : Entry := ((t.val, (μ t).val), (start t, stop t), pre t, post t)
  refine ⟨e, ⟨fun _ _ h => h, fun t => (μ t).isLt, limit, ?_, deadline, ?_, ?_⟩, ?_⟩
  · intro t h
    change pre t = post t at h
    have ht : ¬late t := by
      intro hl
      have hwpos : 0 < weight i t := by
        unfold weight
        rw [List.getD_eq_getElem _ _ (show t.val < i.2.length by rw [hw.1.2.1]; exact t.isLt)]
        exact hw.1.2.2.2.1 _ (List.getElem_mem _)
      rw [step, show cost t = weight i t from ite_eq_left hl] at h
      omega
    change start t + processing i t = stop t
    rw [show start t = ⌊S t⌋₊ from ite_eq_right ht, show stop t = _ from ite_eq_right ht]
  · intro t
    change pre t = post t ∨ pre t + weight i t = post t
    rw [step]
    unfold cost
    split <;> simp
  · intro t u
    constructor
    · intro htu
      exact Finset.sum_le_sum_of_subset fun a ha => Finset.mem_Iio.mpr
        (lt_of_le_of_lt (Finset.mem_Iic.mp ha) (show t < u from htu))
    · intro hne hmch
      change stop t ≤ start u ∨ stop u ≤ start t
      by_cases ht : late t
      · exact .inl ((show stop t = 0 from ite_eq_left ht).le.trans (Nat.zero_le _))
      by_cases hu : late u
      · exact .inr ((show stop u = 0 from ite_eq_left hu).le.trans (Nat.zero_le _))
      rw [show start t = ⌊S t⌋₊ from ite_eq_right ht, show start u = ⌊S u⌋₊ from ite_eq_right hu,
        show stop t = _ from ite_eq_right ht, show stop u = _ from ite_eq_right hu]
      exact (hsep t u (fun h => hne (congrArg Fin.val h)) (Fin.ext hmch)).imp
        (fun h => Nat.le_floor ((rounded t).trans h)) (fun h => Nat.le_floor ((rounded u).trans h))
  · intro t
    refine ⟨rfl, le_trans (show start t ≤ stop t by unfold start stop; split <;> simp) (deadline t),
      le_trans (show pre t ≤ post t by rw [step]; exact Nat.le_add_right _ _) (limit t)⟩

/-! ### Checking decoded schedules -/

private def jobOK (i : UniformMachinesWeightedLateJobsInstance) (e : Entry) (j : ℕ) : Bool :=
  let free := decide (e.2.2.1 = e.2.2.2)
  decide (e.1.2 < i.1.1.2.1.length) && decide (e.2.2.2 ≤ i.1.1.2.2) &&
    (!free || decide (e.2.1.1 + i.1.1.1.getD j 0 = e.2.1.2)) &&
    decide (e.2.1.2 ≤ i.1.2.getD j 0) &&
    (free || decide (e.2.2.1 + i.2.getD j 0 = e.2.2.2))

private def pairOK (e f : Entry) : Bool :=
  (!decide (e.1.1 < f.1.1) || !decide (f.2.2.1 < e.2.2.2)) &&
    (decide (e.1.1 = f.1.1) || !decide (e.1.2 = f.1.2) || !decide (f.2.1.1 < e.2.1.2) ||
      !decide (e.2.1.1 < f.2.1.2))

private theorem pairOK_iff (e f : Entry) : pairOK e f = true ↔ Compatible e f := by
  simp [pairOK, Compatible]
  omega

private def check (m : ℕ) (i : UniformMachinesWeightedLateJobsInstance) (c : List Entry) : Bool :=
  decide (c.length = i.1.1.1.length) &&
    i.1.1.1.all (fun p => decide (0 < p)) && decide (i.1.1.2.1.length = m) &&
    i.1.1.2.1.all (fun s => decide (s = (1, 1))) &&
    decide (i.1.2.length = i.1.1.1.length) && decide (i.2.length = i.1.1.1.length) &&
    i.1.2.all (fun d => decide (0 < d)) && i.2.all (fun w => decide (0 < w)) &&
    decide (0 < i.1.1.2.2) && (c.zipIdx.all fun z => jobOK i z.1 z.2) &&
    decide (c.Pairwise fun a b => decide (a.1.1 < b.1.1) = true) &&
    c.all fun a => c.all (pairOK a)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyCheck (m : ℕ) :
    PolyRaw (fun z : UniformMachinesWeightedLateJobsInstance × List Entry => check m z.1 z.2) := by
  unfold check jobOK pairOK
  fun_prop

private theorem check_iff {i : UniformMachinesWeightedLateJobsInstance} {e : Job i → Entry}
    (m : ℕ) : check m i (List.ofFn e) = true ↔ WellFormed m i ∧ Valid i e := by
  have jobs : ((List.ofFn e).zipIdx.all fun z => jobOK i z.1 z.2) = true ↔
      ∀ t : Job i, jobOK i (e t) t = true := by
    simp only [List.all_eq_true, List.forall_mem_zipIdx', List.length_ofFn, List.getElem_ofFn,
      Fin.forall_iff]
  have htime (t : Job i) : i.1.1.1.getD t 0 = processing i t := by
    rw [List.getD_eq_getElem _ _ (show t.val < i.1.1.1.length from t.isLt)]
    rfl
  simp only [check, Bool.and_assoc, Bool.and_eq_true, jobs]
  simp only [List.length_ofFn, List.all_eq_true, decide_eq_true_eq, List.pairwise_ofFn,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, pairOK_iff, jobOK, htime,
    Bool.and_assoc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ← imp_iff_not_or]
  constructor
  · rintro ⟨-, hp, hm, hu, hd, hw, hdp, hwp, hk, hj, htag, hpair⟩
    have hsp : ∀ s ∈ i.1.1.2.1, 0 < s.1 ∧ 0 < s.2 := fun s h => by rw [hu s h]; decide
    exact ⟨⟨⟨⟨hp, hm, hsp, hd⟩, hw, hdp, hwp, hk⟩, hu⟩, htag, fun t => (hj t).1,
      fun t => (hj t).2.1, fun t => (hj t).2.2.1, fun t => (hj t).2.2.2.1,
      fun t => (hj t).2.2.2.2, hpair⟩
  · rintro ⟨⟨⟨⟨hp, hm, -, hd⟩, hw, hdp, hwp, hk⟩, hu⟩, v⟩
    exact ⟨rfl, hp, hm, hu, hd, hw, hdp, hwp, hk,
      fun t => ⟨v.machine t, v.budget t, v.duration t, v.deadline t, v.charge t⟩, v.tags, v.pairs⟩

private theorem check_sound (m : ℕ) (i : UniformMachinesWeightedLateJobsInstance) (c : List Entry)
    (hc : check m i c = true) : WellFormed m i ∧ UniformMachinesWeightedLateJobsFeasible i := by
  induction c using List.ofFnRec with
  | h n e =>
    have hn : n = (toMultiprocessorScheduling i.1.1).1.length := by
      have h := hc
      simp only [check, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn] at h
      exact h.1
    subst n
    obtain ⟨hw, v⟩ := (check_iff m).mp hc
    exact ⟨hw, sound hw v⟩

/-! ### Certificate size and membership -/

open PolyRaw in
private theorem short {i : UniformMachinesWeightedLateJobsInstance} {e : Job i → Entry}
    (v : Valid i e) (small : ∀ t, (e t).1.1 = t.val ∧ (e t).2.1.1 ≤ dueDate i t ∧
      (e t).2.2.1 ≤ i.1.1.2.2) :
    (bitEncode (List.ofFn e)).length ≤ 30 * ((bitEncode i).length + 1) ^ 2 := by
  let n := (bitEncode i).length
  have base := (length_encode_fst_le i.1).trans (length_encode_fst_le i)
  have limits := (length_encode_snd_le i.1.1).trans base
  have jobs : i.1.1.1.length ≤ n :=
    (length_le_encode_list _).trans ((length_encode_fst_le i.1.1).trans base)
  have machines : i.1.1.2.1.length ≤ n :=
    (length_le_encode_list _).trans ((length_encode_fst_le i.1.1.2).trans limits)
  have bound : i.1.1.2.2.size ≤ n := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (length_encode_snd_le i.1.1.2).trans limits
  have data (a : Entry) (h : a ∈ List.ofFn e) : (bitEncode a).length ≤ 15 * n + 7 := by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp h
    obtain ⟨htag, hstart, hpre⟩ := small t
    have htag' : (e t).1.1.size ≤ n := by
      rw [htag]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (t.isLt.le.trans jobs)
    have hmachine : (e t).1.2.size ≤ n :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((v.machine t).le.trans machines)
    have hdate : (dueDate i t).size ≤ n := by
      rw [← BinaryNatEncoding.length_bitEncode]
      refine (length_encode_getD_le i.1.2 t 0).trans ?_
      simpa [BinaryNatEncoding.length_bitEncode] using
        (length_encode_snd_le i.1).trans (length_encode_fst_le i)
    have h₁ := (Nat.size_le_size hstart).trans hdate
    have h₂ := (Nat.size_le_size (v.deadline t)).trans hdate
    have h₃ := (Nat.size_le_size hpre).trans bound
    have h₄ := (Nat.size_le_size (v.budget t)).trans bound
    simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have h := length_encode_list_le _ _ data
  rw [List.length_ofFn] at h
  exact h.trans ((Nat.mul_le_mul_right _ jobs).trans (by dsimp [n]; ring_nf; omega))

-- The same verifier also works for zero machines, but the problem asks for positive `m`.
/-- **IDENTICAL PARALLEL MACHINE SCHEDULING, weighted number of late jobs (`Pm||Σw_iU_i`), belongs
to NP for every fixed number `m : ℕ` of machines.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time (extending NP membership to `m = 0` is derived here). -/
public theorem parallelMachinesWeightedLateJobs_mem_NP (m : ℕ) :
    parallelMachinesWeightedLateJobsDec m ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed m i ∧ UniformMachinesWeightedLateJobsFeasible i)
    ?_ ?_ ?_ ?_ ?_ (polyCheck m) (check_sound m) (Polynomial.C 30 * (Polynomial.X + 1) ^ 2) ?_
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · intro x
    cases hx : bitDecode (α := UniformMachinesWeightedLateJobsInstance) x <;>
      simp [parallelMachinesWeightedLateJobsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨e, v, small⟩ := complete hw hf
    exact ⟨List.ofFn e, (check_iff m).mpr ⟨hw, v⟩, by simpa using short v small⟩

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesWeightedLateJobs
