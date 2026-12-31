/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasksDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-processor job-shop scheduling with at most two tasks per job belongs to NP

A certificate lists, for each job, the start times of its tasks; a missing entry is read as `0`.
The check tests that the instance is well formed with three processors and at most two tasks in each
job, that every task finishes by the deadline, that each task of a job starts no earlier than the
previous one finishes, and that the tasks of one processor have distinct start times and do not
overlap. Two different tasks cannot start at the same time on one processor, even when their length
is zero.

The times are binary, and the check compares them directly, without enumerating any time slots.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks

open MetaMathlibExt BitstringEncoding
open JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances and start times -/

-- The tasks of all jobs: task `k` of job `j` gives `((j, k), (length, processor))`.
private def entries (jobs : List (List (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  jobs.zipIdx.flatMap fun a => a.1.zipIdx.map fun t => ((a.2, t.2), t.1)

-- The start time that the certificate `c` gives to task `x.2` of job `x.1`.
private def start (c : List (List ℕ)) (x : ℕ × ℕ) : ℕ := (c.getD x.1 []).getD x.2 0

-- The check of the certificate `q.2` for the instance `q.1 = (m, jobs, D)`. For tasks `x` and `y`,
-- the first clause applies when `y` comes right after `x` in the same job, and the second one when
-- `x` and `y` use the same processor.
private def check (q : JobShopSchedulingInstance × List (List ℕ)) : Bool :=
  decide (q.1.1 = 3) && decide (0 < q.1.2.2) &&
    (q.1.2.1.all fun a => !a.isEmpty && !decide (2 < a.length)) &&
    (entries q.1.2.1).all fun x => decide (0 < x.2.2) && !decide (3 < x.2.2) &&
      !decide (q.1.2.2 < start q.2 x.1 + x.2.1) &&
      (entries q.1.2.1).all fun y =>
        (!decide (x.1.1 = y.1.1 ∧ y.1.2 = x.1.2 + 1) ||
          !decide (x.2.2 = y.2.2) && !decide (start q.2 y.1 < start q.2 x.1 + x.2.1)) &&
        (!decide (x.2.2 = y.2.2) ||
          (!decide (start q.2 x.1 = start q.2 y.1) || decide (x.1 = y.1)) &&
          (!decide (start q.2 x.1 < start q.2 y.1) ||
            !decide (start q.2 y.1 < start q.2 x.1 + x.2.1)))

private theorem polyCheck : PolyRaw check := by
  unfold check entries start
  fun_prop

/-! ### Correctness of the check -/

section Decoded

variable {i : JobShopSchedulingInstance}

private theorem forall_entries {P : (ℕ × ℕ) × (ℕ × ℕ) → Prop} :
    (∀ x ∈ entries i.2.1, P x) ↔
      ∀ t : Task i, P ((t.1, t.2), (taskLength i t, taskProcessor i t)) := by
  simp only [entries, List.mem_flatMap, List.mem_map, Prod.exists,
    List.mem_zipIdx_iff_getElem?]
  simp only [List.getElem?_eq_some_iff]
  constructor
  · intro h t
    exact h _ ⟨_, t.1, ⟨t.1.2, rfl⟩, _, _, t.2, ⟨t.2.2, rfl⟩, rfl⟩
  · rintro h _ ⟨_, j, ⟨hj, rfl⟩, _, _, k, ⟨hk, ht⟩, rfl⟩
    exact ht ▸ h ⟨⟨j, hj⟩, ⟨k, hk⟩⟩

private theorem sound {c : List (List ℕ)} (h : check (i, c) = true) :
    RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.isEmpty_eq_false_iff,
    forall_entries, ← imp_iff_not_or] at h
  obtain ⟨⟨⟨hm, hd⟩, hj⟩, ht⟩ := h
  refine ⟨⟨⟨by omega, fun a ha => (hj a ha).1, List.forall_mem_iff_get.mpr fun j =>
      List.forall_mem_iff_get.mpr fun k => ?_, List.forall_mem_iff_get.mpr fun j => ?_, hd⟩, hm,
    fun a ha => (hj a ha).2⟩, fun t => start c (t.1, t.2), fun t u hp he => ?_,
    fun t u hp hlt => (((ht u).2 t).2 hp.symm).2.resolve_left hlt.not_ge, fun j k l h => ?_,
    fun j k _ => (ht ⟨j, k⟩).1.2⟩
  · exact hm ▸ (ht ⟨j, k⟩).1.1
  · exact List.isChain_iff_getElem.mpr fun k hk =>
      (((ht ⟨j, ⟨k, by omega⟩⟩).2 ⟨j, ⟨k + 1, hk⟩⟩).1 ⟨rfl, rfl⟩).1
  · have h := (((ht t).2 u).2 hp).1 he
    obtain ⟨⟨j, hj⟩, k, hk⟩ := t
    obtain ⟨⟨j', hj'⟩, k', hk'⟩ := u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  · exact (((ht ⟨j, k⟩).2 ⟨j, l⟩).1 ⟨rfl, h⟩).2

-- If a well-formed instance with three processors and at most two tasks in each job has a feasible
-- schedule, then the start times of that schedule form a certificate that passes the check. It has
-- one row for each job, with at most two entries, all at most the deadline.
private theorem complete (hw : RestrictedWellFormed i) (hf : JobShopSchedulingFeasible i) :
    ∃ c : List (List ℕ), check (i, c) = true ∧ c.length = i.2.1.length ∧
      ∀ r ∈ c, r.length ≤ 2 ∧ ∀ s ∈ r, s ≤ i.2.2 := by
  obtain ⟨⟨-, hne, hp, ha, hd⟩, hm, hlen⟩ := hw
  obtain ⟨σ, hinj, hmach, hstep, hlast⟩ := hf
  have bound (t : Task i) : σ t + taskLength i t ≤ i.2.2 := by
    obtain ⟨j, k⟩ := t
    have := hlen _ (i.2.1.get_mem j)
    by_cases h : k.val + 1 = (i.2.1.get j).length
    · exact hlast j k h
    let l : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
    exact (hstep j k l rfl).trans ((Nat.le_add_right _ _).trans
      (hlast j l (by change k.val + 1 + 1 = _; omega)))
  let c := List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩
  have hc (t : Task i) : start c (t.1, t.2) = σ t := by
    simp [start, c, List.getD_eq_getElem?_getD]
  refine ⟨c, ?_, by simp [c], fun r hr => ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.isEmpty_eq_false_iff,
      forall_entries, ← imp_iff_not_or, hc]
    refine ⟨⟨⟨hm, hd⟩, fun a h => ⟨hne a h, hlen a h⟩⟩, fun t => ⟨⟨?_, bound t⟩, fun u =>
      ⟨fun h => ?_, fun h => ⟨fun he => by rw [hinj t u h he],
        or_iff_not_imp_left.mpr fun hn => hmach u t h.symm (not_le.mp hn)⟩⟩⟩⟩
    · exact hm ▸ hp _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
    · obtain ⟨j, k⟩ := t
      obtain ⟨j', l, hl⟩ := u
      obtain ⟨hj, rfl⟩ := h
      obtain rfl := Fin.ext hj
      exact ⟨(ha _ (List.get_mem _ j)).getElem k hl, hstep j k ⟨k + 1, hl⟩ rfl⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨by simpa using hlen _ (List.get_mem _ j), fun s hs => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    exact (Nat.le_add_right _ _).trans (bound ⟨j, k⟩)

end Decoded

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and at most two tasks per job.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopTwoTasks_mem_NP :
    threeProcessorJobShopTwoTasksDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => RestrictedWellFormed i ∧ JobShopSchedulingFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (Polynomial.X * (2 * (2 * (2 * Polynomial.X + 1)) + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [threeProcessorJobShopTwoTasksDec, h]
  · obtain ⟨c, hc, hl, hr⟩ := complete hw hf
    have hi := PolyRaw.length_encode_snd_le i
    have hn := (PolyRaw.length_le_encode_list i.2.1).trans (PolyRaw.length_encode_fst_le i.2)
    have hd := PolyRaw.length_encode_snd_le i.2
    refine ⟨c, hc, (PolyRaw.length_encode_list_le c _ fun r h =>
      (PolyRaw.length_encode_list_le r _ fun s hs =>
        (PolyRaw.length_encode_nat_mono ((hr r h).2 s hs)).trans (hd.trans hi)).trans
          (Nat.mul_le_mul_right _ (hr r h).1)).trans ?_⟩
    simpa [hl] using hn.trans hi

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopTwoTasks
