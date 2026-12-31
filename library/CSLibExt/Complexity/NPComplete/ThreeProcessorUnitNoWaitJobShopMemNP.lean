/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShopDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Enum

/-!
# NP membership for three-processor unit-time no-wait job-shop scheduling

A certificate lists one start time per job. In a no-wait schedule with unit-time tasks, the task
at position `k` of a job starting at time `s` runs at time `s + k`, so these times determine the
schedule. A missing start time counts as `0`, and extra entries are ignored. The verifier checks
that the instance is well formed, that each job ends by the deadline, and that tasks of different
jobs on one processor run at different times. It never enumerates times up to the binary deadline.
A yes-instance whose encoding has `n` bits has an accepted certificate of at most
`n * (2 * n + 1)` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop

open JobShopScheduling (JobShopSchedulingInstance taskProcessor taskLength)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The verifier on decoded data -/

-- The conditions on one job started at time `s` with deadline `d`: it has a task, its last task
-- ends by `d`, and each task has length `1`, a processor in `{1, 2, 3}`, and a processor different
-- from that of the next task. After the last task the comparison is with the default processor `0`,
-- which is not in `{1, 2, 3}`.
private def jobFits (d s : ℕ) (job : List (ℕ × ℕ)) : Bool :=
  !job.isEmpty && !decide (d < s + job.length) && job.zipIdx.all fun t =>
    decide (t.1.1 = 1) && decide (0 < t.1.2) && decide (t.1.2 < 4) &&
      !decide (t.1.2 = (job.getD (t.2 + 1) (0, 0)).2)

-- No task of `job` started at time `s` shares its processor and time with a task of `job'` started
-- at time `s'`.
private def apart (s s' : ℕ) (job job' : List (ℕ × ℕ)) : Bool :=
  job.zipIdx.all fun t => job'.zipIdx.all fun t' =>
    !(decide (t.1.2 = t'.1.2) && decide (s + t.2 = s' + t'.2))

-- The check of an instance `(m, jobs, d)` against a list `c` of start times, where job `j` starts
-- at time `c[j]`, or `0` if `c` has no entry `j`: `m = 3`, `0 < d`, each job passes `jobFits`, and
-- each two different jobs pass `apart`.
private def check (i : JobShopSchedulingInstance) (c : List ℕ) : Bool :=
  decide (i.1 = 3) && decide (0 < i.2.2) && i.2.1.zipIdx.all fun j =>
    jobFits i.2.2 (c.getD j.2 0) j.1 && i.2.1.zipIdx.all fun j' =>
      decide (j.2 = j'.2) || apart (c.getD j.2 0) (c.getD j'.2 0) j.1 j'.1

private theorem polyCheck :
    PolyRaw fun z : JobShopSchedulingInstance × List ℕ => check z.1 z.2 := by
  unfold check jobFits apart
  fun_prop

private theorem jobFits_iff {d s : ℕ} {job : List (ℕ × ℕ)} :
    jobFits d s job = true ↔ job ≠ [] ∧ s + job.length ≤ d ∧
      (∀ t ∈ job, t.1 = 1) ∧ (∀ t ∈ job, 1 ≤ t.2 ∧ t.2 ≤ 3) ∧
      job.IsChain fun t t' => t.2 ≠ t'.2 := by
  simp only [jobFits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt, List.all_eq_true,
    List.forall_mem_zipIdx', List.isChain_iff_getElem, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h =>
    ⟨List.forall_mem_iff_getElem.mpr fun k hk => (h k hk).1, List.forall_mem_iff_getElem.mpr
      fun k hk => ⟨(h k hk).2.1, Nat.le_of_lt_succ (h k hk).2.2.1⟩, fun k hk => ?_⟩, ?_⟩
  · rw [← List.getD_eq_getElem job (0, 0) hk]
    exact (h k (by omega)).2.2.2
  · rintro ⟨h₁, h₂, h₃⟩ k hk
    have hp := h₂ _ (List.getElem_mem hk)
    refine ⟨h₁ _ (List.getElem_mem hk), hp.1, Nat.lt_succ_of_le hp.2, ?_⟩
    by_cases hk' : k + 1 < job.length
    · rw [List.getD_eq_getElem _ _ hk']
      exact h₃ k hk'
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.ne_of_gt hp.1

private theorem check_iff {i : JobShopSchedulingInstance} {c : List ℕ} :
    check i c = true ↔ WellFormed i ∧
      (∀ j : Fin i.2.1.length, c.getD j 0 + (i.2.1.get j).length ≤ i.2.2) ∧
      ∀ t t' : JobShopScheduling.Task i, t.1 ≠ t'.1 → taskProcessor i t = taskProcessor i t' →
        c.getD t.1 0 + t.2 ≠ c.getD t'.1 0 + t'.2 := by
  simp only [check, apart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true,
    List.forall_mem_zipIdx', jobFits_iff]
  constructor
  · rintro ⟨⟨hm, hd⟩, h⟩
    have fit (j : Fin i.2.1.length) := (h j j.isLt).1
    have unit : ∀ job ∈ i.2.1, ∀ t ∈ job, t.1 = 1 :=
      List.forall_mem_iff_get.mpr fun j => (fit j).2.2.1
    refine ⟨⟨⟨⟨by omega, List.forall_mem_iff_get.mpr fun j => (fit j).1, ?_,
      List.forall_mem_iff_get.mpr fun j => (fit j).2.2.2.2, hd⟩, hm, 1, unit⟩, unit⟩,
      fun j => (fit j).2.1, ?_⟩
    · rw [hm]
      exact List.forall_mem_iff_get.mpr fun j => (fit j).2.2.2.1
    · rintro ⟨j, k⟩ ⟨j', k'⟩ hj
      exact ((h j j.isLt).2 j' j'.isLt).resolve_left (fun e => hj (Fin.ext e)) k k.isLt k' k'.isLt
  · rintro ⟨⟨⟨⟨-, ne, proc, chain, hd⟩, hm, -⟩, unit⟩, fin, sep⟩
    rw [hm] at proc
    refine ⟨⟨hm, hd⟩, fun j hj => ⟨⟨ne _ (List.getElem_mem hj), fin ⟨j, hj⟩,
      unit _ (List.getElem_mem hj), proc _ (List.getElem_mem hj), chain _ (List.getElem_mem hj)⟩,
      fun j' hj' => or_iff_not_imp_left.mpr fun e k hk k' hk' =>
        sep ⟨⟨j, hj⟩, k, hk⟩ ⟨⟨j', hj'⟩, k', hk'⟩ fun h => e (congrArg Fin.val h)⟩⟩

/-! ### Soundness and completeness -/

private theorem sound {i : JobShopSchedulingInstance} {c : List ℕ} (h : check i c = true) :
    WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopFeasible i := by
  obtain ⟨hw, hd, hc⟩ := check_iff.mp h
  have one (t : JobShopScheduling.Task i) : taskLength i t = 1 :=
    hw.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  refine ⟨hw, fun t => c.getD t.1 0 + t.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp ht
    by_cases hj : j = j'
    · subst hj
      exact congrArg _ (Fin.ext (Nat.add_left_cancel ht))
    · exact absurd ht (hc _ _ hj hp)
  · intro t t' _ ht
    rw [one]
    exact ht
  · intro j k k' hk
    simp only [one, hk, Nat.add_assoc]
  · intro j k hk
    rw [one, Nat.add_assoc, hk]
    exact hd j

private theorem complete {i : JobShopSchedulingInstance} (hw : WellFormed i)
    (hf : ThreeProcessorUnitNoWaitJobShopFeasible i) :
    ∃ c, check i c = true ∧
      (bitEncode c).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨σ, inj, -, next, last⟩ := hf
  have one (t : JobShopScheduling.Task i) : taskLength i t = 1 :=
    hw.2 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  simp only [one] at next last
  have pos (j : Fin i.2.1.length) : 0 < (i.2.1.get j).length :=
    List.length_pos_of_ne_nil (hw.1.1.2.1 _ (List.get_mem _ j))
  let s (j : Fin i.2.1.length) := σ ⟨j, 0, pos j⟩
  have start (j) (k : ℕ) (hk : k < (i.2.1.get j).length) : σ ⟨j, k, hk⟩ = s j + k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [next j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih, Nat.add_assoc]
  have get (j : Fin i.2.1.length) : (List.ofFn s).getD j 0 = s j := by simp
  have fin (j : Fin i.2.1.length) : s j + (i.2.1.get j).length ≤ i.2.2 := by
    have hp := pos j
    have h := last j ⟨(i.2.1.get j).length - 1, by omega⟩ (Nat.sub_add_cancel hp)
    rw [start] at h
    omega
  refine ⟨List.ofFn s, check_iff.mpr ⟨hw, fun j => by rw [get]; exact fin j, ?_⟩, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hj hp ht
    rw [get, get, ← start j k k.isLt, ← start j' k' k'.isLt] at ht
    exact hj (congrArg Sigma.fst (inj _ _ hp ht))
  · have hd := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    have hj := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ (by rwa [List.length_ofFn]))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (PolyRaw.length_encode_nat_mono (by have := fin j; omega)).trans hd

/-- **THREE-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING (`J3|p_ij=1;no-wait|C_max`) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorUnitNoWaitJobShop_mem_NP :
    threeProcessorUnitNoWaitJobShopDec ∈ Cslib.Complexity.NP := by
  classical
  have cl := polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
    polyCanonical_nat))
  have dl := polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cl polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dl polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ ThreeProcessorUnitNoWaitJobShopFeasible i) (fun x => ?_)
    polyCheck (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1))
    (fun i ⟨hw, hf⟩ => by simpa using complete hw hf)
  unfold threeProcessorUnitNoWaitJobShopDec
  cases bitDecode (α := JobShopSchedulingInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorUnitNoWaitJobShop
