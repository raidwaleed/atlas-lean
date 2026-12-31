/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-processor job-shop scheduling with three jobs belongs to NP

The certificate lists, for each job, the start times of its tasks in order. The verifier tests the
restrictions on the instance and the deadline, and compares every two tasks. Equal starts on a
processor are forbidden for distinct tasks, including tasks of duration zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on a decoded instance and start times -/

-- The entry at position `p.2` of the list at position `p.1`, or `d` when there is none.
private def entry {α : Type} (L : List (List α)) (d : α) (p : ℕ × ℕ) : α :=
  (L.getD p.1 []).getD p.2 d

-- The tasks of the jobs, each as its job and its position in that job.
private def tasks (jobs : List (List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (List.range jobs.length).flatMap fun j =>
    (List.range (jobs.getD j []).length).map fun k => (j, k)

-- Test two tasks, each given as its position, start time, length and processor. On one processor
-- distinct tasks have different starts, and if the second task starts earlier then it ends no later
-- than the first one starts. If the second task is the successor of the first in a job, then the
-- processor changes and the second task starts no earlier than the first one ends.
private def pairTest (a b : (ℕ × ℕ) × ℕ × ℕ × ℕ) : Bool :=
  (!decide (a.2.2.2 = b.2.2.2) ||
    (!decide (a.2.1 = b.2.1) || decide (a.1 = b.1)) &&
      (!decide (b.2.1 < a.2.1) || decide (b.2.1 + b.2.2.1 ≤ a.2.1))) &&
  (!decide (a.1.1 = b.1.1 ∧ b.1.2 = a.1.2 + 1) ||
    !decide (a.2.2.2 = b.2.2.2) && decide (a.2.1 + a.2.2.1 ≤ b.2.1))

-- The task at position `p` in the form that `pairTest` reads, with its start in the certificate.
private def row (z : JobShopSchedulingInstance × List (List ℕ)) (p : ℕ × ℕ) :
    (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  (p, entry z.2 0 p, entry z.1.2.1 (0, 0) p)

-- Test that the certificate has one start time for each task, then the restrictions on the
-- instance, the processor and the deadline of each task, and every two tasks.
private def check (z : JobShopSchedulingInstance × List (List ℕ)) : Bool :=
  decide (z.2.map List.length = z.1.2.1.map List.length) &&
    decide (z.1.1 = 3 ∧ z.1.2.1.length = 3 ∧ 0 < z.1.2.2) && !decide ([] ∈ z.1.2.1) &&
    (tasks z.1.2.1).all (fun p => decide (1 ≤ (row z p).2.2.2) && decide ((row z p).2.2.2 ≤ 3) &&
      decide ((row z p).2.1 + (row z p).2.2.1 ≤ z.1.2.2)) &&
    (tasks z.1.2.1).all fun p => (tasks z.1.2.1).all fun q => pairTest (row z p) (row z q)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check pairTest row tasks entry
  fun_prop

/-! ### Soundness and completeness -/

section Decoded

variable {i : JobShopSchedulingInstance}

-- A property holds at all positions in `tasks` exactly when it holds for all tasks.
private theorem forall_tasks {P : ℕ × ℕ → Prop} :
    (∀ p ∈ tasks i.2.1, P p) ↔ ∀ t : Task i, P (t.1, t.2) := by
  simp only [tasks, List.mem_flatMap, List.mem_map, List.mem_range, Sigma.forall, Fin.forall_iff]
  refine ⟨fun h j hj k hk => h _ ⟨j, hj, k, ?_, rfl⟩, ?_⟩
  · rwa [List.getD_eq_getElem _ _ hj]
  · rintro h _ ⟨j, hj, k, hk, rfl⟩
    exact h j hj k (by rwa [List.getD_eq_getElem _ _ hj] at hk)

-- Let `σ` be the start times that `s` gives. The check accepts `s` exactly when `s` has one entry
-- for each task, the instance is well-formed and `σ` is a schedule whose tasks all end by the
-- deadline.
private theorem check_iff {s : List (List ℕ)} {σ : Task i → ℕ}
    (hs : ∀ t : Task i, entry s 0 (t.1, t.2) = σ t) :
    check (i, s) = true ↔ s.map List.length = i.2.1.map List.length ∧ RestrictedWellFormed i ∧
      (∀ t u, taskProcessor i t = taskProcessor i u → σ t = σ u → t = u) ∧
      (∀ t u, taskProcessor i t = taskProcessor i u → σ u < σ t → σ u + taskLength i u ≤ σ t) ∧
      (∀ j (k l : Fin (i.2.1.get j).length), l.val = k.val + 1 →
        σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, l⟩) ∧
      ∀ t, σ t + taskLength i t ≤ i.2.2 := by
  have hr (t : Task i) : row (i, s) (t.1.val, t.2.val) =
      ((t.1.val, t.2.val), σ t, taskLength i t, taskProcessor i t) := by
    rw [row, hs]
    simp [entry, taskLength, taskProcessor]
  simp only [check, pairTest, Bool.and_eq_true, List.all_eq_true, forall_tasks, hr,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ← imp_iff_not_or]
  constructor
  · rintro ⟨⟨⟨⟨hl, hm, hj, hD⟩, hn⟩, ht⟩, hp⟩
    refine ⟨hl, ⟨⟨hm ▸ three_pos, fun _ h h' => hn (h' ▸ h), fun job hjob a ha => ?_,
      fun job hjob => ?_, hD⟩, hm, hj⟩, fun t u h he => ?_, fun t u h => ((hp t u).1 h).2,
      fun j k l h => ((hp ⟨j, k⟩ ⟨j, l⟩).2 ⟨rfl, h⟩).2, fun t => (ht t).2⟩
    · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
      obtain ⟨k, rfl⟩ := List.get_of_mem ha
      exact hm ▸ (ht ⟨j, k⟩).1
    · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
      exact List.isChain_iff_getElem.mpr fun k hk =>
        ((hp ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩).2 ⟨rfl, rfl⟩).1
    · obtain ⟨j, k⟩ := t
      obtain ⟨j', k'⟩ := u
      have h := ((hp _ _).1 h).1 he
      obtain rfl : j = j' := Fin.ext (congrArg Prod.fst h)
      obtain rfl : k = k' := Fin.ext (congrArg Prod.snd h)
      rfl
  · rintro ⟨hl, ⟨⟨-, hn, ht, hc, hD⟩, hm, hj⟩, hi, hs, ha, hd⟩
    refine ⟨⟨⟨⟨hl, hm, hj, hD⟩, fun h => hn _ h rfl⟩, fun t =>
      ⟨hm ▸ ht _ (List.get_mem _ t.1) _ (List.get_mem _ t.2), hd t⟩⟩, fun t u =>
      ⟨fun h => ⟨fun he => by rw [hi t u h he], hs t u h⟩, ?_⟩⟩
    obtain ⟨j, k⟩ := t
    obtain ⟨j', l, hk⟩ := u
    rintro ⟨h, rfl⟩
    obtain rfl : j = j' := Fin.ext h
    exact ⟨List.isChain_iff_getElem.mp (hc _ (List.get_mem _ j)) k hk, ha j k ⟨_, hk⟩ rfl⟩

/-- Precedence propagates the deadline from the last task to the whole job. -/
private theorem all_finish {σ : Task i → ℕ}
    (ha : ∀ j (k l : Fin (i.2.1.get j).length), l.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, l⟩)
    (hd : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2)
    (t : Task i) : σ t + taskLength i t ≤ i.2.2 := by
  obtain ⟨j, k⟩ := t
  by_cases he : k.val + 1 = (i.2.1.get j).length
  · exact hd j k he
  · let l : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
    exact (ha j k l rfl).trans ((Nat.le_add_right _ _).trans (all_finish ha hd ⟨j, l⟩))
termination_by (i.2.1.get t.1).length - t.2.val
decreasing_by omega

-- The certificate with the start times `σ`.
private def starts (σ : Task i → ℕ) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩

-- With three jobs, if every task ends by the deadline, then the encoded length of `starts σ` is at
-- most quadratic in that of the instance.
private theorem length_starts {σ : Task i → ℕ} (hj : i.2.1.length = 3)
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2) : (bitEncode (starts σ)).length ≤
      3 * (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  have hi := PolyRaw.length_encode_snd_le i
  have hb : ∀ l ∈ starts σ, (bitEncode l).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := fun l hl => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun n hn => ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hn
      exact (PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (hd ⟨j, k⟩))).trans
        ((PolyRaw.length_encode_snd_le i.2).trans hi)
    · simpa using (PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans
          ((PolyRaw.length_encode_fst_le i.2).trans hi))
  simpa [starts, hj] using PolyRaw.length_encode_list_le (starts σ) _ hb

end Decoded

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors and three jobs (`J3|n=3|C_max`).**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorJobShopThreeJobs_mem_NP :
    threeProcessorJobShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (V := check)
    (P := fun i => RestrictedWellFormed i ∧ JobShopSchedulingFeasible i)
    (polyCanonical_prod cn
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) polyCheck (fun i s h => ?_)
    (3 * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) fun i ⟨hw, σ, hi, hs, ha, hd⟩ => ?_
  · cases h : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [threeProcessorJobShopThreeJobsDec, h]
  · obtain ⟨-, hw, hi, hs, ha, hd⟩ := (check_iff fun _ => rfl).mp h
    exact ⟨hw, _, hi, hs, ha, fun j k _ => hd ⟨j, k⟩⟩
  · have hd := all_finish ha hd
    refine ⟨starts σ, (check_iff fun t => ?_).mpr ⟨?_, hw, hi, hs, ha, hd⟩,
      by simpa using length_starts hw.2.2 hd⟩
    · simp [entry, starts]
    · simp [starts, List.map_ofFn, Function.comp_def, List.ofFn_getElem_eq_map]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobs
