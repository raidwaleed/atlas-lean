/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTimeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Enum

/-!
# NP membership for two-processor no-wait job-shop total completion time

The certificate lists the start times of the jobs. Without waiting, each task of a job starts at
the start time of the job plus the total length of the job's earlier tasks. The check asks that
the instance is well formed, that two tasks on one processor start at the same time only if they
are the same task, that a task starting after another one on its processor waits until that one
finishes, and that the completion times add up to at most the bound. A yes-instance whose encoding
has length `ℓ` has an accepted certificate whose encoding has length at most `ℓ (2 ℓ + 1)`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)

/-! ### The check on decoded instances and start times -/

-- The start of task `k` of the job `a.1` at position `a.2`, when the jobs start at the times `s`
-- (at time zero past the end of `s`) and never wait. When `k` is the number of tasks, this is the
-- completion time of the job.
private def start (s : List ℕ) (a : List (ℕ × ℕ) × ℕ) (k : ℕ) : ℕ :=
  s.getD a.2 0 + ((a.1.take k).map Prod.fst).sum

-- The clauses of well-formedness, the processor constraints for every two tasks, and the bound on
-- the total completion time.
private def check (z : JobShopSchedulingInstance × List ℕ) : Bool :=
  decide (0 < z.1.1) && (z.1.2.1.all fun job => !job.isEmpty) &&
    (z.1.2.1.all fun job => job.all fun t => decide (1 ≤ t.2) && decide (t.2 ≤ z.1.1)) &&
    (z.1.2.1.all fun job => (job.zip job.tail).all fun p => !decide (p.1.2 = p.2.2)) &&
    decide (0 < z.1.2.2) && decide (z.1.1 = 2) &&
    (z.1.2.1.zipIdx.all fun a => a.1.zipIdx.all fun t =>
      z.1.2.1.zipIdx.all fun b => b.1.zipIdx.all fun u => !decide (t.1.2 = u.1.2) ||
        (!decide (start z.2 a t.2 = start z.2 b u.2) || decide (a.2 = b.2 ∧ t.2 = u.2)) &&
        (!decide (start z.2 b u.2 < start z.2 a t.2) ||
          decide (start z.2 b u.2 + u.1.1 ≤ start z.2 a t.2))) &&
    decide ((z.1.2.1.zipIdx.map fun a => start z.2 a a.1.length).sum ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip PolyRaw.tail

private theorem polyCheck : PolyRaw check := by
  unfold check start
  fun_prop

/-! ### Soundness and completeness -/

variable {i : JobShopSchedulingInstance}

-- A job without a wait starts its next task, or completes, when its current task finishes.
private theorem start_eq (s : List ℕ) (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) {n : ℕ}
    (hn : n = k.1 + 1) :
    start s (i.2.1.get j, j) n = start s (i.2.1.get j, j) k + taskLength i ⟨j, k⟩ := by
  simp [hn, start, taskLength, add_assoc]

-- The check asks for well-formedness and for the conditions on the start times of the tasks.
private theorem check_iff {s : List ℕ} : check (i, s) = true ↔ WellFormed i ∧
    (∀ t t' : Task i, taskProcessor i t = taskProcessor i t' →
      (start s (i.2.1.get t.1, t.1) t.2 = start s (i.2.1.get t'.1, t'.1) t'.2 → t = t') ∧
      (start s (i.2.1.get t'.1, t'.1) t'.2 < start s (i.2.1.get t.1, t.1) t.2 →
        start s (i.2.1.get t'.1, t'.1) t'.2 + taskLength i t' ≤
          start s (i.2.1.get t.1, t.1) t.2)) ∧
    ∑ j : Fin i.2.1.length, start s (i.2.1.get j, j) (i.2.1.get j).length ≤ i.2.2 := by
  have hsum : ((i.2.1.zipIdx.map fun a => start s a a.1.length).sum) =
      ∑ j : Fin i.2.1.length, start s (i.2.1.get j, j) (i.2.1.get j).length := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) (by simp))
  have heq : ∀ t t' : Task i, t = t' ↔ t.1.1 = t'.1.1 ∧ t.2.1 = t'.2.1 := fun ⟨j, k⟩ ⟨j', k'⟩ =>
    ⟨by rintro ⟨⟩; exact ⟨rfl, rfl⟩, fun ⟨hj, hk⟩ => by
      obtain rfl := Fin.ext hj
      obtain rfl := Fin.ext hk
      rfl⟩
  have hchain (job : List (ℕ × ℕ)) : job.IsChain (fun t t' => t.2 ≠ t'.2) ↔
      ∀ p ∈ job.zip job.tail, p.1.2 ≠ p.2.2 := by
    simp only [List.isChain_iff_getElem, List.forall_mem_iff_getElem, List.getElem_zip,
      List.getElem_tail, List.length_zip, List.length_tail]
    exact ⟨fun h k hk => h k (by omega), fun h k hk => h k (by omega)⟩
  simp only [check, WellFormed, JobShopScheduling.WellFormed, hsum, heq, hchain, and_assoc,
    Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.isEmpty_eq_false_iff, List.forall_mem_zipIdx', Sigma.forall,
    Fin.forall_iff, ← imp_iff_not_or]
  exact Iff.rfl

private theorem sound {s : List ℕ} (h : check (i, s) = true) :
    WellFormed i ∧ TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i := by
  obtain ⟨hw, ht, hs⟩ := check_iff.mp h
  exact ⟨hw, _, fun t t' hp => (ht t t' hp).1, fun t t' hp => (ht t t' hp).2,
    fun j k _ hk => (start_eq s j k hk).ge, fun j k _ => start_eq s j k, _,
    fun j k hk => start_eq s j k hk.symm, hs⟩

-- The start times of the first tasks pass the check, and none exceeds the bound.
private theorem complete (hw : WellFormed i)
    (hf : TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i) :
    ∃ s : List ℕ, check (i, s) = true ∧ s.length = i.2.1.length ∧ ∀ a ∈ s, a ≤ i.2.2 := by
  obtain ⟨σ, h1, h2, -, hn, C, hC, hsum⟩ := hf
  have hpos (j) : 0 < (i.2.1.get j).length :=
    List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ j))
  obtain ⟨s, hl, hs⟩ : ∃ s : List ℕ, s.length = i.2.1.length ∧
      ∀ j : Fin i.2.1.length, s.getD j 0 = σ ⟨j, ⟨0, hpos j⟩⟩ :=
    ⟨List.ofFn fun j => σ ⟨j, ⟨0, hpos j⟩⟩, by simp, fun j => by simp⟩
  obtain rfl : σ = fun t => start s (i.2.1.get t.1, t.1) t.2 := by
    funext ⟨j, k, hk⟩
    induction k with
    | zero => simp [start, ← hs]
    | succ k ih => rw [hn j ⟨k, by omega⟩ _ rfl, ih, start_eq s j ⟨k, _⟩ rfl]
  obtain rfl : C = fun j => start s (i.2.1.get j, j) (i.2.1.get j).length := by
    funext j
    have hk := Nat.sub_add_cancel (hpos j)
    exact (hC j ⟨_, Nat.sub_one_lt_of_lt (hpos j)⟩ hk).trans (start_eq s j ⟨_, _⟩ hk.symm).symm
  refine ⟨s, check_iff.mpr ⟨hw, fun t t' hp => ⟨h1 t t' hp, h2 t t' hp⟩, hsum⟩, hl, fun a ha => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  rw [← List.getD_eq_getElem s 0 hj]
  exact (Nat.le_add_right _ _).trans ((Finset.single_le_sum (f := fun j => start s _ _)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨j, hl ▸ hj⟩)).trans hsum)

/-- **TWO-PROCESSOR NO-WAIT JOB-SHOP TOTAL COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitJobShopTotalCompletionTime_mem_NP :
    twoProcessorNoWaitJobShopTotalCompletionTimeDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod hn hn))) hn))
    (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod hd hd))) hd))
    (polyCanonical_list hn) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ TwoProcessorNoWaitJobShopTotalCompletionTimeFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [twoProcessorNoWaitJobShopTotalCompletionTimeDec, h]
  · obtain ⟨s, hs, hl, hK⟩ := complete hw hf
    refine ⟨s, hs, (PolyRaw.length_encode_list_le s _ fun a ha =>
      PolyRaw.length_encode_nat_mono (hK a ha)).trans ?_⟩
    have h1 := PolyRaw.length_le_encode_list i.2.1
    have h2 := PolyRaw.length_encode_prod i
    have h3 := PolyRaw.length_encode_prod i.2
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    exact Nat.mul_le_mul (by omega) (by omega)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitJobShopTotalCompletionTime
