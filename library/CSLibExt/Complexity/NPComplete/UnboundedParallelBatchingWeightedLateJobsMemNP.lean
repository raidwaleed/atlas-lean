/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS belongs to NP

A certificate is a list of start times, read as one start per job; a missing start counts as zero
and further entries are ignored. Jobs with equal starts share a batch and complete together. The
check on the decoded instance and certificate requires that the instance is well formed, that a job
which starts before another one has also been processed by the start of the other, and that the late
jobs have total weight at most the bound. A job is late when the processing of some job with the
same start ends after its due date.

If an instance is well formed and feasible, then some list of starts, one per job and each at most
the sum of the processing times, passes the check, and the encoded length of this list is at most a
fixed polynomial in that of the instance. The shared theorem on verifiers for decoded values then
gives membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open BoundedParallelBatchingReleaseCompletion (batchLength IsBatchSequence completion)
open UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance Job proc dueDate weight)
open UnboundedParallelBatchingReleaseWeightedLateJobs
  (UnboundedParallelBatchingReleaseWeightedLateJobsFeasible)
open UnboundedParallelBatchingWeightedTardiness (WellFormed)

private abbrev Inst := UnboundedParallelBatchingReleaseWeightedTardinessInstance

/-! ### The check on decoded data -/

-- The jobs of `i`, each with its start in the list `s`; a missing start counts as zero.
private def rows (i : Inst) (s : List ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  i.1.zipIdx.map fun a => (a.1, s.getD a.2 0)

-- The check of a list `s` of starts: positive processing times and zero release dates, then the
-- order of the batches, then the total weight of the late jobs.
private def check : Inst × List ℕ → Bool
  | (i, s) =>
    (i.1.all fun a => decide (0 < a.1 ∧ a.2.1 = 0)) &&
    ((rows i s).all fun r => (rows i s).all fun q =>
      !decide (r.2 < q.2) || decide (r.2 + r.1.1 ≤ q.2)) &&
    decide (((rows i s).map fun r =>
      if ((rows i s).any fun q => decide (q.2 = r.2 ∧ r.1.2.2.1 < q.2 + q.1.1)) = true then
        r.1.2.2.2 else 0).sum ≤ i.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check rows
  fun_prop

/-! ### Correctness of the check -/

-- What the check asks of the starts `s` of the jobs of `i`.
private def Valid (i : Inst) (s : Job i → ℕ) : Prop :=
  WellFormed i ∧ (∀ j k, s j < s k → s j + proc i j ≤ s k) ∧
    ∑ j with ∃ k, s k = s j ∧ dueDate i j < s k + proc i k, weight i j ≤ i.2

private theorem rows_eq (i : Inst) (s : List ℕ) :
    rows i s = List.ofFn fun j : Job i => (i.1.get j, s.getD j 0) := by
  apply List.ext_getElem <;> simp [rows]

private theorem check_iff (i : Inst) (s : List ℕ) :
    check (i, s) = true ↔ Valid i fun j => s.getD j 0 := by
  simp only [check, rows_eq, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_ofFn,
    exists_exists_eq_and, forall_exists_index, forall_apply_eq_imp_iff, List.map_ofFn,
    List.sum_ofFn, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ← imp_iff_not_or, Function.comp_apply, forall_and, and_assoc, Valid, Finset.sum_filter,
    WellFormed, UnboundedParallelBatchingReleaseWeightedTardiness.WellFormed]
  congr!

private theorem sound {i : Inst} {s : Job i → ℕ} (h : Valid i s) :
    WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i := by
  obtain ⟨hw, hs, ht⟩ := h
  have last (j) : ∃ k, s k = s j ∧ batchLength (proc i) s (s j) = proc i k := by
    obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_sup {k | s k = s j} ⟨j, by simp⟩ (proc i)
    exact ⟨k, by simpa using hk, h⟩
  refine ⟨hw, s, id, fun j k hjk => ?_, fun j => ?_,
    (Finset.sum_le_sum_of_subset fun j hj => ?_).trans ht⟩
  · obtain ⟨l, hl, he⟩ := last j
    simpa only [id, he, hl] using hs l k (hl ▸ hjk)
  · exact (hw.2 _ (List.get_mem _ j)).trans_le (Nat.zero_le _)
  · obtain ⟨l, hl, he⟩ := last j
    rw [Finset.mem_filter_univ] at hj ⊢
    exact ⟨l, hl, by simpa only [completion, id, he, hl] using hj⟩

-- The start of job `j` in the schedule `b`, `S`, or the total processing time of the jobs in the
-- batches before its own if that is less.
private def starts (i : Inst) (b : Job i → ℕ) (S : ℕ → ℕ) (j : Job i) : ℕ :=
  min (S (b j)) (∑ k with b k < b j, proc i k)

private theorem starts_valid {i : Inst} {b : Job i → ℕ} {S : ℕ → ℕ} (hw : WellFormed i)
    (hs : IsBatchSequence (proc i) b S)
    (ht : ∑ j with dueDate i j < completion (proc i) b S j, weight i j ≤ i.2) :
    Valid i (starts i b S) := by
  have hp (j) : proc i j ≤ batchLength (proc i) b (b j) := Finset.le_sup (by simp)
  have next {j k} (h : b j < b k) : starts i b S j + proc i j ≤ starts i b S k := by
    have hsum : ∑ l with b l < b j, proc i l + proc i j ≤ ∑ l with b l < b k, proc i l := by
      rw [add_comm, ← Finset.sum_insert (by simp)]
      refine Finset.sum_le_sum_of_subset fun l hl => ?_
      simp only [Finset.mem_insert, Finset.mem_filter_univ] at hl ⊢
      exact hl.elim (· ▸ h) (·.trans h)
    have := hs j k h
    have := hp j
    unfold starts
    omega
  have lt {j k} (h : b j < b k) : starts i b S j < starts i b S k :=
    (Nat.lt_add_of_pos_right (hw.1 _ (List.get_mem _ j))).trans_le (next h)
  refine ⟨hw, fun j k hjk => next (lt_of_not_ge fun h => ?_),
    (Finset.sum_le_sum_of_subset fun j hj => ?_).trans ht⟩
  · rcases h.eq_or_lt with h | h
    · simp only [starts, h, lt_irrefl] at hjk
    · exact (lt h).not_gt hjk
  · rw [Finset.mem_filter_univ] at hj ⊢
    obtain ⟨k, hk, hj⟩ := hj
    have h : b k = b j := le_antisymm (le_of_not_gt fun h => (lt h).ne' hk)
      (le_of_not_gt fun h => (lt h).ne hk)
    exact hj.trans_le (Nat.add_le_add (hk ▸ min_le_left _ _) (h ▸ hp k))

-- For some polynomial `q`, every well-formed feasible instance with an encoding of length `n` has a
-- list of starts that passes the check and has an encoding of length at most `q n`.
private theorem complete : ∃ q : Polynomial ℕ, ∀ i : Inst,
    WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i →
      ∃ s, check (i, s) = true ∧ (bitEncode s).length ≤ q.eval (bitEncode i).length := by
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := fun i : Inst => (i.1.map fun a => a.1).sum)
    (PolyRaw.listSum (by fun_prop))
  refine ⟨Polynomial.X * (2 * q + 1), fun i ⟨hw, b, S, hs, _, ht⟩ =>
    ⟨List.ofFn (starts i b S), (check_iff i _).mpr ?_, ?_⟩⟩
  · simpa using starts_valid hw hs ht
  refine (PolyRaw.length_encode_list_le _ (q.eval (bitEncode i).length) fun t h => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    refine (PolyRaw.length_encode_nat_mono ((min_le_right _ _).trans ?_)).trans (hq i)
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq (by simp [proc])
  · simpa using (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)

/-- **UNBOUNDED PARALLEL-BATCHING WEIGHTED NUMBER OF LATE JOBS (`1|p-batch|Σw_iU_i`) belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unboundedParallelBatchingWeightedLateJobs_mem_NP :
    unboundedParallelBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  obtain ⟨q, hq⟩ := complete
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedLateJobsFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn cn)))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn dn)))) dn)
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun i s h => sound ((check_iff i s).mp h)) q hq
  unfold unboundedParallelBatchingWeightedLateJobsDec
  cases bitDecode (α := Inst) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedLateJobs
