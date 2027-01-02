/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.EquivFin

/-!
# Bounded parallel batching with release dates and total completion time belongs to NP

The verifier uses start times as batch identifiers. Each row gives a job's start, slot,
finish bound and slack, together with the suffix sum of finish bounds in input order.
When the check passes, positive processing times force the finish bounds to be positive,
so the suffix sums strictly decrease. The pairwise check can thus distinguish even identical
jobs and enforce distinct slots and a common finish bound within each batch.

For a well-formed instance with a feasible schedule, the list of rows constructed by
`complete` passes the check and its encoding has length at most $N(18N + 9)$, where $N$
is the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := BoundedParallelBatchingReleaseCompletionInstance

/-- Suffix sum, start, slot, finish and slack, in input order. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def stop : Row := (0, 0, 0, 0, 0)

private def row (w : List Row) (j : ℕ) : Row := w[j]?.getD stop

private def fits (b : ℕ) (job : ℕ × ℕ) (a : Row) : Bool :=
  decide (0 < job.1) && !decide (a.2.1 < job.2) && decide (a.2.2.1 < b) &&
    decide (a.2.1 + (job.1 + a.2.2.2.2) = a.2.2.2.1)

private def compatible (a b : Row) : Bool :=
  (!decide (a.2.1 < b.2.1) || !decide (b.2.1 < a.2.2.2.1)) &&
    (!decide (a.2.1 = b.2.1) || (decide (a.2.2.2.1 = b.2.2.2.1) &&
      (!decide (a.2.2.1 = b.2.2.1) || decide (a.1 = b.1))))

private def Valid (i : Inst) (w : List Row) : Prop :=
  (0 < i.1 ∧ i.1 < numJobs i ∧ 0 < i.2.2) ∧ numJobs i = w.length ∧
  (∀ j : Fin (numJobs i), fits i.1 (i.2.1.get j) (row w j) = true) ∧
  (∀ a ∈ w, ∀ b ∈ w, compatible a b = true) ∧
  (∀ j : Fin (numJobs i), (row w j).1 = (row w j).2.2.2.1 + (row w (j.val + 1)).1) ∧
  (row w 0).1 ≤ i.2.2

private def remaining {n : ℕ} (f : Fin n → ℕ) (k : ℕ) := ∑ j with k ≤ j.val, f j

private theorem remaining_step {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    remaining f j = f j + remaining f (j.val + 1) := by
  have he : Finset.univ.filter (fun k : Fin n => j.val ≤ k.val) =
      insert j (Finset.univ.filter fun k : Fin n => j.val + 1 ≤ k.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  unfold remaining
  rw [he, Finset.sum_insert (by simp)]

private theorem remaining_end {n : ℕ} (f : Fin n → ℕ) : remaining f n = 0 := by
  simp [remaining, show ∀ j : Fin n, ¬ n ≤ j.val from fun j => not_le.mpr j.isLt]

private theorem sound {i : Inst} {w : List Row} (h : Valid i w) :
    WellFormed i ∧ BoundedParallelBatchingReleaseCompletionFeasible i := by
  obtain ⟨⟨hb, hn, hk⟩, hl, hj, hp, hs, ht⟩ := h
  let B (j : Fin (numJobs i)) := (row w j).2.1
  let F (j : Fin (numJobs i)) := (row w j).2.2.2.1
  have jobs (j : Fin (numJobs i)) : 0 < proc i j ∧ release i j ≤ B j ∧
      (row w j).2.2.1 < i.1 ∧ B j + proc i j ≤ F j := by
    specialize hj j
    simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hj
    unfold proc release B F
    omega
  have mem (j : Fin (numJobs i)) : row w j ∈ w := by
    simp only [row, List.getElem?_eq_getElem (show j.val < w.length by omega), Option.getD_some]
    exact List.getElem_mem _
  have pairs (j k : Fin (numJobs i)) : (B j < B k → F j ≤ B k) ∧
      (B j = B k → F j = F k ∧ ((row w j).2.2.1 = (row w k).2.2.1 →
        (row w j).1 = (row w k).1)) := by
    have := hp _ (mem j) _ (mem k)
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at this
    unfold B F
    omega
  have totals (k : ℕ) (hkn : k ≤ numJobs i) : (row w k).1 = remaining F k := by
    induction hkn using Nat.decreasingInduction with
    | self => rw [remaining_end]; simp [row, hl, stop]
    | of_succ k h ih =>
      exact (hs ⟨k, h⟩).trans ((congrArg (F ⟨k, h⟩ + ·) ih).trans
        (remaining_step F ⟨k, h⟩).symm)
  have lt (j k : Fin (numJobs i)) (hjk : j < k) : (row w k).1 < (row w j).1 := by
    have he := remaining_step F j
    have hle : remaining F k ≤ remaining F (j.val + 1) :=
      Finset.sum_le_sum_of_subset fun _ h => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans hjk (Finset.mem_filter.mp h).2⟩
    have := jobs j
    rw [totals _ k.isLt.le, totals _ j.isLt.le]
    omega
  have bound (j : Fin (numJobs i)) : completion (proc i) B id j ≤ F j := by
    change B j + batchLength (proc i) B (B j) ≤ F j
    have hle : batchLength (proc i) B (B j) ≤ F j - B j := by
      apply Finset.sup_le
      intro k h
      have he := (Finset.mem_filter.mp h).2
      have := ((pairs k j).2 he).1
      have := jobs k
      omega
    have := jobs j
    omega
  refine ⟨⟨hb, hn, ?_, hk⟩, B, id, ?_, ?_, fun j => (jobs j).2.1, ?_⟩
  · intro job hm
    obtain ⟨k, h, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (jobs ⟨k, h⟩).1
  · exact fun j k h => (bound j).trans ((pairs j k).1 h)
  · intro k
    apply le_trans _ (Finset.card_range i.1).le
    apply Finset.card_le_card_of_injOn (fun j : Fin (numJobs i) => (row w j).2.2.1)
    · exact fun j _ => Finset.mem_range.mpr (jobs j).2.2.1
    intro j hj k' hk' he
    have eq := (Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk').2.symm
    have hsum := ((pairs j k').2 eq).2 he
    exact le_antisymm (le_of_not_gt fun h => (lt k' j h).ne hsum)
      (le_of_not_gt fun h => (lt j k' h).ne hsum.symm)
  · rw [totals 0 (Nat.zero_le _)] at ht
    exact (Finset.sum_le_sum fun j _ => bound j).trans (by simpa [remaining] using ht)

/-- Number the jobs of each batch independently, including batches with repeated job data. -/
private theorem slots {n b : ℕ} {B : Fin n → ℕ}
    (h : ∀ k, (Finset.univ.filter (fun j => B j = k)).card ≤ b) :
    ∃ s : Fin n → ℕ, (∀ j, s j < b) ∧ ∀ j k, B j = B k → s j = s k → j = k := by
  let A (u : ℕ) := Finset.univ.filter fun j => B j = u
  let rank (u : ℕ) (j : Fin n) := if hj : j ∈ A u then ((A u).equivFin ⟨j, hj⟩).val else 0
  have mem (j : Fin n) : j ∈ A (B j) := by simp [A]
  refine ⟨fun j => rank (B j) j, fun j => ?_, fun j k he => ?_⟩
  · simp only [rank, dite_eq_left (mem j)]
    exact lt_of_lt_of_le (Fin.isLt _) (h _)
  · have hm : j ∈ A (B k) := he ▸ mem j
    simp only [he, rank, dite_eq_left hm, dite_eq_left (mem k)]
    exact fun hs => congrArg Subtype.val ((A (B k)).equivFin.injective (Fin.ext hs))

private theorem complete {i : Inst} (hi : WellFormed i)
    (hf : BoundedParallelBatchingReleaseCompletionFeasible i) :
    ∃ w, Valid i w ∧ ∀ a ∈ w, a.1 ≤ i.2.2 ∧ a.2.1 ≤ i.2.2 ∧ a.2.2.1 < i.1 ∧
      a.2.2.2.1 ≤ i.2.2 ∧ a.2.2.2.2 ≤ i.2.2 := by
  obtain ⟨B, S, seq, cap, rel, total⟩ := hf
  obtain ⟨s, hslot, hinj⟩ := slots cap
  let F := completion (proc i) B S
  let R (j : Fin (numJobs i)) : Row :=
    (remaining F j, S (B j), s j, F j, batchLength (proc i) B (B j) - proc i j)
  have hrow (j : Fin (numJobs i)) : row (List.ofFn R) j = R j := by
    simp [row]
  have sums (k : ℕ) (h : k ≤ numJobs i) : (row (List.ofFn R) k).1 = remaining F k := by
    rcases h.eq_or_lt with rfl | hlt
    · rw [remaining_end]; simp [row, stop]
    · exact congrArg Prod.fst (hrow ⟨k, hlt⟩)
  have pos (j : Fin (numJobs i)) : 0 < proc i j := hi.2.2.1 _ (List.get_mem _ _)
  have len (j : Fin (numJobs i)) : proc i j ≤ batchLength (proc i) B (B j) :=
    Finset.le_sup (f := proc i) (by simp)
  have earlier (j k : Fin (numJobs i)) (hlt : B j < B k) : S (B j) < S (B k) := by
    have := seq j k hlt
    have := len j
    have := pos j
    omega
  refine ⟨List.ofFn R, ⟨⟨hi.1, hi.2.1, hi.2.2.2⟩, List.length_ofFn.symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rw [hrow]
    simp only [fits, R, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    exact ⟨⟨⟨pos j, not_lt.mpr (rel j)⟩, hslot j⟩, congrArg (S (B j) + ·)
      (Nat.add_sub_of_le (len j))⟩
  · simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro j k
    simp only [compatible, R, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    rcases lt_trichotomy (B j) (B k) with h | h | h
    · exact ⟨Or.inr (not_lt.mpr (seq j k h)), Or.inl (earlier j k h).ne⟩
    · refine ⟨Or.inl (by rw [h]; omega), Or.inr ⟨by simp [F, completion, h], ?_⟩⟩
      exact or_iff_not_imp_left.mpr fun hs => by rw [hinj j k h (not_not.mp hs)]
    · exact ⟨Or.inl (earlier k j h).not_gt, Or.inl (earlier k j h).ne'⟩
  · intro j
    rw [hrow, sums _ j.isLt]
    exact remaining_step F j
  · rw [sums 0 (Nat.zero_le _)]
    simpa [remaining, F] using total
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hrem : remaining F j ≤ i.2.2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans total
    have hF : F j ≤ i.2.2 := (Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans total
    refine ⟨hrem, ?_, hslot j, hF, ?_⟩ <;> simp only [R, F, completion] at * <;> omega

/-! ### Checking the decoded schedule -/

private def check (i : Inst) (w : List Row) : Bool :=
  decide (0 < i.1 ∧ i.1 < numJobs i ∧ 0 < i.2.2) && decide (numJobs i = w.length) &&
    ((List.range (numJobs i)).all fun j => fits i.1 (i.2.1.getD j (0, 0)) (row w j)) &&
    (w.all fun a => w.all fun b => compatible a b) &&
    ((List.range (numJobs i)).all fun j =>
      decide ((row w j).1 = (row w j).2.2.2.1 + (row w (j + 1)).1)) &&
    decide ((row w 0).1 ≤ i.2.2)

private theorem check_iff {i : Inst} {w : List Row} : check i w = true ↔ Valid i w := by
  simp only [check, Valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, ← List.getD_eq_get i.2.1 (0, 0), Fin.forall_iff, and_assoc]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : Inst × List Row => check z.1 z.2) := by
  simp only [check, numJobs, fits, compatible, row, ← List.getD_eq_getElem?_getD]
  fun_prop

private theorem short {i : Inst} {w : List Row} (hl : numJobs i = w.length)
    (h : ∀ a ∈ w, a.1 ≤ i.2.2 ∧ a.2.1 ≤ i.2.2 ∧ a.2.2.1 < i.1 ∧
      a.2.2.2.1 ≤ i.2.2 ∧ a.2.2.2.2 ≤ i.2.2) :
    (bitEncode w).length ≤ (bitEncode i).length * (18 * (bitEncode i).length + 9) := by
  have hn : w.length ≤ (bitEncode i).length := by
    rw [← hl, numJobs, PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    have := PolyRaw.length_le_encode_list i.2.1
    omega
  refine (PolyRaw.length_encode_list_le w (9 * (bitEncode i).length + 4) ?_).trans
    (Nat.mul_le_mul hn (by omega))
  intro a ha
  obtain ⟨hs, ht, hu, hv, hw⟩ := h a ha
  have := PolyRaw.length_encode_nat_mono hs
  have := PolyRaw.length_encode_nat_mono ht
  have := PolyRaw.length_encode_nat_mono hu.le
  have := PolyRaw.length_encode_nat_mono hv
  have := PolyRaw.length_encode_nat_mono hw
  simp only [PolyRaw.length_encode_prod]
  omega

/-- **BOUNDED PARALLEL-BATCHING TOTAL COMPLETION TIME WITH RELEASE DATES
(`1|p-batch;r_i;b<n|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem boundedParallelBatchingReleaseCompletion_mem_NP :
    boundedParallelBatchingReleaseCompletionDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cp := polyCanonical_prod c c
  have dp := polyDecodable_prod d d
  refine mem_NP_of_polyRaw
    (P := fun i : Inst => WellFormed i ∧ BoundedParallelBatchingReleaseCompletionFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list cp) c))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list dp) d))
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c cp))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d dp))))
    ?_ polyCheck (fun _ _ h => sound (check_iff.mp h))
    (Polynomial.X * (Polynomial.C 18 * Polynomial.X + Polynomial.C 9)) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [boundedParallelBatchingReleaseCompletionDec, hx]
  · rintro i ⟨hi, hf⟩
    obtain ⟨w, hv, hb⟩ := complete hi hf
    exact ⟨w, check_iff.mpr hv, by simpa using short hv.2.1 hb⟩

end MetaMathlibExt.Complexity.NPComplete.BoundedParallelBatchingReleaseCompletion
