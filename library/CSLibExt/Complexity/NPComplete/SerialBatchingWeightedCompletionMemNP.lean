/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Forall2

/-!
# Serial batching with weighted completion times is in NP

With positive setup time, use setup start times as batch labels. In a schedule meeting
the budget $K$, every job that finishes after $K$ has weight zero. Group these jobs into
a single final batch starting at $K + 1$. This bounds the labels even with arbitrary idle time.

For each job the witness lists the processing times contributing to its batch, padded
with zeros at the other positions. The verifier pairs jobs with entries, checks the
contributions and the separation of batches, and compares the sum of the recorded
weighted charges with the budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := SerialBatchingWeightedCompletionInstance

private theorem bounded_starts {i : Instance} (hs : WellFormed i)
    (hf : SerialBatchingWeightedCompletionFeasible i) :
    ∃ t : Fin (numJobs i) → ℕ, (∀ j, t j ≤ i.2.2 + 1) ∧ IsBatchSchedule i t id ∧
      ∑ j, weight i j * completion i t id j ≤ i.2.2 := by
  obtain ⟨b, S, h, hc⟩ := hf
  let c := completion i b S
  let t := fun j => if c j ≤ i.2.2 then S (b j) else i.2.2 + 1
  have lt (j) : S (b j) < c j := by
    unfold WellFormed at hs
    unfold c completion batchCompletion
    omega
  have before (j k) (hj : S (b j) ≤ S (b k)) (hne : b j ≠ b k) : c j ≤ S (b k) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h j k hlt
    · exact False.elim ((lt k).not_ge ((h k j hgt).trans hj))
  have bound (j) : t j ≤ i.2.2 + 1 := by
    have := lt j
    unfold t
    split <;> omega
  have same (j) (hj : c j ≤ i.2.2) : completion i t id j = c j := by
    have eq (k) : t k = t j ↔ b k = b j := by
      constructor
      · intro he
        have e : S (b k) = S (b j) := by
          have := lt j
          simp only [t, ite_eq_left hj] at he
          split at he <;> omega
        by_contra hn
        exact (lt k).not_ge ((before k j e.le hn).trans e.ge)
      · intro e
        simp only [t, c, completion, e]
    simp only [c, completion, batchCompletion, id_eq, Finset.sum_filter, eq]
    rw [show t j = S (b j) from ite_eq_left hj]
  refine ⟨t, bound, ?_, le_trans (Finset.sum_le_sum ?_) hc⟩
  · intro j k hjk
    have hj : c j ≤ i.2.2 := by
      by_contra hn
      exact hjk.not_ge (by simpa only [t, ite_eq_right hn] using bound k)
    change completion i t id j ≤ t k
    rw [same j hj]
    by_cases hk : c k ≤ i.2.2
    · simp only [t, ite_eq_left hj, ite_eq_left hk] at hjk ⊢
      exact before j k hjk.le (fun e => hjk.ne (congrArg S e))
    · simpa only [t, ite_eq_right hk] using Nat.le_succ_of_le hj
  · intro j _
    by_cases hw : weight i j = 0
    · simp [hw]
    have hj : c j ≤ i.2.2 := (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)).trans
      ((Finset.single_le_sum (f := fun k => weight i k * c k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans hc)
    rw [same j hj]

-- The four fields are setup start, processing time, weighted charge and batch contributions.
private abbrev Entry := ℕ × ℕ × ℕ × List ℕ
private abbrev Witness := List Entry × List ℕ

private def part (t : ℕ) (e : Entry) := if e.1 = t then e.2.1 else 0

private def endTime (s : ℕ) (e : Entry) := e.1 + s + e.2.2.2.sum

private abbrev accounts (s : ℕ) (es : List Entry) (job : ℕ × ℕ) (e : Entry) : Prop :=
  e.2.1 = job.1 ∧ e.2.2.1 = job.2 * endTime s e ∧
    (∀ d ∈ es, e.1 < d.1 → endTime s e ≤ d.1) ∧ es.map (part e.1) = e.2.2.2

private def accepts (i : Instance) (w : Witness) : Bool :=
  decide (0 < i.1 ∧ (i.2.1.length = w.1.length ∧
    ∀ p ∈ i.2.1.zip w.1, accounts i.1 w.1 p.1 p.2) ∧
    w.1.map (fun e => e.2.2.1) = w.2 ∧ w.2.sum ≤ i.2.2)

private theorem accepts_iff {i : Instance} {w : Witness} :
    accepts i w = true ↔ WellFormed i ∧ List.Forall₂ (accounts i.1 w.1) i.2.1 w.1 ∧
      w.1.map (fun e => e.2.2.1) = w.2 ∧ w.2.sum ≤ i.2.2 := by
  simp only [accepts, decide_eq_true_eq, WellFormed, List.forall₂_iff_zip, Prod.forall]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem verifier_time : PolyRaw (fun z : Instance × Witness => accepts z.1 z.2) := by
  unfold accepts accounts endTime part
  simp only [↓Bool.decide_and, ↓List.decide_forall_mem, decide_implies, dite_eq_ite]
  fun_prop

private theorem indexed_accounts {i : Instance} {f : Fin (numJobs i) → Entry} :
    List.Forall₂ (accounts i.1 (List.ofFn f)) i.2.1 (List.ofFn f) ↔
      ∀ j, accounts i.1 (List.ofFn f) (i.2.1.get j) (f j) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hl, h⟩ ⟨j, hj⟩
    simpa using h j hj (hl ▸ hj)
  · intro h
    refine ⟨by simp [numJobs], fun j hj _ => ?_⟩
    simpa using h ⟨j, hj⟩

private theorem schedule_of_accepts {i : Instance} {w : Witness} (h : accepts i w = true) :
    WellFormed i ∧ SerialBatchingWeightedCompletionFeasible i := by
  obtain ⟨es, costs⟩ := w
  simp only [accepts_iff] at h
  obtain ⟨hs, ha, rfl, hb⟩ := h
  let f : Fin (numJobs i) → Entry := fun j => es.get (j.cast ha.length_eq)
  have he : es = List.ofFn f := (List.ofFn_get es).symm.trans
    (List.ofFn_congr ha.length_eq.symm es.get)
  rw [he] at ha hb
  have hj := indexed_accounts.mp ha
  let t := fun j => (f j).1
  have hend (j) : endTime i.1 (f j) = completion i t id j := by
    unfold endTime
    rw [← (hj j).2.2.2, List.map_ofFn, List.sum_ofFn]
    simp only [completion, batchCompletion, Finset.sum_filter, Function.comp_apply, part, t,
      id_eq, fun k => (hj k).1, proc]
  refine ⟨hs, t, id, ?_, ?_⟩
  · intro j k hlt
    change completion i t id j ≤ t k
    rw [← hend]
    exact (hj j).2.2.1 (f k) (List.mem_ofFn.mpr ⟨k, rfl⟩) hlt
  · rw [List.map_ofFn, List.sum_ofFn] at hb
    simpa only [Function.comp_apply, fun j => (hj j).2.1, hend, weight] using hb

private def charges (i : Instance) (t : Fin (numJobs i) → ℕ) (j : Fin (numJobs i)) :=
  weight i j * completion i t id j

private def entries (i : Instance) (t : Fin (numJobs i) → ℕ) (j : Fin (numJobs i)) : Entry :=
  (t j, proc i j, charges i t j, List.ofFn fun k => if t k = t j then proc i k else 0)

private def recordSchedule (i : Instance) (t : Fin (numJobs i) → ℕ) : Witness :=
  (List.ofFn (entries i t), List.ofFn (charges i t))

private theorem accepts_record {i : Instance} {t : Fin (numJobs i) → ℕ} (hs : WellFormed i)
    (ht : IsBatchSchedule i t id) (hb : ∑ j, charges i t j ≤ i.2.2) :
    accepts i (recordSchedule i t) = true := by
  rw [accepts_iff]
  refine ⟨hs, indexed_accounts.mpr ?_, ?_, by simpa [recordSchedule, List.sum_ofFn] using hb⟩
  · intro j
    have he : endTime i.1 (entries i t j) = completion i t id j := by
      simp [endTime, entries, completion, batchCompletion, Finset.sum_filter, List.sum_ofFn]
    refine ⟨rfl, by rw [he]; rfl, ?_, ?_⟩
    · intro d hd hlt
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
      rw [he]
      exact ht j k hlt
    · rw [List.map_ofFn]
      rfl
  · simp only [recordSchedule, List.map_ofFn]
    rfl

/-! ### Size of the record for starts at most $K + 1$ and total charge at most $K$ -/

open Polynomial

private noncomputable def allowance : Polynomial ℕ :=
  let field := 2 * (X + 2) + 1
  let row := 3 * field + X * field
  2 * (X * (2 * row + 1)) + 1 + X * field

open PolyRaw in
private theorem record_size {i : Instance} {t : Fin (numJobs i) → ℕ}
    (ht : ∀ j, t j ≤ i.2.2 + 1) (hb : ∑ j, charges i t j ≤ i.2.2) :
    (bitEncode (recordSchedule i t)).length ≤ allowance.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  let m := n + 2
  let d := 2 * m + 1
  have hjobs := (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have hn : numJobs i ≤ n := (length_le_encode_list _).trans hjobs
  have hk := (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hp (j) : (bitEncode (proc i j)).length ≤ m :=
    (length_encode_fst_le _).trans ((length_encode_mem_le (i.2.1.get_mem j)).trans
      (hjobs.trans (Nat.le_add_right _ 2)))
  have hs (j) : (bitEncode (t j)).length ≤ m := by
    refine (length_encode_nat_mono (ht j)).trans ((length_encode_add_le _ _).trans ?_)
    change (bitEncode i.2.2).length + 1 + 1 ≤ n + 2
    omega
  have hc (j) : (bitEncode (charges i t j)).length ≤ m :=
    (length_encode_nat_mono ((Finset.single_le_sum (f := charges i t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans hb)).trans (hk.trans (Nat.le_add_right _ 2))
  have vec {α : Type} [BitstringEncoding α] (f : Fin (numJobs i) → α) (B : ℕ)
      (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
      (bitEncode (List.ofFn f)).length ≤ n * (2 * B + 1) := by
    refine (length_encode_list_le _ B ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hf j
    · simpa only [List.length_ofFn] using hn
  have row (j) : (bitEncode (entries i t j)).length ≤ 3 * d + n * d := by
    have hv := vec (fun k => if t k = t j then proc i k else 0) m (by
      intro k
      split
      · exact hp k
      · simp)
    simp only [entries, length_encode_prod, d]
    have hstart := hs j
    have hproc := hp j
    have hcharge := hc j
    omega
  rw [recordSchedule, length_encode_prod]
  simp only [allowance, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (vec _ _ row)) 1) (vec _ _ hc)

/-- **SERIAL-BATCHING TOTAL WEIGHTED COMPLETION TIME belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem serialBatchingWeightedCompletion_mem_NP :
    serialBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ce : PolyCanonical Entry :=
    polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_list c)))
  have de : PolyDecodable Entry :=
    polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_list d)))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SerialBatchingWeightedCompletionFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c c)) c))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d)) d))
    (polyCanonical_prod (polyCanonical_list ce) (polyCanonical_list c))
    (polyDecodable_prod (polyDecodable_list de) (polyDecodable_list d))
    ?_ verifier_time (fun _ _ => schedule_of_accepts) allowance ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [serialBatchingWeightedCompletionDec, hx]
  · rintro i ⟨hs, hf⟩
    obtain ⟨t, ht, h, hb⟩ := bounded_starts hs hf
    exact ⟨recordSchedule i t, accepts_record hs h hb, record_size ht hb⟩

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion
