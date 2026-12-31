/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Fin.Basic

/-!
# Membership of two-machine total completion time with release dates in NP

The checker takes a decoded list of jobs (length and release date), a bound and a list of
rows (start, finish, machine and running total of completion times), all with natural number
entries. It requires positive job lengths, a positive bound and one row per job in input order.
If the checker accepts, each finish time is positive and the adjacent-row checks add it to the
previous total, starting from zero. The totals therefore increase strictly, so the overlap
check can distinguish even identical jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion

open TotalCompletionTimeWithReleaseTimes (TotalCompletionTimeWithReleaseTimesInstance Task
  taskLength releaseTime WellFormed)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := TotalCompletionTimeWithReleaseTimesInstance
public abbrev Row := ℕ × ℕ × ℕ × ℕ
@[expose] public def pad : Row := (0, 0, 0, 0)
@[expose] public def total (r : Row) := r.2.2.2

private def fits (k : ℕ) (job : ℕ × ℕ) (r : Row) : Bool :=
  decide (0 < job.1) && !decide (r.1 < job.2) && decide (r.1 + job.1 = r.2.1) &&
    decide (r.2.2.1 < 2) && !decide (k < total r)

private def compatible (a b : Row) : Bool :=
  decide (total a = total b) || !decide (a.2.2.1 = b.2.2.1) ||
    !decide (b.1 < a.2.1) || !decide (a.1 < b.2.1)

-- Only the trailing pad can have finish time zero after the local checks.
private def follows (a b : Row) : Bool :=
  decide (b.2.1 = 0) || decide (total a + b.2.1 = total b)

private def check (i : Input) (rs : List Row) : Bool :=
  decide (0 < i.2) && (decide (i.1.length = rs.length) &&
    (i.1.zip rs).all fun p => fits i.2 p.1 p.2) &&
    ((pad :: rs).zip (rs ++ [pad])).all (fun p => follows p.1 p.2) &&
    rs.all fun a => rs.all (compatible a)

public theorem allZip {α β : Type} {n : ℕ} (a : Fin n → α) (b : Fin n → β)
    (p : α → β → Bool) :
    ((List.ofFn a).zip (List.ofFn b)).all (fun x => p x.1 x.2) = true ↔
      ∀ t, p (a t) (b t) = true := by
  have hz : (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun t => (a t, b t)) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_zip, List.getElem_ofFn]
  simp [hz, List.all_eq_true, List.mem_ofFn]

@[expose] public def padded {n : ℕ} (r : Fin n → Row) : Fin (n + 1) → Row := Fin.cons pad r

private theorem check_iff (i : Input) (r : Task i → Row) :
    check i (List.ofFn r) = true ↔
      0 < i.2 ∧ (∀ t, fits i.2 (i.1.get t) (r t) = true) ∧
      (∀ t, follows (padded r t.castSucc) (r t) = true) ∧
      ∀ t u, compatible (r t) (r u) = true := by
  have hj := allZip i.1.get r (fits i.2)
  rw [List.ofFn_get] at hj
  have hs : List.ofFn (Fin.snoc r pad : Fin (i.1.length + 1) → Row) = List.ofFn r ++ [pad] := by
    rw [List.ofFn_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  have hl := allZip (padded r) (Fin.snoc r pad) follows
  rw [hs, Fin.forall_fin_succ'] at hl
  simp only [padded, List.ofFn_cons, Fin.snoc_last, Fin.snoc_castSucc] at hl
  have hpad (a : Row) : follows a pad = true := rfl
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, hj, hl, hpad,
    and_true, true_and, and_assoc]
  simp [List.all_eq_true, List.mem_ofFn, padded]

private theorem fits_iff (i : Input) (t : Task i) (a : Row) :
    fits i.2 (i.1.get t) a = true ↔
      0 < taskLength i t ∧ releaseTime i t ≤ a.1 ∧ a.1 + taskLength i t = a.2.1 ∧
        a.2.2.1 < 2 ∧ total a ≤ i.2 := by
  simp [fits, taskLength, releaseTime, and_assoc]

@[expose] public def partialCost {n : ℕ} (c : Fin n → ℕ) (j : Fin (n + 1)) : ℕ :=
  ((List.ofFn c).take j.val).sum

public theorem partialCost_step {n : ℕ} (c : Fin n → ℕ) (j : Fin n) :
    partialCost c j.succ = partialCost c j.castSucc + c j := by
  unfold partialCost
  rw [Fin.val_succ, Fin.val_castSucc, List.sum_take_succ _ _ (by simp), List.getElem_ofFn]

private theorem sound (i : Input) (r : Task i → Row) (h : check i (List.ofFn r) = true) :
    WellFormed i ∧ TwoProcessorReleaseTotalCompletionFeasible i := by
  obtain ⟨hk, hf, hl, hp⟩ := (check_iff i r).mp h
  simp only [fits_iff] at hf
  let c := fun t => (r t).1 + taskLength i t
  let s := fun j => total (padded r j)
  have step (t : Task i) : s t.succ = s t.castSucc + c t := by
    have he := hl t
    obtain ⟨ht, _, hc, _, _⟩ := hf t
    simp only [follows, Bool.or_eq_true, decide_eq_true_eq] at he
    simp only [s, padded, Fin.cons_succ, c, hc]
    exact (he.resolve_left (by omega)).symm
  have inc : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun t => by
    rw [step]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (hf t).1)
  have cost (j : Fin (i.1.length + 1)) : s j = partialCost c j := by
    induction j using Fin.induction with
    | zero => simp [s, padded, pad, total, partialCost]
    | succ t ih => rw [step, ih, partialCost_step]
  refine ⟨⟨?_, hk⟩, fun t => (r t).1, fun t => ⟨(r t).2.2.1, (hf t).2.2.2.1⟩,
    ?_, fun t => (hf t).2.1, ?_⟩
  · intro x hx
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hx
    exact (hf t).1
  · intro t u hne hm
    have hd : total (r t) ≠ total (r u) := by
      have hn := inc.injective.ne (show t.succ ≠ u.succ by simpa)
      simpa [s, padded] using hn
    have he : (r t).2.2.1 = (r u).2.2.1 := congrArg Fin.val hm
    rw [(hf t).2.2.1, (hf u).2.2.1]
    simpa [compatible, hd, he] using hp t u
  · have bound (j : Fin (i.1.length + 1)) : s j ≤ i.2 := by
      cases j using Fin.cases with
      | zero => exact Nat.zero_le _
      | succ t => simpa [s, padded] using (hf t).2.2.2.2
    have hb := bound (Fin.last i.1.length)
    rw [cost] at hb
    simpa [partialCost, List.take_of_length_le, Fin.sum_ofFn, c] using hb

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : TwoProcessorReleaseTotalCompletionFeasible i) :
    ∃ r : Task i → Row, check i (List.ofFn r) = true := by
  obtain ⟨σ, μ, hd, hr, hb⟩ := hf
  let c := fun t => σ t + taskLength i t
  let r := fun t => (σ t, c t, (μ t).val, partialCost c t.succ)
  refine ⟨r, (check_iff i r).mpr ⟨hw.2, ?_, ?_, ?_⟩⟩
  · intro t
    refine (fits_iff i t _).mpr ⟨hw.1 _ (List.get_mem _ _), hr t, rfl, (μ t).isLt, ?_⟩
    have hle := (List.take_sublist t.succ.val (List.ofFn c)).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [Fin.sum_ofFn] at hle
    exact hle.trans hb
  · have hprev (j : Fin (i.1.length + 1)) : total (padded r j) = partialCost c j := by
      cases j using Fin.cases with
      | zero => simp [padded, pad, total, partialCost]
      | succ t => simp [padded, total, r]
    intro t
    rw [follows, Bool.or_eq_true]
    right
    rw [decide_eq_true_eq, hprev]
    exact (partialCost_step c t).symm
  · intro t u
    by_cases h : t = u
    · simp [compatible, h]
    by_cases hm : μ t = μ u
    · simpa [compatible, r, hm, c, or_assoc] using
        (show total (r t) = total (r u) ∨ c t ≤ σ u ∨ c u ≤ σ t from Or.inr (hd t u h hm))
    · have hn : (μ t).val ≠ (μ u).val := fun he => hm (Fin.ext he)
      simp [compatible, r, hn]

/-! ### Verification on the given encodings -/

public abbrev Bits := List Bool

public theorem decode_snoc_pad {w : Bits} {rs : List Row} (h : bitDecode w = some rs) :
    bitDecode (w ++ delimit (bitEncode pad)) = some (rs ++ [pad]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : w ++ delimit (bitEncode pad) = ((bs ++ [bitEncode pad]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = some _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp [List.mapM_cons, bitDecode_bitEncode]

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck : PolyRaw (fun z : Input × List Row => check z.1 z.2) := by
  unfold check fits follows compatible total
  fun_prop

/-! ### The size of the canonical certificate -/

public theorem rows_length (k : ℕ) (rs : List Row)
    (h : ∀ r ∈ rs, r.1 ≤ k ∧ r.2.1 ≤ k ∧ r.2.2.1 ≤ k ∧ total r ≤ k) :
    (bitEncode rs).length ≤ rs.length * (14 * k.size + 7) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨⟨ha, hb, hc, hd⟩, ht⟩ := h
    specialize ih ht
    change (delimit (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode (total r)))) ++ bitEncode rs).length ≤ _
    rw [List.length_cons, Nat.succ_mul]
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size ha
    have := Nat.size_le_size hb
    have := Nat.size_le_size hc
    have := Nat.size_le_size hd
    omega

private theorem short {i : Input} (r : Task i → Row) (h : check i (List.ofFn r) = true) :
    (bitEncode (List.ofFn r)).length ≤ (bitEncode i).length * (14 * (bitEncode i).length + 7) := by
  refine (rows_length i.2 _ ?_).trans ?_
  · intro a ha
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨hpos, hf, hl, _⟩ := (check_iff i r).mp h
    obtain ⟨ht, _, hc, hm, hb⟩ := (fits_iff i t _).mp (hf t)
    have he := hl t
    simp only [follows, Bool.or_eq_true, decide_eq_true_eq] at he
    omega
  · rw [List.length_ofFn, PolyRaw.encode_prod i, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    have := PolyRaw.length_le_encode_list i.1
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **TWO PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME `P2|r_i|ΣC_i` belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorReleaseTotalCompletion_mem_NP :
    twoProcessorReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i : Input => WellFormed i ∧
        TwoProcessorReleaseTotalCompletionFeasible i)
      (polyCanonical_prod (polyCanonical_list cp) cn)
      (polyDecodable_prod (polyDecodable_list dp) dn)
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cp)))
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp)))
      ?_ polyCheck ?_ (X * (C 14 * X + C 7)) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [twoProcessorReleaseTotalCompletionDec, hx]
  · intro i rs hc
    have hn : i.1.length = rs.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc.1.1.2.1
    obtain ⟨r, rfl⟩ : ∃ r : Task i → Row, rs = List.ofFn r := by
      refine ⟨fun t => rs.get (Fin.cast hn t), ?_⟩
      exact List.ext_getElem (by simpa using hn.symm) (by intros; simp)
    exact sound i r hc
  · rintro i ⟨hw, hf⟩
    obtain ⟨r, hr⟩ := complete hw hf
    exact ⟨List.ofFn r, hr, by simpa using short r hr⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorReleaseTotalCompletion
