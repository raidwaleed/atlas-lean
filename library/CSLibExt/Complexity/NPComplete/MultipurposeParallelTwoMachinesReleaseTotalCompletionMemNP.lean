/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Inst := MultipurposeParallelTwoMachinesReleaseTotalCompletionInstance

/-- A certificate row: a machine and a start, then a completion time and the running total of the
completion times. -/
private abbrev Row := Prod (ℕ × ℕ) (ℕ × ℕ)

/-- The row that closes the running totals. Its machine is `0`, which the test rejects in the row
of a job. -/
private def stop : Row := ((0, 0), 0, 0)

/-- A row against the operation `(p, μ)` of its job, with `m` machines: the machines of `μ` lie in
`{1, …, m}`, the row's machine is one of them, and the completion is the start plus `p`. -/
private def opFits (m : ℕ) (r : Row) (o : ℕ × List ℕ) : Bool :=
  o.2.all (fun M => decide (0 < M) && !decide (m < M)) &&
    o.2.any (fun M => decide (M = r.1.1)) && decide (r.1.2 + o.1 = r.2.1)

/-- A row against its job, with `m` machines and the bound `K`: the job has one operation, which
the row fits, and the running total is at most `K`. -/
private def jobFits (m K : ℕ) (job : List (ℕ × List ℕ)) (r : Row) : Bool :=
  decide (job.length = 1) && job.all (opFits m r) && !decide (K < r.2.2)

/-- Consecutive rows: the second adds its completion time to the first's running total, unless it
is on machine `0`, as `stop` is. -/
private def adds (a b : Row) : Bool :=
  decide (b.1.1 = 0) || decide (a.2.2 + b.2.1 = b.2.2)

/-- Both rows have positive length, and their intervals from start to completion meet. -/
private def overlap (a b : Row) : Bool :=
  decide (a.1.2 < a.2.1) && decide (b.1.2 < b.2.1) && decide (b.1.2 < a.2.1) &&
    decide (a.1.2 < b.2.1)

/-- Two rows with different running totals on one machine do not overlap. -/
private def apart (a b : Row) : Bool :=
  decide (a.2.2 = b.2.2) || !decide (a.1.1 = b.1.1) || !overlap a b

-- `List.all₂` does not reduce across the module boundary in the executable examples.
private def lockstep {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β) : Bool :=
  decide (as.length = bs.length) && (as.zip bs).all fun p => f p.1 p.2

private theorem lockstep_eq {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β) :
    lockstep f as bs = List.all₂ f as bs := by
  rw [Bool.eq_iff_iff, List.all₂_eq_true, List.forall₂_iff_zip]
  simp [lockstep, List.all_eq_true]

/-- The verifier's test on a decoded instance and a decoded list of rows. -/
private def test (i : Inst) (rs : List Row) : Bool :=
  decide (i.1.1 = 2) && lockstep (jobFits i.1.1 i.1.2.2) i.1.2.1 rs &&
    lockstep (fun q b => !decide (b.1.2 < q)) i.2 rs &&
    lockstep adds (stop :: rs) (rs ++ [stop]) && rs.all fun a => rs.all (apart a)

/-! ### The test on decoded rows -/

/-- With one operation per job, the operations are the jobs. -/
private def opEquiv {i : Inst} (h : ∀ job ∈ i.1.2.1, job.length = 1) :
    ((j : Fin i.1.2.1.length) × Fin (i.1.2.1.get j).length) ≃ Fin i.1.2.1.length := by
  letI uniqueSlot : ∀ j : Fin i.1.2.1.length, Unique (Fin (i.1.2.1.get j).length) := fun j => by
    rw [h _ (List.get_mem _ j)]
    infer_instance
  exact Equiv.sigmaUnique _ _

/-- The facts that the running-total test gives, one adjacent pair at a time. -/
private theorem adds_at {n : ℕ} (r : Fin n → Row)
    (h : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true)
    (k : ℕ) (hk : k < n) :
    adds ((stop :: List.ofFn r)[k]'(by simp; omega)) (r ⟨k, hk⟩) = true := by
  have e : (List.ofFn r ++ [stop])[k]'(by simp; omega) = r ⟨k, hk⟩ := by
    rw [List.getElem_append_left (by simpa using hk), List.getElem_ofFn]
  have := (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp h)).2 k (by simp; omega)
    (by simp; omega)
  simpa [e] using this

/-- The running totals of rows that pass the test are the prefix sums of their completion
times. -/
private theorem total_eq {n : ℕ} (r : Fin n → Row) (hm : ∀ j, (r j).1.1 ≠ 0)
    (h : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true) :
    ∀ (k : ℕ) (hk : k < n),
      (r ⟨k, hk⟩).2.2 = ((List.ofFn fun j => (r j).2.1).take (k + 1)).sum := by
  have step (k : ℕ) (hk : k < n) :
      ((stop :: List.ofFn r)[k]'(by simp; omega)).2.2 + (r ⟨k, hk⟩).2.1 = (r ⟨k, hk⟩).2.2 := by
    have := adds_at r h k hk
    simp only [adds, Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left (hm _)
  intro k hk
  induction k with
  | zero =>
    have h₀ := step 0 hk
    rw [List.sum_take_succ _ _ (by simpa using hk)]
    simp only [List.getElem_cons_zero, stop, zero_add] at h₀
    simp [h₀]
  | succ k ih =>
    have h₁ := step (k + 1) hk
    rw [List.sum_take_succ _ _ (by simpa using hk), ← ih (by omega)]
    simp only [List.getElem_cons_succ, List.getElem_ofFn] at h₁
    simp [h₁]

/-- Running totals grow by at least the later row's completion time. -/
private theorem total_lt {n : ℕ} (r : Fin n → Row) (hm : ∀ j, (r j).1.1 ≠ 0)
    (h : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true)
    {j j' : Fin n} (hj : j < j') (hpos : 0 < (r j').2.1) : (r j).2.2 < (r j').2.2 := by
  have hsum := List.sum_take_succ (List.ofFn fun j => (r j).2.1) j' (by simp)
  have hle : ((List.ofFn fun j => (r j).2.1).take (j + 1)).sum ≤
      ((List.ofFn fun j => (r j).2.1).take j').sum :=
    ((List.take_prefix_take_left (by omega)).sublist).sum_le_sum fun _ _ => Nat.zero_le _
  rw [total_eq r hm h j j.isLt, total_eq r hm h j' j'.isLt]
  simp only [List.getElem_ofFn, Fin.eta] at hsum
  omega

private theorem feasible_of_test (i : Inst) (r : Fin i.1.2.1.length → Row)
    (hc : test i (List.ofFn r) = true) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i := by
  simp only [test, lockstep_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hm, hjobs⟩, hrel⟩, hchain⟩, hpairs⟩ := hc
  have hlen : i.2.length = i.1.2.1.length := by
    simpa using (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hrel)).1
  have hfit (j : Fin i.1.2.1.length) : jobFits i.1.1 i.1.2.2 i.1.2.1[j.val] (r j) = true := by
    simpa using (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hjobs)).2 j j.isLt (by simp)
  have hrel' (j : Fin i.1.2.1.length) : i.2[j.val]'(hlen.symm ▸ j.isLt) ≤ (r j).1.2 := by
    simpa using
      (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hrel)).2 j (hlen.symm ▸ j.isLt)
        (by simp)
  simp only [jobFits, opFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, hm] at hfit
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    at hpairs
  have hone (job) (hjob : job ∈ i.1.2.1) : job.length = 1 := by
    obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    exact (hfit j).1.1
  -- The checks on the operation of job `j`.
  have hop (j : Fin i.1.2.1.length) (o) (ho : o ∈ i.1.2.1.get j) :
      (∀ M ∈ o.2, 0 < M ∧ M ≤ 2) ∧ (r j).1.1 ∈ o.2 ∧ (r j).1.2 + o.1 = (r j).2.1 := by
    obtain ⟨⟨-, hall⟩, -⟩ := hfit j
    obtain ⟨⟨hμ, M, hM, hMr⟩, hadd⟩ := hall o ho
    exact ⟨hμ, hMr ▸ hM, hadd⟩
  have hmach (j : Fin i.1.2.1.length) : (r j).1.1 ≠ 0 := by
    have hj : 0 < (i.1.2.1.get j).length := by rw [hone _ (List.get_mem _ _)]; exact Nat.one_pos
    obtain ⟨hμ, hM, -⟩ := hop j _ (List.getElem_mem hj)
    exact (hμ _ hM).1.ne'
  have hfin (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
      (r j).1.2 + ((i.1.2.1.get j).get k).1 = (r j).2.1 := (hop j _ (List.get_mem _ k)).2.2
  refine ⟨⟨⟨hm, fun job hjob => List.ne_nil_of_length_pos (by rw [hone job hjob]; exact
    Nat.one_pos), fun job hjob o ho => ?_, fun job hjob o ho M hM => ?_⟩, hone, hlen⟩, ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    exact List.ne_nil_of_mem (hop j o ho).2.1
  · obtain ⟨j, rfl⟩ := List.get_of_mem hjob
    have := (hop j o ho).1 M hM
    rw [hm]
    omega
  refine ⟨fun t => (r t.1).1.1, fun t => (r t.1).1.2, ⟨fun t => (hop t.1 _ (List.get_mem _ _)).2.1,
    fun t t' hne heq hp hp' => ?_, fun j k k' hk => ?_⟩, fun t => ?_, ?_⟩
  · -- Distinct positive-length operations have different jobs and running totals.
    have hjj : t.1 ≠ t'.1 := (opEquiv hone).injective.ne hne
    have hf := hfin t.1 t.2
    have hf' := hfin t'.1 t'.2
    have ht := lt_of_lt_of_eq (Nat.lt_add_of_pos_right hp) hf
    have ht' := lt_of_lt_of_eq (Nat.lt_add_of_pos_right hp') hf'
    have htot : (r t.1).2.2 ≠ (r t'.1).2.2 := by
      rcases lt_or_gt_of_ne hjj with hlt | hlt
      · exact (total_lt r hmach hchain hlt ((Nat.zero_le _).trans_lt ht')).ne
      · exact (total_lt r hmach hchain hlt ((Nat.zero_le _).trans_lt ht)).ne'
    have hap := hpairs (t.1) (t'.1)
    simp only [apart, overlap, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at hap
    beta_reduce at heq ⊢
    refine Or.imp hf.le.trans hf'.le.trans ?_
    omega
  · have h1 := hone _ (List.get_mem i.1.2.1 j)
    have := k'.isLt
    omega
  · rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact t.1.isLt)]
    exact hrel' t.1
  · refine (Fintype.sum_equiv (opEquiv hone) _ (fun j => (r j).2.1)
      (fun t => hfin t.1 t.2)).le.trans ?_
    rcases Nat.eq_zero_or_pos i.1.2.1.length with hn | hn
    · simp [hn]
    · have hlast := total_eq r hmach hchain _ (Nat.sub_lt hn Nat.one_pos)
      rw [Nat.sub_add_cancel hn, List.take_of_length_le (by simp), List.sum_ofFn] at hlast
      rw [← hlast]
      exact (hfit _).2

private theorem test_of_feasible {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i) :
    ∃ r : Fin i.1.2.1.length → Row, test i (List.ofFn r) = true := by
  obtain ⟨⟨hm, -, -, hM⟩, hone, hlen⟩ := hw
  obtain ⟨a, σ, ⟨helig, hdisj, -⟩, hrel, hsum⟩ := hf
  let e := (opEquiv hone).symm
  let job (j : Fin i.1.2.1.length) := (i.1.2.1.get j).get (e j).2
  let finish (j : Fin i.1.2.1.length) := σ (e j) + (job j).1
  let r (j : Fin i.1.2.1.length) : Row :=
    ((a (e j), σ (e j)), finish j, ((List.ofFn finish).take (j.val + 1)).sum)
  have htot : (List.ofFn finish).sum ≤ i.1.2.2 := by
    rw [List.sum_ofFn]
    rw [← e.sum_comp] at hsum
    exact hsum
  refine ⟨r, ?_⟩
  have hjobs : List.all₂ (jobFits i.1.1 i.1.2.2) i.1.2.1 (List.ofFn r) = true := by
    refine (List.all₂_eq_true _ _).mpr (List.forall₂_iff_get.mpr ⟨by simp, fun k hk _ => ?_⟩)
    suffices key : jobFits i.1.1 i.1.2.2 (i.1.2.1.get ⟨k, hk⟩) (r ⟨k, hk⟩) = true by
      simpa using key
    generalize (⟨k, hk⟩ : Fin i.1.2.1.length) = j
    have h1 := hone _ (List.get_mem i.1.2.1 j)
    have hmem (o) (ho : o ∈ i.1.2.1.get j) : o = job j := by
      have hj : job j ∈ i.1.2.1.get j := List.get_mem _ _
      obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp h1
      simp only [hv, List.mem_singleton] at ho hj
      exact ho.trans hj.symm
    have hel : a (e j) ∈ (job j).2 := helig (e j)
    have hle := ((List.take_sublist (j.val + 1) (List.ofFn finish)).sum_le_sum
      fun _ _ => Nat.zero_le _).trans htot
    simp only [jobFits, opFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨by simpa using h1, fun o ho => ?_⟩, hle⟩
    obtain rfl := hmem o ho
    refine ⟨⟨fun M hM' => ?_, ⟨_, hel, rfl⟩⟩, rfl⟩
    have := hM _ (List.get_mem i.1.2.1 j) (job j) (List.get_mem _ _) M hM'
    omega
  have hrels : List.all₂ (fun q b => !decide (b.1.2 < q)) i.2 (List.ofFn r) = true := by
    refine (List.all₂_eq_true _ _).mpr (List.forall₂_iff_get.mpr ⟨by simpa using hlen,
      fun k hk hk' => ?_⟩)
    have := hrel (e ⟨k, by simpa using hk'⟩)
    rw [show (e ⟨k, _⟩).1.val = k from rfl, List.getD_eq_getElem _ _ hk] at this
    simpa [r] using this
  have hchain : List.all₂ adds (stop :: List.ofFn r) (List.ofFn r ++ [stop]) = true := by
    refine (List.all₂_eq_true _ _).mpr (List.forall₂_iff_get.mpr ⟨by simp, fun k hk hk' => ?_⟩)
    simp only [List.length_cons, List.length_ofFn] at hk
    rw [List.get_eq_getElem, List.get_eq_getElem]
    rcases Nat.lt_or_ge k i.1.2.1.length with hkn | hkn
    · rw [List.getElem_append_left (by simpa using hkn), List.getElem_ofFn]
      simp only [adds, Bool.or_eq_true, decide_eq_true_eq]
      right
      have hs := List.sum_take_succ (List.ofFn finish) k (by simpa using hkn)
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, stop, r, zero_add, hs, List.take_zero,
          List.sum_nil, List.getElem_ofFn]
      | succ k =>
        rw [List.getElem_cons_succ, List.getElem_ofFn]
        simp only [r, hs, List.getElem_ofFn]
    · obtain rfl : k = i.1.2.1.length := by omega
      rw [List.getElem_append_right (by simp)]
      simp [adds, stop]
  have hpairs : ((List.ofFn r).all fun x => (List.ofFn r).all (apart x)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro j j'
    rcases eq_or_ne j j' with rfl | hjj
    · simp [apart]
    simp only [apart, overlap, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt, r, finish]
    by_cases hmac : a (e j) = a (e j')
    · by_cases hp : 0 < (job j).1
      · by_cases hp' : 0 < (job j').1
        · have hd : finish j ≤ σ (e j') ∨ finish j' ≤ σ (e j) :=
            hdisj _ _ (e.injective.ne hjj) hmac hp hp'
          unfold finish at hd
          omega
        · omega
      · omega
    · exact Or.inl (Or.inr hmac)
  simp only [test, lockstep_eq, hjobs, hrels, hchain, hpairs]
  simp [hm]

/-! ### Polynomial-time checks on decoded rows -/

-- Run the examples with the same pair decoding as `mem_NP_of_polyRaw`.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst × List Row) (delimit q.1 ++ q.2)).elim false fun z => test z.1 z.2

attribute [local fun_prop] PolyRaw.zip in
private theorem testPoly : PolyRaw (fun z : Inst × List Row => test z.1 z.2) := by
  unfold test lockstep jobFits opFits adds apart overlap
  fun_prop

/-! ### The size of the certificate -/

/-- Rows that pass the test have machines at most `2`, and starts, completion times and running
totals at most `K`. -/
private theorem row_le {i : Inst} {r : Fin i.1.2.1.length → Row} (hc : test i (List.ofFn r) = true)
    (j : Fin i.1.2.1.length) :
    (r j).1.1 ≤ 2 ∧ (r j).1.2 ≤ i.1.2.2 ∧ (r j).2.1 ≤ i.1.2.2 ∧ (r j).2.2 ≤ i.1.2.2 := by
  simp only [test, lockstep_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hm, hjobs⟩, -⟩, hchain⟩, -⟩ := hc
  have hfit (k : Fin i.1.2.1.length) : jobFits i.1.1 i.1.2.2 i.1.2.1[k.val] (r k) = true := by
    simpa using (List.forall₂_iff_get.mp ((List.all₂_eq_true _ _).mp hjobs)).2 k k.isLt (by simp)
  simp only [jobFits, opFits, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, hm] at hfit
  have hrow (k : Fin i.1.2.1.length) : 0 < (r k).1.1 ∧ (r k).1.1 ≤ 2 ∧ (r k).1.2 ≤ (r k).2.1 := by
    obtain ⟨⟨hlen, hall⟩, -⟩ := hfit k
    obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨⟨hμ, M, hM, hMr⟩, hadd⟩ := hall o (by simp [ho])
    have := hμ M hM
    omega
  have htot := total_eq r (fun k => (hrow k).1.ne') hchain j j.isLt
  have hsum := List.sum_take_succ (List.ofFn fun k => (r k).2.1) j (by simp)
  simp only [List.getElem_ofFn, Fin.eta] at hsum htot
  have hK := (hfit j).2
  have := hrow j
  omega

private theorem encode_rows_le {i : Inst} (r : Fin i.1.2.1.length → Row)
    (hc : test i (List.ofFn r) = true) :
    (bitEncode (List.ofFn r)).length ≤ (bitEncode i).length * (6 * (bitEncode i).length + 1) := by
  obtain ⟨hn, hK⟩ : i.1.2.1.length ≤ (bitEncode i).length ∧
      2 * i.1.2.2.size + 5 ≤ (bitEncode i).length := by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := PolyRaw.length_le_encode_list i.1.2.1
    omega
  refine (length_bitEncode_list_le (l := List.ofFn r) (m := 3 * (bitEncode i).length)
    fun a ha => ?_).trans (Nat.mul_le_mul (by simpa using hn) (by omega))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨h₁, h₂, h₃, h₄⟩ := row_le hc j
  have b₁ : (r j).1.1.size ≤ 2 := (Nat.size_le_size h₁).trans (by decide)
  have b₂ := Nat.size_le_size h₂
  have b₃ := Nat.size_le_size h₃
  have b₄ := Nat.size_le_size h₄
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesReleaseTotalCompletion_mem_NP :
    multipurposeParallelTwoMachinesReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  open Polynomial in
    refine mem_NP_of_polyRaw (α := Inst) (β := List Row) ?_ ?_ ?_ ?_
      (P := fun i => WellFormed i ∧ MultipurposeParallelTwoMachinesReleaseTotalCompletionFeasible i)
      (fun x => ?_) testPoly (fun i rs h => ?_) (X * (C 6 * X + 1)) (fun i hg => ?_)
  · have n := polyCanonical_nat
    have job := polyCanonical_list (polyCanonical_prod n (polyCanonical_list n))
    exact polyCanonical_prod (polyCanonical_prod n (polyCanonical_prod (polyCanonical_list job) n))
      (polyCanonical_list n)
  · have n := polyDecodable_nat
    have job := polyDecodable_list (polyDecodable_prod n (polyDecodable_list n))
    exact polyDecodable_prod (polyDecodable_prod n (polyDecodable_prod (polyDecodable_list job) n))
      (polyDecodable_list n)
  · have pair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
    exact polyCanonical_list (polyCanonical_prod pair pair)
  · have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    exact polyDecodable_list (polyDecodable_prod pair pair)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [multipurposeParallelTwoMachinesReleaseTotalCompletionDec, hx]
  · have hn : rs.length = i.1.2.1.length := by
      simp only [test, lockstep_eq, Bool.and_eq_true, List.all₂_eq_true] at h
      exact h.1.1.1.2.length_eq.symm
    rw [← List.ofFn_get rs, List.ofFn_congr hn] at h
    exact feasible_of_test i _ h
  · obtain ⟨r, hr⟩ := test_of_feasible hg.1 hg.2
    exact ⟨List.ofFn r, hr, by simpa using encode_rows_le r hr⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesReleaseTotalCompletion
