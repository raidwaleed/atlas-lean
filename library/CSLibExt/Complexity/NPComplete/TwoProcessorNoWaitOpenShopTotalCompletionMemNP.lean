/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases

/-!
# NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i` belongs to NP

Each job carries a positive serial number, the running sum of completion times, and a pair
of start and finish times on each machine. The verifier checks each job against its entry,
checks successive entries for consistent serial numbers and running totals, and compares all
pairs of entries for machine conflicts. The serial numbers distinguish different jobs even
when they have identical processing times.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling (taskLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Times := ℕ × ℕ
private abbrev Entry := (ℕ × ℕ) × Times × Times
private abbrev Jobs := List (List ℕ)

private def sentinel : Entry := ((0, 0), (0, 0), (0, 0))

private def finish (e : Entry) : ℕ := max e.2.1.2 e.2.2.2

private def fits (K a b : ℕ) (e : Entry) : Bool :=
  decide (0 < e.1.1) && !decide (K < e.1.2) &&
  decide (e.2.1.1 + a = e.2.1.2) && decide (e.2.2.1 + b = e.2.2.2) &&
  (decide (e.2.1.2 = e.2.2.1) || decide (e.2.2.2 = e.2.1.1))

private def row (K : ℕ) (r : List ℕ) (e : Entry) : Bool :=
  decide (r.length = 2) && fits K (r.getD 0 0) (r.getD 1 0) e

-- Only the final padding entry may have serial number zero.
private def step (p q : Entry) : Bool :=
  decide (q.1.1 = 0) ||
    (decide (p.1.1 + 1 = q.1.1) && decide (p.1.2 + finish q = q.1.2))

private def apart (a b : Times) : Bool :=
  (decide (a.1 < b.1) && !decide (b.1 < a.2)) ||
  (decide (b.1 < a.1) && !decide (a.1 < b.2))

private def compatible (p q : Entry) : Bool :=
  decide (p.1.1 = q.1.1) || (apart p.2.1 q.2.1 && apart p.2.2 q.2.2)

private def check (i : OpenShopSchedulingInstance) (c : List Entry) : Bool :=
  decide (i.1 = 2) && (decide (i.2.1.length = c.length) &&
    (i.2.1.zip c).all fun z => row i.2.2 z.1 z.2) &&
  (((sentinel :: c).zip (c ++ [sentinel])).all fun z => step z.1 z.2) &&
  c.all fun p => c.all (compatible p)

/-! ### Reading the two simultaneous list scans by job index -/

private def ledger {n : ℕ} (e : Fin n → Entry) : Fin (n + 1) → Entry :=
  Fin.cons (α := fun _ => Entry) sentinel e

private theorem check_iff (J : Jobs) (K : ℕ) (e : Fin J.length → Entry) :
    check (2, J, K) (List.ofFn e) = true ↔
      (∀ j, row K (J.get j) (e j) = true) ∧
      (∀ j, step (ledger e j.castSucc) (e j) = true) ∧
      ∀ j k, compatible (e j) (e k) = true := by
  have rows : J.zip (List.ofFn e) = List.ofFn fun j => (J.get j, e j) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_zip, List.getElem_ofFn, List.get_eq_getElem]
  have shifted : (sentinel :: List.ofFn e).zip (List.ofFn e ++ [sentinel]) =
      (List.ofFn fun j => (ledger e j.castSucc, e j)) ++ [(ledger e (Fin.last _), sentinel)] := by
    have h : sentinel :: List.ofFn e = List.ofFn (ledger e) := by
      rw [List.ofFn_succ]
      simp [ledger]
    rw [h]
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      by_cases hlt : j < J.length
      · rw [List.getElem_zip, List.getElem_ofFn, List.getElem_append_left (by simpa using hlt),
          List.getElem_ofFn, List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
        rfl
      · simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at hj'
        obtain rfl : j = J.length := by omega
        rw [List.getElem_zip, List.getElem_ofFn]
        simp [List.getElem_append_right, Fin.last]
  simp only [check, rows, shifted, List.length_ofFn, decide_true, Bool.true_and,
    Bool.and_eq_true, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    List.all_eq_true, List.forall_mem_ofFn_iff]
  simp [step, sentinel, and_assoc]

private def running {n : ℕ} (f : Fin n → ℕ) (k : ℕ) := ((List.ofFn f).take k).sum

private theorem running_succ {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    running f (j.val + 1) = running f j.val + f j := by
  unfold running
  rw [List.take_succ_eq_append_getElem (by simp)]
  simp

private theorem running_total {n : ℕ} (f : Fin n → ℕ) : running f n = ∑ j, f j := by
  rw [running, List.take_of_length_le (by simp), Fin.sum_ofFn]

private theorem running_le {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : running f k ≤ ∑ j, f j := by
  rw [← Fin.sum_ofFn]
  apply Nat.le.intro (k := ((List.ofFn f).drop k).sum)
  rw [running, ← List.sum_append, List.take_append_drop]

private theorem row_iff (K : ℕ) (r : List ℕ) (e : Entry) :
    row K r e = true ↔ r.length = 2 ∧ 0 < e.1.1 ∧ e.1.2 ≤ K ∧
      e.2.1.1 + r.getD 0 0 = e.2.1.2 ∧ e.2.2.1 + r.getD 1 0 = e.2.2.2 ∧
      (e.2.1.2 = e.2.2.1 ∨ e.2.2.2 = e.2.1.1) := by
  simp [row, fits, and_assoc]

private theorem ledger_spec {J : Jobs} {K : ℕ} {e : Fin J.length → Entry}
    (hr : ∀ j, row K (J.get j) (e j) = true)
    (hs : ∀ j, step (ledger e j.castSucc) (e j) = true) (i : Fin (J.length + 1)) :
    (ledger e i).1 = (i.val, running (finish ∘ e) i.val) ∧ (ledger e i).1.2 ≤ K := by
  induction i using Fin.induction with
  | zero => simp [ledger, sentinel, running]
  | succ j ih =>
    obtain ⟨-, hp, hk, -⟩ := (row_iff _ _ _).mp (hr j)
    have h := hs j
    simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih.1,
      Fin.val_castSucc, Nat.ne_of_gt hp, false_or] at h
    rw [Fin.val_succ, running_succ]
    simp only [ledger, Fin.cons_succ, Function.comp_apply]
    exact ⟨Prod.ext h.1.symm h.2.symm, hk⟩

private theorem apart_iff (a b : Times) :
    apart a b = true ↔ (a.1 < b.1 ∧ a.2 ≤ b.1) ∨ (b.1 < a.1 ∧ b.2 ≤ a.1) := by
  simp [apart]

private theorem sup_two (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  rw [Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton]

private def operation (e : Entry) (p : Fin 2) : Times := if p = 0 then e.2.1 else e.2.2

private theorem sound_two {J : Jobs} {K : ℕ} {e : Fin J.length → Entry}
    (hc : check (2, J, K) (List.ofFn e) = true) :
    WellFormed (2, J, K) ∧ TwoProcessorNoWaitOpenShopTotalCompletionFeasible (2, J, K) := by
  obtain ⟨hr, hs, hp⟩ := (check_iff _ _ _).mp hc
  have hrow := fun j => (row_iff _ _ _).mp (hr j)
  have ht (j : Fin J.length) : (e j).1.1 = j.val + 1 := by
    simpa [ledger] using congrArg Prod.fst (ledger_spec hr hs j.succ).1
  have hsep (p : Fin 2) (j k : Fin J.length) (hne : j ≠ k) :
      apart (operation (e j) p) (operation (e k) p) = true := by
    have h := hp j k
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, ht] at h
    have ha := h.resolve_left (fun eq => hne (Fin.ext (Nat.succ.inj eq)))
    unfold operation
    split
    · exact ha.1
    · exact ha.2
  let σ := fun (p : Fin 2) (j : Fin J.length) => (operation (e j) p).1
  have hend (p : Fin 2) (j : Fin J.length) :
      σ p j + taskLength (2, J, K) p j = (operation (e j) p).2 := by
    obtain ⟨-, -, -, ha, hb, -⟩ := hrow j
    fin_cases p
    · exact ha
    · exact hb
  have htotal : (∑ j, finish (e j)) ≤ K := by
    obtain ⟨he, hk⟩ := ledger_spec hr hs (Fin.last _)
    rw [he, Fin.val_last, running_total] at hk
    exact hk
  have hnw (j : Fin J.length) : (e j).2.1.2 = (e j).2.2.1 ∨ (e j).2.2.2 = (e j).2.1.1 :=
    (hrow j).2.2.2.2.2
  refine ⟨⟨rfl, ?_⟩, σ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact List.forall_mem_iff_get.mpr fun j => (hrow j).1
  · intro p j k he
    by_contra hne
    have h := (apart_iff _ _).mp (hsep p j k hne)
    change (operation (e j) p).1 = (operation (e k) p).1 at he
    omega
  · intro p j k hlt
    rw [hend]
    have h := (apart_iff _ _).mp (hsep p k j (ne_of_apply_ne (σ p) hlt.ne))
    change (operation (e k) p).1 < (operation (e j) p).1 at hlt
    exact (h.resolve_right fun h' => hlt.not_ge h'.1.le).2
  · intro j p q hne
    rw [Set.Ico_disjoint_Ico, hend, hend]
    have h := hnw j
    change Fin 2 at p q
    fin_cases p <;> fin_cases q <;> simp [σ, operation] at hne ⊢ <;> omega
  · intro p j
    rw [hend]
    have h := (Finset.single_le_sum (f := fun k => finish (e k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans htotal
    exact le_trans (by unfold operation finish; split <;> omega) h
  · intro j
    rcases hnw j with h | h
    · exact ⟨0, 1, zero_ne_one, ((hend 0 j).trans h).symm⟩
    · exact ⟨1, 0, one_ne_zero, ((hend 1 j).trans h).symm⟩
  · simp only [sup_two, hend]
    exact htotal

private theorem sound {i : OpenShopSchedulingInstance} {c : List Entry} (h : check i c = true) :
    WellFormed i ∧ TwoProcessorNoWaitOpenShopTotalCompletionFeasible i := by
  obtain ⟨m, J, K⟩ := i
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨rfl, hl, -⟩, -⟩, -⟩ := h'
  let e := fun j : Fin J.length => c.get (j.cast hl)
  have he : List.ofFn e = c := by
    apply List.ext_getElem
    · simpa using hl
    · intro j hj hj'
      rw [List.getElem_ofFn]
      rfl
  apply sound_two (e := e)
  rwa [he]

private theorem complete {J : Jobs} {K : ℕ} (hw : WellFormed (2, J, K))
    (hf : TwoProcessorNoWaitOpenShopTotalCompletionFeasible (2, J, K)) :
    let n := (bitEncode ((2, J, K) : OpenShopSchedulingInstance)).length
    ∃ c : List Entry, check (2, J, K) c = true ∧ (bitEncode c).length ≤ n * (30 * n + 15) := by
  intro n
  obtain ⟨σ, ⟨hinj, hbefore, -, hend⟩, hnw, hsum⟩ := hf
  let op := fun (p : Fin 2) (j : Fin J.length) => (σ p j, σ p j + taskLength (2, J, K) p j)
  let cost := fun j => max (op 0 j).2 (op 1 j).2
  let e := fun j => ((j.val + 1, running cost (j.val + 1)), op 0 j, op 1 j)
  have hbound : (∑ j, cost j) ≤ K := by
    simp only [sup_two] at hsum
    exact hsum
  have hprev (j : Fin (J.length + 1)) : (ledger e j).1 = (j.val, running cost j.val) := by
    induction j using Fin.cases with
    | zero => simp [ledger, sentinel, running]
    | succ j => simp [ledger, e]
  refine ⟨List.ofFn e, (check_iff _ _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    refine (row_iff _ _ _).mpr ⟨hw.2 _ (List.get_mem _ _), Nat.succ_pos _,
      (running_le cost _).trans hbound, rfl, rfl, ?_⟩
    obtain ⟨p, q, hne, heq⟩ := hnw j
    change Fin 2 at p q
    fin_cases p <;> fin_cases q
    · exact (hne rfl).elim
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm
    · exact (hne rfl).elim
  · intro j
    simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hprev,
      Fin.val_castSucc]
    exact Or.inr ⟨rfl, (running_succ cost j).symm⟩
  · intro j k
    by_cases hj : j = k
    · simp [compatible, hj]
    have ha (p : Fin 2) : apart (op p j) (op p k) = true := by
      apply (apart_iff _ _).mpr
      rcases lt_or_gt_of_ne ((hinj p).ne hj) with h | h
      · exact Or.inl ⟨h, hbefore p k j h⟩
      · exact Or.inr ⟨h, hbefore p j k h⟩
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨ha 0, ha 1⟩
  · have hlen : J.length + K.size ≤ n := by
      simp only [n, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := PolyRaw.length_le_encode_list J
      omega
    -- Each field of the constructed entry uses at most n bits, including the serial number.
    have hentry (j : Fin J.length) : (bitEncode (e j)).length ≤ 15 * n + 7 := by
      have htag := size_le_self (j.val + 1)
      have hrun := Nat.size_le_size ((running_le cost (j.val + 1)).trans hbound)
      have htime (p : Fin 2) : (op p j).1.size ≤ K.size ∧ (op p j).2.size ≤ K.size :=
        ⟨Nat.size_le_size ((Nat.le_add_right _ _).trans (hend p j)), Nat.size_le_size (hend p j)⟩
      have ha := htime 0
      have hb := htime 1
      simp only [e, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    refine (length_bitEncode_list_le (List.forall_mem_ofFn_iff.mpr hentry)).trans ?_
    rw [List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by omega)

attribute [local fun_prop] PolyRaw.zip PolyRaw.le

/-- **NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoProcessorNoWaitOpenShopTotalCompletion_mem_NP :
    twoProcessorNoWaitOpenShopTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have hcheck : PolyRaw (fun z : OpenShopSchedulingInstance × List Entry => check z.1 z.2) := by
    unfold check row fits step finish compatible apart
    simp only [max_def]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoProcessorNoWaitOpenShopTotalCompletionFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn))
    (polyCanonical_list (polyCanonical_prod cp (polyCanonical_prod cp cp)))
    (polyDecodable_list (polyDecodable_prod dp (polyDecodable_prod dp dp)))
    ?_ hcheck (fun _ _ h => sound h)
    (Polynomial.X * (Polynomial.C 30 * Polynomial.X + Polynomial.C 15)) ?_
  · intro x
    cases hx : bitDecode (α := OpenShopSchedulingInstance) x <;>
      simp [twoProcessorNoWaitOpenShopTotalCompletionDec, hx]
  · rintro ⟨m, J, K⟩ ⟨hw, hf⟩
    have hm : m = 2 := hw.1
    subst m
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion
