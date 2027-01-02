/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTimeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# NP membership for two-processor unit-time job shops with chains

`twoProcessorUnitJobShopChainsCompletionTime_mem_NP` takes as certificate the table of the start
times, one row per job. The completion time of a job is the start time of its last task plus one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTime

section Helpers

open BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)

private abbrev Inst := TwoProcessorUnitJobShopChainsCompletionTimeInstance

variable {A : Type}

private abbrev row (i : Inst) (j : ℕ) := i.1.2.1.getD j []
private abbrev proc (i : Inst) (j k : ℕ) := ((row i j).getD k (0, 0)).2
private abbrev start (w : List (List ℕ)) (j k : ℕ) := (w.getD j []).getD k 0
private abbrev finish (i : Inst) (w : List (List ℕ)) (j : ℕ) :=
  start w j ((row i j).length - 1) + 1

-- `P j k` holds for every task `k` of every job `j`.
private def tasksOK (i : Inst) (P : ℕ → ℕ → Bool) : Bool :=
  (List.range i.1.2.1.length).all fun j => (List.range (row i j).length).all (P j)

-- The certificate `z.2` lists the start times, one row per job. The conjuncts test, in order,
-- the numbers of the instance and the total completion time, the tasks of the jobs, the arcs,
-- and, for each task, the next task of its job and the tasks on the same processor.
private def check (z : Inst × List (List ℕ)) : Bool :=
  let i := z.1
  let w := z.2
  (decide (i.1.1 = 2) && decide (0 < i.1.2.2) &&
      decide (((List.range i.1.2.1.length).map (finish i w)).sum ≤ i.1.2.2)) &&
    (i.1.2.1.all fun l => decide (0 < l.length) &&
      l.all fun t => decide (t.1 = 1) && (decide (1 ≤ t.2) && decide (t.2 ≤ 2))) &&
    (i.2.all fun a => decide (a.1 < i.1.2.1.length) && decide (a.2 < i.1.2.1.length) &&
      decide (finish i w a.1 ≤ start w a.2 0) &&
      i.2.all fun b => (!decide (a.1 = b.1) || decide (a = b)) &&
        (!decide (a.2 = b.2) || decide (a = b))) &&
    tasksOK i fun j k => (!decide (k + 1 < (row i j).length) ||
        !decide (proc i j k = proc i j (k + 1)) && decide (start w j k < start w j (k + 1))) &&
      tasksOK i fun u v => !decide (proc i j k = proc i u v) ||
        (!decide (start w j k = start w u v) || decide ((j, k) = (u, v)))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check tasksOK
  fun_prop

open JobShopScheduling (Task taskProcessor taskLength)

private abbrev Job (i : Inst) := Fin i.1.2.1.length

private theorem row_eq (i : Inst) (j : Job i) : row i j = i.1.2.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem tasksOK_iff {i : Inst} {P : ℕ → ℕ → Bool} :
    tasksOK i P = true ↔ ∀ t : Task i.1, P t.1 t.2 = true := by
  simp only [tasksOK, List.all_eq_true, List.mem_range]
  exact ⟨fun h t => h _ t.1.isLt _ (by rw [row_eq]; exact t.2.isLt),
    fun h j hj k hk => h ⟨⟨j, hj⟩, k, by rwa [← row_eq]⟩⟩

private theorem proc_eq (i : Inst) (t : Task i.1) : proc i t.1 t.2 = taskProcessor i.1 t := by
  simp [proc, row, taskProcessor]

-- The conditions that `check` tests, with the tasks of the instance as indices.
private theorem check_iff {i : Inst} {w : List (List ℕ)} : check (i, w) = true ↔
    ((i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ ∑ j : Job i, finish i w j ≤ i.1.2.2) ∧
      (∀ l ∈ i.1.2.1, 0 < l.length ∧ ∀ t ∈ l, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2) ∧
      ∀ a ∈ i.2, (a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) ∧
        finish i w a.1 ≤ start w a.2 0 ∧
        ∀ b ∈ i.2, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)) ∧
    ∀ t : Task i.1, (t.2 + 1 < (i.1.2.1.get t.1).length →
        proc i t.1 t.2 ≠ proc i t.1 (t.2 + 1) ∧ start w t.1 t.2 < start w t.1 (t.2 + 1)) ∧
      ∀ u : Task i.1, taskProcessor i.1 t = taskProcessor i.1 u →
        start w t.1 t.2 = start w u.1 u.2 → t = u := by
  have hs : ((List.range i.1.2.1.length).map (finish i w)).sum = ∑ j : Job i, finish i w j := by
    rw [Fin.sum_univ_eq_sum_range (finish i w), Finset.sum_range, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  have ht (t u : Task i.1) : ((t.1 : ℕ), (t.2 : ℕ)) = (u.1.val, u.2.val) ↔ t = u := by
    obtain ⟨j, k⟩ := t
    obtain ⟨u, v⟩ := u
    constructor
    · intro h
      obtain rfl : j = u := Fin.ext (congrArg Prod.fst h)
      exact congrArg (Sigma.mk j) (Fin.ext (congrArg Prod.snd h))
    · rintro ⟨⟩
      rfl
  simp only [check, Bool.and_eq_true, tasksOK_iff, hs, proc_eq, row_eq, ht, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← imp_iff_not_or, and_assoc, ne_eq]

-- In an accepted table every task of a job starts before the job finishes.
private theorem start_lt_finish {i : Inst} {w : List (List ℕ)} (h : check (i, w) = true)
    (t : Task i.1) : start w t.1 t.2 < finish i w t.1 := by
  have hk := t.2.isLt
  refine Nat.lt_succ_of_le (Nat.decreasingInduction (motive := fun k _ =>
    start w t.1 k ≤ start w t.1 ((row i t.1).length - 1)) (fun k hk h' => ?_) le_rfl ?_)
  · rw [row_eq] at hk
    exact ((check_iff.1 h).2 ⟨t.1, k, by omega⟩ |>.1 (by dsimp only; omega)).2.le.trans h'
  · rw [row_eq]
    omega

private theorem sound {i : Inst} {w : List (List ℕ)} (h : check (i, w) = true) :
    WellFormed i ∧ TwoProcessorUnitJobShopChainsCompletionTimeFeasible i := by
  have hlt := start_lt_finish h
  obtain ⟨⟨⟨hm, hb, hs⟩, hj, ha⟩, ht⟩ := check_iff.1 h
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    ((hj _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)).1
  have inc (j u : Job i) (e : Relation.TransGen (Arc i) j u) : finish i w j < finish i w u := by
    have arc (j u : Job i) (e : Arc i j u) : finish i w j < finish i w u :=
      (ha _ e).2.1.trans_lt (hlt ⟨u, 0, (hj _ (List.get_mem _ u)).1⟩)
    induction e with
    | single e => exact arc _ _ e
    | tail _ e ih => exact ih.trans (arc _ _ e)
  refine ⟨⟨⟨by omega, fun l hl => List.ne_nil_of_length_pos (hj l hl).1,
      fun l hl t ht => hm ▸ ((hj l hl).2 t ht).2, fun l hl => ?_, hb⟩, hm,
      fun l hl t ht => ((hj l hl).2 t ht).1, fun a e => (ha a e).1,
      fun a e b f => ((ha a e).2.2 b f).1, fun a e b f => ((ha a e).2.2 b f).2,
      fun j e => lt_irrefl _ (inc j j e)⟩,
    fun t => start w t.1 t.2, fun t u => (ht t).2 u, fun t u _ hlt => by rwa [unit], ?_, ?_,
    fun j => finish i w j, ?_, hs⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hl
    refine List.isChain_iff_getElem.2 fun k hk => ?_
    have := ((ht ⟨j, k, by omega⟩).1 hk).1
    simpa only [proc, row_eq, List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk)] using this
  · intro j k r e
    rw [unit]
    dsimp only
    rw [e]
    exact ((ht ⟨j, k⟩).1 (e ▸ r.isLt)).2
  · intro j u e k r hk hr
    rw [unit]
    have := (ha _ e).2.1
    simpa only [finish, row_eq, ← hk, hr, Nat.add_sub_cancel] using this
  · intro j k e
    rw [unit]
    simp only [finish, row_eq, ← e, Nat.add_sub_cancel]

-- A well-formed instance with a feasible schedule has start times whose table is accepted and
-- which are at most the bound `K` of the instance.
private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : TwoProcessorUnitJobShopChainsCompletionTimeFeasible i) :
    ∃ σ : Task i.1 → ℕ, check (i, List.ofFn fun j : Job i => List.ofFn fun k => σ ⟨j, k⟩) = true ∧
      ∀ t, σ t ≤ i.1.2.2 := by
  obtain ⟨σ, hinj, -, hnext, harc, C, hend, hsum⟩ := hf
  let w := List.ofFn fun j : Job i => List.ofFn fun k => σ ⟨j, k⟩
  have st (t : Task i.1) : start w t.1 t.2 = σ t := by simp [start, w]
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hw.2.2.1 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  have pos (j : Job i) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hw.1.2.1 _ (List.get_mem _ j))
  have last (j : Job i) : (i.1.2.1.get j).length - 1 + 1 = (i.1.2.1.get j).length :=
    Nat.sub_add_cancel (pos j)
  have ft (j : Job i) : finish i w j = C j := by
    rw [hend j ⟨_, (last j).le⟩ (last j), unit, ← st, finish, row_eq]
  have hc : check (i, w) = true := by
    refine check_iff.2 ⟨⟨⟨hw.2.1, hw.1.2.2.2.2, by simpa only [ft] using hsum⟩, fun l hl =>
      ⟨List.length_pos_of_ne_nil (hw.1.2.1 l hl), fun t ht =>
        ⟨hw.2.2.1 l hl t ht, hw.2.1 ▸ hw.1.2.2.1 l hl t ht⟩⟩, fun a e => ?_⟩, fun t => ⟨?_, ?_⟩⟩
    · obtain ⟨hu, hv⟩ := hw.2.2.2.1 a e
      refine ⟨⟨hu, hv⟩, ?_, fun b f => ⟨hw.2.2.2.2.1 a e b f, hw.2.2.2.2.2.1 a e b f⟩⟩
      have := harc ⟨a.1, hu⟩ ⟨a.2, hv⟩ e ⟨_, (last _).le⟩ ⟨0, pos _⟩ (last _) rfl
      rw [← hend _ _ (last _), ← ft, ← st] at this
      exact this
    · intro hk
      have := hnext t.1 t.2 ⟨t.2 + 1, hk⟩ rfl
      rw [unit, ← st, ← st] at this
      refine ⟨?_, this⟩
      have := List.isChain_iff_getElem.1 (hw.1.2.2.2.1 _ (List.get_mem _ t.1)) t.2 hk
      simpa only [proc, row_eq, List.getD_eq_getElem _ _ hk,
        List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hk)] using this
    · intro u hp
      rw [st, st]
      exact hinj t u hp
  refine ⟨σ, hc, fun t => ?_⟩
  rw [← st]
  refine (start_lt_finish hc t).le.trans ?_
  rw [ft]
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)).trans hsum

-- Only the type of a task differs between the two chain job-shop inputs.
theorem inputBounds [enc : BitstringEncoding A] {x : List Bool}
    {i : (ℕ × List (List A) × ℕ) × List (ℕ × ℕ)} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (∀ job ∈ i.1.2.1, job.length ≤ x.length) ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨a, b, rfl, ha, -⟩ := decoded_pair_parts hx
  obtain ⟨m, c, rfl, -, hc⟩ := decoded_pair_parts ha
  obtain ⟨js, k, rfl, hj, hk⟩ := decoded_pair_parts hc
  have he : decodeNat k = i.1.2.2 := Option.some.inj hk
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, he] at hs
  have hn := decoded_list_length_le hj
  simp only [List.length_append, length_delimit]
  refine ⟨hn.trans (by omega), ?_, hs.trans (by omega)⟩
  intro job h
  have hs' := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hj
  have hu := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) h)
  exact hu.trans (hs'.trans (by omega))

-- A list of indices, a table of start times and a list of completion times, the times being at
-- most `K`. The two orders of the last two fields frame different payloads, so bound both
-- encodings. The certificate in this module is the table of start times alone.
theorem short {jobs : List (List A)} {N K : ℕ} (hn : jobs.length ≤ N)
    (hl : ∀ job ∈ jobs, job.length ≤ N) (hk : K.size ≤ N + 1)
    (σ : ((j : Fin jobs.length) × Fin (jobs.get j).length) → ℕ) (C : Fin jobs.length → ℕ)
    (hs : ∀ t, σ t ≤ K) (hc : ∀ j, C j ≤ K) :
    let T := List.ofFn fun j : Fin jobs.length => List.ofFn fun k : Fin (jobs.get j).length =>
      σ ⟨j, k⟩
    (bitEncode (List.range (N + 1), T, List.ofFn C)).length ≤ 20 * (N + 1) ^ 3 ∧
    (bitEncode (List.range (N + 1), List.ofFn C, T)).length ≤ 20 * (N + 1) ^ 3 := by
  intro T
  have hr := bounded_nat_list_encode_length_le (List.range (N + 1)) (N + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have rowBound {n : ℕ} (f : Fin n → ℕ) (h : n ≤ N) (hf : ∀ j, f j ≤ K) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * (N + 1) + 1) := by
    refine (list_nat_encode_length_le _ (N + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact List.forall_mem_ofFn_iff.mpr fun j => (Nat.size_le_size (hf j)).trans hk
    · simpa using h
  have hC := rowBound C hn hc
  have hT : (bitEncode T).length ≤ N * (2 * (N * (2 * (N + 1) + 1)) + 1) := by
    refine (length_bitEncode_list_le (m := N * (2 * (N + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · refine List.forall_mem_ofFn_iff.mpr fun j => ?_
      exact rowBound _ (hl _ (List.get_mem _ j)) fun k => hs ⟨j, k⟩
    · simpa [T] using hn
  simp only [length_bitEncode_prod]
  constructor <;> nlinarith [Nat.zero_le (N ^ 3)]

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **TWO-PROCESSOR UNIT-TIME JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitJobShopChainsCompletionTime_mem_NP :
    twoProcessorUnitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoProcessorUnitJobShopChainsCompletionTimeFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn)) cp)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn)) dp)
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) polyRaw_check (fun _ _ => sound) (Polynomial.C 20 * (Polynomial.X + 1) ^ 3) ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [twoProcessorUnitJobShopChainsCompletionTimeDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨σ, hc, hs⟩ := complete hw hf
    obtain ⟨hn, hl, hk⟩ := inputBounds (bitDecode_bitEncode i)
    have h := (short hn hl hk σ (fun _ => 0) hs fun _ => Nat.zero_le _).2
    refine ⟨_, hc, (PolyRaw.length_encode_snd_le _).trans
      ((PolyRaw.length_encode_snd_le _).trans (h.trans_eq (by simp)))⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTime
