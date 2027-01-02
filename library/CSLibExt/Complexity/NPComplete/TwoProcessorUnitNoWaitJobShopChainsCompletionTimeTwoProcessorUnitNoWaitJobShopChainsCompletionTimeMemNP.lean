/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain

/-!
# NP membership for two-processor unit no-wait job-shop completion time with chains

`twoProcessorUnitNoWaitJobShopChainsCompletionTime_mem_NP` takes as certificate the list of the
start times of the jobs. The task at position `k` of a job starts `k` time units after the job,
and the job finishes after as many time units as it has tasks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open JobShopScheduling (Task taskLength taskProcessor)

private abbrev Input := TwoProcessorUnitNoWaitJobShopChainsCompletionTimeInstance
private abbrev Job (i : Input) := Fin i.1.2.1.length

private abbrev row (i : Input) (j : ℕ) := i.1.2.1.getD j []
private abbrev start (w : List ℕ) (j : ℕ) := w.getD j 0

-- A job has a task, its tasks have length `1` and a processor in `{1, 2}`, and consecutive tasks
-- have different processors.
private def jobOK (l : List (ℕ × ℕ)) : Bool :=
  decide (0 < l.length) &&
    (l.all fun t => decide (t.1 = 1) && (decide (1 ≤ t.2) && decide (t.2 ≤ 2))) &&
    (List.range l.length).all fun k => !decide (k + 1 < l.length) ||
      !decide ((l.getD k (0, 0)).2 = (l.getD (k + 1) (0, 0)).2)

-- The arc `a` names two jobs, the second starts no earlier than the first finishes, and no other
-- arc has the same tail or the same head.
private def arcOK (i : Input) (w : List ℕ) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < i.1.2.1.length) && decide (a.2 < i.1.2.1.length) &&
    decide (start w a.1 + (row i a.1).length ≤ start w a.2) &&
    i.2.all fun b => (!decide (a.1 = b.1) || decide (a = b)) &&
      (!decide (a.2 = b.2) || decide (a = b))

-- No task of the job `j` has the processor and the start time of a task of another job.
private def apart (i : Input) (w : List ℕ) (j : ℕ) : Bool :=
  (List.range i.1.2.1.length).all fun u => decide (j = u) ||
    (List.range (row i j).length).all fun k => (List.range (row i u).length).all fun v =>
      !decide (((row i j).getD k (0, 0)).2 = ((row i u).getD v (0, 0)).2) ||
        !decide (start w j + k = start w u + v)

-- The check on an instance and a list of start times of the jobs. The first conjunct tests
-- the numbers of the instance and the total completion time.
private def check (z : Input × List ℕ) : Bool :=
  (decide (z.1.1.1 = 2) && decide (0 < z.1.1.2.2) && decide (((List.range z.1.1.2.1.length).map
      fun j => start z.2 j + (row z.1 j).length).sum ≤ z.1.1.2.2)) &&
    z.1.1.2.1.all jobOK && z.1.2.all (arcOK z.1 z.2) &&
    (List.range z.1.1.2.1.length).all (apart z.1 z.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check jobOK arcOK apart
  fun_prop

private theorem row_eq (i : Input) (j : Job i) : row i j = i.1.2.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem jobOK_iff {l : List (ℕ × ℕ)} : jobOK l = true ↔
    0 < l.length ∧ (∀ t ∈ l, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2) ∧
      l.IsChain fun t t' => t.2 ≠ t'.2 := by
  simp only [jobOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ← imp_iff_not_or, and_assoc,
    List.isChain_iff_getElem]
  refine and_congr_right' (and_congr_right' ⟨fun h k hk => ?_, fun h k _ hk => ?_⟩)
  · simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk)]
      using h k (by omega) hk
  · simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk)]
      using h k hk

-- The conditions that `check` tests, with the jobs and tasks of the instance as indices.
private theorem check_iff {i : Input} {w : List ℕ} : check (i, w) = true ↔
    (i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ ∑ j : Job i, (start w j + (i.1.2.1.get j).length) ≤ i.1.2.2) ∧
    (∀ l ∈ i.1.2.1, 0 < l.length ∧ (∀ t ∈ l, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2) ∧
      l.IsChain fun t t' => t.2 ≠ t'.2) ∧
    (∀ a ∈ i.2, (a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) ∧
      start w a.1 + (row i a.1).length ≤ start w a.2 ∧
      ∀ b ∈ i.2, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)) ∧
    ∀ t u : Task i.1, taskProcessor i.1 t = taskProcessor i.1 u →
      start w t.1 + t.2 = start w u.1 + u.2 → t.1 = u.1 := by
  have hs : ((List.range i.1.2.1.length).map fun j => start w j + (row i j).length).sum =
      ∑ j : Job i, (start w j + (i.1.2.1.get j).length) := by
    simp only [← row_eq, Fin.sum_univ_eq_sum_range fun j => start w j + (row i j).length]
    rfl
  have ha : (∀ j < i.1.2.1.length, apart i w j = true) ↔
      ∀ t u : Task i.1, taskProcessor i.1 t = taskProcessor i.1 u →
        start w t.1 + t.2 = start w u.1 + u.2 → t.1 = u.1 := by
    have hp (t : Task i.1) : ((row i t.1).getD t.2 (0, 0)).2 = taskProcessor i.1 t := by
      simp [row, taskProcessor]
    simp only [apart, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · intro h t u he hq
      by_contra hn
      have := ((h _ t.1.isLt _ u.1.isLt).resolve_left fun e => hn (Fin.ext e)) t.2
        (by rw [row_eq]; exact t.2.isLt) u.2 (by rw [row_eq]; exact u.2.isLt)
      rw [hp, hp] at this
      exact this.elim (· he) (· hq)
    · intro h j hj u hu
      refine or_iff_not_imp_left.2 fun hn k hk v hv => not_and_or.1 fun ⟨he, hq⟩ => hn ?_
      let t : Task i.1 := ⟨⟨j, hj⟩, k, by rwa [← row_eq]⟩
      let t' : Task i.1 := ⟨⟨u, hu⟩, v, by rwa [← row_eq]⟩
      exact congrArg Fin.val (h t t' (by rw [← hp, ← hp]; exact he) hq)
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, ha, hs, jobOK_iff, arcOK,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    ← imp_iff_not_or, and_assoc]

private theorem sound {i : Input} {w : List ℕ} (h : check (i, w) = true) :
    WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i := by
  obtain ⟨⟨hm, hK, hs⟩, hj, ha, ht⟩ := check_iff.1 h
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    ((hj _ (List.get_mem _ t.1)).2.1 _ (List.get_mem _ t.2)).1
  have arc (j u : Job i) (e : Arc i j u) :
      start w j + (i.1.2.1.get j).length ≤ start w u := row_eq i j ▸ (ha _ e).2.1
  have path (j u : Job i) (e : Relation.TransGen (Arc i) j u) : start w j < start w u := by
    have step (j u : Job i) (e : Arc i j u) : start w j < start w u :=
      (Nat.lt_add_of_pos_right (hj _ (List.get_mem _ j)).1).trans_le (arc j u e)
    induction e with
    | single e => exact step _ _ e
    | tail _ e ih => exact ih.trans (step _ _ e)
  refine ⟨⟨⟨by omega, fun l hl => List.ne_nil_of_length_pos (hj l hl).1,
      fun l hl t ht => hm ▸ ((hj l hl).2.1 t ht).2, fun l hl => (hj l hl).2.2, hK⟩, hm,
      fun l hl t ht => ((hj l hl).2.1 t ht).1, fun a e => (ha a e).1,
      fun a e b f => ((ha a e).2.2 b f).1, fun a e b f => ((ha a e).2.2 b f).2,
      fun j e => lt_irrefl _ (path j j e)⟩,
    fun t => start w t.1 + t.2, ?_, fun t u _ hlt => by rwa [unit], ?_, ?_,
    fun j => start w j + (i.1.2.1.get j).length, ?_, hs⟩
  · rintro ⟨j, k⟩ ⟨u, v⟩ hp hq
    obtain rfl : j = u := ht _ _ hp hq
    exact congrArg (Sigma.mk j) (Fin.ext (Nat.add_left_cancel hq))
  · intro j k r e
    simp only [unit, e, Nat.add_assoc]
  · intro j u e k r hk hr
    simp only [unit, hr, Nat.add_assoc, hk]
    exact arc j u e
  · intro j k e
    simp only [unit, ← e, Nat.add_assoc]

-- A well-formed instance with a feasible schedule has an accepted list of start times, with one
-- entry per job, each at most the bound `K` of the instance.
private theorem complete {i : Input} (hw : WellFormed i)
    (hf : TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i) :
    ∃ w : List ℕ, check (i, w) = true ∧ w.length = i.1.2.1.length ∧ ∀ x ∈ w, x ≤ i.1.2.2 := by
  obtain ⟨⟨-, hne, hp, hc, hK⟩, hm, hl, ha, htail, hhead, -⟩ := hw
  obtain ⟨σ, hinj, -, hnext, harc, C, hend, hsum⟩ := hf
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hl _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  have pos (j : Job i) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
  let w := List.ofFn fun j : Job i => σ ⟨j, 0, pos j⟩
  have st (j : Job i) : start w j = σ ⟨j, 0, pos j⟩ := by simp [start, w]
  have time (j : Job i) (k : ℕ) (hk : k < (i.1.2.1.get j).length) :
      σ ⟨j, k, hk⟩ = start w j + k := by
    induction k with
    | zero => exact (st j).symm
    | succ k ih => rw [hnext j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, unit, ih, Nat.add_assoc]
  have last (j : Job i) : (i.1.2.1.get j).length - 1 + 1 = (i.1.2.1.get j).length :=
    Nat.sub_add_cancel (pos j)
  have fin (j : Job i) : C j = start w j + (i.1.2.1.get j).length := by
    rw [hend j ⟨_, (last j).le⟩ (last j), unit, time, Nat.add_assoc, last]
  refine ⟨w, check_iff.2 ⟨⟨hm, hK, by simpa only [fin] using hsum⟩, fun l h =>
    ⟨List.length_pos_of_ne_nil (hne l h), fun t ht => ⟨hl l h t ht, hm ▸ hp l h t ht⟩, hc l h⟩,
    fun a e => ⟨ha a e, ?_, fun b f => ⟨htail a e b f, hhead a e b f⟩⟩, fun t u he hq =>
      congrArg Sigma.fst (hinj t u he (by rw [time, time]; exact hq))⟩, by simp [w], ?_⟩
  · obtain ⟨hu, hv⟩ := ha a e
    have := harc ⟨a.1, hu⟩ ⟨a.2, hv⟩ e ⟨_, (last _).le⟩ ⟨0, pos _⟩ (last _) rfl
    rw [← hend _ _ (last _), fin, ← st, ← row_eq] at this
    exact this
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    rw [← st]
    exact ((Nat.le_add_right _ _).trans_eq (fin j).symm).trans
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hsum)

/-- **TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP TOTAL COMPLETION TIME WITH CHAINS belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitNoWaitJobShopChainsCompletionTime_mem_NP :
    twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ TwoProcessorUnitNoWaitJobShopChainsCompletionTimeFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cn)) cp)
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dn)) dp)
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := Input) x <;>
      simp [twoProcessorUnitNoWaitJobShopChainsCompletionTimeDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨w, hc, hl, hK⟩ := complete hw hf
    have hr := (PolyRaw.length_encode_snd_le i.1).trans (PolyRaw.length_encode_fst_le i)
    have hn := (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.1.2).trans hr)
    refine ⟨w, hc, (PolyRaw.length_encode_list_le w _ fun x hx =>
      (PolyRaw.length_encode_nat_mono (hK x hx)).trans
        ((PolyRaw.length_encode_snd_le i.1.2).trans hr)).trans ?_⟩
    simpa only [hl, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one] using Nat.mul_le_mul_right _ hn

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsCompletionTime
