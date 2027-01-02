/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTimeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Unit multiprocessor-task job shops with chains and total completion time

`unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP` takes as certificate the table of the
start times, one row per job.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime

open UnitMultiPurposeJobShopMakespan (Operation eligible)
open UnitMultiprocessorTaskJobShopMakespan (IsUnitMPTSchedule)

section Helpers

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

private abbrev Inst := UnitMultiprocessorTaskJobShopChainsCompletionTimeInstance
private abbrev Job (i : Inst) := Fin i.1.2.1.length

-- The start time of task `k` of job `j` in the table `w`.
private abbrev start (w : List (List ℕ)) (j k : ℕ) := (w.getD j []).getD k 0

-- One more than the start time of the last task of a nonempty job `j` in the table `w`.
private abbrev finish (i : Inst) (w : List (List ℕ)) (j : ℕ) :=
  start w j ((i.1.2.1.getD j []).length - 1) + 1

-- The tasks of the instance, each as its job, its position in the job and its processors.
private abbrev tasks (i : Inst) : List ((ℕ × ℕ) × List ℕ) :=
  i.1.2.1.zipIdx.flatMap fun a => a.1.zipIdx.map fun b => ((a.2, b.2), b.1)

-- The certificate `z.2` is the table of start times. The conjuncts test, in order, the number of
-- processors and the total completion time, the jobs and processor sets, the arcs, and, for every
-- two tasks, the order in a job and the start times of tasks that share a processor.
private def check (z : Inst × List (List ℕ)) : Bool :=
  (decide (z.1.1.1 = 2) &&
      decide (((List.range z.1.1.2.1.length).map (finish z.1 z.2)).sum ≤ z.1.1.2.2)) &&
    (z.1.1.2.1.all fun job => decide (0 < job.length) && job.all fun μ =>
      decide (0 < μ.length) && μ.all fun m => decide (1 ≤ m) && decide (m ≤ 2)) &&
    (z.1.2.all fun a => (decide (a.1 < z.1.1.2.1.length) && decide (a.2 < z.1.1.2.1.length)) &&
      (decide (finish z.1 z.2 a.1 ≤ start z.2 a.2 0) &&
        decide (finish z.1 z.2 a.1 < finish z.1 z.2 a.2)) &&
      z.1.2.all fun b => (!decide (a.1 = b.1) || decide (a = b)) &&
        (!decide (a.2 = b.2) || decide (a = b))) &&
    (tasks z.1).all fun t => (tasks z.1).all fun u =>
      (!(decide (t.1.1 = u.1.1) && decide (u.1.2 = t.1.2 + 1)) ||
        decide (start z.2 t.1.1 t.1.2 + 1 ≤ start z.2 u.1.1 u.1.2)) &&
      (!(t.2.any fun m => decide (m ∈ u.2)) || (decide (t.1 = u.1) ||
        !decide (start z.2 t.1.1 t.1.2 = start z.2 u.1.1 u.1.2)))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem forall_tasks {i : Inst} {P : (ℕ × ℕ) × List ℕ → Prop} :
    (∀ t ∈ tasks i, P t) ↔ ∀ t : Operation i.1, P ((t.1, t.2), eligible i.1 t) := by
  simp only [tasks, List.mem_flatMap, List.mem_map, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff]
  constructor
  · exact fun h t => h _ ⟨_, t.1, ⟨t.1.isLt, rfl⟩, _, t.2, ⟨t.2.isLt, rfl⟩, rfl⟩
  · rintro h _ ⟨_, j, ⟨hj, rfl⟩, _, k, ⟨hk, rfl⟩, rfl⟩
    exact h ⟨⟨j, hj⟩, k, hk⟩

private theorem index_inj {i : Inst} {t u : Operation i.1} :
    ((t.1 : ℕ), (t.2 : ℕ)) = (u.1.val, u.2.val) ↔ t = u := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨j, k⟩ := t
  obtain ⟨l, r⟩ := u
  obtain ⟨hj, hk⟩ := Prod.mk.inj h
  obtain rfl := Fin.ext hj
  exact congrArg _ (Fin.ext hk)

-- The conditions that `check` tests, with the tasks of the instance as indices.
private theorem check_iff {i : Inst} {w : List (List ℕ)} : check (i, w) = true ↔
    (((i.1.1 = 2 ∧ ∑ j : Job i, finish i w j ≤ i.1.2.2) ∧
      ∀ job ∈ i.1.2.1, 0 < job.length ∧ ∀ μ ∈ job, 0 < μ.length ∧ ∀ m ∈ μ, 1 ≤ m ∧ m ≤ 2) ∧
      ∀ a ∈ i.2, ((a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) ∧
        finish i w a.1 ≤ start w a.2 0 ∧ finish i w a.1 < finish i w a.2) ∧
        ∀ b ∈ i.2, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)) ∧
    ∀ t u : Operation i.1,
      (t.1.val = u.1.val ∧ u.2.val = t.2.val + 1 → start w t.1 t.2 + 1 ≤ start w u.1 u.2) ∧
      ((∃ m ∈ eligible i.1 t, m ∈ eligible i.1 u) → t = u ∨
        start w t.1 t.2 ≠ start w u.1 u.2) := by
  have hs : ((List.range i.1.2.1.length).map (finish i w)).sum = ∑ j : Job i, finish i w j :=
    Finset.sum_range (finish i w)
  simp only [check, Bool.and_eq_true, List.all_eq_true, forall_tasks, hs, index_inj,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, decide_eq_true_eq,
    ← imp_iff_not_or, ne_eq]

private theorem finish_eq {i : Inst} (w : List (List ℕ)) {j : Job i}
    {k : Fin (i.1.2.1.get j).length} (h : k.val + 1 = (i.1.2.1.get j).length) :
    finish i w j = start w j k + 1 := by
  have hj : i.1.2.1.getD j [] = i.1.2.1.get j := List.getD_eq_getElem _ _ j.isLt
  rw [finish, hj, Nat.sub_eq_of_eq_add h.symm]

private theorem sound {i : Inst} {w : List (List ℕ)} (h : check (i, w) = true) :
    WellFormed i ∧ UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i := by
  obtain ⟨⟨⟨⟨hm, hs⟩, hj⟩, ha⟩, ht⟩ := check_iff.1 h
  have inc (j l : Job i) (e : Relation.TransGen (Arc i) j l) : finish i w j < finish i w l := by
    induction e with
    | single e => exact (ha _ e).1.2.2
    | tail _ e ih => exact ih.trans (ha _ e).1.2.2
  refine ⟨⟨⟨hm, fun job h => List.ne_nil_of_length_pos (hj job h).1,
      fun job h μ u => List.ne_nil_of_length_pos ((hj job h).2 μ u).1,
      fun job h μ u => hm ▸ ((hj job h).2 μ u).2⟩, fun a h => (ha a h).1.1,
      fun a h b u => ((ha a h).2 b u).1, fun a h b u => ((ha a h).2 b u).2,
      fun j e => lt_irrefl _ (inc j j e)⟩,
    fun t => start w t.1 t.2, ⟨fun t u hne hp => ((ht t u).2 hp).resolve_left hne,
      fun j k r e => (ht ⟨j, k⟩ ⟨j, r⟩).1 ⟨rfl, e⟩⟩, fun j l a k r hk hr => ?_,
    fun j => finish i w j, fun j k => finish_eq w, hs⟩
  have := (ha _ a).1.2.1
  rw [finish_eq w hk] at this
  exact this.trans_eq (congrArg (start w l) hr.symm)

private theorem lt_completion {i : Inst} {σ : Operation i.1 → ℕ} (hs : IsUnitMPTSchedule i.1 σ)
    {C : Job i → ℕ} (hc : ∀ j (k : Fin (i.1.2.1.get j).length),
      k.val + 1 = (i.1.2.1.get j).length → C j = σ ⟨j, k⟩ + 1) (j : Job i)
    (k : Fin (i.1.2.1.get j).length) : σ ⟨j, k⟩ < C j := by
  by_cases he : k.val + 1 = (i.1.2.1.get j).length
  · exact (hc j k he).symm ▸ Nat.lt_succ_self _
  · exact Nat.lt_of_succ_lt
      ((hs.2 j k ⟨k.val + 1, by omega⟩ rfl).trans_lt (lt_completion hs hc j _))
termination_by (i.1.2.1.get j).length - k.val

-- A well-formed instance with a feasible schedule has start times whose table is accepted and
-- which are at most the bound `K` of the instance.
private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i) :
    ∃ σ : Operation i.1 → ℕ, (∀ t, σ t ≤ i.1.2.2) ∧
      check (i, List.ofFn fun j => List.ofFn fun k => σ ⟨j, k⟩) = true := by
  obtain ⟨⟨hm, hj, hu, hp⟩, ha, ht, hh, -⟩ := hw
  obtain ⟨σ, hs, harc, C, hc, hb⟩ := hf
  have lt := lt_completion hs hc
  refine ⟨σ, fun t => (lt t.1 t.2).le.trans
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1)).trans hb), ?_⟩
  set w := List.ofFn fun j : Job i => List.ofFn fun k => σ ⟨j, k⟩
  have st (t : Operation i.1) : start w t.1 t.2 = σ t := by simp [start, w]
  have pos (j : Job i) : 0 < (i.1.2.1.get j).length :=
    List.length_pos_of_ne_nil (hj _ (List.get_mem _ j))
  have last (j : Job i) : (i.1.2.1.get j).length - 1 + 1 = (i.1.2.1.get j).length :=
    Nat.sub_add_cancel (pos j)
  have ft (j : Job i) : finish i w j = C j := by
    rw [hc j ⟨_, (last j).le⟩ (last j), finish_eq w (k := ⟨_, (last j).le⟩) (last j), ← st]
  refine check_iff.2 ⟨⟨⟨⟨hm, by simpa only [ft] using hb⟩, fun job h =>
    ⟨List.length_pos_of_ne_nil (hj _ h), fun μ u =>
      ⟨List.length_pos_of_ne_nil (hu _ h _ u), hm ▸ hp _ h _ u⟩⟩⟩, fun a h =>
    ⟨⟨ha a h, ?_⟩, fun b u => ⟨ht a h b u, hh a h b u⟩⟩⟩, fun t u => ⟨?_, fun h => ?_⟩⟩
  · let j : Job i := ⟨a.1, (ha a h).1⟩
    let l : Job i := ⟨a.2, (ha a h).2⟩
    have := harc j l h ⟨_, (last j).le⟩ ⟨0, pos l⟩ (last j) rfl
    rw [← hc j _ (last j), ← ft, ← st] at this
    refine ⟨this, this.trans_lt ?_⟩
    rw [st ⟨l, 0, pos l⟩, ft l]
    exact lt _ _
  · obtain ⟨j, k⟩ := t
    obtain ⟨l, r⟩ := u
    rintro ⟨e, h⟩
    obtain rfl := Fin.ext e
    rw [st, st]
    exact hs.2 _ _ _ h
  · rw [st, st]
    exact or_iff_not_imp_left.2 fun hne => hs.1 t u hne h

-- A list of at most `N` entries whose encodings have length at most `B` has an encoding of length
-- at most `N * (2 * B + 1)`.
private theorem length_ofFn_le {A : Type} [enc : MetaMathlibExt.BitstringEncoding A] {n N B : ℕ}
    (f : Fin n → A) (hn : n ≤ N) (h : ∀ j, (bitEncode (f j)).length ≤ B) :
    (bitEncode (List.ofFn f)).length ≤ N * (2 * B + 1) :=
  (PolyRaw.length_encode_list_le _ B (List.forall_mem_ofFn_iff.2 h)).trans
    (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hn))

end Helpers

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|chains;p_ij=1|ΣC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopChainsCompletionTime_mem_NP :
    unitMultiprocessorTaskJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnitMultiprocessorTaskJobShopChainsCompletionTimeFeasible i)
    (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_list cn))) cn))
      (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_list dn))) dn))
      (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)) ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [unitMultiprocessorTaskJobShopChainsCompletionTimeDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨σ, hs, hc⟩ := complete hw hf
    have h₁ := PolyRaw.length_encode_fst_le i
    have h₂ := (PolyRaw.length_encode_snd_le i.1).trans h₁
    have h₃ := (PolyRaw.length_encode_fst_le i.1.2).trans h₂
    refine ⟨_, hc, (length_ofFn_le _ ((PolyRaw.length_le_encode_list _).trans h₃) fun j =>
      length_ofFn_le _ ((PolyRaw.length_le_encode_list _).trans
        ((PolyRaw.length_encode_mem_le (List.get_mem _ j)).trans h₃)) fun k =>
      (PolyRaw.length_encode_nat_mono (hs _)).trans
        ((PolyRaw.length_encode_snd_le i.1.2).trans h₂)).trans_eq (by simp)⟩

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopChainsCompletionTime
