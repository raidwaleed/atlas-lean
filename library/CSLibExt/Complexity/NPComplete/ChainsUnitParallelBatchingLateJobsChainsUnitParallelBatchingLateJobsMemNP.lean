/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Count

/-!
# NP membership for unit-time parallel batching with chains and late jobs

The theorem `chainsUnitParallelBatchingLateJobs_mem_NP` uses a list of start times as certificate.
The check asks for a well-formed instance and the three conditions on a schedule, with the
capacity tested only at the start times of jobs. A yes-instance with `n` jobs has a feasible
schedule in which every job starts before time `n`: replace each start time by the number of
smaller start times in use. The list of these `n` start times passes the check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs

open TardyTasksUnitChains (Task deadline Prec ImmediatePredecessor)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := ChainsUnitParallelBatchingLateJobsInstance

attribute [local fun_prop] PolyRaw.le

/-- The conditions on an instance and a list of start times, read as zero outside the list: the
instance is well formed, at most `b` jobs share the start time of any given job, a job starts
after the jobs that precede it, and at most `K` jobs are late. -/
private def Check (i : Instance) (s : List ℕ) : Prop :=
  WellFormed i ∧
  (∀ a : Task i.1, (Finset.univ.filter fun t : Task i.1 => s.getD t 0 = s.getD a 0).card ≤ i.2) ∧
  (∀ t t' : Task i.1, Prec i.1 t t' → s.getD t 0 < s.getD t' 0) ∧
  (Finset.univ.filter fun t : Task i.1 => deadline i.1 t < s.getD t 0 + 1).card ≤ i.1.2.2

private theorem check_sound {i : Instance} {s : List ℕ} (h : Check i s) :
    WellFormed i ∧ ChainsUnitParallelBatchingLateJobsFeasible i := by
  obtain ⟨hw, hc, hp, hl⟩ := h
  refine ⟨hw, fun t => s.getD t 0, fun u => ?_, hp, hl⟩
  by_cases hu : ∃ a : Task i.1, s.getD a 0 = u
  · obtain ⟨a, rfl⟩ := hu
    exact hc a
  · rw [Finset.filter_false_of_mem fun t _ ht => hu ⟨t, ht⟩]
    exact Nat.zero_le _

/-- A well-formed instance with `n` jobs and a feasible schedule passes the check with some list
of `n` start times below `n`. -/
private theorem check_complete {i : Instance} (hw : WellFormed i)
    (h : ChainsUnitParallelBatchingLateJobsFeasible i) :
    ∃ s, Check i s ∧ s.length = i.1.1.length ∧ ∀ v ∈ s, v < i.1.1.length := by
  classical
  obtain ⟨σ, hc, hp, hl⟩ := h
  let used := fun u => ∃ t, σ t = u
  have hu (t) : used (σ t) := ⟨t, rfl⟩
  let rank := fun t => Nat.count used (σ t)
  have hs (t : Task i.1) : (List.ofFn rank).getD t 0 = rank t := by simp
  refine ⟨List.ofFn rank, ⟨hw, fun a => ?_, fun t t' ht => ?_, ?_⟩, by simp, fun v hv => ?_⟩
  · refine (Finset.card_le_card fun t ht => ?_).trans (hc (σ a))
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact Nat.count_injective (hu t) (hu a) ht
  · simpa only [hs] using Nat.count_strict_mono (hu t) (hp t t' ht)
  · refine (Finset.card_le_card fun t ht => ?_).trans hl
    simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.trans_le (Nat.succ_le_succ (Nat.count_le _))
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv
    -- Fewer start times below that of `t` are in use than there are jobs.
    have hf : (Set.ofPred used).Finite := Set.finite_range σ
    refine (Nat.count_lt_card hf (hu t)).trans_le ?_
    rw [show hf.toFinset = Finset.univ.image σ by ext; simp [used]]
    exact Finset.card_image_le.trans (by simp)

/-! ### The check is polynomial-time -/

-- Counting among the elements of `Fin n` is counting among the numbers below `n`.
private theorem card_filter_fin {n : ℕ} (p : ℕ → Bool) :
    (Finset.univ.filter fun t : Fin n => p t = true).card = ((List.range n).filter p).length := by
  rw [← List.countP_ofFn, ← List.countP_eq_length_filter, List.ofFn_eq_map,
    List.map_coe_finRange_eq_range]

open Classical in
private theorem polyCheck : PolyRaw fun z : Instance × List ℕ => decide (Check z.1 z.2) := by
  -- The numbers of the jobs, and the test for an immediate predecessor on two of them.
  let N := fun z : Instance × List ℕ => List.range z.1.1.1.length
  let imm := fun (z : Instance × List ℕ) (a b : ℕ) => decide ((a, b) ∈ z.1.1.2.1) &&
    (N z).all fun c => !(decide ((a, c) ∈ z.1.1.2.1) && decide ((c, b) ∈ z.1.1.2.1))
  have h : PolyRaw fun z : Instance × List ℕ =>
      z.1.1.1.all (fun d => decide (0 < d)) && decide (0 < z.1.1.2.2) &&
      decide (z.1.1.2.2 ≤ z.1.1.1.length) &&
      z.1.1.2.1.all (fun e => decide (e.1 < z.1.1.1.length) && decide (e.2 < z.1.1.1.length)) &&
      (N z).all (fun a => !decide ((a, a) ∈ z.1.1.2.1)) &&
      (N z).all (fun a => (N z).all fun b => (N z).all fun c =>
        !decide ((a, b) ∈ z.1.1.2.1) || (!decide ((b, c) ∈ z.1.1.2.1) ||
          decide ((a, c) ∈ z.1.1.2.1))) &&
      (N z).all (fun t => (N z).all fun a => (N z).all fun b =>
        (!imm z a t || (!imm z b t || decide (a = b))) &&
          (!imm z t a || (!imm z t b || decide (a = b)))) &&
      decide (0 < z.1.2) && decide (z.1.2 < z.1.1.1.length) &&
      (N z).all (fun a =>
        decide (((N z).filter fun t => decide (z.2.getD t 0 = z.2.getD a 0)).length ≤ z.1.2)) &&
      (N z).all (fun a => (N z).all fun b =>
        !decide ((a, b) ∈ z.1.1.2.1) || decide (z.2.getD a 0 < z.2.getD b 0)) &&
      decide (((N z).filter fun t =>
        decide (z.1.1.1.getD t 0 < z.2.getD t 0 + 1)).length ≤ z.1.1.2.2) := by
    dsimp only [imm, N]
    fun_prop
  refine h.congr fun ⟨⟨⟨ds, es, k⟩, b⟩, s⟩ => ?_
  have hN (p : ℕ → Bool) :
      (N (((ds, es, k), b), s)).all p = true ↔ ∀ a : Fin ds.length, p a = true := by
    simp [N, Fin.forall_iff]
  have hcard (p : ℕ → Bool) : ((N (((ds, es, k), b), s)).filter p).length =
      (Finset.univ.filter fun t : Fin ds.length => p t = true).card := (card_filter_fin p).symm
  have himm (a c : Fin ds.length) : imm (((ds, es, k), b), s) a c = true ↔
      ImmediatePredecessor (ds, es, k) a c := by
    simp only [imm, hN, ImmediatePredecessor, Prec, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true]
  have hget (t : Fin ds.length) : ds.getD t 0 = ds.get t := by simp
  have horder (r : Fin ds.length → Fin ds.length → Prop) :
      IsStrictOrder _ r ↔ (∀ a, ¬ r a a) ∧ ∀ a b c, r a b → r b c → r a c :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  rw [Bool.eq_iff_iff]
  simp only [Check, WellFormed, TardyTasksUnitChains.WellFormed, horder, Prec, deadline, hN,
    hcard, himm, hget, Fin.ext_iff, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, ← imp_iff_not_or, forall_and,
    and_assoc]
  rfl

/-! ### Membership -/

/-- **PARALLEL BATCHING `1|chains;p_i=1;p-batch;b<n|ΣU_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitParallelBatchingLateJobs_mem_NP :
    chainsUnitParallelBatchingLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_list hn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn)) hn)
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_list hn')
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn' hn')) hn')) hn')
    (polyCanonical_list hn) (polyDecodable_list hn')
    (P := fun i => WellFormed i ∧ ChainsUnitParallelBatchingLateJobsFeasible i) (fun x => ?_)
    polyCheck (fun i s h => check_sound (of_decide_eq_true h))
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · unfold chainsUnitParallelBatchingLateJobsDec
    cases bitDecode (α := Instance) x <;> simp
  · obtain ⟨s, hs, hl, hb⟩ := check_complete hw hf
    have hi : i.1.1.length ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i.1.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    refine ⟨s, decide_eq_true hs, ?_⟩
    simpa using bounded_nat_list_encode_length_le s _ (hl.trans_le hi)
      fun v hv => (hb v hv).trans_le hi

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobs
