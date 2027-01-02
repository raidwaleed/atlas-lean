/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two processors, unit jobs in chains and weighted completion time

A certificate is a list of start times in job order; a missing entry counts as zero, and entries
past the last job are ignored. The check on a decoded instance and a certificate tests the listed
processing times and pairs, tests every triple of jobs for the order, chain and capacity
conditions, and compares the weighted completion time with the threshold. It passes exactly when
the instance is well formed and the start times are a schedule within the threshold (`check_iff`).

A well-formed instance with such a schedule also has one whose start times are below the number of
jobs (`compact`). The list of these start times is an accepted certificate of encoded length at
most `ℓ (2 ℓ + 1)`, where `ℓ` is the encoded length of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open TwoProcessorTreePrecedenceCompletionTime (TwoProcessorTreePrecedenceCompletionTimeInstance
  TwoProcessorTreePrecedenceCompletionTimeFeasible Task toParent Prec ImmediatePredecessor)
open SchedulingToMinimizeWeightedCompletionTime (running taskLength weight weightedCompletionTime)

private abbrev Input := TwoProcessorTreePrecedenceCompletionTimeInstance

/-! ### The check on decoded instances and start times -/

-- The pair `(a, b)` is listed.
private def listed (i : Input) (a b : ℕ) : Bool := decide ((a, b) ∈ i.2.2.2)

-- The pair `(a, b)` is listed, and no job lies between `a` and `b`.
private def direct (i : Input) (a b : ℕ) : Bool :=
  listed i a b && (List.range i.2.1.length).all fun j => !(listed i a j && listed i j b)

-- The conditions on three jobs with start times `t`: listed pairs start in order and are
-- transitive, immediate successors and predecessors are unique, and no three jobs share a slot.
private def triple (i : Input) (t : List ℕ) (a b c : ℕ) : Bool :=
  (!listed i a b || decide (t.getD a 0 < t.getD b 0)) &&
    (!(listed i a b && listed i b c) || listed i a c) &&
    (!(direct i a b && direct i a c) || decide (b = c)) &&
    (!(direct i b a && direct i c a) || decide (b = c)) &&
    (!(decide (t.getD a 0 = t.getD b 0) && decide (t.getD a 0 = t.getD c 0)) ||
      (decide (a = b) || decide (a = c) || decide (b = c)))

-- The instance has two processors, unit jobs and pairs naming jobs, every three jobs pass `triple`,
-- and the weighted completion time is at most the threshold.
private def check (z : Input × List ℕ) : Bool :=
  decide (z.1.1 = 2) && (z.1.2.1.all fun p => decide (p.1 = 1)) &&
    (z.1.2.2.2.all fun e => decide (e.1 < z.1.2.1.length) && decide (e.2 < z.1.2.1.length)) &&
    ((List.range z.1.2.1.length).all fun a => (List.range z.1.2.1.length).all fun b =>
      (List.range z.1.2.1.length).all fun c => triple z.1 z.2 a b c) &&
    decide (((List.range z.1.2.1.length).map fun a =>
      (z.2.getD a 0 + 1) * (z.1.2.1.getD a (0, 0)).2).sum ≤ z.1.2.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check triple direct listed
  fun_prop

/-! ### Relating the check to schedules -/

-- The start times `s` respect the number of processors and the listed pairs, and the weighted
-- completion time is at most the threshold.
private def Schedule (i : Input) (s : Task i → ℕ) : Prop :=
  (∀ u, (running (toParent i) s u).card ≤ i.1) ∧
    (∀ a b, Prec i a b → s a + taskLength (toParent i) a ≤ s b) ∧
    weightedCompletionTime (toParent i) s ≤ i.2.2.1

private theorem unitLength {i : Input} (h : ∀ p ∈ i.2.1, p.1 = 1) (a : Task i) :
    taskLength (toParent i) a = 1 := h _ (List.get_mem _ a)

private theorem seats_iff {i : Input} (h : ∀ p ∈ i.2.1, p.1 = 1) (s : Task i → ℕ) :
    (∀ a b c, s a = s b → s a = s c → a = b ∨ a = c ∨ b = c) ↔
      ∀ u, (running (toParent i) s u).card ≤ 2 := by
  have run (u : ℕ) (a : Task i) : a ∈ running (toParent i) s u ↔ s a = u := by
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, unitLength h]
    omega
  constructor
  · intro hs u
    by_contra! hf
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hf
    rw [run] at ha hb hc
    have := hs a b c (ha.trans hb.symm) (ha.trans hc.symm)
    tauto
  · intro hr a b c hab hac
    by_contra! hn
    obtain ⟨nab, nac, nbc⟩ := hn
    exact (hr (s a)).not_gt (Finset.two_lt_card_iff.mpr ⟨a, b, c, (run _ _).mpr rfl,
      (run _ _).mpr hab.symm, (run _ _).mpr hac.symm, nab, nac, nbc⟩)

private theorem direct_iff {i : Input} (a b : Task i) :
    direct i a b = true ↔ ImmediatePredecessor i a b := by
  simp [direct, listed, ImmediatePredecessor, Prec, Fin.forall_iff, imp_iff_not_or]

private theorem triple_iff {i : Input} (t : List ℕ) (a b c : Task i) :
    triple i t a b c = true ↔
      (Prec i a b → t.getD a 0 < t.getD b 0) ∧ (Prec i a b → Prec i b c → Prec i a c) ∧
        (ImmediatePredecessor i a b → ImmediatePredecessor i a c → b = c) ∧
        (ImmediatePredecessor i b a → ImmediatePredecessor i c a → b = c) ∧
        (t.getD a 0 = t.getD b 0 → t.getD a 0 = t.getD c 0 → a = b ∨ a = c ∨ b = c) := by
  simp only [triple, listed, Prec, ← direct_iff, Fin.ext_iff]
  grind

private theorem cost_eq {i : Input} (h : ∀ p ∈ i.2.1, p.1 = 1) (t : List ℕ) :
    ((List.range i.2.1.length).map fun a =>
      (t.getD a 0 + 1) * (i.2.1.getD a (0, 0)).2).sum =
      weightedCompletionTime (toParent i) fun a => t.getD a 0 := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  exact Finset.sum_congr rfl fun a _ => by simp [unitLength h, weight]

private theorem check_iff (i : Input) (t : List ℕ) :
    check (i, t) = true ↔ WellFormed i ∧ Schedule i fun a => t.getD a 0 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨hm, hp⟩, he⟩, ht⟩, hk⟩
    have T (a b c : Task i) := (triple_iff t a b c).mp (ht a a.isLt b b.isLt c c.isLt)
    refine ⟨⟨hm, hp, he,
      { irrefl a h := lt_irrefl _ ((T a a a).1 h), trans a b c := (T a b c).2.1 },
      fun a b c => (T a b c).2.2.1, fun a b c => (T a b c).2.2.2.1⟩, ?_, fun a b h => ?_,
      cost_eq hp t ▸ hk⟩
    · rw [hm]
      exact (seats_iff hp _).mp fun a b c => (T a b c).2.2.2.2
    · rw [unitLength hp]
      exact (T a b a).1 h
  · rintro ⟨⟨hm, hp, he, rel, hin, hout⟩, cap, order, hk⟩
    rw [hm] at cap
    refine ⟨⟨⟨⟨hm, hp⟩, he⟩, fun a ha b hb c hc => (triple_iff t ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩).mpr
      ⟨fun h => ?_, rel.trans _ _ _, hin _ _ _, hout _ _ _, (seats_iff hp _).mpr cap _ _ _⟩⟩,
      (cost_eq hp t).trans_le hk⟩
    simpa only [unitLength hp, Nat.succ_le_iff] using order _ _ h

-- A well-formed instance with a feasible schedule has one whose start times are below the number of
-- jobs. Rank the distinct occupied slots, not the jobs: simultaneous starts stay simultaneous.
private theorem compact {i : Input} (wf : WellFormed i)
    (feas : TwoProcessorTreePrecedenceCompletionTimeFeasible i) :
    ∃ s : Task i → ℕ, (∀ a, s a < i.2.1.length) ∧ Schedule i s := by
  obtain ⟨t, hr, ht, hk⟩ := feas
  let occupied := Finset.univ.image t
  let prior := fun a => occupied.filter (· < t a)
  let s := fun a => (prior a).card
  have self (a) : t a ∈ occupied := Finset.mem_image_of_mem t (Finset.mem_univ a)
  have smaller (a b) (h : t a < t b) : s a < s b := by
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp_right fun k => k.trans h)
    · have := sub (Finset.mem_filter.mpr ⟨self a, h⟩)
      exact (lt_irrefl _ (Finset.mem_filter.mp this).2)
  have reflect (a b) (h : s a = s b) : t a = t b :=
    le_antisymm (le_of_not_gt fun k => h.symm.not_lt (smaller b a k))
      (le_of_not_gt fun k => h.not_lt (smaller a b k))
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro a
    have hs : prior a ⊂ occupied := by
      refine ⟨Finset.filter_subset _ _, fun sub => ?_⟩
      exact (lt_irrefl _ (Finset.mem_filter.mp (sub (self a))).2)
    simpa [TwoProcessorTreePrecedenceCompletionTime.Task, s] using
      (Finset.card_lt_card hs).trans_le Finset.card_image_le
  · rw [wf.1] at hr ⊢
    exact (seats_iff wf.2.1 s).mp fun a b c ab ac =>
      (seats_iff wf.2.1 t).mpr hr a b c (reflect a b ab) (reflect a c ac)
  · intro a b e
    rw [unitLength wf.2.1]
    exact smaller a b (by simpa only [unitLength wf.2.1, Nat.succ_le_iff] using ht a b e)
  · apply le_trans _ hk
    refine Finset.sum_le_sum fun a _ => ?_
    have sub : prior a ⊆ Finset.range (t a) := fun x h =>
      Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    have hs : s a ≤ t a := (Finset.card_le_card sub).trans_eq (Finset.card_range _)
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _)

/-- **TWO-PROCESSOR UNIT-TIME CHAINS SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME (`P2|pᵢ = 1;
chains|∑wᵢCᵢ`) belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem twoProcessorUnitChainsWeightedCompletion_mem_NP :
    twoProcessorUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have cn := polyCanonical_list (polyCanonical_prod hn hn)
  have dn := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hn (polyCanonical_prod cn (polyCanonical_prod hn cn)))
    (polyDecodable_prod hd (polyDecodable_prod dn (polyDecodable_prod hd dn)))
    (polyCanonical_list hn) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ TwoProcessorTreePrecedenceCompletionTimeFeasible i)
    (fun x => ?_) polyCheck (fun i t h => ((check_iff i t).mp h).imp_right fun hs => ⟨_, hs⟩)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨wf, feas⟩ => ?_
  · cases h : bitDecode (α := Input) x <;> simp [twoProcessorUnitChainsWeightedCompletionDec, h]
  · obtain ⟨s, hs, sched⟩ := compact wf feas
    have hl : i.2.1.length ≤ (bitEncode i).length := by
      have := PolyRaw.length_le_encode_list i.2.1
      simp only [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    refine ⟨List.ofFn s, (check_iff i _).mpr ⟨wf, by simpa using sched⟩, ?_⟩
    simpa using bounded_nat_list_encode_length_le (List.ofFn s) _ (by simpa using hl) fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (hs j).trans_le hl

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsWeightedCompletion
