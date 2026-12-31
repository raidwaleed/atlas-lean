/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Range

/-!
# Two processors, chains and a unit resource: membership in NP

The verifier reads a list of start times in task order and generates the task indices from
the number of requirement rows. For a well-formed instance, it checks the two-processor limit
on triples of tasks and the unit resource limit on pairs, without enumerating time slots up
to the binary deadline.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open ResourceConstrainedScheduling (Task req bound running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance Prec PrecedenceFeasible)

/-! ### The finite checks -/

private abbrev Instance := PrecedenceResourceSchedulingInstance

private abbrev shape (i : Instance) : Prop :=
  i.1.1 = 2 ∧ i.1.2.1 = 1 ∧ i.1.2.2.1.length = 1 ∧ bound i.1 0 = 1 ∧
    (∀ r ∈ i.1.2.2.2.1, r.length = 1 ∧ r.getD 0 0 < 2) ∧ 0 < i.1.2.2.2.2 ∧
    ∀ p ∈ i.2, p.1 < i.1.2.2.2.1.length ∧ p.2 < i.1.2.2.2.1.length

private abbrev cover (i : Instance) (ids : List ℕ) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2 ∧ ∀ c ∈ ids, ¬ ((a, c) ∈ i.2 ∧ (c, b) ∈ i.2)

private abbrev orderCheck (i : Instance) (ids : List ℕ) : Prop :=
  (∀ a ∈ ids, (a, a) ∉ i.2) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, (a, b) ∈ i.2 → (b, c) ∈ i.2 → (a, c) ∈ i.2) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, cover i ids a b → cover i ids a c → b = c) ∧
  ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, cover i ids b a → cover i ids c a → b = c

private abbrev slotCheck (i : Instance) (ids times : List ℕ) : Prop :=
  (∀ a ∈ ids, times.getD a 0 < i.1.2.2.2.2) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, (a, b) ∈ i.2 → times.getD a 0 < times.getD b 0) ∧
  (∀ a ∈ ids, ∀ b ∈ ids, times.getD a 0 = times.getD b 0 →
    (i.1.2.2.2.1.getD a []).getD 0 0 = 1 → (i.1.2.2.2.1.getD b []).getD 0 0 = 1 → a = b) ∧
  ∀ a ∈ ids, ∀ b ∈ ids, ∀ c ∈ ids, times.getD a 0 = times.getD b 0 →
    times.getD a 0 = times.getD c 0 → a = b ∨ a = c ∨ b = c

private abbrev check (v : Instance × List ℕ) : Prop :=
  let n := v.1.1.2.2.2.1.length
  (shape v.1 ∧ orderCheck v.1 (List.range n)) ∧ v.2.length = n ∧
    slotCheck v.1 (List.range n) v.2

open Classical in
private theorem polyCheck : PolyRaw (fun v => decide (check v)) := by
  simp only [check, List.decide_forall_mem, Bool.decide_and, Bool.decide_or,
    decide_not, decide_implies, dite_eq_ite, Bool.ite_true_right]
  unfold bound
  fun_prop

/-! ### Correctness -/

private theorem overRange (n : ℕ) (P : ℕ → Prop) :
    (∀ a ∈ List.range n, P a) ↔ ∀ a : Fin n, P a.val := by
  simp only [List.mem_range, Fin.forall_iff]

private theorem order_iff (i : Instance) :
    orderCheck i (List.range i.1.2.2.2.1.length) ↔
      IsStrictOrder (Task i.1) (Prec i) ∧ IsChains i := by
  simp only [orderCheck, cover, overRange, Fin.val_inj]
  constructor
  · rintro ⟨irr, tr, hc⟩
    exact ⟨{ irrefl := irr, trans := tr }, hc⟩
  · rintro ⟨ho, hc⟩
    exact ⟨ho.irrefl, ho.trans, hc⟩

private theorem shape_order_iff (i : Instance) :
    (shape i ∧ orderCheck i (List.range i.1.2.2.2.1.length)) ↔ WellFormed i := by
  rw [order_iff]
  constructor
  · rintro ⟨⟨hm, hr, hl, hb, rows, hd, pairs⟩, ho, hc⟩
    refine ⟨⟨⟨by omega, by omega, hl.trans hr.symm, ?_, ?_, hd⟩, pairs, ho⟩, hm, hr, hb, hc⟩
    · obtain ⟨b, he⟩ := List.length_eq_one_iff.mp hl
      simp [bound, he] at hb
      simp [he, hb]
    · intro r h
      obtain ⟨hs, hv⟩ := rows r h
      refine ⟨hs.trans hr.symm, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      change r.getD 0 0 ≤ bound i.1 0
      omega
  · rintro ⟨⟨⟨-, -, hl, -, rows, hd⟩, pairs, ho⟩, hm, hr, hb, hc⟩
    refine ⟨⟨hm, hr, hl.trans hr, hb, ?_, hd, pairs⟩, ho, hc⟩
    intro r h
    obtain ⟨hs, hv⟩ := rows r h
    have h0 : r.getD 0 0 ≤ bound i.1 0 := hv 0 (by omega)
    exact ⟨hs.trans hr, by omega⟩

private theorem running_iff {i : Instance} (σ : Task i.1 → ℕ) (u : ℕ) (t : Task i.1) :
    t ∈ running i.1 σ u ↔ σ t = u := by
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem processors_iff (i : Instance) (σ : Task i.1 → ℕ) :
    (∀ u, (running i.1 σ u).card ≤ 2) ↔
      ∀ a b c, σ a = σ b → σ a = σ c → a = b ∨ a = c ∨ b = c := by
  simp only [← not_lt, Finset.two_lt_card_iff, running_iff (i := i)]
  constructor
  · intro h a b c hab hac
    by_contra! hn
    exact h (σ a) ⟨a, b, c, rfl, hab.symm, hac.symm, hn⟩
  · rintro h u ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    exact (h a b c (ha.trans hb.symm) (ha.trans hc.symm)).elim hab (fun e => e.elim hac hbc)

private theorem resource_iff {i : Instance} (hw : WellFormed i) (σ : Task i.1 → ℕ) :
    (∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k) ↔
      ∀ a b, σ a = σ b → req i.1 a 0 = 1 → req i.1 b 0 = 1 → a = b := by
  have hr := hw.2.2.1
  have hb := hw.2.2.2.1
  have hreq (t : Task i.1) : req i.1 t 0 ≤ 1 := by
    have hm : i.1.2.2.2.1.getD t [] ∈ i.1.2.2.2.1 := by
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact List.getElem_mem _
    rw [← hb]
    exact (hw.1.1.2.2.2.2.1 _ hm).2 0 (by omega)
  have load (u : ℕ) : (∑ t ∈ running i.1 σ u, req i.1 t 0) =
      ((running i.1 σ u).filter fun t => req i.1 t 0 = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hreq t
    split <;> omega
  rw [hr]
  simp only [Nat.lt_one_iff, forall_eq, hb, load, Finset.card_le_one, Finset.mem_filter,
    running_iff (i := i)]
  exact ⟨fun h a b he ha hb => h (σ a) a ⟨rfl, ha⟩ b ⟨he.symm, hb⟩,
    fun h _ a ha b hb => h a b (ha.1.trans hb.1.symm) ha.2 hb.2⟩

private theorem slots_iff {i : Instance} (hw : WellFormed i) (times : List ℕ)
    (σ : Task i.1 → ℕ) (ht : ∀ a, times.getD a.val 0 = σ a) :
    slotCheck i (List.range i.1.2.2.2.1.length) times ↔
      (∀ a, σ a + 1 ≤ i.1.2.2.2.2) ∧ (∀ u, (running i.1 σ u).card ≤ i.1.1) ∧
      (∀ a b, Prec i a b → σ a + 1 ≤ σ b) ∧
      ∀ u, ∀ k < i.1.2.1, ∑ t ∈ running i.1 σ u, req i.1 t k ≤ bound i.1 k := by
  rw [hw.2.1, processors_iff i, resource_iff hw]
  simp only [slotCheck, overRange, ht, Fin.val_inj, Prec, req, Nat.succ_le_iff]
  exact ⟨fun h => ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩⟩

private theorem sound {i : Instance} {times : List ℕ} (h : check (i, times)) :
    WellFormed i ∧ PrecedenceFeasible i := by
  have hw := (shape_order_iff i).mp h.1
  exact ⟨hw, _, (slots_iff hw times (fun a => times.getD a.val 0) (fun _ => rfl)).mp h.2.2⟩

private theorem complete {i : Instance} (hw : WellFormed i) (hf : PrecedenceFeasible i) :
    ∃ times, check (i, times) ∧
      (bitEncode times).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨σ, hs⟩ := hf
  refine ⟨List.ofFn σ, ⟨(shape_order_iff i).mpr hw, List.length_ofFn,
    (slots_iff hw (List.ofFn σ) σ ?_).mpr hs⟩, ?_⟩
  · intro a
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  -- The input encodes a row per task and the deadline in binary.
  · have hsize : i.1.2.2.2.1.length ≤ (bitEncode i).length ∧
        i.1.2.2.2.2.size ≤ (bitEncode i).length := by
      have := length_le_length_bitEncode i.1.2.2.2.1
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    refine (list_nat_encode_length_le (List.ofFn σ) (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.le.trans hsize.1))
    intro t ht
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ht
    exact (Nat.size_le_size (Nat.le_of_succ_le (hs.1 a))).trans hsize.2

/-- **RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem resourceConstrainedSchedulingChainsUnitResource_mem_NP :
    resourceConstrainedSchedulingChainsUnitResourceDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have cl := polyCanonical_list c
  have d := polyDecodable_nat
  have dl := polyDecodable_list d
  have hc : PolyCanonical Instance :=
    polyCanonical_prod (polyCanonical_prod c (polyCanonical_prod c
      (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list cl) c))))
      (polyCanonical_list (polyCanonical_prod c c))
  have hd : PolyDecodable Instance :=
    polyDecodable_prod (polyDecodable_prod d (polyDecodable_prod d
      (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list dl) d))))
      (polyDecodable_list (polyDecodable_prod d d))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrecedenceFeasible i)
    hc hd cl dl (fun x => ?_) polyCheck (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) (fun i h => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [resourceConstrainedSchedulingChainsUnitResourceDec, hx]
  · obtain ⟨times, ht, hlen⟩ := complete h.1 h.2
    exact ⟨times, decide_eq_true ht, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource
