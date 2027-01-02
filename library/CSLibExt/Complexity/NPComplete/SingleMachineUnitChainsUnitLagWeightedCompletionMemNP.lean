/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted completion time for unit jobs in chains with unit lags on one machine is in NP

The certificate lists one start time per job. The verifier checks that the instance is well
formed, that the listed starts are distinct and respect the lags, and that the weighted
completion time is within the budget.

For completeness, take a well-formed instance with `n` jobs and a feasible schedule, and keep only
the time slots at which a job starts or finishes. This preserves both strict order and gaps of at
least two, even for jobs of weight zero, and gives a feasible schedule whose starts are at most
`2 * n`. The list of its starts is an accepted certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open SingleMachineChainsTimeLagMakespan (SingleMachineChainsTimeLagMakespanInstance)
open Finset

private abbrev Inst := SingleMachineChainsTimeLagMakespanInstance

-- The check of an instance `z.1` against the list `z.2` of the start times of its jobs.
private def check (z : Inst × List ℕ) : Bool :=
  decide (z.1.2.2.1 = 1) && decide (z.1.2.1.flatten.dedup = z.1.2.1.flatten) &&
  (z.1.2.1.flatten.all fun j => decide (j < z.1.1.length)) &&
  decide (z.2.length = z.1.1.length) && decide (z.2.dedup = z.2) &&
  (z.1.2.1.all fun c => (List.range c.length).all fun k => !decide (k + 1 < c.length) ||
    decide (z.2.getD (c.getD k 0) 0 + 2 ≤ z.2.getD (c.getD (k + 1) 0) 0)) &&
  decide (((List.range z.1.1.length).map fun j =>
    z.1.1.getD j 0 * (z.2.getD j 0 + 1)).sum ≤ z.1.2.2.2)

private theorem check_iff (i : Inst) (s : List ℕ) :
    check (i, s) = true ↔ WellFormed i ∧ s.length = i.1.length ∧ s.Nodup ∧
      (∀ c ∈ i.2.1, ∀ k, k + 1 < c.length →
        s.getD (c.getD k 0) 0 + 2 ≤ s.getD (c.getD (k + 1) 0) 0) ∧
      ∑ j ∈ Finset.range i.1.length, weight i j * (s.getD j 0 + 1) ≤ i.2.2.2 := by
  have hsum : ((List.range i.1.length).map fun j => i.1.getD j 0 * (s.getD j 0 + 1)).sum =
      ∑ j ∈ Finset.range i.1.length, weight i j * (s.getD j 0 + 1) := rfl
  have hc (c : List ℕ) : (∀ k < c.length, ¬ k + 1 < c.length ∨
      s.getD (c.getD k 0) 0 + 2 ≤ s.getD (c.getD (k + 1) 0) 0) ↔ ∀ k, k + 1 < c.length →
        s.getD (c.getD k 0) 0 + 2 ≤ s.getD (c.getD (k + 1) 0) 0 :=
    ⟨fun h k hk => (h k (by omega)).resolve_left (not_not.mpr hk),
      fun h k _ => (em _).symm.imp_right (h k)⟩
  simp only [check, hsum, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, List.dedup_eq_self, hc, WellFormed,
    SingleMachineChainsTimeLagMakespan.WellFormed]
  tauto

private theorem sound {i : Inst} {s : List ℕ} (h : check (i, s) = true) :
    WellFormed i ∧ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i := by
  obtain ⟨hw, hl, hs, hc, hK⟩ := (check_iff i s).mp h
  refine ⟨hw, fun j => s.getD j 0, ⟨fun a b he => ?_, fun _ _ hlt => hlt⟩, ?_, hK⟩
  · have ha := a.isLt.trans_eq hl.symm
    have hb := b.isLt.trans_eq hl.symm
    simp only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at he
    exact Fin.ext (hs.getElem_inj_iff.mp he)
  · simpa only [hw.2] using hc

-- Counting retained slots strictly before a time never increases it.
private theorem compress (n : ℕ) (S : ℕ → ℕ) :
    ∃ R : ℕ → ℕ, (∀ j, R j ≤ 2 * n) ∧ (∀ j, R j ≤ S j) ∧
      (∀ j < n, ∀ k, S j < S k → R j < R k) ∧
      ∀ j < n, ∀ k, S j + 2 ≤ S k → R j + 2 ≤ R k := by
  let A := (Finset.range n).image S ∪ (Finset.range n).image (fun j => S j + 1)
  let r := fun t => (A.filter (· < t)).card
  have step {a b : ℕ} (ha : a ∈ A) (hab : a < b) : r a < r b := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hab⟩,
      fun h => (lt_irrefl a) (mem_filter.mp (h (mem_filter.mpr ⟨ha, hab⟩))).2⟩
  have keep (j) (hj : j < n) : S j ∈ A :=
    mem_union_left _ (mem_image_of_mem S (mem_range.mpr hj))
  refine ⟨fun j => r (S j), fun j => ?_, fun j => ?_, fun j hj _ => step (keep j hj), ?_⟩
  · apply (card_filter_le _ _).trans
    apply (card_union_le _ _).trans
    simpa [two_mul] using Nat.add_le_add
      (card_image_le (s := Finset.range n) (f := S))
      (card_image_le (s := Finset.range n) (f := fun j => S j + 1))
  · exact (card_le_card (t := Finset.range (S j)) fun _ h =>
      mem_range.mpr (mem_filter.mp h).2).trans (card_range _).le
  · intro j hj k h
    have he : S j + 1 ∈ A := mem_union_right _ (mem_image_of_mem (fun j => S j + 1)
      (mem_range.mpr hj))
    exact Nat.lt_of_le_of_lt (step (keep j hj) (Nat.lt_succ_self _)) (step he h)

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i) :
    ∃ s : List ℕ, check (i, s) = true ∧ s.length = i.1.length ∧ ∀ a ∈ s, a ≤ 2 * i.1.length := by
  obtain ⟨S, hS, hc, hK⟩ := hf
  obtain ⟨R, hR, hle, hstrict, hgap⟩ := compress i.1.length S
  have entry {j : ℕ} (h : j < i.1.length) :
      ((List.range i.1.length).map R).getD j 0 = R j := by
    simp [List.getD_eq_getElem?_getD, h]
  refine ⟨(List.range i.1.length).map R, (check_iff _ _).mpr ⟨hw, by simp, ?_, ?_, ?_⟩,
    by simp, fun a ha => ?_⟩
  · refine List.nodup_range.map_on fun j hj k hk h => ?_
    rw [List.mem_range] at hj hk
    rcases lt_trichotomy (S j) (S k) with hl | he | hg
    · exact ((hstrict j hj k hl).ne h).elim
    · exact congrArg Fin.val (hS.1 (a₁ := ⟨j, hj⟩) (a₂ := ⟨k, hk⟩) he)
    · exact ((hstrict k hk j hg).ne h.symm).elim
  · intro c hm k h
    have hj (a) (ha : a < c.length) : c.getD a 0 < i.1.length := by
      rw [List.getD_eq_getElem _ _ ha]
      exact hw.1.2 _ (List.mem_flatten.mpr ⟨c, hm, List.getElem_mem ha⟩)
    rw [entry (hj k (by omega)), entry (hj _ h)]
    exact hgap _ (hj k (by omega)) _ (by simpa only [hw.2] using hc c hm k h)
  · refine (sum_le_sum fun j hj => ?_).trans hK
    rw [entry (Finset.mem_range.mp hj)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hle j) 1)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
    exact hR j

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

/-- **`1|chains(1);p_i=1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem singleMachineUnitChainsUnitLagWeightedCompletion_mem_NP :
    singleMachineUnitChainsUnitLagWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have l := polyCanonical_list polyCanonical_nat
  have l' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ SingleMachineUnitChainsUnitLagWeightedCompletionFeasible i)
    (polyCanonical_prod l (polyCanonical_prod (polyCanonical_list l)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod l' (polyDecodable_prod (polyDecodable_list l')
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    l l' (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (Polynomial.X * (4 * Polynomial.X + 1)) fun i hi => ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [singleMachineUnitChainsUnitLagWeightedCompletionDec, hx]
  · obtain ⟨s, hs, hl, hb⟩ := complete hi.1 hi.2
    refine ⟨s, hs, (length_bitEncode_list_le (m := 2 * i.1.length) fun a ha => ?_).trans ?_⟩
    · rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self a).trans (hb a ha)
    · have hn : i.1.length ≤ (bitEncode i).length := by
        have := PolyRaw.length_le_encode_list i.1
        rw [length_bitEncode_prod]
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      exact Nat.mul_le_mul (hl.trans_le hn) (by omega)

end MetaMathlibExt.Complexity.NPComplete.SingleMachineUnitChainsUnitLagWeightedCompletion
