/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Count

/-!
# Weighted completion time in a two-machine unit flow shop with chains is in NP

The certificate lists one time per job, the start of its operation on the first machine; the
operation on the second machine starts one time unit later. This loses nothing, since the first
operation of a job can always be delayed until just before its second one. Strict progress along
arcs rules out cycles.

Counting only the time slots in use before each start gives a yes-instance an accepted certificate
with entries of at most twice the number of jobs, even when some jobs have weight zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job Arc WellFormed)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := TwoProcessorUnitFlowShopChainsTardinessInstance

-- The list `z.2` gives every job a different start time on the first machine, every arc joins two
-- jobs and leaves room for both operations of its tail, two arcs share their tails exactly when
-- they share their heads, and the total weighted completion time is at most the bound.
private def check (z : Instance × List ℕ) : Bool :=
  decide (z.2.length = z.1.1.length) && decide (z.2.dedup = z.2) &&
    (z.1.2.1.all fun a => decide (a.1 < z.1.1.length ∧ a.2 < z.1.1.length) &&
      decide (z.2.getD a.1 0 + 1 < z.2.getD a.2 0) &&
      z.1.2.1.all fun b => decide (decide (a.1 = b.1) = decide (a.2 = b.2))) &&
    decide (((List.range z.1.1.length).map fun j =>
      z.1.1.getD j 0 * (z.2.getD j 0 + 2)).sum ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check
  fun_prop

private theorem sound (i : Instance) (s : List ℕ) (h : check (i, s) = true) :
    WellFormed i ∧ UnitFlowShopChainsWeightedCompletionFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    decide_eq_decide, and_assoc] at h
  obtain ⟨hl, hs, ha, hk⟩ := h
  have path {j k : Job i} (p : Relation.TransGen (Arc i) j k) : s.getD j 0 < s.getD k 0 := by
    induction p with
    | single e => exact (Nat.lt_succ_self _).trans (ha _ e).2.2.1
    | tail _ e ih => exact ih.trans ((Nat.lt_succ_self _).trans (ha _ e).2.2.1)
  refine ⟨⟨fun a e => ⟨(ha a e).1, (ha a e).2.1⟩,
    fun a ea b eb h => Prod.ext h (((ha a ea).2.2.2 b eb).mp h),
    fun a ea b eb h => Prod.ext (((ha a ea).2.2.2 b eb).mpr h) h, fun j p => (path p).false⟩,
    fun m j => s.getD j 0 + m, ⟨fun m => ⟨fun j k h => ?_, fun _ _ h => h⟩, fun j => le_rfl⟩,
    fun a b e => (ha _ e).2.2.1, ?_⟩
  · have hj : j.val < s.length := j.isLt.trans_eq hl.symm
    have hk : k.val < s.length := k.isLt.trans_eq hl.symm
    simp only [Nat.add_right_cancel_iff, List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hk] at h
    exact Fin.ext (hs.getElem_inj_iff.mp h)
  · refine le_trans (le_of_eq ?_) hk
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_range _).symm
    rw [List.getD_eq_getElem _ _ j.isLt]
    rfl

-- In a feasible schedule, let every first operation run just before its second operation, and then
-- start it at the number of earlier slots in which some operation runs. This number is at most the
-- start time that it replaces, and it grows by one over each slot in use.
private theorem complete (i : Instance) (hw : WellFormed i)
    (hf : UnitFlowShopChainsWeightedCompletionFeasible i) :
    ∃ s : List ℕ, check (i, s) = true ∧ s.length = i.1.length ∧
      ∀ t ∈ s, t ≤ 2 * i.1.length := by
  classical
  obtain ⟨σ, ⟨hm, hflow⟩, hp, hk⟩ := hf
  let u (j : Job i) := σ 1 j - 1
  have hu (j : Job i) : σ 0 j ≤ u j ∧ σ 1 j = u j + 1 := by
    have : σ 0 j + 1 ≤ σ 1 j := hflow j
    grind
  let p (t : ℕ) : Prop := ∃ j, t = u j ∨ t = u j + 1
  have hc (j : Job i) : Nat.count p (u j + 1) = Nat.count p (u j) + 1 := by
    rw [Nat.count_succ, ite_eq_left ⟨j, .inl rfl⟩]
  have card (t : ℕ) : Nat.count p t ≤ 2 * i.1.length := by
    have hsub : (Finset.range t).filter p ⊆
        Finset.univ.image u ∪ Finset.univ.image fun j => u j + 1 := by
      intro x hx
      obtain ⟨j, rfl | rfl⟩ := (Finset.mem_filter.mp hx).2 <;> simp
    rw [Nat.count_eq_card_filter_range, two_mul]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    exact Nat.add_le_add (Finset.card_image_le.trans_eq (by simp))
      (Finset.card_image_le.trans_eq (by simp))
  have get (j : Job i) : (List.ofFn fun j => Nat.count p (u j)).getD j 0 = Nat.count p (u j) := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn fun j => Nat.count p (u j), ?_, List.length_ofFn,
    List.forall_mem_ofFn_iff.mpr fun _ => card _⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    decide_eq_decide, and_assoc]
  refine ⟨List.length_ofFn, List.nodup_ofFn.mpr fun j k h => (hm 1).1 ?_, fun a e =>
    ⟨(hw.1 a e).1, (hw.1 a e).2, ?_, fun b eb => ⟨fun h => congrArg Prod.snd (hw.2.1 a e b eb h),
      fun h => congrArg Prod.fst (hw.2.2.1 a e b eb h)⟩⟩, ?_⟩
  · rw [(hu j).2, (hu k).2, Nat.count_injective (p := p) ⟨j, .inl rfl⟩ ⟨k, .inl rfl⟩ h]
  · obtain ⟨ha, hb⟩ := hw.1 a e
    have h := hp ⟨a.1, ha⟩ ⟨a.2, hb⟩ e
    rw [get ⟨a.1, ha⟩, get ⟨a.2, hb⟩, ← hc]
    refine Nat.count_strict_mono ⟨_, .inr rfl⟩ ?_
    have := hu ⟨a.1, ha⟩
    have := hu ⟨a.2, hb⟩
    omega
  · refine le_trans (le_of_eq_of_le (Finset.sum_range _) (Finset.sum_le_sum fun j _ => ?_)) hk
    rw [get, List.getD_eq_getElem _ _ j.isLt, (hu j).2]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.count_le p) 2)

/-- **FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitFlowShopChainsWeightedCompletion_mem_NP :
    unitFlowShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ UnitFlowShopChainsWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_list cn)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod (polyDecodable_list dn)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyCheck sound
    (Polynomial.X * (4 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := Instance) x <;>
      simp [unitFlowShopChainsWeightedCompletionDec, h]
  · obtain ⟨s, hs, hl, hb⟩ := complete i hw hf
    have hn : i.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    refine ⟨s, hs, (PolyRaw.length_encode_list_le s (2 * i.1.length) fun t ht => ?_).trans ?_⟩
    · rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hb t ht)
    · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_ofNat, hl]
      exact Nat.mul_le_mul hn (by omega)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
