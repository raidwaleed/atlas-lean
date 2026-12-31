/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# `1|chains(l)|Cmax` belongs to NP

A certificate is a list `R` of natural numbers, read as the start times `j ↦ R.getD j 0`. On a
decoded instance, `check` tests that the instance is well formed and that these start times
complete every job by `K`, never run two jobs at once, and start each job of a chain at least the
lag after the job before it completes. Times are only added and compared, never enumerated.

* `check_iff`: the check passes exactly when the instance is well formed and the start times read
  from `R` satisfy the three conditions of a feasible schedule.
* `complete`: a well-formed instance with a feasible schedule has a certificate that passes and
  whose encoding has at most `m (2 m + 1)` bits, where `m` is the length of the canonical encoding
  of the instance. The proof takes the list of the start times of the jobs in one such schedule.
* `singleMachineChainsTimeLagMakespan_mem_NP`: `1|chains(l)|Cmax` belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded values -/

/-- The check of start times `z.2` against a decoded instance `z.1`: well-formedness, the bound on
the completion times, no overlap of two jobs, and the lag between consecutive jobs of a chain. -/
private def check (z : SingleMachineChainsTimeLagMakespanInstance × List ℕ) : Bool :=
  decide (z.1.2.1.flatten.dedup = z.1.2.1.flatten) &&
    z.1.2.1.flatten.all (fun j => decide (j < z.1.1.length)) &&
    (List.range z.1.1.length).all (fun j => decide (z.2.getD j 0 + pt z.1 j ≤ z.1.2.2.2)) &&
    (List.range z.1.1.length).all (fun a => (List.range z.1.1.length).all fun b =>
      decide (a = b) || (decide (z.2.getD a 0 + pt z.1 a ≤ z.2.getD b 0) ||
        decide (z.2.getD b 0 + pt z.1 b ≤ z.2.getD a 0))) &&
    z.1.2.1.all fun c => (List.range c.length).all fun k => !decide (k + 1 < c.length) ||
      decide (z.2.getD (c.getD k 0) 0 + pt z.1 (c.getD k 0) + z.1.2.2.1 ≤
        z.2.getD (c.getD (k + 1) 0) 0)

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw check := by
  unfold check pt
  fun_prop

/-- The check passes exactly on a well-formed instance for which the start times read from `R`
satisfy the three conditions of a feasible schedule. -/
private theorem check_iff {i : SingleMachineChainsTimeLagMakespanInstance} {R : List ℕ} :
    check (i, R) = true ↔ WellFormed i ∧
      (∀ j < i.1.length, R.getD j 0 + pt i j ≤ i.2.2.2) ∧
      (∀ a < i.1.length, ∀ b < i.1.length, a ≠ b →
        R.getD a 0 + pt i a ≤ R.getD b 0 ∨ R.getD b 0 + pt i b ≤ R.getD a 0) ∧
      ∀ c ∈ i.2.1, ∀ k, k + 1 < c.length →
        R.getD (c.getD k 0) 0 + pt i (c.getD k 0) + i.2.2.1 ≤ R.getD (c.getD (k + 1) 0) 0 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_range,
    List.dedup_eq_self, ← imp_iff_not_or, ← or_iff_not_imp_left, ne_eq, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun c _ =>
      ⟨fun h k hk => h k (by omega) hk, fun h k _ hk => h k hk⟩

/-! ### Soundness and completeness -/

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem sound (i : SingleMachineChainsTimeLagMakespanInstance) (R : List ℕ)
    (h : check (i, R) = true) : WellFormed i ∧ SingleMachineChainsTimeLagMakespanFeasible i :=
  ⟨(check_iff.mp h).1, fun j => R.getD j 0, (check_iff.mp h).2⟩

open Polynomial in
/-- **Completeness.** A well-formed instance with a feasible schedule has a certificate that passes
the check and whose encoding has at most `m (2 m + 1)` bits, where `m` is the length of the
canonical encoding of the instance. -/
private theorem complete (i : SingleMachineChainsTimeLagMakespanInstance)
    (h : WellFormed i ∧ SingleMachineChainsTimeLagMakespanFeasible i) :
    ∃ R, check (i, R) = true ∧
      (bitEncode R).length ≤ (X * (C 2 * X + 1) : ℕ[X]).eval (bitEncode i).length := by
  obtain ⟨hw, S, hK, hsep, hlag⟩ := h
  have hR : ∀ j < i.1.length, ((List.range i.1.length).map S).getD j 0 = S j := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hj]
  have hc : ∀ c ∈ i.2.1, ∀ k < c.length, c.getD k 0 < i.1.length := fun c hc k hk =>
    List.getD_eq_getElem c 0 hk ▸ hw.2 _ (List.mem_flatten.mpr ⟨c, hc, List.getElem_mem hk⟩)
  refine ⟨(List.range i.1.length).map S, check_iff.mpr ⟨hw, fun j hj => hR j hj ▸ hK j hj,
    fun a ha b hb hab => ?_, fun c hcm k hk => ?_⟩, ?_⟩
  · rw [hR a ha, hR b hb]
    exact hsep a ha b hb hab
  · rw [hR _ (hc c hcm k (by omega)), hR _ (hc c hcm _ hk)]
    exact hlag c hcm k hk
  · have hb := PolyRaw.length_encode_list_le ((List.range i.1.length).map S)
      (bitEncode i.2.2.2).length fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact PolyRaw.length_encode_nat_mono
          ((Nat.le_add_right _ _).trans (hK j (List.mem_range.mp hj)))
    have hn := PolyRaw.length_le_encode_list i.1
    have h₁ := PolyRaw.length_encode_prod i
    have h₂ := PolyRaw.length_encode_prod i.2
    have h₃ := PolyRaw.length_encode_prod i.2.2
    simp only [List.length_map, List.length_range] at hb
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_one]
    exact hb.trans (Nat.mul_le_mul (by omega) (by omega))

/-- **`1|chains(l)|Cmax` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleMachineChainsTimeLagMakespan_mem_NP :
    singleMachineChainsTimeLagMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ SingleMachineChainsTimeLagMakespanFeasible i)
    (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod cn cn)))
    (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod dn dn)))
    cl dl (fun x => ?_) polyCheck sound _ complete
  unfold singleMachineChainsTimeLagMakespanDec
  cases bitDecode (α := SingleMachineChainsTimeLagMakespanInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
