/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClassConstrainedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# CLASS-CONSTRAINED KNAPSACK belongs to NP

The certificate lists quantities by class. The verifier reads only the rectangle determined
by the instance, treating missing entries as zero. It checks that supply equals total volume,
the target is positive, each row respects its supply, each column respects its volume and
compartment limits, and the packed total reaches the target. Each nonzero entry uses one
compartment, so the certificate need not include a separate Boolean matrix.

For a well-formed instance with a feasible placement, `packingOf` records its quantity matrix.
If the canonical instance encoding has length `n`, both dimensions are at most `n`, and each
entry is bounded by its class supply, so it takes at most `n` bits. Framing the entries and
then the rows gives this accepted witness length at most `n * (2 * (n * (2 * n + 1)) + 1)`.
`mem_NP_of_polyRaw` handles decoding, including inputs outside the image of the encoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private def occupied (q : ℕ) := (decide (q ≠ 0)).toNat

/- Credit for the former raw normalization, now handled by the typed verifier.

Source: the closing bits for volume follow `normList` in
`CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`. -/

/- Credit for the former raw sum check, now handled by `PolyRaw.listSum`.

Source: the all-true mask follows `sumRaw` in
`CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP`. -/

private def checkPacking (z : ClassConstrainedKnapsackInstance × List (List ℕ)) : Bool :=
  let i := z.1
  let ks := List.range i.1.length
  let js := List.range i.2.1.length
  let q := fun k j => (z.2.getD k []).getD j 0
  let packed := fun k => (js.map (q k)).sum
  decide (i.1.sum = (i.2.1.map Prod.fst).sum ∧ 0 < i.2.2) &&
    (js.all fun j =>
      let b := i.2.1.getD j (0, 0)
      decide ((ks.map fun k => q k j).sum ≤ b.1 ∧ (ks.map fun k => occupied (q k j)).sum ≤ b.2)) &&
    (ks.all fun k => decide (packed k ≤ i.1.getD k 0)) &&
    decide (i.2.2 ≤ (ks.map packed).sum)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheckPacking : PolyRaw checkPacking := by
  have occ (q : ℕ) : occupied q = if q = 0 then 0 else 1 := by
    by_cases h : q = 0 <;> simp [occupied, h]
  unfold checkPacking
  simp only [occ]
  fun_prop

variable {i : ClassConstrainedKnapsackInstance}

private theorem checkPacking_iff {rows : List (List ℕ)}
    (Q : Fin i.1.length → Fin i.2.1.length → ℕ)
    (hQ : ∀ k j, (rows.getD k.val []).getD j.val 0 = Q k j) :
    checkPacking (i, rows) = true ↔ WellFormed i ∧
      (∀ j, (∑ k, Q k j) ≤ i.2.1[j].1 ∧ (∑ k, occupied (Q k j)) ≤ i.2.1[j].2) ∧
      (∀ k, (∑ j, Q k j) ≤ i.1[k]) ∧ i.2.2 ≤ ∑ k, ∑ j, Q k j := by
  simp +contextual only [checkPacking, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range,
    WellFormed, and_assoc, Fin.forall_iff, ← hQ, List.getD_eq_getElem]
  rfl

private theorem valid_sound (i : ClassConstrainedKnapsackInstance) (rows : List (List ℕ))
    (h : checkPacking (i, rows) = true) : WellFormed i ∧ ClassConstrainedKnapsackFeasible i := by
  let Q (k : Fin i.1.length) (j : Fin i.2.1.length) := (rows.getD k.val []).getD j.val 0
  obtain ⟨hw, hb, hu, ht⟩ := (checkPacking_iff (i := i) (rows := rows) Q (fun _ _ => rfl)).mp h
  exact ⟨hw, fun k j => decide (Q k j ≠ 0), Q, fun j => (hb j).1, fun j => (hb j).2,
    hu, by simp, ht⟩

private def packingOf (i : ClassConstrainedKnapsackInstance)
    (Q : Fin i.1.length → Fin i.2.1.length → ℕ) : List (List ℕ) :=
  List.ofFn fun k => List.ofFn (Q k)

private theorem accept_packingOf (hw : WellFormed i)
    {I : Fin i.1.length → Fin i.2.1.length → Bool}
    {Q : Fin i.1.length → Fin i.2.1.length → ℕ}
    (hv : ∀ j, ∑ k, Q k j ≤ i.2.1[j].1) (hc : ∀ j, ∑ k, (I k j).toNat ≤ i.2.1[j].2)
    (hu : ∀ k, ∑ j, Q k j ≤ i.1[k]) (hz : ∀ k j, I k j = false → Q k j = 0)
    (ht : i.2.2 ≤ ∑ k, ∑ j, Q k j) : checkPacking (i, packingOf i Q) = true := by
  have occ (k j) : occupied (Q k j) ≤ (I k j).toNat := by
    cases h : I k j with
    | false => simp [occupied, hz k j h]
    | true => exact Bool.toNat_le _
  refine (checkPacking_iff Q ?_).mpr ⟨hw, fun j => ⟨hv j,
    (Finset.sum_le_sum fun k _ => occ k j).trans (hc j)⟩, hu, ht⟩
  intro k j
  simp [packingOf]

private theorem packingOf_bound {Q : Fin i.1.length → Fin i.2.1.length → ℕ}
    (hu : ∀ k, ∑ j, Q k j ≤ i.1[k]) :
    (bitEncode (packingOf i Q)).length ≤
      let n := (bitEncode i).length
      n * (2 * (n * (2 * n + 1)) + 1) := by
  let n := (bitEncode i).length
  have hs : (bitEncode i.1).length ≤ n := by
    unfold n
    rw [length_bitEncode_prod i]
    omega
  have hr := (length_le_length_bitEncode i.1).trans hs
  have hc : i.2.1.length ≤ n := by
    unfold n
    rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
    have := length_le_length_bitEncode i.2.1
    omega
  unfold packingOf
  refine (length_bitEncode_list_le (m := n * (2 * n + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa only [List.length_ofFn] using hr))
  intro row hrow
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hrow
  refine (length_bitEncode_list_le (m := n) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa only [List.length_ofFn] using hc))
  intro q hq
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  have cell := (Finset.single_le_sum (f := Q k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (hu k)
  have size : 2 * (bitEncode i.1[k]).length + 1 ≤ n :=
    (length_bitEncode_le_of_mem (List.getElem_mem k.isLt)).trans hs
  rw [BinaryNatEncoding.length_bitEncode] at size ⊢
  exact (Nat.size_le_size cell).trans (by omega)

open Polynomial in
/-- **CLASS-CONSTRAINED KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem classConstrainedKnapsack_mem_NP :
    classConstrainedKnapsackDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ci : PolyCanonical ClassConstrainedKnapsackInstance := polyCanonical_prod
    (polyCanonical_list cn) (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)
  have di : PolyDecodable ClassConstrainedKnapsackInstance := polyDecodable_prod
    (polyDecodable_list dn) (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)
  refine mem_NP_of_polyRaw ci di (polyCanonical_list (polyCanonical_list cn))
    (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ ClassConstrainedKnapsackFeasible i) ?_ polyCheckPacking
    valid_sound (X * (2 * (X * (2 * X + 1)) + 1)) ?_
  · intro x
    unfold classConstrainedKnapsackDec
    cases bitDecode (α := ClassConstrainedKnapsackInstance) x <;> simp
  · rintro i ⟨hw, I, Q, hv, hc, hu, hz, ht⟩
    refine ⟨packingOf i Q, accept_packingOf hw hv hc hu hz ht, ?_⟩
    simp only [eval_mul, eval_add, eval_X, eval_ofNat, eval_one]
    exact packingOf_bound hu

end MetaMathlibExt.Complexity.NPComplete.ClassConstrainedKnapsack
