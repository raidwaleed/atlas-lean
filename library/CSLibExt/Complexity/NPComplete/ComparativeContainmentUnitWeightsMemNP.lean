/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# COMPARATIVE CONTAINMENT with unit weights belongs to NP

For an instance `(n, R, S)`, the candidate certificate is a list of natural numbers. The verifier
checks that every member of both collections lists distinct elements below `n` and has weight 1,
and that every certificate entry is below `n`. It then compares the total weights of the members
containing all the listed elements, accepting when the sum for `S` is at most that for `R`.
Repeated certificate entries do not affect containment.

A well-formed feasible instance with canonical encoding of length `m` has an accepted list of
encoded length at most `(m + 1) * (2 * m + 1)`. If a witness has more than `m + 1` elements,
any `m + 1` of them suffice: no member of `S` even lists that many elements.
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles decoding and the passage from
canonical lengths to a polynomial bound in the input length.

## Implementation notes

The original bit-string verifier followed `ConjunctiveBooleanQueryMemNP.lean` for its layout,
decoding, polynomial-time proof and `size_decodeNat_le` argument. Its list of ones for SUBSET-SUM
followed `guardInput` and `lengthGuard_spec` of
`LongestCommonSubsequenceLongestCommonSubsequenceMemNP.lean`. The typed verifier computes the
sums directly with `PolyRaw.listSum`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- A member of weight 1: distinct elements below `n` and the weight 1. -/
private def memberOk (n : ℕ) (T : List ℕ × ℕ) : Bool :=
  decide T.1.Nodup && T.1.all (fun e => decide (e < n)) && decide (T.2 = 1)

/-- Sum the weights of the members of `C` containing every entry of the list `l`. -/
private def total (C : List (List ℕ × ℕ)) (l : List ℕ) : ℕ :=
  (C.map fun T => if l.all (fun y => decide (y ∈ T.1)) then T.2 else 0).sum

/-- Check well-formedness, the range of the entries of `l` and the comparison of the two sums. -/
private def check (i : ComparativeContainmentUnitWeightsInstance) (l : List ℕ) : Bool :=
  i.2.1.all (memberOk i.1) && i.2.2.all (memberOk i.1) && l.all (fun y => decide (y < i.1)) &&
    decide (total i.2.2 l ≤ total i.2.1 l)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun p : ComparativeContainmentUnitWeightsInstance × List ℕ =>
    check p.1 p.2) := by
  unfold check memberOk total
  simp only [← List.dedup_eq_self]
  fun_prop

private theorem check_iff {i : ComparativeContainmentUnitWeightsInstance} {l : List ℕ} :
    check i l = true ↔ WellFormed i ∧ (∀ y ∈ l, y < i.1) ∧ total i.2.2 l ≤ total i.2.1 l := by
  simp only [check, memberOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hR, hS⟩, hl⟩, h⟩
    refine ⟨⟨⟨?_, ?_⟩, fun T hT => (hR T hT).2, fun T hT => (hS T hT).2⟩, hl, h⟩
    · intro T hT
      obtain ⟨⟨hd, hb⟩, hw⟩ := hR T hT
      exact ⟨hd, hb, by simp [hw]⟩
    · intro T hT
      obtain ⟨⟨hd, hb⟩, hw⟩ := hS T hT
      exact ⟨hd, hb, by simp [hw]⟩
  · rintro ⟨⟨⟨hR, hS⟩, huR, huS⟩, hl, h⟩
    exact ⟨⟨⟨fun T hT => ⟨⟨(hR T hT).1, (hR T hT).2.1⟩, huR T hT⟩,
      fun T hT => ⟨⟨(hS T hT).1, (hS T hT).2.1⟩, huS T hT⟩⟩, hl⟩, h⟩

private theorem feasible_iff {i : ComparativeContainmentUnitWeightsInstance} :
    ComparativeContainmentUnitWeightsFeasible i ↔ ∃ Y : Finset (Fin i.1),
      total i.2.2 (Y.toList.map Fin.val) ≤ total i.2.1 (Y.toList.map Fin.val) := by
  simp only [total, List.all_eq_true, decide_eq_true_eq, List.forall_mem_map, Finset.mem_toList]
  rfl

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : ComparativeContainmentUnitWeightsInstance} {l : List ℕ}
    (h : check i l = true) : WellFormed i ∧ ComparativeContainmentUnitWeightsFeasible i := by
  obtain ⟨hw, hl, ht⟩ := check_iff.mp h
  let Y : Finset (Fin i.1) := Finset.univ.filter fun k => (k : ℕ) ∈ l
  have hmem (y : ℕ) : y ∈ Y.toList.map Fin.val ↔ y ∈ l := by
    simp only [List.mem_map, Finset.mem_toList, Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hy => ⟨⟨y, hl y hy⟩, hy, rfl⟩⟩
  refine ⟨hw, feasible_iff.mpr ⟨Y, ?_⟩⟩
  simpa only [total, List.all_eq_true, hmem] using ht

/-- A feasible instance has a witness of cardinality at most one more than the length of the
canonical instance encoding. -/
private theorem short_witness {i : ComparativeContainmentUnitWeightsInstance}
    (hf : ComparativeContainmentUnitWeightsFeasible i) :
    ∃ Y : Finset (Fin i.1), Y.card ≤ (bitEncode i).length + 1 ∧
      total i.2.2 (Y.toList.map Fin.val) ≤ total i.2.1 (Y.toList.map Fin.val) := by
  obtain ⟨Y, hY⟩ := feasible_iff.mp hf
  by_cases hs : Y.card ≤ (bitEncode i).length + 1
  · exact ⟨Y, hs, hY⟩
  obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (le_of_not_ge hs)
  refine ⟨Z, hZ.le, le_trans (le_of_eq ?_) (Nat.zero_le _)⟩
  -- No member of S can contain Z: even its list of elements is too short.
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hx
  apply ite_eq_right
  simp only [List.all_eq_true, List.forall_mem_map, Finset.mem_toList, decide_eq_true_eq]
  intro h
  have hin : Z.card ≤ T.1.toFinset.card :=
    Finset.card_le_card_of_injOn Fin.val (fun y hy => List.mem_toFinset.mpr (h y hy))
      Fin.val_injective.injOn
  have hlen : Z.card ≤ (bitEncode i).length := calc
    _ ≤ T.1.length := hin.trans (List.toFinset_card_le _)
    _ ≤ (bitEncode T.1).length := PolyRaw.length_le_encode_list _
    _ ≤ (bitEncode T).length := PolyRaw.length_encode_fst_le _
    _ ≤ (bitEncode i.2.2).length := PolyRaw.length_encode_mem_le hT
    _ ≤ (bitEncode i.2).length := PolyRaw.length_encode_snd_le _
    _ ≤ (bitEncode i).length := PolyRaw.length_encode_snd_le _
  omega

/-- A well-formed feasible instance with canonical encoding of length `m` has an accepted list
of encoded length at most `(m + 1) * (2 * m + 1)`. -/
private theorem check_complete {i : ComparativeContainmentUnitWeightsInstance} (hw : WellFormed i)
    (hf : ComparativeContainmentUnitWeightsFeasible i) :
    ∃ l : List ℕ, check i l = true ∧
      (bitEncode l).length ≤ ((bitEncode i).length + 1) * (2 * (bitEncode i).length + 1) := by
  obtain ⟨Y, hsize, hY⟩ := short_witness hf
  have hl : ∀ y ∈ Y.toList.map Fin.val, y < i.1 := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
    exact k.isLt
  refine ⟨_, check_iff.mpr ⟨hw, hl, hY⟩, ?_⟩
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun y hy =>
    (PolyRaw.length_encode_nat_mono (hl y hy).le).trans (PolyRaw.length_encode_fst_le i)).trans ?_
  exact Nat.mul_le_mul_right _ (by simpa using hsize)

/-- **COMPARATIVE CONTAINMENT with unit weights belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem comparativeContainmentUnitWeights_mem_NP :
    comparativeContainmentUnitWeightsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
    polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    polyDecodable_nat)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ ComparativeContainmentUnitWeightsFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd hd))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck (fun _ _ => check_sound)
    ((Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := ComparativeContainmentUnitWeightsInstance) x <;>
      simp [comparativeContainmentUnitWeightsDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainmentUnitWeights
