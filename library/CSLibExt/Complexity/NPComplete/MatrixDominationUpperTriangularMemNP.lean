/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixDominationUpperTriangularDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Range

/-!
# MATRIX DOMINATION for upper triangular matrices belongs to NP

For a decoded instance with dimension `n` and budget `k`, the verifier checks that the matrix
has `n` rows of length `n`, that `k` is positive and that the certificate lists at most `k`
positions, each containing a one. Every one must lie on or above the diagonal and share a row
or column with a listed position. Both index loops use the actual row count, not the binary
input `n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular

open MetaMathlibExt BitstringEncoding
open MatrixDomination
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def cellTest (rows : List (List Bool)) (C : List (ℕ × ℕ)) (r c : ℕ) : Bool :=
  !((rows.getD r []).getD c false) || (decide (r ≤ c) &&
    C.any fun p => decide (p.1 = r) || decide (p.2 = c))

private def verify (z : MatrixDominationInstance × List (ℕ × ℕ)) : Bool :=
  let n := z.1.1
  let rows := z.1.2.1
  let k := z.1.2.2
  let C := z.2
  let indices := List.range rows.length
  decide (rows.length = n) && (rows.all fun row => decide (row.length = n)) &&
    decide (0 < k) && decide (C.length ≤ k) &&
    (C.all fun p => (rows.getD p.1 []).getD p.2 false) &&
    indices.all fun r => indices.all (cellTest rows C r)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify cellTest
  fun_prop

private theorem verify_iff {i : MatrixDominationInstance} {C : List (ℕ × ℕ)} :
    verify (i, C) = true ↔ WellFormed i ∧ C.length ≤ i.2.2 ∧ (∀ p ∈ C, Entry i p.1 p.2) ∧
      ∀ r < i.2.1.length, ∀ c < i.2.1.length, Entry i r c →
        r ≤ c ∧ ∃ p ∈ C, p.1 = r ∨ p.2 = c := by
  simp only [verify, cellTest, WellFormed, Entry, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    and_assoc, ← Bool.not_eq_true, ← imp_iff_not_or]

private theorem entry_bounds {i : MatrixDominationInstance} (hw : WellFormed i) {r c : ℕ}
    (h : Entry i r c) : r < i.1 ∧ c < i.1 := by
  unfold Entry at h
  have hr : r < i.2.1.length := by
    by_contra! hle
    rw [List.getD_eq_default _ _ hle] at h
    simp at h
  refine ⟨hr.trans_eq hw.1, ?_⟩
  rw [List.getD_eq_getElem _ _ hr] at h
  by_contra! hle
  rw [List.getD_eq_default _ _ ((hw.2.1 _ (List.getElem_mem hr)).trans_le hle)] at h
  contradiction

private theorem sound (i : MatrixDominationInstance) (C : List (ℕ × ℕ))
    (hv : verify (i, C) = true) :
    WellFormed i ∧ UpperTriangular i ∧ MatrixDominationFeasible i := by
  obtain ⟨hi, hk, hsel, hall⟩ := verify_iff.mp hv
  rw [hi.1] at hall
  have hcell (r c : ℕ) (h : Entry i r c) :=
    hall r (entry_bounds hi h).1 c (entry_bounds hi h).2 h
  refine ⟨hi, fun r c h => (hcell r c h).1, C.toFinset, (List.toFinset_card_le C).trans hk,
    fun p hp => hsel p (List.mem_toFinset.mp hp), fun r c h => ?_⟩
  simpa only [List.mem_toFinset] using (hcell r c h).2

-- The witness built from a set of entries lists at most n² distinct positions.
private theorem certificate_bound {i : MatrixDominationInstance} (hi : WellFormed i)
    {C : Finset (ℕ × ℕ)} (hsel : ∀ p ∈ C, Entry i p.1 p.2) :
    (bitEncode C.toList).length ≤ (bitEncode i).length ^ 2 * (6 * (bitEncode i).length + 3) := by
  have hn : i.1 ≤ (bitEncode i).length := hi.1.symm.trans_le
    ((PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))
  have hs : C ⊆ Finset.range i.1 ×ˢ Finset.range i.1 := by
    intro p hp
    simpa only [Finset.mem_product, Finset.mem_range] using entry_bounds hi (hsel p hp)
  have hcard : C.toList.length ≤ (bitEncode i).length ^ 2 := by
    rw [Finset.length_toList, sq]
    apply (Finset.card_le_card hs).trans
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul hn hn
  refine (PolyRaw.length_encode_list_le C.toList (3 * (bitEncode i).length + 1) ?_).trans
    (Nat.mul_le_mul hcard (by omega))
  intro p hp
  obtain ⟨hr, hc⟩ := entry_bounds hi (hsel p (Finset.mem_toList.mp hp))
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have := Nat.size_le.mpr ((hr.trans_le hn).trans Nat.lt_two_pow_self)
  have := Nat.size_le.mpr ((hc.trans_le hn).trans Nat.lt_two_pow_self)
  omega

/-- **MATRIX DOMINATION belongs to NP for upper triangular matrices.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem matrixDominationUpperTriangular_mem_NP :
    matrixDominationUpperTriangularDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UpperTriangular i ∧
    MatrixDominationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    ?_ polyVerify sound (Polynomial.X ^ 2 * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)) ?_
  · intro x
    cases hx : bitDecode (α := MatrixDominationInstance) x <;>
      simp [matrixDominationUpperTriangularDec, hx]
  · rintro i ⟨hi, ht, C, hk, hsel, hdom⟩
    refine ⟨C.toList, verify_iff.mpr ?_, by simpa using certificate_bound hi hsel⟩
    refine ⟨hi, by simpa using hk, ?_, fun r _ c _ h => ?_⟩
    · simpa only [Finset.mem_toList] using hsel
    · exact ⟨ht r c h, by simpa only [Finset.mem_toList] using hdom r c h⟩

end MetaMathlibExt.Complexity.NPComplete.MatrixDominationUpperTriangular
