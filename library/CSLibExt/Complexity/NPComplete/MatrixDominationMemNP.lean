/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatrixDominationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Prod

/-!
# MATRIX DOMINATION belongs to NP

A certificate is a list `T` of positions `(r, c)`, the chosen entries. The check `check (i, T)` asks
that the instance `i = (n, M, K)` is well formed, that `T` has at most `K` positions and that each
of them is a non-zero entry of `M`, and that every non-zero entry of `M` shares its row or its
column with a position of `T`. The loops over rows and columns run below the number of rows that
`M` lists, not below the binary number `n`.

* `check_iff`: what the check says about the instance and the certificate.
* `length_certificate_le`: the certificate that lists a set of non-zero entries of a well-formed
  instance `i` once each has at most `L² (6 L + 3)` bits, where `L` is the length of the encoding
  of `i`.
* `matrixDomination_mem_NP`: MATRIX DOMINATION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MatrixDomination

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a certificate `T`, a list of positions `(r, c)`, against an instance
`(n, M, K)`. -/
private def check (q : MatrixDominationInstance × List (ℕ × ℕ)) : Bool :=
  decide (q.1.2.1.length = q.1.1) && q.1.2.1.all (fun row => decide (row.length = q.1.1)) &&
    decide (0 < q.1.2.2) && !decide (q.1.2.2 < q.2.length) &&
    q.2.all (fun p => (q.1.2.1.getD p.1 []).getD p.2 false) &&
    (List.range q.1.2.1.length).all fun r => (List.range q.1.2.1.length).all fun c =>
      !(q.1.2.1.getD r []).getD c false || q.2.any fun p => decide (p.1 = r) || decide (p.2 = c)

/-- The check is a polynomial-time test on encoded pairs of an instance and a certificate. -/
private theorem polyCheck : PolyRaw check := by
  unfold check
  fun_prop

/-- A non-zero entry of a well-formed instance has its row and its column below `n`. -/
private theorem lt_of_entry {i : MatrixDominationInstance} (hw : WellFormed i) {r c : ℕ}
    (h : Entry i r c) : r < i.1 ∧ c < i.1 := by
  obtain ⟨n, M, K⟩ := i
  obtain ⟨hMn, hrows, -⟩ := hw
  simp only [Entry] at h
  dsimp only at hMn hrows ⊢
  by_cases hr : r < M.length
  · rw [List.getD_eq_getElem _ _ hr] at h
    by_cases hc : c < M[r].length
    · exact ⟨hMn ▸ hr, hrows _ (List.getElem_mem hr) ▸ hc⟩
    · rw [List.getD_eq_default _ _ (not_lt.mp hc)] at h
      exact absurd h Bool.false_ne_true
  · rw [List.getD_eq_default _ _ (not_lt.mp hr)] at h
    simp at h

/-- The check passes exactly when the instance is well formed and `T` lists at most `K` positions,
all of them non-zero entries, that dominate every non-zero entry. -/
private theorem check_iff {i : MatrixDominationInstance} {T : List (ℕ × ℕ)} :
    check (i, T) = true ↔ WellFormed i ∧ T.length ≤ i.2.2 ∧ (∀ p ∈ T, Entry i p.1 p.2) ∧
      ∀ r c, Entry i r c → ∃ p ∈ T, p.1 = r ∨ p.2 = c := by
  have h : check (i, T) = true ↔ WellFormed i ∧ T.length ≤ i.2.2 ∧ (∀ p ∈ T, Entry i p.1 p.2) ∧
      ∀ r < i.2.1.length, ∀ c < i.2.1.length, Entry i r c → ∃ p ∈ T, p.1 = r ∨ p.2 = c := by
    simp [check, WellFormed, Entry, and_assoc, imp_iff_not_or]
  rw [h]
  refine and_congr_right fun hw => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun H r c hrc => ?_, fun H r _ c _ => H r c⟩
  have hlt := lt_of_entry hw hrc
  rw [← hw.1] at hlt
  exact H r hlt.1 c hlt.2 hrc

/-- The list of a set of non-zero entries of a well-formed instance has an encoding of at most
`L² (6 L + 3)` bits, where `L` is the length of the encoding of the instance. -/
private theorem length_certificate_le {i : MatrixDominationInstance} (hw : WellFormed i)
    {C : Finset (ℕ × ℕ)} (hC : ∀ p ∈ C, Entry i p.1 p.2) :
    (bitEncode C.toList).length ≤ (bitEncode i).length ^ 2 * (6 * (bitEncode i).length + 3) := by
  have hn : i.1 ≤ (bitEncode i).length := hw.1 ▸ (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hcard : C.card ≤ i.1 * i.1 := by
    simpa using Finset.card_le_card (t := Finset.range i.1 ×ˢ Finset.range i.1) fun p hp => by
      simpa using lt_of_entry hw (hC p hp)
  refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode i).length + 1) fun p hp => ?_).trans ?_
  · obtain ⟨h₁, h₂⟩ := lt_of_entry hw (hC p (Finset.mem_toList.mp hp))
    have h₁ := PolyRaw.length_encode_nat_mono h₁.le
    have h₂ := PolyRaw.length_encode_nat_mono h₂.le
    have h₃ := PolyRaw.length_encode_fst_le i
    rw [PolyRaw.length_encode_prod]
    omega
  · rw [Finset.length_toList, sq]
    exact Nat.mul_le_mul (hcard.trans (Nat.mul_le_mul hn hn)) (by omega)

/-- **MATRIX DOMINATION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem matrixDomination_mem_NP :
    matrixDominationDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MatrixDominationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (fun x => ?_) polyCheck (fun i T h => ?_)
    (Polynomial.X ^ 2 * (6 * Polynomial.X + 3)) fun i ⟨hw, C, hCK, hC, hdom⟩ => ?_
  · unfold matrixDominationDec
    cases bitDecode (α := MatrixDominationInstance) x <;> simp
  · obtain ⟨hw, hTK, hT, hdom⟩ := check_iff.mp h
    exact ⟨hw, T.toFinset, (List.toFinset_card_le T).trans hTK, by simpa using hT,
      by simpa using hdom⟩
  · exact ⟨C.toList, check_iff.mpr ⟨hw, by simpa using hCK, by simpa using hC, by simpa using hdom⟩,
      by simpa using length_certificate_le hw hC⟩

end MetaMathlibExt.Complexity.NPComplete.MatrixDomination
