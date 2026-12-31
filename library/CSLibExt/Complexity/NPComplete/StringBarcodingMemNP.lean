/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StringBarcoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Infix

/-!
# STRING BARCODING belongs to NP

The certificate is a list of probes. The verifier compares the barcodes at distinct input
positions and tests substring occurrences by comparing decoded letters at each possible offset.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StringBarcoding

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def Separates (S L : List (List ℕ)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∃ p ∈ L, ¬ (p <:+: v ↔ p <:+: w)

private def Check (i : StringBarcodingInstance) (L : List (List ℕ)) : Prop :=
  WellFormed i ∧ (∀ p ∈ L, ∀ a ∈ p, a < i.1) ∧ L.length ≤ i.2.2 ∧ Separates i.2.1 L

private instance instDecidableCheck (i : StringBarcodingInstance) (L : List (List ℕ)) :
    Decidable (Check i L) := by
  unfold Check WellFormed Separates
  infer_instance

private theorem decide_infix (p v : List ℕ) :
    decide (p <:+: v) = (List.range (v.length + 1)).any fun k =>
      decide (p = (v.drop k).take p.length) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, ← List.prefix_iff_eq_take]
  constructor
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp only [List.length_append]; omega, ?_⟩
    simp [List.append_assoc]
  · rintro ⟨k, _, h⟩
    exact h.isInfix.trans (List.drop_suffix k v).isInfix

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : StringBarcodingInstance × List (List ℕ) =>
    decide (Check z.1 z.2)) := by
  simp only [Check, WellFormed, Separates, ← List.dedup_eq_self, ne_eq, ← or_iff_not_imp_left,
    Bool.decide_and, Bool.decide_or, List.decide_forall_mem, List.decide_exists_mem, decide_not,
    Bool.decide_iff_dist, beq_eq_decide, decide_infix, List.range_succ]
  fun_prop

/-! ### Certificate size -/

private theorem small_probes {n k : ℕ} {S : List (List ℕ)}
    (hf : StringBarcodingFeasible (n, S, k)) :
    ∃ L : List (List ℕ), L.length ≤ k ∧ L.length ≤ S.length ∧
      (∀ p ∈ L, ∃ v ∈ S, p <:+: v) ∧ Separates S L := by
  classical
  by_cases h : S.length ≤ k
  · -- All input words together distinguish any two distinct words.
    refine ⟨S, h, le_rfl, fun v hv => ⟨v, hv, List.infix_rfl⟩, ?_⟩
    intro v hv w hw hne
    by_cases hvw : v <:+: w
    · exact ⟨w, hw, fun he => hne (List.infix_antisymm hvw (he.mpr List.infix_rfl))⟩
    · exact ⟨v, hv, fun he => hvw (he.mp List.infix_rfl)⟩
  · -- Discard probes occurring nowhere, even when the budget is small.
    obtain ⟨P, hk, _, sep⟩ := hf
    let Q := P.filter fun p => ∃ v ∈ S, p <:+: v
    have hq : Q.toList.length ≤ k := by
      rw [Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans hk
    refine ⟨Q.toList, hq, hq.trans (le_of_not_ge h), ?_, ?_⟩
    · exact fun _ hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    intro v hv w hw hne
    obtain ⟨p, hp, hd⟩ := sep v hv w hw hne
    refine ⟨p, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hp, ?_⟩), hd⟩
    by_cases hvp : p <:+: v
    · exact ⟨v, hv, hvp⟩
    · exact ⟨w, hw, Classical.byContradiction fun hwp => hd (iff_of_false hvp hwp)⟩

private theorem certificate_bound {i : StringBarcodingInstance} {L : List (List ℕ)}
    (hl : L.length ≤ i.2.1.length) (ho : ∀ p ∈ L, ∃ v ∈ i.2.1, p <:+: v) :
    (bitEncode L).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hs := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine (PolyRaw.length_encode_list_le L (bitEncode i).length ?_).trans
    (Nat.mul_le_mul_right _ (hl.trans ((PolyRaw.length_le_encode_list _).trans hs)))
  intro p hp
  obtain ⟨v, hv, s, t, rfl⟩ := ho p hp
  have h := (PolyRaw.length_encode_mem_le hv).trans hs
  simp only [PolyRaw.encode_append, List.length_append] at h
  omega

/-- **STRING BARCODING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem stringBarcoding_mem_NP :
    stringBarcodingDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ StringBarcodingFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    hc hd ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases h : bitDecode (α := StringBarcodingInstance) x <;> simp [stringBarcodingDec, h]
  · intro i L h
    obtain ⟨hw, hp, hk, hs⟩ := of_decide_eq_true h
    refine ⟨hw, L.toFinset, (List.toFinset_card_le L).trans hk, ?_, ?_⟩
    · exact fun p h => hp p (List.mem_toFinset.mp h)
    · simpa only [Separates, List.mem_toFinset] using hs
  · rintro ⟨n, S, k⟩ ⟨hw, hf⟩
    obtain ⟨L, hk, hl, ho, hs⟩ := small_probes hf
    refine ⟨L, decide_eq_true ⟨hw, ?_, hk, hs⟩, ?_⟩
    · intro p hp a hpa
      obtain ⟨v, hv, hin⟩ := ho p hp
      exact hw.1 v hv a (hin.sublist.subset hpa)
    · simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_one] using certificate_bound (i := (n, S, k)) hl ho

end MetaMathlibExt.Complexity.NPComplete.StringBarcoding
