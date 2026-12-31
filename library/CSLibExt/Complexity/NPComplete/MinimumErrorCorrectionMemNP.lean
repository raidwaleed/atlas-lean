/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM ERROR CORRECTION belongs to NP

A certificate is a pair of lists of bits, read as the two haplotypes, with zeros beyond their
lengths. The verifier checks that every row has the stated width and entries at most `2`, counts
the mismatches of each row with either haplotype, and accepts exactly when these checks succeed
and the sum over the rows of the smaller of the two counts is within the budget. Assigning each
row to a haplotype with the smaller count then shows that the instance is feasible.

If the matrix has a row, its width is at most the number of bits of the instance, so listing both
haplotypes of a feasible, well-formed instance gives an accepted certificate of linear length. If
it has no row, the two empty lists are accepted, however large the stated width is.

Source:
R. Cilibrasi, L. van Iersel, S. Kelk and J. Tromp, "The complexity of the single individual
SNP haplotyping problem", Algorithmica 49 (2007), 13-36, doi:10.1007/s00453-007-0029-z,
arXiv:q-bio/0508012, Section II.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The number of positions of the row `r` whose entry `x` is not `2` (a hole) and for which `x = 1`
-- differs from the bit of the haplotype `h` there, read as `false` beyond the length of `h`.
private def dist (r : List ℕ) (h : List Bool) : ℕ :=
  ((List.range r.length).filter fun j =>
    !decide (r.getD j 2 = 2) && !decide (decide (r.getD j 2 = 1) = h.getD j false)).length

private def check (i : MinimumErrorCorrectionInstance) (c : List Bool × List Bool) : Bool :=
  (i.2.1.all fun r => decide (r.length = i.1) && r.all fun x => decide (x ≤ 2)) &&
    decide ((i.2.1.map fun r =>
      if dist r c.1 ≤ dist r c.2 then dist r c.1 else dist r c.2).sum ≤ i.2.2)

private theorem check_iff {i : MinimumErrorCorrectionInstance} {c : List Bool × List Bool} :
    check i c = true ↔ WellFormed i ∧
      (i.2.1.map fun r => min (dist r c.1) (dist r c.2)).sum ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, min_def]

private theorem mismatches_eq {m : ℕ} {r : List ℕ} (hr : r.length = m) {h : List Bool}
    {H : Fin m → Bool} (hH : ∀ j, h.getD j.val false = H j) : mismatches r H = dist r h := by
  subst hr
  rw [mismatches, Finset.card_filter]
  simp only [← hH]
  rw [Fin.sum_univ_eq_sum_range
    fun j => if r.getD j 2 ≠ 2 ∧ decide (r.getD j 2 = 1) ≠ h.getD j false then 1 else 0,
    ← Finset.card_filter]
  simp only [dist, ← decide_not, ← Bool.decide_and]
  rfl

private theorem check_sound {i : MinimumErrorCorrectionInstance} {c : List Bool × List Bool}
    (h : check i c = true) : WellFormed i ∧ MinimumErrorCorrectionFeasible i := by
  obtain ⟨hw, hk⟩ := check_iff.mp h
  refine ⟨hw, fun j => c.1.getD j false, fun j => c.2.getD j false,
    fun r => decide (dist (i.2.1.get r) c.2 < dist (i.2.1.get r) c.1), le_of_eq_of_le ?_ hk⟩
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hr := (hw _ (List.get_mem _ r)).1
  simp only [decide_eq_true_eq]
  split_ifs with hd
  · exact (mismatches_eq hr fun _ => rfl).trans (min_eq_right hd.le).symm
  · exact (mismatches_eq hr fun _ => rfl).trans (min_eq_left (not_lt.mp hd)).symm

private theorem check_complete {i : MinimumErrorCorrectionInstance} (hw : WellFormed i)
    (hf : MinimumErrorCorrectionFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ 9 * (bitEncode i).length + 1 := by
  obtain ⟨a, b, s, hk⟩ := hf
  by_cases hn : i.2.1 = []
  · exact ⟨([], []), check_iff.mpr ⟨hw, by simp [hn]⟩, by
      simp [PolyRaw.length_encode_prod, PolyRaw.encode_nil]⟩
  refine ⟨(List.ofFn a, List.ofFn b), check_iff.mpr ⟨hw, le_trans ?_ hk⟩, ?_⟩
  · rw [← Fin.sum_univ_fun_getElem]
    refine Finset.sum_le_sum fun r _ => ?_
    have hr := (hw _ (List.get_mem _ r)).1
    split_ifs
    · exact (min_le_right _ _).trans_eq (mismatches_eq hr fun j => by simp).symm
    · exact (min_le_left _ _).trans_eq (mismatches_eq hr fun j => by simp).symm
  · obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hn
    have hm : i.1 ≤ (bitEncode i).length := by
      rw [← (hw r hr).1]
      exact (PolyRaw.length_le_encode_list r).trans ((PolyRaw.length_encode_mem_le hr).trans
        ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))
    have hl (H : Fin i.1 → Bool) : (bitEncode (List.ofFn H)).length ≤ i.1 * 3 := by
      simpa using PolyRaw.length_encode_list_le (List.ofFn H) 1 fun _ _ => le_rfl
    have ha := hl a
    have hb := hl b
    rw [PolyRaw.length_encode_prod]
    dsimp only
    omega

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **MINIMUM ERROR CORRECTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumErrorCorrection_mem_NP :
    minimumErrorCorrectionDec ∈ Cslib.Complexity.NP := by
  have hcan := polyCanonical_list polyCanonical_bool
  have hdec := polyDecodable_list polyDecodable_bool
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumErrorCorrectionFeasible i)
    (V := fun z => check z.1 z.2)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_prod hcan hcan) (polyDecodable_prod hdec hdec) ?_ ?_ (fun _ _ => check_sound)
    (Polynomial.C 9 * Polynomial.X + 1) ?_
  · intro x
    cases hx : bitDecode (α := MinimumErrorCorrectionInstance) x <;>
      simp [minimumErrorCorrectionDec, hx]
  · unfold check dist
    fun_prop
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
