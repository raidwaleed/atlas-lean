/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# SHIFT BRIBERY for Borda belongs to NP

The certificate lists one shift per voter. The verifier computes the prices and the shifted
votes, then compares the preferred candidate's score with each candidate's score. It takes the
candidates from the first ranking, not from a loop up to the binary candidate count. For a
well-formed election this covers all candidates unless there are no voters, when all scores tie.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BordaManipulationTwoManipulators (IsVote bordaVector bordaScore)
open CoalitionalManipulationBorda (points score)

private def check (x : ShiftBriberyBordaInstance) (ks : List ℕ) : Prop :=
  let voters := x.2.2.1
  let rows := voters.zip ks
  let votes := rows.map fun r => shift r.1.1 x.2.1 r.2
  WellFormed x ∧ ks.length = voters.length ∧
    (∀ r ∈ rows, r.2 ≤ r.1.1.idxOf x.2.1) ∧
    (rows.map fun r => price r.1.2 r.2).sum ≤ x.2.2.2 ∧
    ∀ d ∈ (voters.headD ([], [])).1, bordaScore x.1 votes d ≤ bordaScore x.1 votes x.2.1

private theorem check_ofFn (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) :
    check x (List.ofFn k) ↔ WellFormed x ∧
      (∀ i, k i ≤ (x.2.2.1.get i).1.idxOf x.2.1) ∧
      ∑ i, price (x.2.2.1.get i).2 (k i) ≤ x.2.2.2 ∧
      ∀ d < x.1,
        bordaScore x.1 (List.ofFn fun i => shift (x.2.2.1.get i).1 x.2.1 (k i)) d ≤
          bordaScore x.1 (List.ofFn fun i => shift (x.2.2.1.get i).1 x.2.1 (k i)) x.2.1 := by
  have rows : x.2.2.1.zip (List.ofFn k) = List.ofFn fun i => (x.2.2.1.get i, k i) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  simp only [check, List.length_ofFn, true_and, rows, List.forall_mem_ofFn_iff,
    List.map_ofFn, Function.comp_def, List.sum_ofFn]
  refine and_congr_right fun hw => and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases he : x.2.2.1 = []
  · have h0 := List.length_eq_zero_iff.mpr he
    simp [List.ofFn_eq_nil_iff.mpr h0, bordaScore, score]
  · have hmem : x.2.2.1.headD ([], []) ∈ x.2.2.1 := by
      cases h : x.2.2.1 with
      | nil => exact (he h).elim
      | cons => simp
    have hv := (hw.2 _ hmem).1
    unfold IsVote at hv
    simp only [hv.mem_iff, List.mem_range]

private theorem sound {x : ShiftBriberyBordaInstance} {ks : List ℕ} (h : check x ks) :
    WellFormed x ∧ ShiftBriberyBordaFeasible x := by
  obtain ⟨k, rfl⟩ : ∃ k : Voter x → ℕ, ks = List.ofFn k := by
    unfold Voter
    rw [← h.2.1]
    exact ⟨ks.get, (List.ofFn_get ks).symm⟩
  rw [check_ofFn] at h
  exact ⟨h.1, k, h.2⟩

-- Test a ranking by enumerating only as many indices as it has entries.
private theorem isVote_iff (m : ℕ) (v : List ℕ) :
    IsVote m v ↔ v.length = m ∧ ∀ d ∈ List.range v.length, d ∈ v := by
  unfold IsVote
  constructor
  · intro h
    have hl := h.length_eq.trans List.length_range
    exact ⟨hl, fun d hd => h.mem_iff.mpr (hl ▸ hd)⟩
  · rintro ⟨rfl, h⟩
    exact ((List.subperm_of_subset List.nodup_range h).perm_of_length_le (by simp)).symm

private theorem borda_points (m v d) :
    points (bordaVector m) v d = m - 1 - v.idxOf d := by
  unfold points bordaVector
  by_cases h : v.idxOf d < (List.range m).reverse.length
  · rw [List.getD_eq_getElem _ _ h, List.getElem_reverse, List.getElem_range, List.length_range]
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    simp only [List.length_reverse, List.length_range] at h
    omega

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise PolyRaw.zip

open Classical in
private theorem polyCheck : PolyRaw (fun z : ShiftBriberyBordaInstance × List ℕ =>
    decide (check z.1 z.2)) := by
  have prices (l : List ℕ) : l.Pairwise (· ≤ ·) ↔ l.Pairwise fun a b => decide (a ≤ b) = true := by
    simp
  have erase (v : List ℕ) (p : ℕ) : v.erase p = v.eraseIdx (v.idxOf p) :=
    List.erase_eq_eraseIdx_of_idxOf rfl
  simp only [check, WellFormed, isVote_iff, prices, price, bordaScore, score, List.map_map,
    Function.comp_def, one_mul, borda_points, shift, erase, List.eraseIdx_eq_take_drop_succ,
    Bool.decide_and, List.decide_forall_mem]
  fun_prop

open Cslib.Complexity.PolyTimeKit in
private theorem certificate_bound {x : ShiftBriberyBordaInstance} {k : Voter x → ℕ}
    (hk : ∀ i, k i ≤ (x.2.2.1.get i).1.idxOf x.2.1) :
    (bitEncode (List.ofFn k)).length ≤ (bitEncode x).length * (2 * (bitEncode x).length + 1) := by
  apply bounded_nat_list_encode_length_le
  · have := length_le_length_bitEncode x.2.2.1
    simp only [List.length_ofFn, length_bitEncode_prod]
    omega
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hi := (hk i).trans (List.idxOf_le_length.trans
      (length_le_length_bitEncode (x.2.2.1.get i).1))
    have hm := length_bitEncode_le_of_mem (List.get_mem x.2.2.1 i)
    simp only [length_bitEncode_prod] at hm ⊢
    omega

/-- **SHIFT BRIBERY for Borda belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shiftBriberyBorda_mem_NP :
    shiftBriberyBordaDec ∈ Cslib.Complexity.NP := by
  classical
  have cs := polyCanonical_list polyCanonical_nat
  have canon : PolyCanonical ShiftBriberyBordaInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cs cs)) polyCanonical_nat))
  have ns := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable ShiftBriberyBordaInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod ns ns)) polyDecodable_nat))
  refine mem_NP_of_polyRaw canon inst cs ns
    (P := fun x => WellFormed x ∧ ShiftBriberyBordaFeasible x) (fun s => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := ShiftBriberyBordaInstance) s <;> simp [shiftBriberyBordaDec, hx]
  · rintro x ⟨hw, k, hk, hb, hwin⟩
    refine ⟨List.ofFn k, decide_eq_true ((check_ofFn x k).mpr ⟨hw, hk, hb, hwin⟩), ?_⟩
    simpa using certificate_bound hk

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
