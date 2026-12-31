/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SymmetricLatinSquareCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# Symmetric Latin square completion belongs to NP

The certificate is the completed grid.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion

open LatinSquareCompletion (LatinSquareCompletionInstance)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Grid := List (List ℕ)

/-! ### A local criterion for a completion -/

private def Square (n : ℕ) (G : Grid) : Prop :=
  G.length = n ∧ ∀ row ∈ G, row.length = n

private theorem Square.row {n : ℕ} {G : Grid} (h : Square n G) {r : ℕ} (hr : r < n) :
    (G.getD r []).length = n := by
  rw [List.getD_eq_getElem _ _ (hr.trans_eq h.1.symm)]
  exact h.2 _ (List.getElem_mem _)

private def Fits (i : LatinSquareCompletionInstance) (C : Grid) : Prop :=
  0 < i.1 ∧ Square i.1 i.2 ∧ Square i.1 C ∧
    ∀ r < i.1, ∀ c < i.1, entry i.2 r c = entry i.2 c r ∧ entry C r c = entry C c r ∧
      (entry i.2 r c = 0 ∨ entry i.2 r c = entry C r c) ∧ c + 1 ∈ C.getD r []

private theorem Fits.perm {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C)
    {r : ℕ} (hr : r < i.1) : (C.getD r []).Perm ((List.range i.1).map (· + 1)) := by
  apply List.Perm.symm
  apply List.Subperm.perm_of_length_le _ (by
    rw [List.length_map, List.length_range, h.2.2.1.row hr])
  apply (List.nodup_range.map Nat.succ_injective).subperm
  intro a ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  exact (h.2.2.2 r hr c (List.mem_range.mp hc)).2.2.2

private theorem Fits.bound {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C)
    {r a : ℕ} (hr : r < i.1) (ha : a ∈ C.getD r []) : a ≤ i.1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((h.perm hr).mem_iff.mp ha)
  exact List.mem_range.mp hc

private theorem Fits.sound {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C) :
    WellFormed i ∧ SymmetricLatinSquareCompletionFeasible i := by
  have ⟨hn, hg, hc, cells⟩ := h
  have symmC := fun r hr c hc' => (cells r hr c hc').2.1
  have agree := fun r hr c hc' => (cells r hr c hc').2.2.1
  refine ⟨⟨⟨hn, hg.1, hg.2, ?_⟩, fun r hr c hc' => (cells r hr c hc').1, ?_⟩,
    C, hc.1, hc.2, agree, fun _ hr => h.perm hr, ?_, symmC⟩
  · intro row hrow a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨c, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have hrn := hr.trans_eq hg.1
    have hjn := hj.trans_eq (hg.2 _ (List.getElem_mem hr))
    have e := agree r hrn c hjn
    unfold entry at e
    rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hj] at e
    rcases e with e | e
    · exact e.le.trans (Nat.zero_le _)
    · rw [e, List.getD_eq_getElem _ _ (hjn.trans_eq (hc.row hrn).symm)]
      exact h.bound hrn (List.getElem_mem _)
  · intro r hr c hj d hd hne hzero heq
    have eq := ((agree r hr c hj).resolve_left hzero).symm.trans
      (heq.trans ((agree r hr d hd).resolve_left (heq ▸ hzero)))
    have nd := (h.perm hr).nodup_iff.mpr (List.nodup_range.map Nat.succ_injective)
    unfold entry at eq
    rw [List.getD_eq_getElem _ _ (hj.trans_eq (hc.row hr).symm),
      List.getD_eq_getElem _ _ (hd.trans_eq (hc.row hr).symm)] at eq
    exact hne (nd.getElem_inj_iff.mp eq)
  · intro c hj
    have col : (List.range i.1).map (fun r => entry C r c) = C.getD c [] := by
      calc
        _ = (List.range i.1).map (fun r => entry C c r) :=
          List.map_congr_left fun r hr => symmC r (List.mem_range.mp hr) c hj
        _ = _ := by simpa only [hc.row hj, entry] using
          Cslib.Complexity.Karp.EmitClique.map_getD_range (C.getD c []) 0
    exact col.symm ▸ h.perm hj

private theorem complete {i : LatinSquareCompletionInstance} (hw : WellFormed i)
    (hf : SymmetricLatinSquareCompletionFeasible i) : ∃ C, Fits i C := by
  obtain ⟨C, hl, hr, agree, rows, -, symmC⟩ := hf
  refine ⟨C, hw.1.1, ⟨hw.1.2.1, hw.1.2.2.1⟩, ⟨hl, hr⟩, fun r h c hc =>
    ⟨hw.2.1 r h c hc, symmC r h c hc, agree r h c hc, (rows r h).mem_iff.mpr ?_⟩⟩
  exact List.mem_map_of_mem (List.mem_range.mpr hc)

/-! ### Checking the decoded grids -/

-- Bound both loops by the actual row count, even if the declared order is much larger.
private def check (i : LatinSquareCompletionInstance) (C : Grid) : Bool :=
  let square (G : Grid) := decide (G.length = i.1) && G.all fun row => decide (row.length = i.1)
  let indices := List.range i.2.length
  decide (0 < i.1) && square i.2 && square C &&
    indices.all fun r => indices.all fun c =>
      decide (entry i.2 r c = entry i.2 c r) && decide (entry C r c = entry C c r) &&
        (decide (entry i.2 r c = 0) || decide (entry i.2 r c = entry C r c)) &&
        decide (c + 1 ∈ C.getD r [])

private theorem check_spec {i : LatinSquareCompletionInstance} {C : Grid} :
    check i C = true ↔ Fits i C := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Fits, Square, and_assoc]
  exact and_congr_right' (and_congr_right fun h => by rw [h])

private theorem polyCheck : PolyRaw (fun z : LatinSquareCompletionInstance × Grid =>
    check z.1 z.2) := by
  simp only [check, entry]
  fun_prop

private theorem Fits.size {i : LatinSquareCompletionInstance} {C : Grid} (h : Fits i C) :
    (bitEncode C).length ≤ 7 * ((bitEncode i).length + 1) ^ 3 := by
  have hn : i.1 ≤ (bitEncode i).length := h.2.1.1 ▸
    (PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)
  have hc := h.2.2.1
  calc
    _ ≤ C.length * (2 * ((i.1 + 1) * (2 * (i.1 + 1) + 1)) + 1) := by
      apply PolyRaw.length_encode_list_le
      intro row hm
      refine bounded_nat_list_encode_length_le _ _ (by rw [hc.2 _ hm]; omega) ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hm
      intro a ha
      exact Nat.lt_succ_of_le (h.bound (hr.trans_eq hc.1) (by
        rw [List.getD_eq_getElem _ _ hr]; exact ha))
    _ ≤ 7 * (i.1 + 1) ^ 3 := by rw [hc.1]; nlinarith [Nat.zero_le (i.1 ^ 3)]
    _ ≤ _ := by gcongr

/-- **SYMMETRIC LATIN SQUARE COMPLETION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem symmetricLatinSquareCompletion_mem_NP :
    symmetricLatinSquareCompletionDec ∈ Cslib.Complexity.NP := by
  have canon := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have dec := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SymmetricLatinSquareCompletionFeasible i)
    (polyCanonical_prod polyCanonical_nat canon) (polyDecodable_prod polyDecodable_nat dec)
    canon dec ?_ polyCheck (fun _ _ h => (check_spec.mp h).sound)
    (Polynomial.C 7 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := LatinSquareCompletionInstance) x <;>
      simp [symmetricLatinSquareCompletionDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, fits⟩ := complete hw hf
    exact ⟨C, check_spec.mpr fits, by simpa using fits.size⟩

end MetaMathlibExt.Complexity.NPComplete.SymmetricLatinSquareCompletion
