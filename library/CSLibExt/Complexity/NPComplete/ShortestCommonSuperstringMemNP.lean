/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestCommonSuperstringSatDecPolyManyOneRedShortestCommonSuperstring
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SHORTEST COMMON SUPERSTRING belongs to NP

This module proves `shortestCommonSuperstring_mem_NP`: SHORTEST COMMON SUPERSTRING belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The certificate is a word `w`. Every symbol of `w` is below the alphabet size, `w` is no longer
-- than the positive bound, and every string of the instance is read in `w` from some position,
-- which is at most the length of `w`.
private def check (i : ShortestCommonSuperstringInstance) (w : List ℕ) : Bool :=
  w.all (fun a => decide (a < i.1)) && decide (w.length ≤ i.2.2) && decide (0 < i.2.2) &&
    i.2.1.all fun x => (List.range (0 :: w).length).any fun j =>
      decide ((w.drop j).take x.length = x)

private theorem check_iff {i : ShortestCommonSuperstringInstance} {w : List ℕ} :
    check i w = true ↔
      (∀ a ∈ w, a < i.1) ∧ w.length ≤ i.2.2 ∧ 0 < i.2.2 ∧ ∀ x ∈ i.2.1, x <:+: w := by
  have hinf (x : List ℕ) :
      (∃ j < (0 :: w).length, (w.drop j).take x.length = x) ↔ x <:+: w := by
    constructor
    · rintro ⟨j, -, h⟩
      rw [← h]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    · rintro ⟨s, t, rfl⟩
      exact ⟨s.length, by simp, by simp⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, hinf, and_assoc]

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : ShortestCommonSuperstringInstance × List ℕ =>
    check z.1 z.2) := by
  unfold check
  fun_prop

private theorem sound {i : ShortestCommonSuperstringInstance} {w : List ℕ}
    (h : check i w = true) : WellFormed i ∧ ShortestCommonSuperstringFeasible i := by
  obtain ⟨ha, hl, hK, hR⟩ := check_iff.mp h
  exact ⟨⟨fun x hx a hax => ha a ((hR x hx).subset hax), hK⟩, w, ha, hl, hR⟩

-- A yes-instance whose encoding has length `n` has an accepted word whose encoding has length at
-- most `n (2 n + 1)`: a feasible word, or the concatenation of the given strings if that is
-- shorter.
private theorem exists_certificate {i : ShortestCommonSuperstringInstance} (hw : WellFormed i)
    (hf : ShortestCommonSuperstringFeasible i) :
    ∃ w, check i w = true ∧
      (bitEncode w).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨w, hwa, hwK, hwL, hwR⟩ : ∃ w : List ℕ, (∀ a ∈ w, a < i.1) ∧ w.length ≤ i.2.2 ∧
      w.length ≤ i.2.1.flatten.length ∧ ∀ x ∈ i.2.1, x <:+: w := by
    obtain ⟨w, hwa, hwK, hwR⟩ := hf
    by_cases hle : w.length ≤ i.2.1.flatten.length
    · exact ⟨w, hwa, hwK, hle, hwR⟩
    refine ⟨i.2.1.flatten, fun a ha => ?_, by omega, le_rfl,
      fun x hx => List.infix_of_mem_flatten hx⟩
    obtain ⟨x, hx, hax⟩ := List.mem_flatten.mp ha
    exact hw.1 x hx a hax
  have hflat (R : List (List ℕ)) : R.flatten.length ≤ (bitEncode R).length := by
    induction R with
    | nil => simp
    | cons x R ih =>
      have := PolyRaw.length_le_encode_list x
      rw [List.flatten_cons, PolyRaw.encode_cons, List.length_append, List.length_append,
        length_delimit]
      omega
  have hlen : w.length ≤ (bitEncode i).length := hwL.trans <| (hflat _).trans <|
    (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
  refine ⟨w, check_iff.mpr ⟨hwa, hwK, hw.2, hwR⟩, ?_⟩
  exact (PolyRaw.length_encode_list_le w _ fun a ha =>
    (PolyRaw.length_encode_nat_mono (hwa a ha).le).trans
      (PolyRaw.length_encode_fst_le i)).trans (Nat.mul_le_mul_right _ hlen)

/-- **SHORTEST COMMON SUPERSTRING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shortestCommonSuperstring_mem_NP :
    shortestCommonSuperstringDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat)) hc hd
    (P := fun i => WellFormed i ∧ ShortestCommonSuperstringFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => by simpa using exists_certificate h.1 h.2
  cases hx : bitDecode (α := ShortestCommonSuperstringInstance) x <;>
    simp [shortestCommonSuperstringDec, hx]

end MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstring
