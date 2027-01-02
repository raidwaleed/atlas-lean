/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularConsecutiveSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Subperm

/-!
# CIRCULAR CONSECUTIVE SETS belongs to NP

The certificate is a word. The verifier requires a positive length bound, a word no longer
than that bound and all its symbols in the input alphabet. For each input list `S`, it checks
that `S` has no duplicates and searches the doubled word for a block of at most `S.length`
symbols containing every element of `S`. Since the elements are distinct, such a block must
be a permutation of `S`.

For a well-formed, feasible instance, we can choose a word no longer than the concatenation
of the input lists: use the concatenation if it fits the length bound, and any solution
otherwise. The encoding of this word has length at most the square of the canonical instance
encoding length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Include the end position so an empty list can match even in an empty word.
private def checkSet (u S : List ℕ) : Bool :=
  decide (S.dedup = S) && (List.range (u.length + 1)).any fun j =>
    let block := (u.drop j).take S.length
    S.all fun x => decide (x ∈ block)

private theorem checkSet_iff (u S : List ℕ) :
    checkSet u S = true ↔ S.Nodup ∧ ∃ b : List ℕ, b <:+: u ∧ b.Perm S := by
  simp only [checkSet, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
    List.any_eq_true, List.mem_range, List.all_eq_true]
  refine and_congr_right fun hd => ⟨?_, ?_⟩
  · rintro ⟨j, -, h⟩
    have hs : S ⊆ (u.drop j).take S.length := fun x hx => h x hx
    exact ⟨_, (List.take_prefix S.length _).isInfix.trans (List.drop_suffix j u).isInfix,
      ((hd.subperm hs).perm_of_length_le (List.length_take_le _ _)).symm⟩
  · rintro ⟨b, ⟨p, q, rfl⟩, hp⟩
    refine ⟨p.length, by simp only [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left, ← hp.length_eq, List.take_left]
    exact fun _ hx => hp.mem_iff.mpr hx

private def verify (z : CircularConsecutiveSetsInstance × List ℕ) : Bool :=
  let i := z.1
  let w := z.2
  decide (0 < i.2.2) && decide (w.length ≤ i.2.2) && w.all (fun x => decide (x < i.1)) &&
    i.2.1.all (checkSet (w ++ w))

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify checkSet
  simp only [List.range_succ]
  fun_prop

private theorem verify_iff {s k : ℕ} {sets : List (List ℕ)} {w : List ℕ} :
    verify ((s, sets, k), w) = true ↔
      0 < k ∧ w.length ≤ k ∧ (∀ x ∈ w, x < s) ∧
        ∀ S ∈ sets, S.Nodup ∧ ∃ b : List ℕ, b <:+: w ++ w ∧ b.Perm S := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, checkSet_iff, and_assoc]

private theorem short_word {s k : ℕ} {sets : List (List ℕ)}
    (hw : WellFormed (s, sets, k)) (hf : CircularConsecutiveSetsFeasible (s, sets, k)) :
    ∃ w : List ℕ, w.length ≤ sets.flatten.length ∧ w.length ≤ k ∧ (∀ x ∈ w, x < s) ∧
      ∀ S ∈ sets, ∃ b : List ℕ, b <:+: w ++ w ∧ b.Perm S := by
  by_cases h : sets.flatten.length ≤ k
  · refine ⟨sets.flatten, le_rfl, h, ?_, ?_⟩
    · intro x hx
      obtain ⟨S, hS, hx⟩ := List.mem_flatten.mp hx
      exact (hw.1 S hS).2 x hx
    · intro S hS
      exact ⟨S, (List.infix_of_mem_flatten hS).trans List.infix_append_left, .refl _⟩
  · obtain ⟨w, hl, ha, hb⟩ := hf
    exact ⟨w, hl.trans (le_of_not_ge h), hl, ha, hb⟩

/-- **CIRCULAR CONSECUTIVE SETS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularConsecutiveSets_mem_NP :
    circularConsecutiveSetsDec ∈ Cslib.Complexity.NP := by
  have wc := polyCanonical_list polyCanonical_nat
  have wd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list wc)
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list wd)
      polyDecodable_nat)) wc wd
    (P := fun i => WellFormed i ∧ CircularConsecutiveSetsFeasible i) ?_ polyVerify ?_
    (Polynomial.X ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := CircularConsecutiveSetsInstance) x <;>
      simp [circularConsecutiveSetsDec, hx]
  · rintro ⟨s, sets, k⟩ w h
    obtain ⟨hk, hl, hw, hs⟩ := verify_iff.mp h
    refine ⟨⟨?_, hk⟩, w, hl, hw, fun S hS => (hs S hS).2⟩
    intro S hS
    obtain ⟨hd, b, hb, hp⟩ := hs S hS
    refine ⟨hd, fun x hx => hw x ?_⟩
    simpa using hb.subset (hp.mem_iff.mpr hx)
  · rintro ⟨s, sets, k⟩ ⟨hw, hf⟩
    obtain ⟨w, hl, hk, ha, hb⟩ := short_word hw hf
    refine ⟨w, verify_iff.mpr ⟨hw.2, hk, ha, fun S hS => ⟨(hw.1 S hS).1, hb S hS⟩⟩, ?_⟩
    have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
      (bitDecode_bitEncode sets)
    rw [List.length_flatten] at hl
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_two]
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    exact (list_nat_encode_length_le w s.size fun a h => Nat.size_le_size (ha a h).le).trans
      (Nat.mul_le_mul (by omega) (by omega))

end MetaMathlibExt.Complexity.NPComplete.CircularConsecutiveSets
