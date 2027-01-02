/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# EXACT COVER belongs to NP

A certificate for `i = (n, C)` is a pair `(U, J)` of lists of natural numbers. The list `U` is
intended to enumerate the universe, and `J` selects subsets by position in `C`, with out-of-range
positions denoting the empty set. The check `check i (U, J)` asks that the instance is well formed,
that `U` has `n` entries and no repeated entry, that each entry of `U` lies in the subset at some
position in `J`, and that the subsets at two different positions in `J` are disjoint.

* `check_sound`: if the check passes, well-formedness puts every entry of `U` below `n`. By
  `FrameRows.mem_of_nodup_of_lt_of_length_le`, these `n` distinct entries cover the universe.
  Keeping the entries of `C` equal to a subset at a position in `J` gives an exact cover.
* `check_complete`, `length_certificate_le`: if `x` decodes to a well-formed instance with an
  exact cover, the list of `0, …, n - 1` paired with the first positions of the chosen subsets
  passes the check and has encoded length at most `9 (|x| + 1)²`.
* `exactCover_mem_NP`: `mem_NP_of_polyRaw` lifts this polynomial-time check on decoded values to
  a verifier on bit strings. The instance and certificate types both admit polynomial-time decoding
  tests and canonicalization. In particular, removing duplicates from a list and comparing it with
  the original detects repeated numbers even when their input encodings differ.
-/

-- The original proof followed the layout of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`, and
-- adapted its private decoding and polynomial-time proofs, now supplied by `mem_NP_of_polyRaw`.
-- The original multiplicity check paralleled the private `canon_iff` of
-- `CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`; here we use `List.dedup_eq_self`.

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactCover

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate: a list `U` of elements of the universe and a list `J` of positions of
subsets. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The check of a certificate `(U, J)` against a decoded instance `(n, C)`, where the subset at a
position `j` is `C.getD j []`, empty when `j` is no position of `C`. -/
private def check (i : ExactCoverInstance) (T : Certificate) : Bool :=
  i.2.all (fun s => decide s.Nodup && s.all fun x => decide (x < i.1)) &&
    decide (T.1.length = i.1) && decide T.1.Nodup &&
    T.1.all (fun u => T.2.any fun j => decide (u ∈ i.2.getD j [])) &&
    T.2.all fun j₁ => T.2.all fun j₂ =>
      decide (j₂ = j₁) || (i.2.getD j₁ []).all fun x => !decide (x ∈ i.2.getD j₂ [])

-- A subset at a position that holds an element is an entry of the list.
private theorem getD_mem_of_mem {C : List (List ℕ)} {j x : ℕ} (hx : x ∈ C.getD j []) :
    C.getD j [] ∈ C := by
  by_cases hj : j < C.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)] at hx
    simp at hx

-- The subset at the first position of an entry is that entry.
private theorem getD_idxOf {C : List (List ℕ)} {s : List ℕ} (hs : s ∈ C) :
    C.getD (C.idxOf s) [] = s := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hs)]
  exact List.getElem_idxOf _

/-- **Soundness.** A passing certificate gives a well-formed instance with an exact cover. -/
private theorem check_sound {i : ExactCoverInstance} {T : Certificate} (h : check i T = true) :
    WellFormed i ∧ ExactCoverFeasible i := by
  obtain ⟨n, C⟩ := i
  obtain ⟨U, J⟩ := T
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hwf, hlen⟩, hnd⟩, hcov⟩, hdisj⟩ := h
  have hW : WellFormed (n, C) := fun s hs => hwf s hs
  refine ⟨hW, C.filter fun s => J.any fun j => C.getD j [] == s, List.filter_sublist,
    fun x hx => ?_⟩
  have hU : ∀ u ∈ U, u < n := fun u hu => by
    obtain ⟨j, -, huj⟩ := hcov u hu
    exact (hW _ (getD_mem_of_mem huj)).2 u huj
  obtain ⟨j, hj, hxj⟩ := hcov x (FrameRows.mem_of_nodup_of_lt_of_length_le hnd hU hlen.ge hx)
  refine ⟨C.getD j [], ⟨?_, hxj⟩, ?_⟩
  · rw [List.mem_filter]
    exact ⟨getD_mem_of_mem hxj, List.any_eq_true.mpr ⟨j, hj, beq_self_eq_true _⟩⟩
  · rintro s ⟨hs, hxs⟩
    obtain ⟨-, hs⟩ := List.mem_filter.mp hs
    obtain ⟨k, hk, hks⟩ := List.any_eq_true.mp hs
    rw [beq_iff_eq] at hks
    subst hks
    rcases hdisj j hj k hk with hkj | hout
    · rw [hkj]
    · exact absurd hxs (hout x hxj)

/-- **Completeness.** A well-formed instance with an exact cover `sub` passes the certificate made
of `0, …, n - 1` and the first positions of the subsets in `sub`. -/
private theorem check_complete {i : ExactCoverInstance} (hw : WellFormed i)
    {sub : List (List ℕ)} (hsub : sub.Sublist i.2) (hu : ∀ x < i.1, ∃! s ∈ sub, x ∈ s) :
    check i (List.range i.1, sub.map i.2.idxOf) = true := by
  obtain ⟨n, C⟩ := i
  dsimp only at hsub hu
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.length_range,
    List.nodup_range, List.mem_range, List.mem_map, and_true]
  refine ⟨⟨fun s hs => hw s hs, fun u hu' => ?_⟩, ?_⟩
  · obtain ⟨s, ⟨hs, hus⟩, -⟩ := hu u hu'
    exact ⟨C.idxOf s, ⟨s, hs, rfl⟩, by rw [getD_idxOf (hsub.subset hs)]; exact hus⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    by_cases h : s₂ = s₁
    · exact Or.inl (by rw [h])
    · refine Or.inr fun x hx hx₂ => ?_
      rw [getD_idxOf (hsub.subset hs₁)] at hx
      rw [getD_idxOf (hsub.subset hs₂)] at hx₂
      obtain ⟨s, -, huniq⟩ := hu x ((hw s₁ (hsub.subset hs₁)).2 x hx)
      exact h ((huniq s₂ ⟨hs₂, hx₂⟩).trans (huniq s₁ ⟨hs₁, hx⟩).symm)

/-! ### Size of the witness constructed from an exact cover -/

/-- Suppose `x` decodes to `(n, C)` and `sub` is a sublist of `C` such that each number below
`n` belongs to exactly one subset in `sub`. The witness formed from `0, …, n - 1` and the first
positions in `C` of the subsets in `sub` has encoded length at most `9 (|x| + 1)²`. -/
private theorem length_certificate_le {x : List Bool} {i : ExactCoverInstance}
    (hx : bitDecode x = some i) {sub : List (List ℕ)} (hsub : sub.Sublist i.2)
    (hu : ∀ y < i.1, ∃! s ∈ sub, y ∈ s) :
    (bitEncode ((List.range i.1, sub.map i.2.idxOf) : Certificate)).length ≤
      9 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C⟩ := i
  dsimp only at hsub hu ⊢
  have hC := decoded_snd_list_length_le hx
  have hn : n ≤ x.length := by
    have hsubset : List.range n ⊆ C.flatten := fun y hy => by
      obtain ⟨s, ⟨hs, hys⟩, -⟩ := hu y (List.mem_range.mp hy)
      exact List.mem_flatten.mpr ⟨s, hsub.subset hs, hys⟩
    obtain ⟨Np, Cp, rfl, -, hCp⟩ := decoded_pair_parts hx
    have hsum := sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hCp
    have hlen := (List.nodup_range.subperm hsubset).length_le
    simp only [List.length_range, List.length_flatten, List.length_append] at hlen ⊢
    omega
  have hU := bounded_nat_list_encode_length_le (List.range n) x.length
    (by simpa using hn) fun a ha => (List.mem_range.mp ha).trans_le hn
  have hJ := bounded_nat_list_encode_length_le (sub.map C.idxOf) x.length
    (by simpa using hsub.length_le.trans hC) fun a ha => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      exact (List.idxOf_lt_length_iff.mpr (hsub.subset hs)).trans_le hC
  rw [PolyRaw.encode_pair, List.length_append, length_delimit]
  nlinarith

/-- **EXACT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem exactCover_mem_NP :
    exactCoverDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw (fun z : ExactCoverInstance × Certificate => check z.1 z.2) := by
    simp only [check, ← List.dedup_eq_self]
    fun_prop
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i : ExactCoverInstance => WellFormed i ∧ ExactCoverFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list hd))
    (polyCanonical_prod hc hc) (polyDecodable_prod hd hd) ?_ hV (fun _ _ h => check_sound h)
    (Polynomial.C 9 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := ExactCoverInstance) x <;> simp [exactCoverDec, hx]
  · rintro i ⟨hw, sub, hsub, hu⟩
    refine ⟨(List.range i.1, sub.map i.2.idxOf), check_complete hw hsub hu, ?_⟩
    simpa using length_certificate_le (bitDecode_bitEncode i) hsub hu

end MetaMathlibExt.Complexity.NPComplete.ExactCover
