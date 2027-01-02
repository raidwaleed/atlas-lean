/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionPatternDiagonalThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INTERSECTION PATTERN with all diagonal entries 3 belongs to NP

A certificate for an `n × n` matrix `A` is a list of lists of row indices, meant to hold one list
for each element of the union of the sets `C₀, …, C_{n-1}`: the indices `i` of the sets `Cᵢ` that
contain it. The verifier checks that `A` is square, that its diagonal entries are `3`, and that
every entry `a_ij` is the number of lists of the certificate that contain both `i` and `j`. The
certificate does not name the elements: soundness takes the positions of its lists as elements.

The sets of a solution have three elements each, so their union has at most `3n` elements. The
certificate that `complete` builds therefore has at most `3n` lists, each of at most `n` indices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionPatternDiagonalThree

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntersectionPattern
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a certificate `T` against a matrix `A`: `A` is square, its diagonal entries are
`3`, and every entry `a_ij` is the number of lists in `T` that contain both `i` and `j`. -/
private def check (A : IntersectionPatternInstance) (T : List (List ℕ)) : Bool :=
  (A.all fun r => decide (r.length = A.length)) && (List.range A.length).all fun i =>
    decide ((A.getD i []).getD i 0 = 3) && (List.range A.length).all fun j =>
      decide ((T.filter fun t => decide (i ∈ t) && decide (j ∈ t)).length = (A.getD i []).getD j 0)

private theorem check_iff {A : IntersectionPatternInstance} {T : List (List ℕ)} :
    check A T = true ↔ WellFormed A ∧ ∀ i j : Fin A.length,
      (T.filter fun t => decide (i.1 ∈ t) && decide (j.1 ∈ t)).length =
        (A.getD i []).getD j 0 := by
  simp only [check, WellFormed, IntersectionPattern.WellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_range, Fin.forall_iff]
  grind

/-- **Soundness.** A matrix with a passing certificate is well formed and feasible: the set of row
`i` consists of the positions in the certificate of the lists that contain `i`. -/
private theorem sound {A : IntersectionPatternInstance} {T : List (List ℕ)}
    (h : check A T = true) : WellFormed A ∧ IntersectionPatternFeasible A := by
  obtain ⟨hw, h⟩ := check_iff.mp h
  refine ⟨hw, fun i => (Finset.range T.length).filter fun k => i.1 ∈ T.getD k [], fun i j => ?_⟩
  have hT : (List.range T.length).map (T.getD · []) = T :=
    List.ext_getElem (by simp) fun k _ hk => by simp [hk]
  rw [← h i j, ← Finset.filter_and, ← congrArg (List.filter _) hT, List.filter_map,
    List.length_map]
  simp only [Function.comp_def, ← Bool.decide_and]
  rfl

/-- **Completeness.** A well-formed feasible matrix `A` has a passing certificate of encoded length
at most `3 m (2 m (2 m + 1) + 1)`, where `m` is the length of the encoding of `A`. -/
private theorem complete {A : IntersectionPatternInstance} (hw : WellFormed A)
    (hf : IntersectionPatternFeasible A) : ∃ T, check A T = true ∧
      (bitEncode T).length ≤ 3 * (bitEncode A).length *
        (2 * ((bitEncode A).length * (2 * (bitEncode A).length + 1)) + 1) := by
  obtain ⟨C, hC⟩ := hf
  have hC3 (i : Fin A.length) : (C i).card = 3 := by
    rw [← Finset.inter_self (C i), hC i i, hw.2 i]
  let U := Finset.univ.biUnion C
  let g (v : ℕ) : List ℕ := ((List.finRange A.length).filter fun i => v ∈ C i).map Fin.val
  have hg (v : ℕ) (i : Fin A.length) : i.1 ∈ g v ↔ v ∈ C i := by simp [g, Fin.val_inj]
  refine ⟨U.toList.map g, check_iff.mpr ⟨hw, fun i j => ?_⟩, ?_⟩
  · have h : C i ∩ C j =
        (U.toList.filter fun v => decide (v ∈ C i) && decide (v ∈ C j)).toFinset := by
      ext v
      simp only [U, Finset.mem_inter, List.mem_toFinset, List.mem_filter, Finset.mem_toList,
        Finset.mem_biUnion, Bool.and_eq_true, decide_eq_true_eq]
      grind
    rw [← hC i j, h, List.toFinset_card_of_nodup (U.nodup_toList.filter _), List.filter_map,
      List.length_map]
    simp only [Function.comp_def, hg]
  · have hU : U.card ≤ 3 * A.length := Finset.card_biUnion_le.trans (by simp [hC3, mul_comm])
    have hA := PolyRaw.length_le_encode_list A
    refine (PolyRaw.length_encode_list_le _ (A.length * (2 * A.length + 1)) fun t ht => ?_).trans ?_
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
      exact bounded_nat_list_encode_length_le _ _
        (by simpa [g] using List.length_filter_le _ (List.finRange A.length)) (by simp [g])
    · rw [List.length_map, Finset.length_toList]
      gcongr
      omega

/-! ### Membership in NP -/

private theorem polyCheck : PolyRaw fun q : IntersectionPatternInstance × List (List ℕ) =>
    check q.1 q.2 := by
  unfold check
  fun_prop

/-- **INTERSECTION PATTERN with all diagonal entries 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem intersectionPatternDiagonalThree_mem_NP :
    intersectionPatternDiagonalThreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have dn := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (α := IntersectionPatternInstance) (β := List (List ℕ)) cn dn cn dn
    (P := fun A => WellFormed A ∧ IntersectionPatternFeasible A) (fun x => ?_) polyCheck
    (fun _ _ => sound) (3 * Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1))
    fun A h => ?_
  · cases h : bitDecode (α := IntersectionPatternInstance) x <;>
      simp [intersectionPatternDiagonalThreeDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.IntersectionPatternDiagonalThree
