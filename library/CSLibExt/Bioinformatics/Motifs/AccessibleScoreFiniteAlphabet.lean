/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.AccessibleScore
public import MathlibExt.Computability.SemialgebraicInstance
import CSLibExt.Computability.Complexity.PolyTimeKit.Int
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices

/-!
# NP-hardness of ACCESSIBLE SCORE over all finite alphabets

An integer position weight matrix over an alphabet of `k` letters is given by its columns, each a
list of `k` integers. ACCESSIBLE SCORE asks whether some word of the matrix width scores a given
target. The two-letter problems of `CSLibExt.Bioinformatics.Motifs.AccessibleScore` fix the
alphabet; here it is part of the input.

## Main definition

* `accessibleScoreDec`: ACCESSIBLE SCORE for integer matrices over any finite alphabet.

## Main statement

* `accessibleScore_npHard`: ACCESSIBLE SCORE is NP-hard, and already for two-letter matrices with
  nonnegative entries and targets.

## References

* H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position Weight
  Matrices*, Algorithms for Molecular Biology 2:15 (2007), Theorem 1 and Lemma 1,
  <https://doi.org/10.1186/1748-7188-2-15>.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Motifs.PWM

open Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolyTimeKit

open Classical in
/-- **ACCESSIBLE SCORE** as a decision problem on bit strings. An instance is a list of columns,
each a list of integers, and an integer target, in the canonical encoding with integers in binary.
It is accepted exactly when, for some `k`, every column has length `k`, and some word over the `k`
letters `0, …, k - 1`, with one letter per column, has the target as its score, the sum of the
entries that its letters select. Bit strings that encode no instance are rejected. A matrix with
no columns has only the empty word, of score `0`, whatever its alphabet. -/
noncomputable def accessibleScoreDec : DecisionProblem := fun x =>
  match bitDecode (α := List (List ℤ) × ℤ) x with
  | some (cols, t) => decide (∃ k, (∀ c ∈ cols, c.length = k) ∧
      Accessible (fun (i : Fin cols.length) (a : Fin k) => (cols.get i).getD a 0) t)
  | none => false

/-- The integer columns `(a, 0)` of the items. -/
private def itemColumns (as : List ℕ) : List (List ℤ) := as.map fun a : ℕ => [(a : ℤ), 0]

private theorem accessible_itemColumns_iff (as : List ℕ) (t : ℕ) :
    (∃ k, (∀ c ∈ itemColumns as, c.length = k) ∧ Accessible
      (fun (i : Fin (itemColumns as).length) (a : Fin k) => ((itemColumns as).get i).getD a 0)
        (t : ℤ)) ↔ ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  have hl : (itemColumns as).length = as.length := List.length_map _
  have hscore (k : ℕ) (w : Fin (itemColumns as).length → Fin k) :
      score (fun i (a : Fin k) => ((itemColumns as).get i).getD a 0) w =
        ((score (itemMatrix as) fun i => decide ((w (Fin.cast hl.symm i) : ℕ) = 0) : ℕ) : ℤ) := by
    simp only [score, Nat.cast_sum]
    refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
    have hi : (itemColumns as).get i = [((as.get (Fin.cast hl i) : ℕ) : ℤ), 0] := by
      unfold itemColumns
      exact List.getElem_map _
    rw [hi]
    rcases h : (w i : ℕ) with _ | n
    · simp [itemMatrix, h]
    · cases n <;> simp [itemMatrix, h]
  rw [← accessible_itemMatrix_iff]
  constructor
  · rintro ⟨k, -, w, hw⟩
    rw [hscore] at hw
    exact ⟨_, Int.natCast_inj.1 hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨2, by simp [itemColumns], fun i => if w (Fin.cast hl i) then 0 else 1, ?_⟩
    rw [hscore, ← hw]
    congr 2
    funext i
    cases h : w i <;> simp [h]

/-- The canonical encoding of the columns `(a, 0)` and target of a SUBSET-SUM instance is
computable in polynomial time from the instance. -/
private theorem isPolyTime_itemColumns :
    IsPolyTime fun p : List ℕ × ℕ => (itemColumns p.1, (p.2 : ℤ)) :=
  polyProd (polyListMap (g := fun q : Bool × ℕ => [(q.2 : ℤ), 0]) (isPolyTime_const true)
      (polyFst isPolyTime_id)
      (polyCons (polyCastInt (polySnd isPolyTime_id)) (isPolyTime_const [0])))
    (polyCastInt (polySnd isPolyTime_id))

/-- The canonical pair encoding of a SUBSET-SUM instance, from its frame encoding. -/
private theorem reframe_encodeSS (as : List ℕ) (t : ℕ) :
    delimit (field false true (encodeSS as t)) ++ field true false (encodeSS as t) =
      bitEncode (as, t) := by
  have he : encodeSS as t =
      delimit (encodeNat t) ++ ((as.map encodeNat).map delimit).flatten := by
    simp [encodeSS, List.flatMap_def, Function.comp_def]
  rw [he, field_delimit, field_delimit]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil]
  rfl

private theorem accessibleScoreDec_npHard : NPHard accessibleScoreDec := by
  obtain ⟨F, hF, hFe⟩ := exists_raw isPolyTime_itemColumns
  have hr : IsPolyTime fun x => delimit (field false true x) ++ field true false x :=
    polyAppend ((polyField false true).comp polyDelimit) (polyField true false)
  refine NPHard.of_polyManyOneRed vertexCoverDec_npHard
    ⟨_, (isPolyTime_reduceSS.comp hr).comp hF, fun x => ?_⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS]
  obtain ⟨as, t, hs⟩ : ∃ as t, reduceSS x = encodeSS as t := by
    unfold reduceSS noSS
    split
    · split <;> exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  apply Bool.eq_iff_iff.2
  simp only [Function.comp_apply, hs, reframe_encodeSS, hFe, subsetSumDec_encodeSS_eq_true,
    accessibleScoreDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (accessible_itemColumns_iff as t).symm

/-- **The accessible score problem is NP-hard.** An integer `t` is accessible for an integer
position weight matrix of width `m` over a finite alphabet if some word of length `m` has score
`t`, the score being the sum of the entries that its letters select. Deciding this is NP-hard
under polynomial-time many-one reductions, for entries and targets written in binary:

1. for two-letter matrices with nonnegative entries and nonnegative targets
   (`natAccessibleDec`);
2. for matrices with arbitrary integer entries over any finite alphabet and arbitrary integer
   targets (`accessibleScoreDec`), where the alphabet size is part of the input.

Source: H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position Weight
Matrices*, Algorithms for Molecular Biology 2:15 (2007), Theorem 1 and Lemma 1,
<https://doi.org/10.1186/1748-7188-2-15>. -/
theorem accessibleScore_npHard : NPHard natAccessibleDec ∧ NPHard accessibleScoreDec :=
  ⟨natAccessibleDec_npHard, accessibleScoreDec_npHard⟩

end Cslib.Bioinformatics.Motifs.PWM
