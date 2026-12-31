/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BordaManipulationTwoManipulatorsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# Borda manipulation with two manipulators

`bordaManipulation_mem_NP` uses the two manipulative rankings as a certificate when the electorate
is nonempty. The verifier checks that all votes are rankings and compares Borda scores. Without
nonmanipulative votes it checks only that the distinguished candidate is a candidate: two votes
that rank this candidate first then make it a winner.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.CoalitionalManipulationBorda (score points)

-- The two manipulative votes.
private abbrev Certificate := List ℕ × List ℕ

-- The nonmanipulative votes followed by the two votes of the certificate.
private def votes (z : BordaManipulationInstance × Certificate) : List (List ℕ) :=
  z.1.2.1 ++ [z.2.1, z.2.2]

-- The Borda score of candidate `d` in the election `votes z`, read off the positions of `d`.
private def total (z : BordaManipulationInstance × Certificate) (d : ℕ) : ℕ :=
  ((votes z).map fun v => z.1.1 - 1 - v.idxOf d).sum

-- The distinguished candidate is a candidate and, unless there are no nonmanipulative votes, every
-- vote ranks the candidates and no candidate scores more than the distinguished one.
private def check (z : BordaManipulationInstance × Certificate) : Bool :=
  decide (z.1.2.2 < z.1.1) && (z.1.2.1.isEmpty ||
    ((votes z).all fun v =>
      decide (v.length = z.1.1) && (v.all fun d => decide (d < z.1.1)) && decide (v.dedup = v)) &&
    z.2.1.all fun d => decide (total z d ≤ total z z.1.2.2))

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck : PolyRaw check := by
  unfold check total votes
  fun_prop

private theorem voteIff (m : ℕ) (v : List ℕ) :
    v.length = m ∧ (∀ d ∈ v, d < m) ∧ v.dedup = v ↔ IsVote m v := by
  rw [List.dedup_eq_self]
  constructor
  · rintro ⟨hl, hm, hd⟩
    exact (List.subperm_of_subset hd fun d h => List.mem_range.mpr (hm d h)).perm_of_length_le
      (by simp [hl])
  · intro h
    exact ⟨by simpa using h.length_eq, fun d hd => List.mem_range.mp (h.mem_iff.mp hd),
      h.nodup_iff.mpr List.nodup_range⟩

private theorem scoreEq (m : ℕ) (vs : List (List ℕ)) (d : ℕ) :
    bordaScore m vs d = (vs.map fun v => m - 1 - v.idxOf d).sum := by
  have h (v : List ℕ) : points (bordaVector m) v d = m - 1 - v.idxOf d := by
    unfold points bordaVector
    by_cases h : v.idxOf d < m
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_reverse, List.getElem_range,
        List.length_range]
    · rw [List.getD_eq_default _ _ (by simpa using h)]
      omega
  simp [bordaScore, score, h, Function.comp_def]

private theorem checkIff {m c : ℕ} {vs : List (List ℕ)} {a b : List ℕ} :
    check ((m, vs, c), (a, b)) = true ↔ c < m ∧ (vs = [] ∨
      (∀ v ∈ vs, IsVote m v) ∧ IsVote m a ∧ IsVote m b ∧
        ∀ d < m, bordaScore m (vs ++ [a, b]) d ≤ bordaScore m (vs ++ [a, b]) c) := by
  simp only [check, total, votes, ← scoreEq, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.isEmpty_iff, voteIff, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, and_assoc]
  refine and_congr_right fun _ => or_congr_right <| and_congr_right fun _ =>
    and_congr_right fun ha => ?_
  simp only [ha.mem_iff, List.mem_range]

private theorem emptyFeasible {m c : ℕ} (hc : c < m) :
    BordaManipulationFeasible (m, [], c) := by
  have hv : IsVote m (c :: (List.range m).erase c) :=
    (List.perm_cons_erase (List.mem_range.mpr hc)).symm
  refine ⟨_, _, hv, hv, fun d _ => ?_⟩
  simp only [scoreEq, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.idxOf_cons_self]
  omega

-- For a well-formed instance with a nonmanipulative vote, two votes that rank its candidates have
-- an encoding of length at most quadratic in that of the instance.
private theorem short {i : BordaManipulationInstance} {a b : List ℕ} (hi : WellFormed i)
    (hne : i.2.1 ≠ []) (ha : IsVote i.1 a) (hb : IsVote i.1 b) : (bitEncode (a, b)).length ≤
      3 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1 := by
  have hm : i.1 ≤ (bitEncode i).length := by
    obtain ⟨v, h⟩ := List.exists_mem_of_ne_nil _ hne
    have h₁ : v.length = i.1 := by simpa using (hi.1 v h).length_eq
    have h₂ := PolyRaw.length_le_encode_list v
    have h₃ := PolyRaw.length_encode_mem_le h
    simp only [PolyRaw.length_encode_prod]
    omega
  have bound (w : List ℕ) (hw : IsVote i.1 w) := bounded_nat_list_encode_length_le w _
    ((by simpa using hw.length_eq : w.length = i.1).trans_le hm)
    fun d hd => (List.mem_range.mp (hw.mem_iff.mp hd)).trans_le hm
  have := bound a ha
  have := bound b hb
  have := PolyRaw.length_encode_prod (a, b)
  simp only at this
  omega

/-- **UNWEIGHTED COALITIONAL MANIPULATION under Borda with two manipulators belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem bordaManipulation_mem_NP :
    bordaManipulationDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hl := polyCanonical_list polyCanonical_nat
  have hl' := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (β := Certificate)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hl) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hl') polyDecodable_nat))
    (polyCanonical_prod hl hl) (polyDecodable_prod hl' hl')
    (P := fun i : BordaManipulationInstance => WellFormed i ∧ BordaManipulationFeasible i)
    (fun x => ?_) polyCheck ?_ (3 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1) ?_
  · cases h : bitDecode (α := BordaManipulationInstance) x <;> simp [bordaManipulationDec, h]
  · rintro ⟨m, vs, c⟩ ⟨a, b⟩ h
    obtain ⟨hc, rfl | ⟨hv, ha, hb, hw⟩⟩ := checkIff.mp h
    · exact ⟨⟨by simp, hc⟩, emptyFeasible hc⟩
    · exact ⟨⟨hv, hc⟩, a, b, ha, hb, hw⟩
  · rintro i ⟨hi, a, b, ha, hb, hw⟩
    by_cases he : i.2.1 = []
    · exact ⟨([], []), checkIff.mpr ⟨hi.2, .inl he⟩, by
        simp [PolyRaw.length_encode_prod, PolyRaw.encode_nil]⟩
    · exact ⟨(a, b), checkIff.mpr ⟨hi.2, .inr ⟨hi.1, ha, hb, hw⟩⟩, by
        simpa using short hi he ha hb⟩

end MetaMathlibExt.Complexity.NPComplete.BordaManipulationTwoManipulators
