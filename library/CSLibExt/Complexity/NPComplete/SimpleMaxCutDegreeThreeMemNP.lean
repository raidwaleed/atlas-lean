/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutDegreeThreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# SIMPLE MAX CUT on graphs of maximum degree 3 belongs to NP

The certificate lists vertices on one side of the cut. The verifier checks that the edge list
is simple, all vertex labels are in range, the threshold is positive and at least that many
edges cross the cut. It checks that each endpoint has at most three distinct neighbors.
The vertex count is given in binary, so it matters that no scan of isolated vertices is needed.

For a well-formed feasible instance, keeping just the endpoint occurrences on one side of a
witnessing cut gives an accepted list whose encoding is no longer than the instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Edges := List (ℕ × ℕ)

private def ends (E : Edges) : List ℕ := E.flatMap fun e => [e.1, e.2]

private theorem mem_ends {E : Edges} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ ends E ∧ e.2 ∈ ends E :=
  ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

private def neighbors (E : Edges) (v : ℕ) : List ℕ :=
  (ends E).filter fun w => decide ((v, w) ∈ E) || decide ((w, v) ∈ E)

private def valid (i : SimpleMaxCutDegreeThreeInstance) : Bool :=
  let E := i.2.1
  (decide (E.dedup = E) && E.all fun e =>
    decide (e.1 < i.1) && (decide (e.2 < i.1) &&
      (!decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)))) &&
    ((ends E).all (fun v => decide ((neighbors E v).dedup.length ≤ 3)) && decide (0 < i.2.2))

private theorem valid_iff (i : SimpleMaxCutDegreeThreeInstance) :
    valid i = true ↔ WellFormed i := by
  classical
  obtain ⟨n, E, K⟩ := i
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.dedup_eq_self, WellFormed]
  refine and_congr_right fun hw => and_congr ?_ Iff.rfl
  have bound (a : ℕ) (ha : a ∈ ends E) : a < n := by
    obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (hw.2 e he).1
    · exact (hw.2 e he).2.1
  -- One label can occur many times in the endpoint list, but contributes only once to degree.
  have deg (v : Fin n) : (edgeGraph n E).degree v = (neighbors E v).dedup.length := by
    rw [← List.card_toFinset, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Finset.card_map Fin.valEmbedding]
    apply congrArg Finset.card
    ext b
    simp only [Finset.mem_map, List.mem_toFinset, neighbors, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨w, hadj, rfl⟩
      have h := ((SimpleGraph.mem_neighborFinset _ _ _).mp hadj).2
      exact ⟨h.elim (fun he => (mem_ends he).2) (fun he => (mem_ends he).1), h⟩
    · rintro ⟨hb, h⟩
      refine ⟨⟨b, bound b hb⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨?_, h⟩, rfl⟩
      have hne : v.val ≠ b := h.elim (fun he => (hw.2 _ he).2.2.1)
        (fun he => Ne.symm (hw.2 _ he).2.2.1)
      exact fun h => hne (congrArg Fin.val h)
  constructor
  · intro h v
    by_cases hv : v ∈ (edgeGraph n E).support
    · obtain ⟨w, hadj⟩ := (SimpleGraph.mem_support _).mp hv
      rw [deg]
      exact h _ (hadj.2.elim (fun he => (mem_ends he).1) (fun he => (mem_ends he).2))
    · rw [(SimpleGraph.degree_eq_zero_iff_notMem_support _ _).mpr hv]
      exact Nat.zero_le _
  · intro h a ha
    exact (deg ⟨a, bound a ha⟩) ▸ h ⟨a, bound a ha⟩

private def crosses (s : List ℕ) (e : ℕ × ℕ) : Bool :=
  (decide (e.1 ∈ s) && !decide (e.2 ∈ s)) || (!decide (e.1 ∈ s) && decide (e.2 ∈ s))

private def check (p : SimpleMaxCutDegreeThreeInstance × List ℕ) : Bool :=
  valid p.1 && (p.2.all (fun v => decide (v < p.1.1)) &&
    decide (p.1.2.2 ≤ (p.1.2.1.filter (crosses p.2)).length))

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check valid neighbors ends crosses
  fun_prop

private theorem check_sound (i : SimpleMaxCutDegreeThreeInstance) (s : List ℕ)
    (h : check (i, s) = true) : WellFormed i ∧ SimpleMaxCutDegreeThreeFeasible i := by
  simp only [check, Bool.and_eq_true, valid_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hw, hs, hk⟩ := h
  refine ⟨hw, s.toFinset, fun v hv => hs v (List.mem_toFinset.mp hv), _, List.filter_sublist,
    hk, fun e he => ?_⟩
  simpa [crosses] using (List.mem_filter.mp he).2

private theorem check_complete (i : SimpleMaxCutDegreeThreeInstance)
    (h : WellFormed i ∧ SimpleMaxCutDegreeThreeFeasible i) :
    ∃ s : List ℕ, check (i, s) = true ∧ (bitEncode s).length ≤ (bitEncode i).length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, S, hS, C, hc, hk, hx⟩ := h
  let s := (ends E).filter fun a => decide (a ∈ S)
  refine ⟨s, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, valid_iff, List.all_eq_true, decide_eq_true_eq]
    refine ⟨hw, fun a ha => hS a (of_decide_eq_true (List.mem_filter.mp ha).2), hk.trans ?_⟩
    have hC : C.filter (crosses s) = C := by
      apply List.filter_eq_self.mpr
      intro e he
      obtain ⟨hu, hv⟩ := mem_ends (hc.subset he)
      simpa [crosses, s, hu, hv] using hx e he
    exact hC ▸ (hc.filter (crosses s)).length_le
  · have hlen (es : Edges) : (bitEncode (ends es)).length ≤ (bitEncode es).length := by
      induction es with
      | nil => exact le_rfl
      | cons e es ih =>
        simp only [ends, List.flatMap_cons, List.cons_append, List.nil_append,
          length_bitEncode_cons, length_bitEncode_prod] at ih ⊢
        omega
    refine (length_bitEncode_sublist (show s.Sublist (ends E) from List.filter_sublist)).trans
      ((hlen E).trans ?_)
    simp only [length_bitEncode_prod]
    omega

/-- **SIMPLE MAX CUT on graphs of maximum degree 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutDegreeThree_mem_NP :
    simpleMaxCutDegreeThreeDec ∈ Cslib.Complexity.NP := by
  have enc : PolyCanonical Edges :=
    polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dec : PolyDecodable Edges :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ SimpleMaxCutDegreeThreeFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod enc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dec polyDecodable_nat))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck check_sound Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := SimpleMaxCutDegreeThreeInstance) x <;>
      simp [simpleMaxCutDegreeThreeDec, hx]
  · simpa only [Polynomial.eval_X] using check_complete

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutDegreeThree
