/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UetUctSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# UET-UCT scheduling belongs to NP

A row `(j, s, t, p)` gives the task, start, a time strictly after the start, and the processor.
The extra time witnesses the communication delay: on an arc crossing processors we require
`s < t < s'`. Taking `t = s + 1` suffices, so only binary comparisons are needed. Strictly
increasing starts along arcs already certify acyclicity.

The verifier checks that the task numbers are exactly `0, …, n - 1` in order, where `n` is the
length of the list of durations. It checks all pairs of rows without enumerating processors or
time slots. For a well-formed instance with a feasible schedule, `complete` constructs a list
that passes these checks and uses at most `N * (8 * N + 1)` bits for a canonical instance
encoding of length `N`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UetUctScheduling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def fits (m d : ℕ) (r : Row) : Bool :=
  decide (r.2.2.2 < m) && decide (r.2.1 < r.2.2.1) && !decide (d < r.2.2.1)

private def compatible (arc : Bool) (r q : Row) : Bool :=
  (decide (r.1 = q.1) || !decide (r.2.2.2 = q.2.2.2) || !decide (r.2.1 = q.2.1)) &&
    (!arc || (decide (r.2.1 < q.2.1) &&
      (decide (r.2.2.2 = q.2.2.2) || decide (r.2.2.1 < q.2.1))))

private def check (i : UetUctSchedulingInstance) (L : List Row) : Bool :=
  decide (0 < i.1) && i.2.1.all (fun p => decide (p = 1)) &&
    i.2.2.1.all (fun a => decide (a.1 < i.2.1.length) && decide (a.2 < i.2.1.length)) &&
    decide (L.map Prod.fst = List.range i.2.1.length) && L.all (fits i.1 i.2.2.2) &&
    L.all fun r => L.all fun q => compatible (decide ((r.1, q.1) ∈ i.2.2.1)) r q

private theorem sound {i : UetUctSchedulingInstance} {L : List Row} (h : check i L = true) :
    WellFormed i ∧ UetUctSchedulingFeasible i := by
  simp only [check, fits, compatible, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hu⟩, ha⟩, ids⟩, hr⟩, hp⟩ := h
  have cover (j : Fin i.2.1.length) : ∃ r ∈ L, r.1 = j.val :=
    List.mem_map.mp (ids.symm ▸ List.mem_range.mpr j.isLt)
  choose R hR hid using cover
  let S := fun j => (R j).2.1
  let P := fun j => (⟨(R j).2.2.2, (hr _ (hR j)).1.1⟩ : Fin i.1)
  have pair (j k : Fin i.2.1.length) := hp _ (hR j) _ (hR k)
  simp only [hid] at pair
  have strict (j k : Fin i.2.1.length) (a : Arc i j k) : S j < S k :=
    ((pair j k).2.resolve_left (not_not.mpr a)).1
  refine ⟨⟨hm, hu, ha, ?_⟩, S, P, ?_, fun j k a _ => strict j k a, ?_, ?_⟩
  · intro j cycle
    have bad : Relation.TransGen (· < ·) (S j) (S j) :=
      Relation.TransGen.lift (p := (· < ·)) S strict j j cycle
    rw [Relation.transGen_eq_self] at bad
    exact lt_irrefl _ bad
  · intro j k hjk hP
    exact ((pair j k).1.resolve_left fun h' =>
      h'.elim (fun he => hjk (Fin.ext he)) (fun hn => hn (congrArg Fin.val hP)))
  · intro j k a hP
    have gap := (((pair j k).2.resolve_left (not_not.mpr a)).2.resolve_left
      fun he => hP (Fin.ext he))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (hr _ (hR j)).1.2 gap)
  · intro j
    exact (hr _ (hR j)).1.2.trans_le (le_of_not_gt (hr _ (hR j)).2)

private theorem complete {i : UetUctSchedulingInstance} (hw : WellFormed i)
    (hf : UetUctSchedulingFeasible i) : ∃ L, check i L = true ∧
      (bitEncode L).length ≤ (bitEncode i).length * (8 * (bitEncode i).length + 1) := by
  obtain ⟨S, P, disjoint, same, diff, deadline⟩ := hf
  let R : Fin i.2.1.length → Row := fun j => (j.val, S j, S j + 1, (P j).val)
  have ids : (List.ofFn R).map Prod.fst = List.range i.2.1.length := by
    apply List.ext_getElem <;> simp [R]
  refine ⟨List.ofFn R, ?_, ?_⟩
  · simp only [check, ids, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.forall_mem_ofFn_iff]
    refine ⟨⟨⟨⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩, trivial⟩, ?_⟩, ?_⟩
    · intro j
      simpa [fits, R] using (show S j < i.2.2.2 from deadline j)
    · intro j k
      simp only [R, compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, Fin.val_inj]
      constructor
      · by_cases h : j = k
        · exact Or.inl (Or.inl h)
        by_cases he : P j = P k
        · exact Or.inr (disjoint j k h he)
        · exact Or.inl (Or.inr he)
      · by_cases a : Arc i j k
        · right
          by_cases he : P j = P k
          · exact ⟨same j k a he, Or.inl he⟩
          · exact ⟨lt_trans (Nat.lt_succ_self _) (diff j k a he), Or.inr (diff j k a he)⟩
        · exact Or.inl a
  · have hn := length_le_length_bitEncode i.2.1
    refine (length_bitEncode_list_le (m := 4 * (bitEncode i).length) ?_).trans ?_
    · rw [List.forall_mem_ofFn_iff]
      intro j
      have hj := (size_le_self j.val).trans j.isLt.le
      have hs := Nat.size_le_size (Nat.le_of_succ_le (deadline j))
      have ht := Nat.size_le_size (deadline j)
      have hp := Nat.size_le_size (P j).isLt.le
      simp only [R, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_ofFn]
      apply Nat.mul_le_mul
      · simp only [length_bitEncode_prod]
        omega
      · omega

/-- **UET-UCT SCHEDULING (UNIT COMMUNICATION DELAYS) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem uetUctScheduling_mem_NP :
    uetUctSchedulingDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UetUctSchedulingFeasible i)
    (V := fun z : UetUctSchedulingInstance × List Row => check z.1 z.2)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list c)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod c c)) c)))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list d)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d)) d)))
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c c))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d d))))
    ?_ ?_ (fun _ _ h => sound h) (Polynomial.X * (Polynomial.C 8 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := UetUctSchedulingInstance) x <;> simp [uetUctSchedulingDec, hx]
  · unfold check fits compatible
    fun_prop
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.UetUctScheduling
