/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Sequencing with two release times and two deadlines belongs to NP

The verifier checks positive processing times and deadlines and at most two distinct values
for each of the release times and deadlines. It takes one natural start time per job in input
order, checks each release time and deadline, and compares jobs by index for non-overlap.

For a well-formed instance with a feasible schedule, the list of starts from that schedule
passes these checks. Each start is at most the corresponding deadline, so the canonical
encoding of this list is no longer than the canonical encoding of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open ReleaseDeadlinesScheduling BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def verify (z : ReleaseDeadlinesSchedulingInstance × List ℕ) : Bool :=
  let i := z.1
  let s := z.2
  let jobs := List.range i.length
  let finish := fun j => s.getD j 0 + (i.getD j (0, 0, 0)).1
  i.all (fun t => decide (0 < t.1) && decide (0 < t.2.2)) &&
    decide ((i.map fun t => t.2.1).dedup.length ≤ 2) &&
    decide ((i.map fun t => t.2.2).dedup.length ≤ 2) &&
    decide (s.length = i.length) &&
    jobs.all (fun j => decide ((i.getD j (0, 0, 0)).2.1 ≤ s.getD j 0) &&
      decide (finish j ≤ (i.getD j (0, 0, 0)).2.2)) &&
    jobs.all (fun a => jobs.all fun b => !decide (a < b) ||
      decide (finish a ≤ s.getD b 0) || decide (finish b ≤ s.getD a 0))

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  dsimp only
  fun_prop

private theorem verify_iff (i : ReleaseDeadlinesSchedulingInstance) (s : List ℕ) :
    verify (i, s) = true ↔ WellFormed i ∧ s.length = i.length ∧
      (∀ j < i.length, (i.getD j (0, 0, 0)).2.1 ≤ s.getD j 0 ∧
        s.getD j 0 + (i.getD j (0, 0, 0)).1 ≤ (i.getD j (0, 0, 0)).2.2) ∧
      ∀ a < i.length, ∀ b < i.length, a < b →
        s.getD a 0 + (i.getD a (0, 0, 0)).1 ≤ s.getD b 0 ∨
        s.getD b 0 + (i.getD b (0, 0, 0)).1 ≤ s.getD a 0 := by
  simp only [verify, WellFormed, List.card_toFinset, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, imp_iff_not_or, and_assoc, or_assoc]

private theorem length_starts_le {i : ReleaseDeadlinesSchedulingInstance} {s : List ℕ}
    (hl : s.length = i.length) (hd : ∀ j < i.length, s.getD j 0 ≤ (i.getD j (0, 0, 0)).2.2) :
    (bitEncode s).length ≤ (bitEncode i).length := by
  induction i generalizing s with
  | nil => simp_all [PolyRaw.encode_nil]
  | cons t i ih =>
    cases s with
    | nil => simp at hl
    | cons u s =>
      have hu : u ≤ t.2.2 := hd 0 (by simp)
      have hsize := Nat.size_le_size hu
      have htail := ih (s := s) (by simpa using hl) fun j hj => by
        simpa only [List.getD_cons_succ] using hd (j + 1) (Nat.succ_lt_succ hj)
      simp only [PolyRaw.encode_cons, PolyRaw.encode_prod, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      omega

/-- **SEQUENCING WITH RELEASE TIMES AND DEADLINES belongs to NP with two release times and two
deadlines.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
public theorem sequencingWithReleaseTimesAndDeadlinesTwoValues_mem_NP :
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ReleaseDeadlinesSchedulingFeasible i)
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyVerify ?_ Polynomial.X ?_
  · intro x
    cases h : bitDecode (α := ReleaseDeadlinesSchedulingInstance) x <;>
      simp [sequencingWithReleaseTimesAndDeadlinesTwoValuesDec, h]
  · intro i s h
    obtain ⟨hw, hs⟩ := (verify_iff i s).mp h
    exact ⟨hw, s, hs⟩
  · rintro i ⟨hw, s, hl, ht, hp⟩
    refine ⟨s, (verify_iff i s).mpr ⟨hw, hl, ht, hp⟩, ?_⟩
    rw [Polynomial.eval_X]
    exact length_starts_le hl fun j hj => (Nat.le_add_right _ _).trans (ht j hj).2

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
