/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP

A certificate is a list of natural numbers, read as the start times of the jobs in order. The check
asks that there are as many start times as jobs, that each job starts at or after its release time
and completes by its deadline, and that of every two jobs one completes no later than the other
starts.

* `check_iff`: the check accepts a list exactly when it gives the start times of a feasible
  schedule.
* `polyCheck`: the check is a raw polynomial-time map of the instance and the certificate.
* `length_start_le`: a list of one start time per job with which every job completes by its deadline
  has an encoding of at most `ℓ (2 ℓ + 1)` bits, where `ℓ` is the length of the encoding of the
  instance.
* `releaseDeadlinesScheduling_mem_NP`: SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- Whether the list `s` gives the start times of a feasible schedule of the jobs `(p, r, d)` of
`i`: there is one start time per job, each job starts at or after `r` and completes by `d`, and of
every two jobs one completes no later than the other starts. -/
private def check (i : ReleaseDeadlinesSchedulingInstance) (s : List ℕ) : Bool :=
  decide (s.length = i.length) &&
    (List.range i.length).all (fun j => decide ((i.getD j (0, 0, 0)).2.1 ≤ s.getD j 0) &&
      decide (s.getD j 0 + (i.getD j (0, 0, 0)).1 ≤ (i.getD j (0, 0, 0)).2.2)) &&
    (List.range i.length).all fun a => (List.range i.length).all fun b => !decide (a < b) ||
      (decide (s.getD a 0 + (i.getD a (0, 0, 0)).1 ≤ s.getD b 0) ||
        decide (s.getD b 0 + (i.getD b (0, 0, 0)).1 ≤ s.getD a 0))

-- The check accepts exactly the lists that `ReleaseDeadlinesSchedulingFeasible` asks for.
private theorem check_iff {i : ReleaseDeadlinesSchedulingInstance} {s : List ℕ} :
    check i s = true ↔ s.length = i.length ∧
      (∀ j < i.length, (i.getD j (0, 0, 0)).2.1 ≤ s.getD j 0 ∧
        s.getD j 0 + (i.getD j (0, 0, 0)).1 ≤ (i.getD j (0, 0, 0)).2.2) ∧
      ∀ a < i.length, ∀ b < i.length, a < b →
        s.getD a 0 + (i.getD a (0, 0, 0)).1 ≤ s.getD b 0 ∨
          s.getD b 0 + (i.getD b (0, 0, 0)).1 ≤ s.getD a 0 := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, and_assoc, ← imp_iff_not_or]

attribute [local fun_prop] PolyRaw.le in
-- The check of a certificate against an instance is raw polynomial-time.
private theorem polyCheck : PolyRaw fun z : ReleaseDeadlinesSchedulingInstance × List ℕ =>
    check z.1 z.2 := by
  unfold check
  fun_prop

/-- If a list `s` has one start time per job of an instance `i`, and with these start times every
job completes by its deadline, then `s` has an encoding of at most `ℓ (2 ℓ + 1)` bits, where `ℓ` is
the length of the encoding of `i`. -/
private theorem length_start_le {i : ReleaseDeadlinesSchedulingInstance} {s : List ℕ}
    (hl : s.length = i.length)
    (hb : ∀ j < i.length, s.getD j 0 + (i.getD j (0, 0, 0)).1 ≤ (i.getD j (0, 0, 0)).2.2) :
    (bitEncode s).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  refine (PolyRaw.length_encode_list_le s _ fun t ht => ?_).trans
    (Nat.mul_le_mul_right _ (hl ▸ PolyRaw.length_le_encode_list i))
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
  have h := hb j (hl ▸ hj)
  rw [List.getD_eq_getElem s _ hj, List.getD_eq_getElem i _ (hl ▸ hj)] at h
  exact (PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans h)).trans
    ((PolyRaw.length_encode_snd_le _).trans ((PolyRaw.length_encode_snd_le _).trans
      (PolyRaw.length_encode_mem_le (List.getElem_mem _))))

/-- **SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem releaseDeadlinesScheduling_mem_NP :
    releaseDeadlinesSchedulingDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (polyCanonical_list cn) (polyDecodable_list dn) (P := ReleaseDeadlinesSchedulingFeasible)
    (fun x => ?_) polyCheck (fun _ s h => ⟨s, check_iff.mp h⟩)
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold releaseDeadlinesSchedulingDec
    cases bitDecode (α := ReleaseDeadlinesSchedulingInstance) x <;> simp
  · rintro i ⟨s, h⟩
    exact ⟨s, check_iff.mpr h, by simpa using length_start_le h.1 fun j hj => (h.2.1 j hj).2⟩

end MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling
