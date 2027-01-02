/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.SharedSquares
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailSide

/-!
# Applying a shared schedule to a single row

The schedule has already passed its periodic check. For the current extension
we check its square classes, the threshold, and the local and dyadic conditions
for every multiplier the schedule can select. The target itself is not bounded.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail.Shared

open Neighbour

def applies (H : Shared) (B : LocalBlock) (P : Plan) (q : ℕ) (A : Extension)
    (R : Part) (r : List ℤ) (k L a top : ℕ) (s : ℤ) : Bool :=
  let d := Receiver.det A.T
  let D := disc A
  let M := period H.slots
  let t := s * R.factor
  decide (H.slots = R.remaining r ∧ H.omitted = R.omitted) &&
    decide (IsCoprime (D * t ^ 2) (M : ℤ) ∧ IsCoprime (2 * d) (M : ℤ)) &&
    H.matchesClass D && H.trials.all fun u =>
      let w := t * u
      decide (startAt A w ≤ top ∧ k ≤ level (D * w ^ 2 - 2 * d * a) P.directTwo) &&
        localCheck B q A L w

theorem represents {H : Shared} {B : LocalBlock} {P : Plan} {q : ℕ} {A : Extension}
    {R : Part} {r : List ℤ} {k L a top m : ℕ} {s : ℤ}
    (h : H.check = true) (hb : Ready B P q) (ha : A.T = B.keys.stage.T)
    (hr : R.fits m) (ht : ticket P k r = true) (hm : Squarefree m) (hres : m % 4 = a)
    (hbound : top ≤ m) (hc : H.applies B P q A R r k L a top s = true) : A.represents m := by
  simp only [applies, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hs, ho⟩, hu, hd⟩, hclass⟩, hside⟩ := hc
  have hcov := cover h hs ho
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hmpos := h.1.1
  have hom : ∀ p ∈ R.omitted, p ∣ period H.slots := by
    rw [← ho]
    exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h.1.2 p hp)
  rw [disc_eq] at hu hclass
  rw [Receiver.det_eq] at hd
  have hc' := classes hclass hmpos hu
  rw [hs] at hc'
  have hpos := (LocalBlock.basic_sound hb.valid.1 ha).1
  have he : 2 ∣ A.T.det := by rw [ha]; exact hb.even
  have hf : ∀ u ∈ H.trials,
      let w := s * (R.factor : ℤ) * (u : ℤ)
      startAt A w ≤ top ∧ A.locallySoluble m w ∧ A.uniqueMark w ∧
        AtTwo k P.directTwo (A.residual m w) := by
    intro u hum
    have hh := List.all_eq_true.mp hside u hum
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    have hloc := hb.local_sound ha hm hh.2
    exact ⟨hh.1.1, hloc.1, hloc.2, level_of_residue he hres (ticket_pos ht) hh.1.2⟩
  obtain ⟨w, hn, hp, horb, h2, hpass⟩ := normalized_tail hpos hr hbound
    (congrArg period hs) hmpos hom hu hd hc' hcov hf
  exact hb.represents ha hn hp horb (Or.inr (ticket_sound ht h2 hpass))

end NumberTheory.QuadraticForms.Internal.Sieve.Tail.Shared
