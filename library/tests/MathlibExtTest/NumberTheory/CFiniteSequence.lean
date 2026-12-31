/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CFiniteSequence
meta import MathlibExt.NumberTheory.CFiniteSequence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt

example : IsIntegerCFiniteSequence (fun _ => 0) :=
  ⟨0, 0, Fin.elim0, fun n _ => by simp⟩

example : IsIntegerCFiniteSequence (fun n => if n = 0 then (1 : ℤ) else 0) :=
  ⟨0, 1, Fin.elim0, fun n hn => by
    have hn0 : n ≠ 0 := by
      intro h
      subst h
      simp at hn
    simp [add_zero, hn0]⟩

example : IsIntegerCFiniteSequence (fun _ => (7 : ℤ)) :=
  ⟨1, 0, fun _ => 1, fun n _ => by simp⟩

example : IsIntegerCFiniteSequence (fun _ => (7 : ℤ)) :=
  ⟨2, 0, fun i => (i : ℤ), fun n _ => by
    rw [Fin.sum_univ_two]
    norm_num⟩

example : IsIntegerCFiniteSequence (fun n => (n : ℤ)) :=
  ⟨2, 0, fun i => if i = 0 then -1 else 2, fun n _ => by
    simp [Fin.sum_univ_two]
    ring⟩

example : (LinearRecurrence.mk 1 (fun _ => (2 : ℤ))).IsSolution (fun n => (2 : ℤ) ^ n) := by
  intro n
  simp [pow_succ]
  ring

example : IsIntegerCFiniteSequence (fun n => (2 : ℤ) ^ n) :=
  isIntegerCFiniteSequence_of_isSolution (LinearRecurrence.mk 1 (fun _ => (2 : ℤ))) _ (by
    intro n
    simp [pow_succ]
    ring)

example : (LinearRecurrence.mk 1 (fun _ => (1 : ℤ))).IsSolution (fun _ => (7 : ℤ)) :=
  by
    simpa using
      (isSolution_tail_of_cFiniteWitness (fun _ => (7 : ℤ)) 1 0 (fun _ => 1)
        (fun n _ => by simp))

example :
    (LinearRecurrence.mk 1 (fun _ => (2 : ℤ))).IsSolution
      (fun n => if n + 1 = 0 then 1 else (2 : ℤ) ^ (n + 1)) := by
  let s : ℕ → ℤ := fun n => if n = 0 then 1 else 2 ^ n
  have hs : ∀ n, 1 ≤ n → s (n + 1) = ∑ i : Fin 1, (2 : ℤ) * s (n + (i : ℕ)) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp [s, hn0, pow_succ, mul_comm]
  simpa [s] using isSolution_tail_of_cFiniteWitness s 1 1 (fun _ => 2) hs

example (P : IntegerLinearRecurrencePresentation) :
    ∃! u : ℕ → ℤ, (∀ i : Fin P.order, u i = P.init i) ∧
      ∀ n, u (n + P.order) = ∑ i, P.coeffs i * u (n + (P.order - (i.val + 1))) := by
  simp_rw [← Fin.val_rev, ← P.eq_sequence_iff]
  exact ⟨P.sequence, rfl, fun _ h => h⟩

-- All four entries are independent, so reversing either tuple changes the assertion.
example (a b x y : ℤ) (n : ℕ) :
    let P : IntegerLinearRecurrencePresentation := ⟨2, by decide, ![a, b], ![x, y]⟩
    P.sequence 0 = x ∧ P.sequence 1 = y ∧
      P.sequence (n + 2) = a * P.sequence (n + 1) + b * P.sequence n := by
  intro P
  obtain ⟨hi, hr⟩ := P.eq_sequence_iff.mp rfl
  refine ⟨hi (0 : Fin 2), hi (1 : Fin 2), ?_⟩
  simpa [P, Fin.sum_univ_two, Fin.val_rev] using hr n

#guard
  let P : IntegerLinearRecurrencePresentation := ⟨3, by decide, ![2, -1, 3], ![3, -2, 1]⟩
  (List.range 6).map P.sequence == [3, -2, 1, 13, 19, 28]

-- A zero coefficient is allowed even at order one.
example (b : ℤ) :
    let P : IntegerLinearRecurrencePresentation := ⟨1, by decide, ![0], ![b]⟩
    (fun n => if n = 0 then b else 0) = P.sequence := by
  intro P
  rw [P.eq_sequence_iff]
  simp [P]

example (s : ℕ → ℤ) (h : ∀ n ≥ 3, s n = 0) :
    ∃ P : IntegerLinearRecurrencePresentation, s = P.sequence := by
  apply (isIntegerCFiniteSequence_iff_exists_presentation s).mp
  exact ⟨0, 3, Fin.elim0, fun n hn => by simpa using h n hn⟩

example (P : IntegerLinearRecurrencePresentation) : IsIntegerCFiniteSequence P.sequence :=
  (isIntegerCFiniteSequence_iff_exists_presentation _).mpr ⟨P, rfl⟩

end MetaMathlibExt
