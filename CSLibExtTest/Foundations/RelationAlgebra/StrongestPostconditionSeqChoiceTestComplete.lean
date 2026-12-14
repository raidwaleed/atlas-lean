/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.RelationAlgebra.StrongestPostconditionSeqChoiceTestComplete

/-!
# Tests for `StrongestPostconditionSeqChoiceTestComplete`

Positive nonzero evaluations of `sp_seq_choice_test` on concrete relations on $\mathbb{N}$, plus
negative boundary tests showing that reversing the sequencing order or replacing choice ($\cup$)
by intersection ($\cap$) causes the stated identities to fail.
-/

namespace CSLibExtTest.Foundations.RelationAlgebra.StrongestPostconditionSeqChoiceTestComplete

open Cslib.StrongestPostcondition
open Cslib.RelationAlgebra
open scoped SetRel

/-- Positive nonzero test: instantiate `sp_seq_choice_test` on concrete relations $c, d$ on
$\mathbb{N}$ and check that all three postconditions are nonempty and match their explicit sets. -/
example :
    let c : SetRel ℕ ℕ := {(0, 1), (1, 2)}
    let d : SetRel ℕ ℕ := {(1, 10), (2, 20)}
    let B : Set ℕ := {1, 3}
    let P : Set ℕ := {0, 1}
    (SetRel.image (c ○ d) P = SetRel.image d (SetRel.image c P) ∧
      SetRel.image (c ○ d) P = {10, 20}) ∧
    (SetRel.image (c ∪ d) P = SetRel.image c P ∪ SetRel.image d P ∧
      SetRel.image (c ∪ d) P = {1, 2, 10}) ∧
    (SetRel.image (testSet B) P = P ∩ B ∧
      SetRel.image (testSet B) P = {1}) := by
  intro c d B P
  obtain ⟨hseq, hchoice, htest⟩ := sp_seq_choice_test c d B P
  refine ⟨⟨hseq, ?_⟩, ⟨hchoice, ?_⟩, ⟨htest, ?_⟩⟩
  · ext x
    simp [c, d, P, SetRel.mem_image, SetRel.mem_comp]
  · ext x
    simp [c, d, P, SetRel.mem_image]
    omega
  · rw [htest]
    ext x
    simp [P, B]
    omega

/-- Negative boundary test 1: the order in the sequencing rule matters; reversing `c` and `d` on
the right-hand side makes `SetRel.image (c ○ d) P = SetRel.image c (SetRel.image d P)` fail. -/
example :
    let c : SetRel ℕ ℕ := {(0, 1)}
    let d : SetRel ℕ ℕ := {(1, 2)}
    let P : Set ℕ := {0}
    SetRel.image (c ○ d) P ≠ SetRel.image c (SetRel.image d P) := by
  intro c d P heq
  have hmem : (2 : ℕ) ∈ SetRel.image (c ○ d) P := by
    refine ⟨0, by simp [P], 1, by simp [c], by simp [d]⟩
  rw [heq] at hmem
  simp [c, d, P, SetRel.mem_image] at hmem

/-- Negative boundary test 2: strongest postcondition does not distribute over relation
intersection (`c ∩ d`) the way it distributes over nondeterministic choice (`c ∪ d`). -/
example :
    let c : SetRel ℕ ℕ := {(0, 2)}
    let d : SetRel ℕ ℕ := {(1, 2)}
    let P : Set ℕ := {0, 1}
    SetRel.image (c ∩ d) P ≠ SetRel.image c P ∩ SetRel.image d P := by
  intro c d P heq
  have hmem : (2 : ℕ) ∈ SetRel.image c P ∩ SetRel.image d P := by
    exact ⟨⟨0, by simp [P], by simp [c]⟩, ⟨1, by simp [P], by simp [d]⟩⟩
  rw [← heq] at hmem
  simp [c, d, P] at hmem

end CSLibExtTest.Foundations.RelationAlgebra.StrongestPostconditionSeqChoiceTestComplete
