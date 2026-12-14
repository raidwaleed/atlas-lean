/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Rel
public import CSLibExt.Foundations.RelationAlgebra.Tests

/-!
# Strongest postcondition forward rules for sequencing, choice, and tests

This module proves the forward strongest-postcondition (`SetRel.image`) equations for relational
sequential composition $c \circ d$, nondeterministic choice $c \cup d$, and diagonal guards
$\mathrm{testSet}(B)$:
- $\mathrm{sp}(c \circ d, P) = \mathrm{sp}(d, \mathrm{sp}(c, P))$,
- $\mathrm{sp}(c \cup d, P) = \mathrm{sp}(c, P) \cup \mathrm{sp}(d, P)$,
- $\mathrm{sp}(\mathrm{testSet}(B), P) = P \cap B$.
-/

@[expose] public section

namespace Cslib.StrongestPostcondition

open scoped SetRel

/-- **Forward rules for sequencing, choice and tests.** The strongest postcondition
(`SetRel.image`) of `P` under a sequencing `c;d` is the image under `d` of the image of `P`
under `c`; under a nondeterministic choice `c∪d` it is the union of the two images; and under a
test `?B` it is `P ∩ B`.

Source: F. Pfenning, *Weakest Preconditions and Strongest Postconditions*, CMU 15-414,
lecture 11 (2022), §5, "Sequential composition", "Nondeterministic choice" and "Guard",
pp. L11.6–L11.7, <https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf>. -/
theorem sp_seq_choice_test {Store : Type*} (c d : SetRel Store Store)
    (B P : Set Store) :
    (SetRel.image (c ○ d) P = SetRel.image d (SetRel.image c P)) ∧
      (SetRel.image (c ∪ d) P = SetRel.image c P ∪ SetRel.image d P) ∧
      (SetRel.image (Cslib.RelationAlgebra.testSet B) P = P ∩ B) := by
  refine ⟨?_, ?_, ?_⟩
  · ext t
    simp only [SetRel.mem_image, SetRel.mem_comp]
    constructor
    · rintro ⟨s, hs, u, hcu, hdu⟩
      exact ⟨u, ⟨s, hs, hcu⟩, hdu⟩
    · rintro ⟨u, ⟨s, hs, hcu⟩, hdu⟩
      exact ⟨s, hs, u, hcu, hdu⟩
  · ext t
    simp only [SetRel.mem_image, Set.mem_union]
    constructor
    · rintro ⟨s, hs, hc | hd⟩
      · exact Or.inl ⟨s, hs, hc⟩
      · exact Or.inr ⟨s, hs, hd⟩
    · rintro (⟨s, hs, hc⟩ | ⟨s, hs, hd⟩)
      · exact ⟨s, hs, Or.inl hc⟩
      · exact ⟨s, hs, Or.inr hd⟩
  · ext t
    simp only [SetRel.mem_image, Cslib.RelationAlgebra.mem_testSet, Set.mem_inter_iff]
    constructor
    · rintro ⟨s, hs, rfl, hB⟩
      exact ⟨hs, hB⟩
    · rintro ⟨hP, hB⟩
      exact ⟨t, hP, rfl, hB⟩

end Cslib.StrongestPostcondition
