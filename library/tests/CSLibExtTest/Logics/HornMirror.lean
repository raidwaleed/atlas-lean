/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.HornMirror

namespace Cslib.Logic.HalpernShohamHorn.Tests

private def point : NonemptyInterval ℕ := ⟨(0, 0), le_rfl⟩
private def here : Valuation ℕ ℕ := fun _ => {point}
private def weakAfter : Semantics := fun r => if r = .after then .weak else .strict

-- The strict target length test rules out the punctual target. The reversed relation
-- must inherit the original mode, not use its own old mode.
example :
    let φ : Formula ℕ := .literal (.diamond .after (.atom 0))
    φ.mirror.SatisfiesAt weakAfter.mirror here.mirror point.dual ∧
      ¬φ.mirror.SatisfiesAt weakAfter here.mirror point.dual := by
  intro φ
  constructor
  · apply (φ.satisfiesAt_iff_mirror weakAfter here point).mp
    exact ⟨point, Relation.holds_weak_punctual_self .after 0, Set.mem_singleton _⟩
  · rintro ⟨j, hj, hv⟩
    change j ∈ NonemptyInterval.dual '' ({point} : Set (NonemptyInterval ℕ)) at hv
    rw [Set.image_singleton, Set.mem_singleton_iff] at hv
    subst j
    exact Relation.not_holds_strict_self .afterBar _ hj

-- An empty-premise clause checks the atom even away from the evaluation interval.
example : ¬(Formula.clause [] (.atom 0)).mirror.SatisfiesAt weakAfter.mirror here.mirror
    point.dual := by
  rw [← Formula.satisfiesAt_iff_mirror]
  intro h
  have h₁ := h ⟨(1, 1), le_rfl⟩ (by simp)
  change (⟨(1, 1), le_rfl⟩ : NonemptyInterval ℕ) = point at h₁
  exact Nat.one_ne_zero (congrArg (fun i : NonemptyInterval ℕ => i.fst) h₁)

-- The only box is nested in a premise, below a diamond.
private def nested : Formula ℕ :=
  .clause [.diamond .begins (.box .overlapsBar (.atom 7))] (.diamond .during .top)

example : nested.mirror.HasBox ∧ ¬nested.mirror.InFragment .diamonds := by
  rw [Formula.mirror_hasBox_iff, Formula.mirror_inFragment_diamonds_iff]
  simp [nested, Formula.HasBox, Literal.HasBox, Formula.InFragment, Literal.InFragment]

-- Check the numeric output against the constructors, including a fixed label and a bar.
example : mirrorCode nested.structuralCode =
    (Formula.clause [.diamond .ends (.box .overlaps (.atom 7))]
      (.diamond .during .top)).structuralCode := by
  rw [(Formula.primrec_mirror (Atom := ℕ)).2]
  rfl

-- Prefix coding distinguishes the two bracketings of three identical leaves.
example (p : ℕ) :
    let φ := Formula.literal (.atom p)
    (Formula.and (.and φ φ) φ).structuralCode ≠ (Formula.and φ (.and φ φ)).structuralCode := by
  intro φ h
  have he := Formula.structuralCode_injective h
  cases he

end Cslib.Logic.HalpernShohamHorn.Tests
