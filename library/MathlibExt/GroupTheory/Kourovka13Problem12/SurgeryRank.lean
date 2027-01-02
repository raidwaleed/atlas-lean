/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Surgery
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Ranks which do not increase under surgery
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G] {ι : Type*} [LinearOrder ι]

open EndAlg

/- An invariant rank admitting nested surgeries that respect the rank bound. -/
structure IsSurgeryRank (r : EndAlg G → ι) : Prop where
  compl : ∀ a, r aᶜ = r a
  smul : ∀ (g : G) (a), r (g • a) = r a
  surgery : ∀ (U : Set (EndAlg G)) (b : EndAlg G), IsNestedFamily U →
    (∀ g : G, Nested b (g • b)) → (∀ a ∈ U, {g : G | ¬ Nested (g • a) b}.Finite) →
    {z | z ∈ U ∧ ¬ Nested z b}.Finite → (∃ z ∈ U, ¬ Nested z b) →
      ∃ a ∈ U, ¬ Nested a b ∧ ∃ b', (b' = b ∨ b' = bᶜ) ∧ IsCut (a ⊓ b') ∧
        (∀ z ∈ U, Nested z (a ⊓ b')) ∧ r (a ⊓ b') ≤ max (r a) (r b) ∧
          (r b < r a → r (a ⊓ b') < r a)

/- The minimal size with respect to an edge system is adapted to surgery. -/
theorem isSurgeryRank_level (S : EdgeSystem.{u, v} G) : IsSurgeryRank S.level where
  compl := EdgeSystem.level_compl
  smul := EdgeSystem.level_smul
  surgery U b hU hb hfin hcr hne := by
    obtain ⟨a, ha, hab, b', hb', hc, hn, hle⟩ := surgery S hU hb hfin hcr hne
    refine ⟨a, ha, hab, b', hb', hc, hn, ?_, fun h => by omega⟩
    rw [le_max_iff]
    omega

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
