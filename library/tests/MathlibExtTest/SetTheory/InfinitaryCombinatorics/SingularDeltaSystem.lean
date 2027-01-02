/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.InfinitaryCombinatorics.SingularDeltaSystem
import MathlibExt.SetTheory.InfinitaryCombinatorics.FiniteDeltaSystemExistsDeltaSystemOfIsRegular

/-!
# Tests for families of pairs without a large Δ-system

* The theorem applies to the singular cardinal `ℵ_ ω`.
* At `ℵ₁`, which is regular, every family of `ℵ₁` two-element subsets of `ℵ₁` contains a Δ-system of
  size `ℵ₁`, by the Δ-system lemma. So the hypothesis that the cardinal is singular cannot be
  dropped.
-/

open Cardinal Ordinal

namespace MathlibExt.SetTheory.DeltaSystemWanted

example : ∃ A : Set (Set (ℵ_ ω : Cardinal.{0}).ord.ToType), #A = ℵ_ ω ∧ (∀ s ∈ A, #s = 2) ∧
    ∀ B ⊆ A, #B = ℵ_ ω → ∀ r, ¬ MetaMathlibExt.IsDeltaSystem B r :=
  exists_family_of_pairs_without_deltaSystem (by simp) isSingular_aleph_omega0

example : ¬ ∃ A : Set (Set (ℵ₁ : Cardinal.{0}).ord.ToType), #A = ℵ₁ ∧ (∀ s ∈ A, #s = 2) ∧
    ∀ B ⊆ A, #B = ℵ₁ → ∀ r, ¬ MetaMathlibExt.IsDeltaSystem B r := by
  rintro ⟨A, hA, h₂, h⟩
  obtain ⟨B, hB, hB', r, hr⟩ := exists_deltaSystem_of_isRegular aleph0_lt_aleph_one
    isRegular_aleph_one A (fun s hs => by
      rw [← Set.finite_coe_iff, ← lt_aleph0_iff_finite, h₂ s hs]
      exact ofNat_lt_aleph0) hA.ge
  exact h B hB hB' r hr

end MathlibExt.SetTheory.DeltaSystemWanted
