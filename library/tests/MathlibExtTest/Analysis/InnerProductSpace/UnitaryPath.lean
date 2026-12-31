/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.UnitaryPath

/-! # Tests for finite-dimensional unitary paths -/

open MathlibExt

-- The spectral index type may be empty.
example (U : unitary (EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0))) :
    Nonempty (Path 1 U) :=
  finite_dimensional_unitary_path U

-- The negative identity lies at distance two from the identity.
example : ∃ γ : C(unitInterval, ℂ →L[ℂ] ℂ), γ 0 = 1 ∧ γ 1 = -1 ∧
    ∀ t, star (γ t) * γ t = 1 ∧ γ t * star (γ t) = 1 := by
  obtain ⟨p⟩ := finite_dimensional_unitary_path (-1 : unitary (ℂ →L[ℂ] ℂ))
  exact ⟨⟨fun t ↦ (p t).val, continuous_subtype_val.comp p.continuous⟩,
    congrArg Subtype.val p.source, congrArg Subtype.val p.target, fun t ↦ (p t).property⟩
