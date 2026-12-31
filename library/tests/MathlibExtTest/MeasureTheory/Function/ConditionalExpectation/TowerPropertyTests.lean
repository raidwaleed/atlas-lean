/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.ConditionalExpectation.TowerProperty

/-!
# Tests for versions of a conditional expectation and the tower property

* Versions exist: Mathlib's `P[X | m]` is one.
* The tower property gives both identities for Mathlib's `P[X | m]`.
* Every version is integrable, although the definition does not ask for it.
* A version may differ from Mathlib's on a null set, so the tower property says more than its
  two identities for `P[X | m]`.
-/

namespace MathlibExtTest.TowerProperty

open MeasureTheory

variable {Ω : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
  [IsProbabilityMeasure P] {X Y : Ω → ℝ}

/-- A version exists. -/
example (hm : m ≤ m₀) (hX : Integrable X P) : ∃ Y, IsCondExp m P X Y :=
  ⟨_, isCondExp_condExp hm hX⟩

/-- Both identities for Mathlib's conditional expectation. -/
example (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (hX : Integrable X P) :
    P[P[X | m₁] | m₂] =ᵐ[P] P[X | m₁] ∧ P[P[X | m₂] | m₁] =ᵐ[P] P[X | m₁] := by
  have h₁ := isCondExp_condExp (h₁₂.trans h₂) hX
  have h := h₁.tower_property h₁₂ h₂ hX
  exact ⟨h.1 _ _ h₁ (isCondExp_condExp h₂ integrable_condExp),
    h.2 _ _ (isCondExp_condExp h₂ hX) (isCondExp_condExp (h₁₂.trans h₂) integrable_condExp)⟩

/-- Every version is integrable. -/
example (hm : m ≤ m₀) (hX : Integrable X P) (hY : IsCondExp m P X Y) : Integrable Y P :=
  integrable_condExp.congr (hY.ae_eq_condExp hm hX).symm

/-- For the point mass at `true`, the indicator of `{false}` is a version of `E(0 | ⊤)`, and it is
not Mathlib's version, which is `0` everywhere. -/
example : IsCondExp ⊤ (Measure.dirac true) 0 (fun b => if b then 0 else 1) ∧
    (Measure.dirac true)[(0 : Bool → ℝ) | ⊤] ≠ fun b => if b then 0 else 1 := by
  classical
  refine ⟨⟨measurable_from_top, fun A _ => by simp [setIntegral_dirac]⟩, fun h => ?_⟩
  rw [condExp_zero] at h
  simpa using congrFun h false

end MathlibExtTest.TowerProperty
