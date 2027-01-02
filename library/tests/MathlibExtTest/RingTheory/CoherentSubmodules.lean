/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.CoherentSubmodules

/-! # Coherence of submodules, Noetherian rings and valuation domains -/

open CoherentSubmodules

-- Finite presentation is required for the smaller submodule itself, over the original ring.
example {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (h : coherent R M)
    (N : Submodule R M) (hN : N.FG) (L : Submodule R N) (hL : L.FG) :
    Module.FinitePresentation R L :=
  (coherent_fg h N hN).2 L hL

-- The Noetherian result also works in the presence of zero divisors.
example : coherent (ℤ × ℤ) (ℤ × ℤ) := noetherian_coherent _

-- On a valuation domain the zero ideal needs no nonzero generator.
example (V : Type*) [CommRing V] [IsDomain V] [ValuationRing V] :
    coherent V (⊥ : Ideal V) :=
  coherent_fg (valuation_coherent V) ⊥ Submodule.fg_bot

-- Recover the conclusion directly from the nonzero fraction field test.
example (V K : Type*) [CommRing V] [IsDomain V] [Field K] [Algebra V K] [IsFractionRing V K]
    (h : ∀ x : K, x ≠ 0 → x ∈ Set.range (algebraMap V K) ∨ x⁻¹ ∈ Set.range (algebraMap V K)) :
    coherent V V := by
  have : ValuationRing V := by
    apply (ValuationRing.iff_isInteger_or_isInteger V K).mpr
    intro x
    by_cases hx : x = 0
    · subst x
      exact Or.inl IsLocalization.isInteger_zero
    exact h x hx
  exact valuation_coherent V
