/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LimitingHodgeStructures
import MathlibExt.LinearAlgebra.Monodromy.LogPowers

/-! # Tests for powers of the monodromy logarithm -/

open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

/-- The general comparison applies directly to the truncated logarithm of a rational deck
operator, with the identity on representatives of the quotient. -/
example {V : ModuleCat.{0} ℚ} (C : RationalComplexification V) {n : ℕ}
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)) {w : ℤ}
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 1 ≤ b)
    (hnil : (H.rationalDeck.toLinearMap - 1) ^ b = 0) (r : ℕ) :
    let N := truncatedRationalLog C e H b
    let A := H.rationalDeck.toLinearMap - 1
    LinearMap.ker (N ^ r) = LinearMap.ker (A ^ r) ∧
      ∃ u : (V ⧸ LinearMap.range (N ^ r)) ≃ₗ[ℚ] V ⧸ LinearMap.range (A ^ r),
        ∀ v : V, u (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by
  obtain ⟨hk, _, hq⟩ :=
    Module.End.ker_range_pow_monodromy_log H.rationalDeck.toLinearMap b hb hnil r
  exact ⟨hk, hq⟩

/-- The cutoff one gives the empty logarithm, even when the power is zero. -/
example {V : Type*} [AddCommGroup V] [Module ℚ V] (T : Module.End ℚ V) (h : T - 1 = 0) (r : ℕ) :
    LinearMap.range ((0 : Module.End ℚ V) ^ r) = LinearMap.range ((T - 1) ^ r) := by
  simpa using (T.ker_range_pow_monodromy_log 1 le_rfl (by simpa using h) r).2.1
