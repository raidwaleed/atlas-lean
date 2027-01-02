/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ProgressionSpan
import Mathlib.FieldTheory.RatFunc.AsPolynomial

open Module
open scoped Pointwise

variable {F : Type*} [Field F]

-- Multiplication by X moves the constant line, but preserves its dimension.
example :
    let X : RatFunc F := RatFunc.X
    let U := Submodule.span F {(1 : RatFunc F)}
    finrank F (X • U : Submodule F (RatFunc F)) = 1 ∧
      1 < finrank F (U ⊔ X • U : Submodule F (RatFunc F)) := by
  intro X U
  obtain ⟨hdim, hgrowth, _⟩ := ProgressionSpan.strict_growth RatFunc.transcendental_X U
  have hU : U ≠ ⊥ := by simp [U]
  have hdimU : finrank F U = 1 := finrank_span_singleton (K := F) one_ne_zero
  exact ⟨hdim.trans hdimU, hdimU ▸ (hgrowth hU).2⟩

example {L : Type*} [Field L] [Algebra F L] {a : L} (ha : Transcendental F a) :
    (⊥ : Submodule F L) ⊔ a • (⊥ : Submodule F L) = ⊥ :=
  ((ProgressionSpan.strict_growth ha ⊥).2.2 rfl).2

-- The algebraic multiplier 1 fixes even a nonzero finite-dimensional subspace.
example :
    let U := Submodule.span F {(1 : RatFunc F)}
    IsAlgebraic F (1 : RatFunc F) ∧ U ≠ ⊥ ∧ U ⊔ (1 : RatFunc F) • U = U := by
  exact ⟨isAlgebraic_one, by simp, by simp⟩
