/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Subspace growth under a transcendental multiplier
-/

open Module
open scoped Pointwise

namespace ProgressionSpan

/-- In a field extension `L/F`, multiplication by a transcendental element `a` preserves
the dimension of every finite-dimensional `F`-subspace `U`. If `U` is nonzero, `a • U`
is not contained in `U`, so their sum has strictly larger dimension than `U`. If `U` is
zero, both the image and the sum are zero. -/
public theorem strict_growth {F L : Type*} [Field F] [Field L] [Algebra F L]
    {a : L} (ha : Transcendental F a) (U : Submodule F L) [FiniteDimensional F U] :
    finrank F (a • U : Submodule F L) = finrank F U ∧
      (U ≠ ⊥ → ¬ a • U ≤ U ∧ finrank F U < finrank F (U ⊔ a • U : Submodule F L)) ∧
      (U = ⊥ → a • U = ⊥ ∧ U ⊔ a • U = U) := by
  refine ⟨(Units.mulLeftLinearEquiv F L (Units.mk0 a ha.ne_zero)).finrank_map_eq U, ?_, ?_⟩
  · intro hU
    have hnot : ¬ a • U ≤ U := by
      intro h
      have hi : IsIntegral F a := isIntegral_of_smul_mem_submodule U hU .of_finite a
        fun x hx => h (Submodule.smul_mem_pointwise_smul x a U hx)
      exact ha hi.isAlgebraic
    have : FiniteDimensional F (a • U : Submodule F L) :=
      Module.Finite.map U (LinearMap.mulLeft F a)
    exact ⟨hnot, Submodule.finrank_lt_finrank_of_lt (left_lt_sup.mpr hnot)⟩
  · rintro rfl
    simp

end ProgressionSpan
