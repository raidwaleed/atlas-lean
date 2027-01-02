/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.FiniteLieRingVarietyFinitelyBasedKourovka2Problem41
import MathlibExt.Algebra.NonFinitelyBasedLieRingVarietyKourovka2Problem39
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic

/-! # Tests for the finite basis of the identities of a finite Lie ring -/

namespace MathlibExtTest.Algebra.FiniteLieRingVarietyFinitelyBasedKourovka2Problem41

open MathlibExt.Algebra.VarietyIdentitiesShared
open MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted
open MathlibExt.Algebra.NonFinitelyBasedVarietiesKourovka2Problem39Wanted

-- The theorem written out: a Lie ring satisfies all identities of `L` if it satisfies those in a
-- finite set `B`, which depends only on `L`.
example (L : Type) [LieRing L] [Finite L] : ∃ B : Finset (FreeLieAlgebra ℤ ℕ),
    (∀ f ∈ B, ∀ a : ℕ → L, FreeLieAlgebra.lift ℤ a f = 0) ∧
      ∀ (M : Type) [LieRing M], (∀ f ∈ B, ∀ a : ℕ → M, FreeLieAlgebra.lift ℤ a f = 0) →
        ∀ f, (∀ a : ℕ → L, FreeLieAlgebra.lift ℤ a f = 0) →
          ∀ a : ℕ → M, FreeLieAlgebra.lift ℤ a f = 0 :=
  finiteLieRingVarietyFinitelyBased_holds L

-- A concrete case: the commutator Lie ring of the `2 × 2` matrices over `ZMod 6`.
attribute [local instance 100] LieRing.ofAssociativeRing in
example : LieIdentitiesFinitelyBased (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  finiteLieRingVarietyFinitelyBased_holds _

-- The Lie ring must be finite: some infinite Lie ring has no finite basis of identities.
example : ∃ (L : Type) (_ : LieRing L), Infinite L ∧ ¬ LieIdentitiesFinitelyBased L := by
  obtain ⟨L, _, h⟩ := nonFinitelyBasedLieRingVarietyExists_holds
  refine ⟨L, inferInstance, not_finite_iff_infinite.mp fun _ => h ?_, h⟩
  exact finiteLieRingVarietyFinitelyBased_holds L

end MathlibExtTest.Algebra.FiniteLieRingVarietyFinitelyBasedKourovka2Problem41
