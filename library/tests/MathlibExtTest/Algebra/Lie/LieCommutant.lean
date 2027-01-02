/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.LieCommutant
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Tests for Schur's lemma for Lie algebra representations -/

open LieCommutant

-- Nontriviality and the submodule dichotomy suffice, with no dimension hypothesis on L.
example {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [FiniteDimensional ℂ V] [Nontrivial V]
    (h : ∀ W : LieSubmodule ℂ L V, W = ⊥ ∨ W = ⊤) (T : V →ₗ[ℂ] V)
    (hT : ∀ (x : L) (v : V), T ⁅x, v⁆ = ⁅x, T v⁆) : ∃ c : ℂ, T = c • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ L V := ⟨h⟩
  exact commuting_endomorphism_scalar T hT

-- The one-dimensional adjoint representation of the abelian Lie algebra ℂ has zero action.
attribute [local instance] LieRing.ofAssociativeRing in
example (T : ℂ →ₗ[ℂ] ℂ) : ∃ c : ℂ, T = c • LinearMap.id := by
  have : LieModule.IsIrreducible ℂ ℂ ℂ := by
    refine LieModule.IsIrreducible.mk fun W hW ↦ (LieSubmodule.toSubmodule_eq_top W).mp ?_
    exact (eq_bot_or_eq_top W.toSubmodule).resolve_left fun h ↦
      hW ((LieSubmodule.toSubmodule_eq_bot W).mp h)
  apply commuting_endomorphism_scalar (L := ℂ) T
  intro x v
  simp [Ring.lie_def, mul_comm]
