/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Schur's lemma for Lie algebra representations

`LieCommutant.commuting_endomorphism_scalar` shows that every endomorphism commuting with an
irreducible finite-dimensional complex Lie algebra representation is scalar.
-/

namespace LieCommutant

/-- **Schur's lemma over an algebraically closed field.** Let `V` be a nonzero finite-dimensional
representation of a Lie algebra `L` over an algebraically closed field `K`, with no Lie submodules
other than zero and `V`. Every Lie module endomorphism of `V` acts by a scalar in `K`. -/
public theorem commuting_endomorphism_scalar_of_isAlgClosed {K L V : Type*}
    [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] [LieModule.IsIrreducible K L V]
    (T : V →ₗ⁅K,L⁆ V) : ∃ c : K, T.toLinearMap = c • LinearMap.id := by
  have := LieModule.nontrivial_of_isIrreducible K L V
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.toLinearMap
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hc
  -- The eigenspace is a Lie submodule because the shifted map is still equivariant.
  let E := (T - c • LieModuleHom.id).ker
  have hne : E ≠ ⊥ := fun h ↦ hc ((LieSubmodule.toSubmodule_eq_bot E).mpr h)
  have htop : LinearMap.ker (T.toLinearMap - c • LinearMap.id) = ⊤ :=
    (LieSubmodule.toSubmodule_eq_top E).mpr ((eq_bot_or_eq_top E).resolve_left hne)
  exact ⟨c, sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)⟩

/-- **Schur's lemma for complex Lie algebra representations.** Let `L` be a complex Lie algebra
and `V` a nonzero finite-dimensional complex representation whose only Lie submodules are zero
and `V`. If a complex-linear endomorphism `T` commutes with the action of every element of `L`,
then `T` is a complex scalar multiple of the identity. This is the complex case of
`commuting_endomorphism_scalar_of_isAlgClosed`. -/
public theorem commuting_endomorphism_scalar {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ L V] (T : V →ₗ[ℂ] V)
    (hT : ∀ (x : L) (v : V), T ⁅x, v⁆ = ⁅x, T v⁆) : ∃ c : ℂ, T = c • LinearMap.id :=
  commuting_endomorphism_scalar_of_isAlgClosed (L := L) ⟨T, fun {x v} ↦ hT x v⟩

end LieCommutant
