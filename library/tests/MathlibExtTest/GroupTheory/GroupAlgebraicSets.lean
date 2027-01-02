/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAlgebraicSets
import MathlibExt.GroupTheory.FreeGroupEquationallyNoetherian
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! # Algebraic sets over free groups and linear groups -/

open MathlibExt.GroupTheory MathlibExt.GroupTheory.GroupEquations
open Monoid (Coprod)

variable {G X : Type*} [Group G]

example [IsFreeGroup G] [Finite X] (S : Set (Coprod G (FreeGroup X))) :
    ∃ L : List (Set (X → G)), (∀ V ∈ L, IsIrreducibleSet V) ∧ solutionSet S = ⋃ V ∈ L, V :=
  exists_irreducible_decomposition equationallyNoetherian_of_isFreeGroup S

example {R κ : Type*} [CommRing R] [IsNoetherianRing R] [Fintype κ] [DecidableEq κ] [Finite X]
    (φ : G →* Matrix.GeneralLinearGroup κ R) (hφ : Function.Injective φ)
    (S : Set (Coprod G (FreeGroup X))) :
    ∃ L : List (Set (X → G)), (∀ V ∈ L, IsIrreducibleSet V) ∧ solutionSet S = ⋃ V ∈ L, V :=
  exists_irreducible_decomposition
    (equationallyNoetherian_of_injective_generalLinearGroup φ hφ) S

-- An inconsistent system fails the criterion already for the empty list of inequations.
example : ¬ IsIrreducibleSet (solutionSet
    ({Coprod.inl (FreeGroup.of true)} : Set (Coprod (FreeGroup Bool) (FreeGroup Unit)))) := by
  rw [isIrreducibleSet_solutionSet_iff]
  intro h
  obtain ⟨x, hx, -⟩ := h [] (by simp)
  simp [solutionSet] at hx

-- With no variables there is just one possible assignment, even in rank zero.
example : IsIrreducibleSet (solutionSet
    (∅ : Set (Coprod (FreeGroup Empty) (FreeGroup Empty)))) := by
  rw [isIrreducibleSet_solutionSet_iff]
  let x : Empty → FreeGroup Empty := fun _ => 1
  refine fun W hw => ⟨x, by simp [solutionSet], fun w h => ?_⟩
  obtain ⟨y, -, hy⟩ := hw w h
  rwa [Subsingleton.elim x y]

-- A single variable in the list tests the values of its possible substitutions.
example [IsFreeGroup G] [Finite X] (f : ℕ → Coprod G (FreeGroup X)) :
    ∃ F : Finset ℕ, ∀ x : X → G,
      (∃ i, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) (f i) ≠ 1) ↔
        ∃ i ∈ F, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) (f i) ≠ 1 := by
  simpa using exists_finset_substitutions equationallyNoetherian_of_isFreeGroup
    (fun i (_ : Unit) => f i) [Coprod.inr (FreeGroup.of ())]
