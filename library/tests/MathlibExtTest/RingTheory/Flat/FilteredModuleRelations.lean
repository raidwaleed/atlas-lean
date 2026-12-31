/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Functor.OfSequence
import MathlibExt.RingTheory.Flat.FilteredModuleRelations

/-! # Tests for finite relations in filtered module colimits -/

open CategoryTheory CategoryTheory.Limits FilteredModuleRelations

universe u v

variable {A : Type u} [Ring A] {J : Type v} [SmallCategory J] [IsFiltered J]
  (M : J ⥤ ModuleCat.{max u v} A)

-- The empty tuple still gives a stage, without a chosen object of the index category.
example : ∃ (j : J) (y : Fin 0 → M.obj j), ∀ i, colimit.ι M j (y i) = 0 :=
  (common_stage_and_relations M 0 (fun _ => 0)).1

-- With no rows the identity works for any representatives.
example (n : ℕ) (x : Fin n → ↥(colimit M)) (j : J) (y : Fin n → M.obj j)
    (hy : ∀ i, colimit.ι M j (y i) = x i) (a : Fin 0 → Fin n → A) :
    ∀ b, ∑ i, a b i • x i = 0 :=
  ((common_stage_and_relations M n x).2 j y hy 0 a).mpr ⟨j, 𝟙 j, fun b => Fin.elim0 b⟩

-- Use the identity matrix to kill all entries by the same arrow.
example (j : J) (n : ℕ) (y : Fin n → M.obj j) (hy : ∀ i, colimit.ι M j (y i) = 0) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, M.map f (y i) = 0 := by
  have h := (common_stage_and_relations M n (fun _ => 0)).2 j y hy n
    (fun b i => if b = i then 1 else 0)
  simpa using h.mp (by simp)

-- The sequence ℤ → ℤ → … with zero maps has zero colimit and noninjective transitions.
private def zeroSequence : ℕ ⥤ ModuleCat ℤ :=
  Functor.ofSequence (X := fun _ => ModuleCat.of ℤ ℤ) (fun _ => 0)

example {N : Type u} {P : Type v} [AddCommGroup N] [AddCommGroup P]
    (g : N →ₗ[ℤ] P) (hg : Function.Injective g) :
    Function.Injective (g.rTensor (↥(colimit zeroSequence))) :=
  (flat_colimit_and_rTensor zeroSequence (fun _ => inferInstanceAs (Module.Flat ℤ ℤ))).2 g hg
