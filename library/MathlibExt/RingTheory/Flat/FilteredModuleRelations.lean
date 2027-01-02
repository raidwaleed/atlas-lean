/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Finite relations in filtered colimits of modules

A finite tuple in a filtered colimit has representatives at a common stage. A finite
system of linear relations on the tuple holds precisely when one transition map makes
all the relations hold. Over a commutative ring, filtered colimits preserve flatness.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace FilteredModuleRelations

universe u v

variable {J : Type v} [SmallCategory J] [IsFiltered J]

/-- In a small filtered diagram of left modules over a ring, every finite tuple in the
colimit lifts to one stage. For any such lift, a finite system of linear relations holds
in the colimit if and only if it holds after applying a single transition map to the lift.
The tuple and the system may be empty, and transition maps need not be injective. -/
theorem common_stage_and_relations {A : Type u} [Ring A] (M : J ⥤ ModuleCat.{max u v} A)
    (n : ℕ) (x : Fin n → ↥(colimit M)) :
    (∃ (j : J) (y : Fin n → M.obj j), ∀ i, colimit.ι M j (y i) = x i) ∧
    ∀ (j : J) (y : Fin n → M.obj j), (∀ i, colimit.ι M j (y i) = x i) →
      ∀ (m : ℕ) (a : Fin m → Fin n → A),
        (∀ b, ∑ i, a b i • x i = 0) ↔
          ∃ (k : J) (f : j ⟶ k), ∀ b, ∑ i, a b i • M.map f (y i) = 0 := by
  -- The ring and the index category may live in different universes.
  have : PreservesColimit M (forget (ModuleCat A)) :=
    preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.FilteredColimits.colimitCoconeIsColimit M)
      (Types.TypeMax.colimitCoconeIsColimit (M ⋙ forget _))
  constructor
  · choose j y hy using fun i => Concrete.colimit_exists_rep M (x i)
    let c := IsFiltered.cocone (Discrete.functor j)
    exact ⟨c.pt, fun i => M.map (c.ι.app ⟨i⟩) (y i),
      fun i => (colimit.w_apply M (c.ι.app ⟨i⟩) (y i)).trans (hy i)⟩
  intro j y hy m a
  constructor
  · intro h
    have hzero (b : Fin m) : colimit.ι M j (∑ i, a b i • y i) = 0 := by
      simpa only [map_sum, map_smul, hy] using h b
    choose k p hp using fun b => Concrete.colimit_rep_eq_zero A M j _ (hzero b)
    obtain ⟨l, f, q, hq⟩ := IsFiltered.wideSpan p
    refine ⟨l, f, fun b => ?_⟩
    rw [← hq b, M.map_comp]
    simp only [ModuleCat.comp_apply, ← map_smul, ← map_sum, hp, map_zero]
  · rintro ⟨k, f, hf⟩ b
    simpa only [map_sum, map_smul, colimit.w_apply, hy, map_zero] using
      congrArg (colimit.ι M k) (hf b)

/-- A small filtered colimit of flat modules over a commutative ring is flat. Tensoring
on the right with this colimit preserves every injective linear map, even if the
transition maps are not injective or the colimit is zero. -/
theorem flat_colimit_and_rTensor {A : Type u} [CommRing A] (M : J ⥤ ModuleCat.{max u v} A)
    (hM : ∀ j, Module.Flat A (M.obj j)) :
    Module.Flat A (↥(colimit M)) ∧
    ∀ {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
      (g : N →ₗ[A] P), Function.Injective g → Function.Injective (g.rTensor (↥(colimit M))) := by
  have hflat : Module.Flat A (↥(colimit M)) := by
    apply Module.Flat.iff_forall_isTrivialRelation.mpr
    intro n r x h
    obtain ⟨⟨j, y, hy⟩, hrel⟩ := common_stage_and_relations M n x
    obtain ⟨k, f, hf⟩ := (hrel j y hy 1 (fun _ => r)).mp (fun _ => h)
    have := hM k
    obtain ⟨m, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (hf 0)
    refine ⟨m, a, fun t => colimit.ι M k (z t), fun i => ?_, ha⟩
    simpa only [colimit.w_apply, hy, map_sum, map_smul] using congrArg (colimit.ι M k) (hz i)
  exact ⟨hflat, fun g hg => Module.Flat.rTensor_preserves_injective_linearMap g hg⟩

end FilteredModuleRelations
