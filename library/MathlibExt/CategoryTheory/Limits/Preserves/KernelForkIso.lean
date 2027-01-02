/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
This lemma comes from a file on singleton derived units with the notice:
portions adapted from AxiomMath/Stacks,
StacksFrontier/Homology/DerivedIndexing/Basic.lean,
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean,
https://github.com/AxiomMath/Stacks
Revision: ea58435651f8d008abd1b5ec5e534e75a56957bb
License: Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The source file carries no author or copyright line.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Natural isomorphisms on kernels

Two functors that preserve the kernel of a morphism agree on the kernel object as soon as a
natural transformation between them is invertible on the source and the target of the morphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

namespace CategoryTheory.NatTrans

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]

/-- A natural transformation invertible on the two terms of a preserved kernel
fork is invertible on its kernel. -/
theorem isIso_app_of_kernelFork {G₁ G₂ : C ⥤ D}
    [G₁.PreservesZeroMorphisms] [G₂.PreservesZeroMorphisms]
    {X Y₀ Y₁ : C} {f : X ⟶ Y₀} {g : Y₀ ⟶ Y₁} (h : f ≫ g = 0)
    [PreservesLimit (Limits.parallelPair g 0) G₁]
    [PreservesLimit (Limits.parallelPair g 0) G₂]
    (η : G₁ ⟶ G₂) (hf : Limits.IsLimit (Limits.KernelFork.ofι f h))
    [IsIso (η.app Y₀)] [IsIso (η.app Y₁)] : IsIso (η.app X) := by
  have k₁ := Limits.KernelFork.mapIsLimit _ hf G₁
  have k₂ := Limits.KernelFork.mapIsLimit _ hf G₂
  have hnat : CategoryTheory.inv (η.app Y₀) ≫ G₁.map g =
      G₂.map g ≫ CategoryTheory.inv (η.app Y₁) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← η.naturality g, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  have hz : (G₂.map f ≫ CategoryTheory.inv (η.app Y₀)) ≫ G₁.map g = 0 := by
    rw [Category.assoc, hnat, ← Category.assoc, ← G₂.map_comp, h, G₂.map_zero, Limits.zero_comp]
  have hl : k₁.lift (Limits.KernelFork.ofι _ hz) ≫ G₁.map f =
      G₂.map f ≫ CategoryTheory.inv (η.app Y₀) :=
    k₁.fac (Limits.KernelFork.ofι _ hz) Limits.WalkingParallelPair.zero
  refine ⟨k₁.lift (Limits.KernelFork.ofι _ hz), ?_, ?_⟩
  · refine Limits.Fork.IsLimit.hom_ext k₁ ?_
    dsimp
    rw [Category.assoc, hl, ← Category.assoc, ← η.naturality f, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · refine Limits.Fork.IsLimit.hom_ext k₂ ?_
    dsimp
    rw [Category.assoc, ← η.naturality f, ← Category.assoc, hl, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

end CategoryTheory.NatTrans
