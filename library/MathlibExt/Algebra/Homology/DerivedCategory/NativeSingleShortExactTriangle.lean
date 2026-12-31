/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The original single short-exact triangle in the bounded-below derived category

The native distinguished single triangle of a short exact sequence lifts through the
fully faithful bounded-below inclusion. Its first two maps are the original single
images, and its connecting map is the native connecting map transported by the single
and shift comparisons.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The original native single connecting map transported to the bounded-below category. -/
def nativeSingleConnectingPlus :
    (DerivedCategory.Plus.singleFunctor C 0).obj S.X₃ ⟶
      ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage
    ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.app S.X₃ ≫ hS.singleδ ≫
      ((DerivedCategory.Plus.singleFunctorιIso C 0).inv.app S.X₁)⟦(1 : ℤ)⟧' ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁))

/-- The original single triangle, now in the native bounded-below derived category. -/
def nativeSingleTrianglePlus : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor C 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C 0).map S.g) hS.nativeSingleConnectingPlus

/-- The lifted triangle has the actual native single triangle as its image. -/
def nativeSingleTrianglePlusIso :
    DerivedCategory.Plus.ι.mapTriangle.obj hS.nativeSingleTrianglePlus ≅ hS.singleTriangle :=
  Triangle.isoMk _ _ ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₁)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₂)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app S.X₃)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.f)
    ((DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality S.g)
    (by
      let ι := DerivedCategory.Plus.ι (C := C)
      let e := DerivedCategory.Plus.singleFunctorιIso C 0
      let U := (DerivedCategory.Plus.singleFunctor C 0).obj S.X₁
      let σ := ι.commShiftIso (1 : ℤ)
      let sh := shiftFunctor (DerivedCategory C) (1 : ℤ)
      let a := e.hom.app S.X₃
      let d := hS.singleδ
      let b := sh.map (e.inv.app S.X₁)
      let c := sh.map (e.hom.app S.X₁)
      let j := σ.inv.app U
      let k := σ.hom.app U
      let x := a ≫ d ≫ b ≫ j
      let T := hS.nativeSingleTrianglePlus
      have hMap : (ι.mapTriangle.obj T).mor₃ = ι.map T.mor₃ ≫ k := rfl
      have hMk : T.mor₃ = ι.preimage x := rfl
      have hPreimage : ι.map T.mor₃ = x :=
        (congrArg ι.map hMk).trans (ι.map_preimage x)
      have hMor : (ι.mapTriangle.obj T).mor₃ = x ≫ k :=
        hMap.trans (congrArg (fun z => z ≫ k) hPreimage)
      have hFirst : ((e.app S.X₁).hom)⟦(1 : ℤ)⟧' = c := rfl
      have hThird : (e.app S.X₃).hom = a := rfl
      have hDelta : hS.singleTriangle.mor₃ = d := rfl
      have hShift : j ≫ k ≫ c = c :=
        (Category.assoc j k c).symm.trans
          ((congrArg (fun z => z ≫ c) (σ.app U).inv_hom_id).trans (Category.id_comp c))
      have hSingle : b ≫ c = 𝟙 _ :=
        (sh.map_comp (e.inv.app S.X₁) (e.hom.app S.X₁)).symm.trans
          ((congrArg sh.map (e.app S.X₁).inv_hom_id).trans (sh.map_id _))
      calc
        _ = (x ≫ k) ≫ c := congrArg₂ (fun z w => z ≫ w) hMor hFirst
        _ = x ≫ k ≫ c := Category.assoc x k c
        _ = a ≫ (d ≫ b ≫ j) ≫ k ≫ c := Category.assoc a (d ≫ b ≫ j) (k ≫ c)
        _ = a ≫ d ≫ (b ≫ j) ≫ k ≫ c :=
          congrArg (fun z => a ≫ z) (Category.assoc d (b ≫ j) (k ≫ c))
        _ = a ≫ d ≫ b ≫ j ≫ k ≫ c :=
          congrArg (fun z => a ≫ d ≫ z) (Category.assoc b j (k ≫ c))
        _ = a ≫ d ≫ b ≫ c := congrArg (fun z => a ≫ d ≫ b ≫ z) hShift
        _ = a ≫ d ≫ 𝟙 _ := congrArg (fun z => a ≫ d ≫ z) hSingle
        _ = a ≫ d := congrArg (fun z => a ≫ z) (Category.comp_id d)
        _ = _ := congrArg₂ (fun z w => z ≫ w) hThird.symm hDelta.symm)

/-- The original lifted short-exact single triangle is distinguished. -/
theorem nativeSingleTrianglePlus_distinguished :
    hS.nativeSingleTrianglePlus ∈ distTriang (DerivedCategory.Plus C) := by
  apply (DerivedCategory.Plus.ι.map_distinguished_iff _).1
  exact isomorphic_distinguished _ hS.singleTriangle_distinguished _
    hS.nativeSingleTrianglePlusIso

end CategoryTheory.ShortComplex.ShortExact
