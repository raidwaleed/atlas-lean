/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeSingleCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleShortExactTriangle
import Mathlib.Tactic

/-!
# Original coefficients in the native right-derived connecting map

The original native single triangle gives a connecting map between ordinary right-derived
objects through the original injective single computations. An arbitrary coefficient
transformation induces a morphism of the two native derived triangles. Its homology
connecting square therefore gives the original ordinary coefficient square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasInjectiveResolutions C] [HasDerivedCategory C] [HasDerivedCategory D]
variable [EnoughInjectives C]

/-- The actual native single-triangle connecting map in ordinary right derivation. -/
def nativeRightDerivedConnecting (F : C ⥤ D) [F.Additive]
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  let T := (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle.obj
    hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor D 0
  let e₃ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₃) n
  let e₁ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  e₃.inv ≫ H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega) ≫ e₁.hom

/-- An arbitrary coefficient transformation preserves the actual ordinary connecting map. -/
theorem nativeRightDerivedConnecting_coefficient
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    (NatTrans.rightDerived α n).app S.X₃ ≫ nativeRightDerivedConnecting G n S hS =
      nativeRightDerivedConnecting F n S hS ≫
        (NatTrans.rightDerived α (n + 1)).app S.X₁ := by
  let U := hS.nativeSingleTrianglePlus
  let F' := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let G' := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let τ := Functor.whiskerRight α.rightDerivedFunctorPlus DerivedCategory.Plus.ι
  let TF := F'.mapTriangle.obj U
  let TG := G'.mapTriangle.obj U
  let H := DerivedCategory.homologyFunctor D 0
  let _ : NatTrans.CommShift τ ℤ := by dsimp [τ]; infer_instance
  let t : TF ⟶ TG := Triangle.homMk _ _ (τ.app U.obj₁) (τ.app U.obj₂) (τ.app U.obj₃)
    (τ.naturality U.mor₁) (τ.naturality U.mor₂) (by
      let f := F'.map U.mor₃
      let g := G'.map U.mor₃
      let sF := (F'.commShiftIso (1 : ℤ)).hom.app U.obj₁
      let sG := (G'.commShiftIso (1 : ℤ)).hom.app U.obj₁
      let q := τ.app U.obj₃
      let u := τ.app (U.obj₁⟦(1 : ℤ)⟧)
      let v := (τ.app U.obj₁)⟦(1 : ℤ)⟧'
      have hF : TF.mor₃ = f ≫ sF := rfl
      have hG : TG.mor₃ = g ≫ sG := rfl
      have hShift : sF ≫ v = u ≫ sG := NatTrans.shift_app_comm τ (1 : ℤ) U.obj₁
      have hNat : f ≫ u = q ≫ g := τ.naturality U.mor₃
      calc
        _ = (f ≫ sF) ≫ v := congrArg (fun k => k ≫ v) hF
        _ = f ≫ sF ≫ v := Category.assoc f sF v
        _ = f ≫ u ≫ sG := congrArg (fun k => f ≫ k) hShift
        _ = (f ≫ u) ≫ sG := (Category.assoc f u sG).symm
        _ = (q ≫ g) ≫ sG := congrArg (fun k => k ≫ sG) hNat
        _ = q ≫ g ≫ sG := Category.assoc q g sG
        _ = _ := congrArg (fun k => q ≫ k) hG.symm)
  let δF := H.homologySequenceδ TF (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let δG := H.homologySequenceδ TG (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let eF₃ : (H.shift (n : ℤ)).obj TF.obj₃ ≅ (F.rightDerived n).obj S.X₃ :=
    InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₃) n
  let eG₃ : (H.shift (n : ℤ)).obj TG.obj₃ ≅ (G.rightDerived n).obj S.X₃ :=
    InjectiveResolution.nativeSingleComputation G (injectiveResolution S.X₃) n
  let eF₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj TF.obj₁ ≅ (F.rightDerived (n + 1)).obj S.X₁ :=
    InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  let eG₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj TG.obj₁ ≅ (G.rightDerived (n + 1)).obj S.X₁ :=
    InjectiveResolution.nativeSingleComputation G (injectiveResolution S.X₁) (n + 1)
  let a₃ := (H.shift (n : ℤ)).map (τ.app U.obj₃)
  let a₁ := (H.shift ((n + 1 : ℕ) : ℤ)).map (τ.app U.obj₁)
  let t₃ := (NatTrans.rightDerived α n).app S.X₃
  let t₁ := (NatTrans.rightDerived α (n + 1)).app S.X₁
  have hc₃ : a₃ ≫ eG₃.hom = eF₃.hom ≫ t₃ :=
    InjectiveResolution.nativeSingleComputation_coefficient α (injectiveResolution S.X₃) n
  have hc₁ : a₁ ≫ eG₁.hom = eF₁.hom ≫ t₁ :=
    InjectiveResolution.nativeSingleComputation_coefficient α (injectiveResolution S.X₁) (n + 1)
  have hi₃ : t₃ ≫ eG₃.inv = eF₃.inv ≫ a₃ := by
    calc
      _ = eF₃.inv ≫ eF₃.hom ≫ t₃ ≫ eG₃.inv := (eF₃.inv_hom_id_assoc (t₃ ≫ eG₃.inv)).symm
      _ = eF₃.inv ≫ (eF₃.hom ≫ t₃) ≫ eG₃.inv :=
        congrArg (fun k => eF₃.inv ≫ k) (Category.assoc eF₃.hom t₃ eG₃.inv).symm
      _ = eF₃.inv ≫ (a₃ ≫ eG₃.hom) ≫ eG₃.inv :=
        congrArg (fun k => eF₃.inv ≫ k ≫ eG₃.inv) hc₃.symm
      _ = eF₃.inv ≫ a₃ ≫ eG₃.hom ≫ eG₃.inv :=
        congrArg (fun k => eF₃.inv ≫ k) (Category.assoc a₃ eG₃.hom eG₃.inv)
      _ = eF₃.inv ≫ a₃ ≫ 𝟙 _ := congrArg (fun k => eF₃.inv ≫ a₃ ≫ k) eG₃.hom_inv_id
      _ = _ := congrArg (fun k => eF₃.inv ≫ k) (Category.comp_id a₃)
  have hd : a₃ ≫ δG = δF ≫ a₁ :=
    H.homologySequenceδ_naturality t (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  have hF : nativeRightDerivedConnecting F n S hS = eF₃.inv ≫ δF ≫ eF₁.hom := rfl
  have hG : nativeRightDerivedConnecting G n S hS = eG₃.inv ≫ δG ≫ eG₁.hom := rfl
  calc
    _ = t₃ ≫ eG₃.inv ≫ δG ≫ eG₁.hom := congrArg (fun k => t₃ ≫ k) hG
    _ = (t₃ ≫ eG₃.inv) ≫ δG ≫ eG₁.hom :=
      (Category.assoc t₃ eG₃.inv (δG ≫ eG₁.hom)).symm
    _ = (eF₃.inv ≫ a₃) ≫ δG ≫ eG₁.hom := congrArg (fun k => k ≫ δG ≫ eG₁.hom) hi₃
    _ = eF₃.inv ≫ a₃ ≫ δG ≫ eG₁.hom := Category.assoc eF₃.inv a₃ (δG ≫ eG₁.hom)
    _ = eF₃.inv ≫ (a₃ ≫ δG) ≫ eG₁.hom :=
      congrArg (fun k => eF₃.inv ≫ k) (Category.assoc a₃ δG eG₁.hom).symm
    _ = eF₃.inv ≫ (δF ≫ a₁) ≫ eG₁.hom := congrArg (fun k => eF₃.inv ≫ k ≫ eG₁.hom) hd
    _ = eF₃.inv ≫ δF ≫ a₁ ≫ eG₁.hom :=
      congrArg (fun k => eF₃.inv ≫ k) (Category.assoc δF a₁ eG₁.hom)
    _ = eF₃.inv ≫ δF ≫ eF₁.hom ≫ t₁ := congrArg (fun k => eF₃.inv ≫ δF ≫ k) hc₁
    _ = eF₃.inv ≫ (δF ≫ eF₁.hom) ≫ t₁ :=
      congrArg (fun k => eF₃.inv ≫ k) (Category.assoc δF eF₁.hom t₁).symm
    _ = (eF₃.inv ≫ δF ≫ eF₁.hom) ≫ t₁ :=
      (Category.assoc eF₃.inv (δF ≫ eF₁.hom) t₁).symm
    _ = _ := congrArg (fun k => k ≫ t₁) hF.symm

end CategoryTheory.Functor
