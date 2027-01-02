/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.Embedding.NonnegativeExtensionCoefficientIso
import Mathlib.Tactic

/-!
# Natural coefficient maps and nonnegative extension

The original coefficient transformation commutes with the native zero-extension
comparison at every integer degree. Its homology map commutes with the original
nonnegative homology reader, without an invertibility assumption on the coefficient.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace HomologicalComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The actual coefficient map commutes with zero extension at the original coordinates. -/
theorem mapNonnegativeExtendIso_coefficient (α : F ⟶ G) (K : CochainComplex C ℕ) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat) ≫ (mapNonnegativeExtendIso G K).hom =
      (mapNonnegativeExtendIso F K).hom ≫ extendMap
        ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K)
        ComplexShape.embeddingUpNat := by
  ext i
  by_cases hi : 0 ≤ i
  · let n : ℕ := i.toNat
    have hn : (n : ℤ) = i := Int.toNat_of_nonneg hi
    rw [← hn]
    apply (cancel_mono
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendXIso
        ComplexShape.embeddingUpNat (by rfl)).hom).1
    simp only [HomologicalComplex.comp_f, Category.assoc]
    change α.app ((K.extend ComplexShape.embeddingUpNat).X (n : ℤ)) ≫
        (mapNonnegativeExtendIso G K).hom.f (n : ℤ) ≫ _ =
      (mapNonnegativeExtendIso F K).hom.f (n : ℤ) ≫
        (extendMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K)
          ComplexShape.embeddingUpNat).f (n : ℤ) ≫ _
    rw [mapNonnegativeExtendIso_hom_f G K n,
      extendMap_f ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K)
        ComplexShape.embeddingUpNat (by rfl)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc, mapNonnegativeExtendIso_hom_f F K n]
    exact (α.naturality ((K.extendXIso ComplexShape.embeddingUpNat (by rfl)).hom)).symm
  · exact (F.map_isZero (K.isZero_extend_X ComplexShape.embeddingUpNat i
      (fun n => by change (n : ℤ) ≠ i; omega))).eq_of_src _ _

/-- The original homology comparison commutes with a possibly noninvertible
coefficient transformation. -/
theorem mapNonnegativeExtendHomologyIso_coefficient
    (α : F ⟶ G) (K : CochainComplex C ℕ) (n : ℕ) :
    homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat)) (n : ℤ) ≫
        (mapNonnegativeExtendHomologyIso G K n).hom =
      (mapNonnegativeExtendHomologyIso F K n).hom ≫
        homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) n := by
  let e := ComplexShape.embeddingUpNat
  let H := homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)
  let φ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K
  let ψ := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app (K.extend e)
  have hn : e.f n = (n : ℤ) := rfl
  let a := H.map (mapNonnegativeExtendIso F K).hom
  let b := H.map (mapNonnegativeExtendIso G K).hom
  let u := H.map ψ
  let v := H.map (extendMap φ e)
  let tF := ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendHomologyIso e hn
  let tG := ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extendHomologyIso e hn
  have h₁ : u ≫ b = a ≫ v :=
    (H.map_comp ψ (mapNonnegativeExtendIso G K).hom).symm.trans
      ((congrArg H.map (mapNonnegativeExtendIso_coefficient α K)).trans
        (H.map_comp (mapNonnegativeExtendIso F K).hom (extendMap φ e)))
  have h₂ : v ≫ tG.hom = tF.hom ≫ homologyMap φ n :=
    extendHomologyIso_hom_naturality φ e hn
  change u ≫ (b ≫ tG.hom) = (a ≫ tF.hom) ≫ homologyMap φ n
  calc
    _ = (u ≫ b) ≫ tG.hom := (Category.assoc u b tG.hom).symm
    _ = (a ≫ v) ≫ tG.hom := congrArg (fun f => f ≫ tG.hom) h₁
    _ = a ≫ (v ≫ tG.hom) := Category.assoc a v tG.hom
    _ = a ≫ (tF.hom ≫ homologyMap φ n) := congrArg (fun f => a ≫ f) h₂
    _ = _ := (Category.assoc a tF.hom (homologyMap φ n)).symm

end HomologicalComplex
