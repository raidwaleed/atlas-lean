/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDuality

/-!
# Coefficient naturality of the native right/op comparison

The existing right-derived comparison with opposite left derivation commutes
with natural transformations of additive functors. The two computations use
the same actual injective resolution and its opposite projective resolution.
Naturality of native homology op-duality identifies the middle square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C]

/-- Existing injective resolutions give resolution availability on the opposite category. -/
instance hasProjectiveResolutions_op_of_injective : HasProjectiveResolutions Cᵒᵖ where
  out X :=
    { out := ⟨injectiveResolutionOpProj (injectiveResolution X.unop)⟩ }

end CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The existing right/op comparison preserves the original coefficient map. -/
@[reassoc]
theorem rightDerivedOpIsoApp_coefficient (α : F ⟶ G) (n : ℕ) (X : C) :
    (NatTrans.rightDerived α n).app X ≫ (G.rightDerivedOpIsoApp n X).hom =
      (F.rightDerivedOpIsoApp n X).hom ≫
        ((NatTrans.leftDerived (NatTrans.op α) n).app (op X)).unop := by
  let I := injectiveResolution X
  let P := injectiveResolutionOpProj I
  let eF := I.isoRightDerivedObj F n
  let eG := I.isoRightDerivedObj G n
  let aF := eF.hom
  let aG := eG.hom
  let KF := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let KG := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let bF := (KF.homologyOp n).hom.unop
  let bG := (KG.homologyOp n).hom.unop
  let rF := P.isoLeftDerivedObj F.op n
  let rG := P.isoLeftDerivedObj G.op n
  let cF := rF.hom.unop
  let cG := rG.hom.unop
  let m : KF ⟶ KG := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let αop : G.op ⟶ F.op := NatTrans.op α
  let p := (αop.mapHomologicalComplex (ComplexShape.down ℕ)).app P.complex
  let Hm := HomologicalComplex.homologyMap m n
  let Hp := (HomologicalComplex.homologyMap p n).unop
  let Rα := (NatTrans.rightDerived α n).app X
  let f := (NatTrans.leftDerived αop n).app (op X)
  let Lα := f.unop
  have hR : Rα = aF ≫ Hm ≫ eG.inv := InjectiveResolution.rightDerived_app_eq α I n
  have hA : Rα ≫ aG = aF ≫ Hm :=
    Eq.trans (congrArg (fun k => k ≫ aG) hR)
      (Eq.trans (Category.assoc aF (Hm ≫ eG.inv) aG)
        (congrArg (fun k => aF ≫ k)
          (Eq.trans (Category.assoc Hm eG.inv aG)
            (Eq.trans (congrArg (fun k => Hm ≫ k) eG.inv_hom_id) (Category.comp_id Hm)))))
  let p₀ := (HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map m.op
  have hp : p₀ = p := by
    ext i <;> rfl
  have hh : (HomologicalComplex.homologyMap p₀ n).unop = Hp :=
    congrArg (fun k => (HomologicalComplex.homologyMap k n).unop) hp
  have hB₀ : bF ≫ (HomologicalComplex.homologyMap p₀ n).unop = Hm ≫ bG :=
    congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality m n)
  have hB : bF ≫ Hp = Hm ≫ bG :=
    Eq.trans (congrArg (fun k => bF ≫ k) hh.symm) hB₀
  let g := HomologicalComplex.homologyMap p n
  have hF : f = rG.hom ≫ g ≫ rF.inv := ProjectiveResolution.leftDerived_app_eq αop P n
  have hC₀ : f ≫ rF.hom = rG.hom ≫ g :=
    Eq.trans (congrArg (fun k => k ≫ rF.hom) hF)
      (Eq.trans (Category.assoc rG.hom (g ≫ rF.inv) rF.hom)
        (congrArg (fun k => rG.hom ≫ k)
          (Eq.trans (Category.assoc g rF.inv rF.hom)
            (Eq.trans (congrArg (fun k => g ≫ k) rF.inv_hom_id) (Category.comp_id g)))))
  have hC : cF ≫ Lα = Hp ≫ cG := congrArg Quiver.Hom.unop hC₀
  have sA : CommSq aF Rα Hm aG := ⟨hA.symm⟩
  have sB : CommSq bF Hm Hp bG := ⟨hB⟩
  have sC : CommSq cF Hp Lα cG := ⟨hC⟩
  change Rα ≫ (aG ≫ bG ≫ cG) = (aF ≫ bF ≫ cF) ≫ Lα
  exact (sA.horiz_comp (sB.horiz_comp sC)).w.symm

/-- The existing opposite comparison can be computed with any supplied actual
injective resolution, retaining its native augmentation and computing maps. -/
theorem rightDerivedOpIsoApp_eq_of_resolution (F : C ⥤ D) [F.Additive]
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    F.rightDerivedOpIsoApp n X =
      I.isoRightDerivedObj F n ≪≫
        (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyOp n).unop ≪≫
          ((injectiveResolutionOpProj I).isoLeftDerivedObj F.op n).unop := by
  apply Iso.ext
  let I₀ := injectiveResolution X
  let P₀ := injectiveResolutionOpProj I₀
  let P := injectiveResolutionOpProj I
  let d : I₀.cocomplex ⟶ I.cocomplex := InjectiveResolution.desc (𝟙 X) I I₀
  have hd : I₀.ι.f 0 ≫ d.f 0 = (𝟙 X) ≫ I.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero (𝟙 X) I I₀
  let p : P.complex ⟶ P₀.complex :=
    (HomologicalComplex.opFunctor C (ComplexShape.up ℕ)).map d.op
  have hp : p.f 0 ≫ P₀.π.f 0 = P.π.f 0 ≫ (𝟙 X).op := by
    let s := (single₀OpIso X).hom.f 0
    let f := (d.f 0).op
    let g₀ := (I₀.ι.f 0).op
    let g := (I.ι.f 0).op
    have hfg : f ≫ g₀ = g :=
      congrArg Quiver.Hom.op (Eq.trans hd (Category.id_comp (I.ι.f 0)))
    have hId : (𝟙 X).op = 𝟙 (((ChainComplex.single₀ Cᵒᵖ).obj (op X)).X 0) := rfl
    change f ≫ g₀ ≫ s = (g ≫ s) ≫ (𝟙 X).op
    exact Eq.trans (Category.assoc f g₀ s).symm
      (Eq.trans (congrArg (fun k => k ≫ s) hfg)
        (Eq.trans (Category.comp_id (g ≫ s)).symm
          (congrArg (fun k => (g ≫ s) ≫ k) hId.symm)))
  let a₀ := (I₀.isoRightDerivedObj F n).hom
  let a := (I.isoRightDerivedObj F n).hom
  let K₀ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I₀.cocomplex
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let b₀ := (K₀.homologyOp n).hom.unop
  let b := (K.homologyOp n).hom.unop
  let c₀ := (P₀.isoLeftDerivedObj F.op n).hom.unop
  let c := (P.isoLeftDerivedObj F.op n).hom.unop
  let m : K₀ ⟶ K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).map d
  let Hm := HomologicalComplex.homologyMap m n
  let Hp := (HomologicalComplex.homologyMap
    ((F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map p) n).unop
  let R := (F.rightDerived n).map (𝟙 X)
  let L := (F.op.leftDerived n).unop.map (𝟙 X)
  have hA : R ≫ a = a₀ ≫ Hm :=
    InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 X) I₀ I d hd F n
  let p₀ := (HomologicalComplex.opFunctor D (ComplexShape.up ℕ)).map m.op
  have hMap : p₀ = (F.op.mapHomologicalComplex (ComplexShape.down ℕ)).map p := by
    ext i <;> rfl
  have hh : (HomologicalComplex.homologyMap p₀ n).unop = Hp :=
    congrArg (fun k => (HomologicalComplex.homologyMap k n).unop) hMap
  have hB₀ : b₀ ≫ (HomologicalComplex.homologyMap p₀ n).unop = Hm ≫ b :=
    congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality m n)
  have hB : b₀ ≫ Hp = Hm ≫ b :=
    Eq.trans (congrArg (fun k => b₀ ≫ k) hh.symm) hB₀
  let H := F.op.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
    HomologicalComplex.homologyFunctor Dᵒᵖ (ComplexShape.down ℕ) n
  let L₀ := ((F.op.leftDerived n).map (𝟙 X).op).unop
  have hL₀ : L = L₀ := rfl
  have hHp : (H.map p).unop = Hp := rfl
  have hC₀ : c₀ ≫ L₀ = (H.map p).unop ≫ c :=
    congrArg Quiver.Hom.unop
      (ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 X).op P P₀ p hp F.op n)
  have hC : c₀ ≫ L = Hp ≫ c :=
    Eq.trans (congrArg (fun k => c₀ ≫ k) hL₀)
      (Eq.trans hC₀ (congrArg (fun k => k ≫ c) hHp))
  have sA : CommSq a₀ R Hm a := ⟨hA.symm⟩
  have sB : CommSq b₀ Hm Hp b := ⟨hB⟩
  have sC : CommSq c₀ Hp L c := ⟨hC⟩
  let t₀ := a₀ ≫ b₀ ≫ c₀
  let t := a ≫ b ≫ c
  have h : t₀ ≫ L = R ≫ t := (sA.horiz_comp (sB.horiz_comp sC)).w
  have hL : L = 𝟙 ((F.op.leftDerived n).unop.obj X) := (F.op.leftDerived n).unop.map_id X
  have hR : R = 𝟙 ((F.rightDerived n).obj X) := (F.rightDerived n).map_id X
  have hLeft : t₀ ≫ L = t₀ :=
    Eq.trans (congrArg (fun k => t₀ ≫ k) hL) (Category.comp_id t₀)
  have hRight : R ≫ t = t :=
    Eq.trans (congrArg (fun k => k ≫ t) hR) (Category.id_comp t)
  change t₀ = t
  exact Eq.trans hLeft.symm (Eq.trans h hRight)

end CategoryTheory.Functor
