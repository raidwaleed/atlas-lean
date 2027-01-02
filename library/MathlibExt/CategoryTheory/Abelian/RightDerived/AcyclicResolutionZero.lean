/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AcyclicResolution
public import MathlibExt.CategoryTheory.Abelian.RightDerived.OpDualityZero

/- The proof uses the opposite augmentation cokernel and homology duality. -/

/-!
# Degree-zero coaugmentation under the acyclic comparison

Let `C,D` be abelian, with injective resolutions in `C`, and
`F : C → D` additive and preserving finite limits. For a termwise
`F`-acyclic coaugmentation quasi-isomorphism `X[0] → I`, the degree-zero
comparison identifies the canonical map to `R⁰F(X)` with the mapped
coaugmentation cycle class. Under `R⁰F(X) ≅ F(X)`, its cycle inclusion
is precisely the map `F(X) → F(I⁰)`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe v₁ u₁ v₂ u₂
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `C,D` be abelian, with injective resolutions in `C`, and
`F : C → D` additive and preserving finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain complexes
with `R^(j+1)F(I^q)=0` for every `q,j`. The canonical map `F(X) → R⁰F(X)`, followed by the acyclic
comparison, `H⁰(F(I)) ≅ Z⁰(F(I))`, and the cycle inclusion into
`F(I⁰)`, equals the mapped coaugmentation `F(ι⁰)`. -/
theorem toRightDerivedZero_acyclicComparison_coaugmentation
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q))) :
    F.toRightDerivedZero.app X ≫
        (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0).hom ≫
          (CochainComplex.isoHomologyπ₀
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)).inv ≫
              ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).iCycles 0 =
      F.map (ι.f 0) := by
  let : HasProjectiveResolutions Cᵒᵖ :=
    { out Z := ⟨⟨injectiveResolutionOpProj (injectiveResolution Z.unop)⟩⟩ }
  let : PreservesFiniteColimits F.op := preservesFiniteColimits_op F
  let J : ChainComplex Cᵒᵖ ℕ := I.op
  let O := HomologicalComplex.opFunctor C (ComplexShape.up ℕ)
  let π : J ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (Opposite.op X) :=
    O.map ι.op ≫ (single₀OpIso X).hom
  have hπ : QuasiIso π := by
    have h₁ : QuasiIso (O.map ι.op) :=
      (HomologicalComplex.quasiIso_opFunctor_map_iff _).mpr inferInstance
    have h₂ : QuasiIso (single₀OpIso X).hom := by
      let _ : IsIso (single₀OpIso X).hom := (single₀OpIso X).isIso_hom
      exact quasiIso_of_isIso _
    exact quasiIso_comp _ _ (hφ := h₁) (hφ' := h₂)
  have hπ0 : QuasiIsoAt π 0 := hπ.quasiIsoAt 0
  have hIop : ∀ q j : ℕ, IsZero ((F.op.leftDerived (j + 1)).obj (J.X q)) := by
    intro q j
    change IsZero ((F.op.leftDerived (j + 1)).obj (Opposite.op (I.X q)))
    have hu : IsZero (Opposite.unop
        ((F.op.leftDerived (j + 1)).obj (Opposite.op (I.X q)))) :=
      (hI q j).of_iso ((F.rightDerivedOpIso (j + 1)).app (I.X q)).symm
    exact hu.op
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let Q : ChainComplex Dᵒᵖ ℕ := (F.op.mapHomologicalComplex (ComplexShape.down ℕ)).obj J
  let h : Q.homology 0 ≅ Opposite.op (K.homology 0) := K.homologyOp 0
  let eπ : K.cycles 0 ≅ K.homology 0 := CochainComplex.isoHomologyπ₀ K
  let eι : Q.homology 0 ≅ Q.opcycles 0 := ChainComplex.isoHomologyι₀ Q
  let eA : Q.homology 0 ≅ Opposite.op (F.obj X) :=
    @ChainComplex.homologyZeroIsoOfPreservedAugmentation
      _ _ _ _ _ _ J (Opposite.op X) F.op _ π hπ0 _
  let eL : (F.op.leftDerived 0).obj (Opposite.op X) ≅ Q.homology 0 :=
    @leftDerivedObjIsoHomologyOfAcyclicResolution _ _ _ _ _ _ _ F.op _ _ _ J π hπ hIop 0
  let q := eL ≪≫ h
  let i : X ⟶ I.X 0 := ι.f 0
  let a : Opposite.op (I.X 0) ⟶ Opposite.op X := π.f 0
  have ha : a.unop = i := by
    have hP : a = i.op ≫ 𝟙 (Opposite.op X) := rfl
    rw [hP, unop_comp, unop_id, Category.id_comp, Quiver.Hom.unop_op]
  have hQuota : eA.hom.unop ≫ eι.inv.unop ≫ (Q.pOpcycles 0).unop = F.map i := by
    have hv := congrArg Quiver.Hom.unop
      (@ChainComplex.pOpcycles_homologyZeroIsoOfPreservedAugmentation_hom
        _ _ _ _ _ _ J (Opposite.op X) F.op _ π hπ0 _)
    simp only [unop_comp, Category.assoc] at hv
    change eA.hom.unop ≫ eι.inv.unop ≫ (Q.pOpcycles 0).unop = F.map a.unop at hv
    exact hv.trans (congrArg F.map ha)
  have hCarrier : h.inv.unop ≫ eπ.inv ≫ K.iCycles 0 =
      eι.inv.unop ≫ (Q.pOpcycles 0).unop :=
    HomologicalComplex.homologyOp_zero_carrier K
  have heL : eL = (F.op.leftDerivedZeroIsoSelf.app (Opposite.op X)) ≪≫ eA.symm := by
    change (@leftDerivedObjIsoHomologyOfAcyclicResolution
      _ _ _ _ _ _ _ F.op _ _ _ J π hπ hIop 0) = _
    rw [leftDerivedObjIsoHomologyOfAcyclicResolution]
    rfl
  have hFrom : eL.inv ≫ F.op.fromLeftDerivedZero.app (Opposite.op X) = eA.hom := by
    rw [heL]
    change (eA.hom ≫ (F.op.leftDerivedZeroIsoSelf.app (Opposite.op X)).inv) ≫
      F.op.fromLeftDerivedZero.app (Opposite.op X) = eA.hom
    have h0 : (F.op.leftDerivedZeroIsoSelf.app (Opposite.op X)).inv ≫
        F.op.fromLeftDerivedZero.app (Opposite.op X) = 𝟙 (Opposite.op (F.obj X)) :=
      (F.op.leftDerivedZeroIsoSelf.app (Opposite.op X)).inv_hom_id
    rw [Category.assoc, h0, Category.comp_id]
  have hFromU : (F.op.fromLeftDerivedZero.app (Opposite.op X)).unop ≫ eL.inv.unop =
      eA.hom.unop := congrArg Quiver.Hom.unop hFrom
  have he : (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0).hom =
      ((F.rightDerivedOpIso 0).app X).hom ≫ q.inv.unop := by
    change ((F.rightDerivedOpIso 0).app X).hom ≫
        (((h.inv ≫
          ((HomologicalComplex.homologyFunctor Dᵒᵖ (ComplexShape.down ℕ) 0).map (𝟙 Q)))) ≫
            eL.inv).unop = _
    let H := HomologicalComplex.homologyFunctor Dᵒᵖ (ComplexShape.down ℕ) 0
    have hid : H.map (𝟙 Q) = 𝟙 (H.obj Q) := H.map_id Q
    exact (congrArg (fun t => ((F.rightDerivedOpIso 0).app X).hom ≫
      (((h.inv ≫ t) ≫ eL.inv).unop)) hid).trans
        (congrArg (fun t => ((F.rightDerivedOpIso 0).app X).hom ≫ (t ≫ eL.inv).unop)
          (Category.comp_id h.inv))
  have hTo : F.toRightDerivedZero.app X ≫
      (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0).hom =
        eA.hom.unop ≫ h.inv.unop := by
    rw [he, ← Category.assoc, toRightDerivedZero_rightDerivedOpIso]
    change (F.op.fromLeftDerivedZero.app (Opposite.op X)).unop ≫
      (h.inv ≫ eL.inv).unop = eA.hom.unop ≫ h.inv.unop
    rw [unop_comp, ← Category.assoc, hFromU]
  change F.toRightDerivedZero.app X ≫
      (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0).hom ≫
        eπ.inv ≫ K.iCycles 0 = F.map i
  calc
    F.toRightDerivedZero.app X ≫
        (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0).hom ≫ eπ.inv ≫ K.iCycles 0 =
        (eA.hom.unop ≫ h.inv.unop) ≫ (eπ.inv ≫ K.iCycles 0) := by
      rw [← Category.assoc, hTo]
    _ = eA.hom.unop ≫ (h.inv.unop ≫ eπ.inv ≫ K.iCycles 0) := by
      simp only [Category.assoc]
    _ = eA.hom.unop ≫ (eι.inv.unop ≫ (Q.pOpcycles 0).unop) :=
      congrArg (fun t => eA.hom.unop ≫ t) hCarrier
    _ = F.map i := hQuota

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `C,D` be abelian, with injective resolutions in `C`, and
`F : C → D` additive and preserving finite limits. Let
`ι : X[0] → I` be a quasi-isomorphism of nonnegative cochain complexes
with `R^(j+1)F(I^q)=0` for every `q,j`. The composite `R⁰F(X) → H⁰(F(I)) ≅ Z⁰(F(I)) → F(I⁰)`
is the canonical degree-zero identification `R⁰F(X) → F(X)`
followed by `F(ι⁰)`. -/
theorem rightDerivedAcyclicComparison_zero_coaugmentation
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {X : C} (I : CochainComplex C ℕ)
    (ι : (CochainComplex.single₀ C).obj X ⟶ I) [QuasiIso ι]
    (hI : ∀ q j : ℕ, IsZero ((F.rightDerived (j + 1)).obj (I.X q))) :
    (F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0).hom ≫
        (CochainComplex.isoHomologyπ₀
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I)).inv ≫
            ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).iCycles 0 =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ F.map (ι.f 0) := by
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I
  let e : (F.rightDerived 0).obj X ≅ K.homology 0 :=
    F.rightDerivedObjIsoHomologyOfAcyclicResolution I ι hI 0
  let c : (F.rightDerived 0).obj X ≅ F.obj X := F.rightDerivedZeroIsoSelf.app X
  let p : K.cycles 0 ≅ K.homology 0 := CochainComplex.isoHomologyπ₀ K
  let i : X ⟶ I.X 0 := ι.f 0
  change e.hom ≫ p.inv ≫ K.iCycles 0 = c.hom ≫ F.map i
  have hp : c.inv ≫ e.hom ≫ p.inv ≫ K.iCycles 0 = F.map i :=
    toRightDerivedZero_acyclicComparison_coaugmentation F I ι hI
  apply (cancel_epi c.inv).1
  calc
    c.inv ≫ (e.hom ≫ p.inv ≫ K.iCycles 0) = F.map i := hp
    _ = c.inv ≫ (c.hom ≫ F.map i) := by
      rw [← Category.assoc, c.inv_hom_id, Category.id_comp]

end CategoryTheory.Functor
