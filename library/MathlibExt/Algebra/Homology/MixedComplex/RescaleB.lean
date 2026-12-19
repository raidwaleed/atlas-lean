/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Functoriality
public import MathlibExt.Algebra.Homology.MixedComplex.RescaleB.Basic

/-!
# Integer rescaling of a mixed operator

Multiplying the degree-one operator by an integer preserves the mixed-complex equations.
Maps into a rescaled target express the compatibility needed for operators which change
the weight of `B`. Additive functors preserve this compatibility, with unchanged underlying
chain maps. Rescaling also multiplies the cycle and homology operators by that integer.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D]

/-- Additive functors commute with integer rescaling of the mixed operator. Each component
of the comparison has the identity underlying chain map. -/
@[implicit_reducible]
def Functor.mapMixedComplexRescaleBIso (F : C ⥤ D) [F.Additive] (a : ℤ) :
    MixedComplex.rescaleBFunctor a ⋙ F.mapMixedComplex ≅
      F.mapMixedComplex ⋙ MixedComplex.rescaleBFunctor a :=
  NatIso.ofComponents (fun M =>
    { hom :=
        { underlying := 𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying)
          comm_B' := by
            intro n
            change 𝟙 _ ≫ (a • F.map (M.B n)) = F.map (a • M.B n) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, F.map_zsmul] }
      inv :=
        { underlying := 𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying)
          comm_B' := by
            intro n
            change 𝟙 _ ≫ F.map (a • M.B n) = (a • F.map (M.B n)) ≫ 𝟙 _
            rw [Category.id_comp, Category.comp_id, F.map_zsmul] }
      hom_inv_id := by apply MixedComplex.hom_ext; simp
      inv_hom_id := by apply MixedComplex.hom_ext; simp }) (by
    intro M N f
    apply MixedComplex.hom_ext
    change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying ≫ 𝟙 _ =
      𝟙 _ ≫ (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying
    simp)

/-- Transport a map into an integer-rescaled target through an additive functor. The
rescaled operator remains in the target, and the chain map is the native mapped chain map. -/
@[implicit_reducible]
def Functor.mapRescaledMixedComplexHom (F : C ⥤ D) [F.Additive] (a : ℤ)
    {M N : MixedComplex C} (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N) :
    F.mapMixedComplex.obj M ⟶ (MixedComplex.rescaleBFunctor a).obj (F.mapMixedComplex.obj N) :=
  F.mapMixedComplex.map f ≫ (F.mapMixedComplexRescaleBIso a).hom.app N

@[simp]
theorem Functor.mapRescaledMixedComplexHom_underlying (F : C ⥤ D) [F.Additive] (a : ℤ)
    {M N : MixedComplex C} (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N) :
    (F.mapRescaledMixedComplexHom a f).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying := by
  change (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Natural transformations of additive functors retain the rescaled-target compatibility. -/
@[reassoc]
theorem NatTrans.mapRescaledMixedComplexHom_naturality {F G : C ⥤ D}
    [F.Additive] [G.Additive] (α : F ⟶ G) (a : ℤ) {M N : MixedComplex C}
    (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N) :
    α.mapMixedComplex.app M ≫ G.mapRescaledMixedComplexHom a f =
      F.mapRescaledMixedComplexHom a f ≫
        (MixedComplex.rescaleBFunctor a).map (α.mapMixedComplex.app N) := by
  apply MixedComplex.hom_ext
  simp only [MixedComplex.comp_underlying, Functor.mapRescaledMixedComplexHom_underlying,
    NatTrans.mapMixedComplex_app_underlying, MixedComplex.rescaleBFunctor_map_underlying]
  exact ((α.mapHomologicalComplex (ComplexShape.down ℕ)).naturality f.underlying).symm

/-- Mapping a composite of rescaled-target maps preserves the product weight and the
actual chain-map composition. -/
theorem Functor.mapRescaledMixedComplexHom_comp (F : C ⥤ D) [F.Additive]
    {M N P : MixedComplex C} {a b : ℤ}
    (f : M ⟶ (MixedComplex.rescaleBFunctor a).obj N)
    (g : N ⟶ (MixedComplex.rescaleBFunctor b).obj P) :
    F.mapRescaledMixedComplexHom (a * b) (MixedComplex.rescaledHomComp f g) =
      MixedComplex.rescaledHomComp (F.mapRescaledMixedComplexHom a f)
        (F.mapRescaledMixedComplexHom b g) := by
  apply MixedComplex.hom_ext
  rw [Functor.mapRescaledMixedComplexHom_underlying, MixedComplex.rescaledHomComp_underlying,
    MixedComplex.rescaledHomComp_underlying, Functor.mapRescaledMixedComplexHom_underlying,
    Functor.mapRescaledMixedComplexHom_underlying, Functor.map_comp]
  rfl

end CategoryTheory
