/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ConstantStalk
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictStalks

/-!
# Charts of log schemes on geometric stalks

A chart of a log scheme over an étale neighbourhood is the same as a homomorphism from its
monoid to the sections of the log structure that is a chart map to the stalk at every geometric
point of the neighbourhood.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

variable {X : LogScheme.{0}} {U : X.scheme.Etale} {P : CommMonCat.{1}}

/- The sections given by the elements of the monoid of a chart. -/
def chartSections (C : Chart X.scheme.smallEtaleTopology X.log U P) : P ⟶ Sections X U :=
  constantSection (J := X.scheme.smallEtaleTopology.over U) P (Over.mk (𝟙 U)) ≫
    C.map.hom.app (op (Over.mk (𝟙 U)))

/- A homomorphism to the sections over `U` is a chart map to the stalk at every geometric point
of `U`. -/
def IsChartOver (φ : P ⟶ Sections X U) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)
    (u : (point x).fiber.obj U), IsChartMap (φ ≫ germ (point x) (logSheaf X) u).hom

section

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)
  (u : (point x).fiber.obj U)
  (m : (constantSheaf (X.scheme.smallEtaleTopology.over U) CommMonCat.{1}).obj P ⟶
    (X.scheme.smallEtaleTopology.overPullback CommMonCat.{1} U).obj (logSheaf X))

private abbrev basePoint : ((point x).over u).fiber.obj (Over.mk (𝟙 U)) :=
  ⟨u, by rw [FunctorToTypes.mem_fromOverSubfunctor_iff]; simp⟩

private theorem stalk_factorization :
    (constantSection (J := X.scheme.smallEtaleTopology.over U) P (Over.mk (𝟙 U)) ≫
      m.hom.app (op (Over.mk (𝟙 U)))) ≫ germ (point x) (logSheaf X) u =
    (constantSection (J := X.scheme.smallEtaleTopology.over U) P (Over.mk (𝟙 U)) ≫
      germ ((point x).over u) _ (basePoint x u)) ≫ stalkMap ((point x).over u) m ≫
        sliceStalk (point x) u (logSheaf X) := by
  ext p
  let c := constantSection (J := X.scheme.smallEtaleTopology.over U) P (Over.mk (𝟙 U)) p
  refine Eq.trans ?_ (congrArg (sliceStalk (point x) u (logSheaf X))
    (stalkMap_germ ((point x).over u) m (basePoint x u) c)).symm
  exact (sliceStalk_germ (point x) u (logSheaf X) _ (basePoint x u)
    (m.hom.app (op (Over.mk (𝟙 U))) c)).symm

private theorem isChartMap_stalk_iff :
    IsChartMap ((constantSection (J := X.scheme.smallEtaleTopology.over U) P (Over.mk (𝟙 U)) ≫
      m.hom.app (op (Over.mk (𝟙 U)))) ≫ germ (point x) (logSheaf X) u).hom ↔
    IsChartMap (stalkMap ((point x).over u) m).hom := by
  rw [stalk_factorization]
  have h₁ := bijective_germ_constantSection (J := X.scheme.smallEtaleTopology.over U) P
    ((point x).over u) (basePoint x u)
  have h₂ := bijective_sliceStalk (point x) u (logSheaf X)
  constructor
  · intro h
    exact .of_bijective_comp h₂ (.of_comp_bijective h₁ h)
  · intro h
    exact ((IsChartMap.of_bijective h₂).comp h).comp_bijective h₁

end

/- The sections of a chart form a chart map to every geometric stalk. -/
theorem isChartOver_chartSections (C : Chart X.scheme.smallEtaleTopology X.log U P) :
    IsChartOver (chartSections C) := by
  intro Ω _ _ x u
  exact (isChartMap_stalk_iff x u C.map).mpr (isChartMap_of_isPushout C.map
    ((unitPart _ X.log).over U) C.pushout ((point x).over u))

/- A homomorphism to the sections that is a chart map to every geometric stalk is given by a
chart. -/
theorem exists_chart (φ : P ⟶ Sections X U) (h : IsChartOver φ) :
    ∃ C : Chart X.scheme.smallEtaleTopology X.log U P, chartSections C = φ := by
  let J := X.scheme.smallEtaleTopology
  let ψ : (Functor.const (Over U)ᵒᵖ).obj P ⟶
      ((J.overPullback CommMonCat.{1} U).obj (logSheaf X)).obj :=
    { app V := φ ≫ (logSheaf X).obj.map V.unop.hom.op
      naturality V W i := by
        change 𝟙 P ≫ φ ≫ (logSheaf X).obj.map W.unop.hom.op =
          (φ ≫ (logSheaf X).obj.map V.unop.hom.op) ≫ (logSheaf X).obj.map i.unop.left.op
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp, ← op_comp, Over.w] }
  let m : (constantSheaf (J.over U) CommMonCat.{1}).obj P ⟶
      (J.overPullback CommMonCat.{1} U).obj (logSheaf X) :=
    ((sheafificationAdjunction (J.over U) CommMonCat.{1}).homEquiv _ _).symm ψ
  have hm : constantSection (J := J.over U) P (Over.mk (𝟙 U)) ≫
      m.hom.app (op (Over.mk (𝟙 U))) = φ := by
    have h₁ : toSheafify (J.over U) ((Functor.const (Over U)ᵒᵖ).obj P) ≫ m.hom = ψ := by
      have := ((sheafificationAdjunction (J.over U) CommMonCat.{1}).homEquiv
        ((Functor.const (Over U)ᵒᵖ).obj P)
          ((J.overPullback CommMonCat.{1} U).obj (logSheaf X))).apply_symm_apply ψ
      rw [Adjunction.homEquiv_unit] at this
      exact this
    refine (NatTrans.congr_app h₁ (op (Over.mk (𝟙 U)))).trans ?_
    exact (congrArg (φ ≫ ·) ((logSheaf X).obj.map_id (op U))).trans (Category.comp_id φ)
  refine ⟨⟨m, ?_⟩, hm⟩
  refine isPushout_of_isChartMap ((detectsCovers_isGeometricPoint X.scheme).over U) m rfl
    ((unitPart _ X.log).over U) ?_
  rintro Ψ ⟨Φ, ⟨Ω, _, _, x, rfl⟩, u, rfl⟩
  exact (isChartMap_stalk_iff x u m).mp (hm ▸ h Ω x u)

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
