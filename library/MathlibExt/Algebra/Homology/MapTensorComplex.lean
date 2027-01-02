/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexMap
public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Tensor comparison for the coefficient functor on integer complexes

The actual cell tensorator gives a map of the two tensor bicomplexes.
Totalizing it and using the existing coproduct-preserving total comparison
constructs the complex morphism from the tensor of mapped complexes to the
mapped tensor. Its summand formula is the original coefficient tensorator
followed by the mapped summand inclusion.

No monoidal structure on the functor on complexes is assumed. A monoidal
coefficient functor preserving the actual total fibers makes this comparison
an isomorphism. Scalar extension supplies those hypotheses through its
native monoidal structure and left adjunction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
  (K L : CochainComplex C ℤ)

/-- The native coefficient tensorator intertwines both unsigned bicomplex differentials. -/
def mapTensorBicomplex :
    (((curriedTensor D).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj K)).obj
      ((F.mapHomologicalComplex (.up ℤ)).obj L) ⟶
    HomologicalComplex₂.mapBicomplex F
      ((((curriedTensor C).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L) :=
  HomologicalComplex₂.homMk
    (fun pq => Functor.LaxMonoidal.μ F (K.X pq.1) (L.X pq.2))
    (by
      intro p p' q hp
      change Functor.LaxMonoidal.μ F (K.X p) (L.X q) ≫
          F.map (K.d p p' ▷ L.X q) =
        (F.map (K.d p p') ▷ F.obj (L.X q)) ≫
          Functor.LaxMonoidal.μ F (K.X p') (L.X q)
      simpa only [F.map_id, MonoidalCategory.tensorHom_id] using
        (Functor.LaxMonoidal.μ_natural F (K.d p p') (𝟙 (L.X q))).symm)
    (by
      intro p q q' hq
      change Functor.LaxMonoidal.μ F (K.X p) (L.X q) ≫
          F.map (K.X p ◁ L.d q q') =
        (F.obj (K.X p) ◁ F.map (L.d q q')) ≫
          Functor.LaxMonoidal.μ F (K.X p) (L.X q')
      simpa only [F.map_id, MonoidalCategory.id_tensorHom] using
        (Functor.LaxMonoidal.μ_natural F (𝟙 (K.X p)) (L.d q q')).symm)

/-- The cell map is the original coefficient tensorator, with no degree sign. -/
@[simp]
theorem mapTensorBicomplex_f_f (p q : ℤ) :
    ((mapTensorBicomplex F K L).f p).f q =
      Functor.LaxMonoidal.μ F (K.X p) (L.X q) := rfl

/-- Invertible coefficient tensorators give an isomorphism of the actual bicomplexes. -/
theorem mapTensorBicomplex_isIso
    [∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)] :
    IsIso (mapTensorBicomplex F K L) := by
  letI : ∀ p q, IsIso (((mapTensorBicomplex F K L).f p).f q) := fun p q => by
    change IsIso (Functor.LaxMonoidal.μ F (K.X p) (L.X q))
    infer_instance
  letI : ∀ p, IsIso ((mapTensorBicomplex F K L).f p) := fun p =>
    HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

section Total

variable [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) C]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) D]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) F]

/-- Totalize the actual tensorator and use the existing total comparison.
Only preservation of the native degree coproducts is required. -/
def mapTensorComparison :
    tensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (tensorObj K L) :=
  HomologicalComplex₂.total.map (mapTensorBicomplex F K L) (.up ℤ) ≫
    (HomologicalComplex₂.mapTotalIso F (.up ℤ)
      ((((curriedTensor C).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L)).inv

/-- The original summand equation characterizes the constructed complex map. -/
@[reassoc]
theorem ι_mapTensorComparison (p q n : ℤ) (hpq : p + q = n) :
    ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) p q n hpq ≫
        (mapTensorComparison F K L).f n =
      Functor.LaxMonoidal.μ F (K.X p) (L.X q) ≫
        F.map (ιTensorObj K L p q n hpq) := by
  dsimp only [mapTensorComparison]
  rw [HomologicalComplex.comp_f]
  let Q := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let B : HomologicalComplex₂ C (.up ℤ) (.up ℤ) :=
    (((curriedTensor C).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L
  let B' : HomologicalComplex₂ D (.up ℤ) (.up ℤ) :=
    (((curriedTensor D).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj
      (Q.obj K)).obj (Q.obj L)
  let φ : B' ⟶ HomologicalComplex₂.mapBicomplex F B := mapTensorBicomplex F K L
  let totalMap := (HomologicalComplex₂.total.map φ (.up ℤ)).f n
  let incl := (HomologicalComplex₂.mapBicomplex F B).ιTotal (.up ℤ) p q n hpq
  let totalInv := (HomologicalComplex₂.mapTotalXIso F (.up ℤ) B n).inv
  let iTensor := ιTensorObj (Q.obj K) (Q.obj L) p q n hpq
  have hι : iTensor = B'.ιTotal (.up ℤ) p q n hpq := rfl
  have hmap : B'.ιTotal (.up ℤ) p q n hpq ≫ totalMap = (φ.f p).f q ≫ incl :=
    HomologicalComplex₂.ιTotal_map (K := B') (L := HomologicalComplex₂.mapBicomplex F B)
      (φ := φ) (c₁₂ := .up ℤ) p q n hpq
  have hleft : iTensor ≫ totalMap = (φ.f p).f q ≫ incl :=
    (congrArg (fun x => x ≫ totalMap) hι).trans hmap
  have hinv : incl ≫ totalInv = F.map (ιTensorObj K L p q n hpq) :=
    HomologicalComplex₂.mapped_ιTotal_comp_mapTotalXIso_inv F (.up ℤ) B p q n hpq
  have hcell : (φ.f p).f q = Functor.LaxMonoidal.μ F (K.X p) (L.X q) :=
    mapTensorBicomplex_f_f F K L p q
  change iTensor ≫ totalMap ≫ totalInv = _
  refine (Category.assoc iTensor totalMap totalInv).symm.trans ?_
  exact (congrArg (fun x => x ≫ totalInv) hleft).trans
    ((Category.assoc ((φ.f p).f q) incl totalInv).trans
      ((congrArg (fun x => (φ.f p).f q ≫ x) hinv).trans
        (congrArg (fun x => x ≫ F.map (ιTensorObj K L p q n hpq)) hcell)))

/-- The tensor comparison is invertible when its actual cells are invertible
and the coefficient functor preserves the native total coproducts. -/
theorem mapTensorComparison_isIso
    [∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)] :
    IsIso (mapTensorComparison F K L) := by
  letI := mapTensorBicomplex_isIso F K L
  letI : IsIso (HomologicalComplex₂.total.map (mapTensorBicomplex F K L) (.up ℤ)) := by
    change IsIso ((HomologicalComplex₂.totalFunctor D (.up ℤ) (.up ℤ) (.up ℤ)).map
      (mapTensorBicomplex F K L))
    infer_instance
  dsimp only [mapTensorComparison]
  infer_instance

end Total

end HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
  [∀ r : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) r)) C]
  [∀ r : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) r)) D]
  [∀ r : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) r)) F]
  {C₁ C₂ A₁ A₂ : CochainComplex C ℤ}

/-- The actual complex tensorator intertwines the original signed homogeneous tensor.
The native sign is retained in both integer degrees, without a monoidal structure on Q. -/
theorem map_tensor_comparison {m n : ℤ}
    (f : Cochain C₁ A₁ m) (g : Cochain C₂ A₂ n) :
    (ofHom (HomologicalComplex.mapTensorComparison F C₁ C₂)).comp
        ((tensor f g).map F) (zero_add (m + n)) =
      (tensor (f.map F) (g.map F)).comp
        (ofHom (HomologicalComplex.mapTensorComparison F A₁ A₂))
        (add_zero (m + n)) := by
  apply Cochain.ext
  intro r s hrs
  apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro p q hpq
  change p + q = r at hpq
  simp only [zero_cochain_comp_v, comp_zero_cochain_v, ofHom_v,
    Cochain.map_v, Category.assoc]
  rw [HomologicalComplex.ι_mapTensorComparison_assoc, ← F.map_comp]
  simp only [tensor_v, HomologicalComplex.ι_mapBifunctorDesc,
    HomologicalComplex.ι_mapBifunctorDesc_assoc, F.map_comp, F.map_units_smul,
    Cochain.map_v, HomologicalComplex.ι_mapTensorComparison,
    HomologicalComplex.ι_mapTensorComparison_assoc, Category.assoc,
    Linear.comp_units_smul, Linear.units_smul_comp]
  exact congrArg ((n * p).negOnePow • ·)
    (Functor.LaxMonoidal.μ_natural_assoc F
      (f.v p (p + m) rfl) (g.v q (q + n) rfl)
      (F.map (HomologicalComplex.ιTensorObj A₁ A₂ (p + m) (q + n) s (by omega)))).symm

end CochainComplex.HomComplex.Cochain

namespace HomologicalComplex

section ScalarExtension

universe u

variable {R S : Type u} [CommRing R] [CommRing S]

local instance extendScalars_additive (σ : R →+* S) :
    (ModuleCat.extendScalars.{u, u, u} σ).Additive := by
  exact (CategoryTheory.preservesFiniteColimits_le_additiveFunctor _ _) _ (by
    rw [ObjectProperty.preservesFiniteColimits_iff]
    infer_instance)

/-- Native scalar extension gives the actual complex tensorator summand law.
The tensor and total coproduct hypotheses are earned by the native module categories
and extension/restriction adjunction; the coefficient-ring map is arbitrary. -/
@[reassoc]
theorem extendScalars_ι_mapTensorComparison (σ : R →+* S)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    (p q n : ℤ) (hpq : p + q = n) :
    ιTensorObj (((ModuleCat.extendScalars.{u, u, u} σ).mapHomologicalComplex (.up ℤ)).obj K)
        (((ModuleCat.extendScalars.{u, u, u} σ).mapHomologicalComplex (.up ℤ)).obj L)
        p q n hpq ≫ (mapTensorComparison (ModuleCat.extendScalars.{u, u, u} σ) K L).f n =
      Functor.LaxMonoidal.μ (ModuleCat.extendScalars.{u, u, u} σ) (K.X p) (L.X q) ≫
        (ModuleCat.extendScalars.{u, u, u} σ).map (ιTensorObj K L p q n hpq) :=
  ι_mapTensorComparison (ModuleCat.extendScalars.{u, u, u} σ) K L p q n hpq

/-- The scalar-extension tensor comparison is an isomorphism by native tensorator
invertibility and actual preservation of the total coproducts. -/
theorem extendScalars_mapTensorComparison_isIso (σ : R →+* S)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso (mapTensorComparison (ModuleCat.extendScalars.{u, u, u} σ) K L) := by
  letI : ∀ X Y : ModuleCat.{u} R,
      IsIso (Functor.LaxMonoidal.μ (ModuleCat.extendScalars.{u, u, u} σ) X Y) :=
    fun X Y => by infer_instance
  exact mapTensorComparison_isIso (ModuleCat.extendScalars.{u, u, u} σ) K L

/-- Both homogeneous tensor degrees and their original sign are retained by
the actual scalar-extension cochain comparison, with no flatness hypothesis. -/
theorem extendScalars_map_tensor_comparison (σ : R →+* S)
    {C₁ C₂ A₁ A₂ : CochainComplex (ModuleCat.{u} R) ℤ} {m n : ℤ}
    (f : CochainComplex.HomComplex.Cochain C₁ A₁ m)
    (g : CochainComplex.HomComplex.Cochain C₂ A₂ n) :
    (CochainComplex.HomComplex.Cochain.ofHom
        (mapTensorComparison (ModuleCat.extendScalars.{u, u, u} σ) C₁ C₂)).comp
        ((CochainComplex.HomComplex.Cochain.tensor f g).map
          (ModuleCat.extendScalars.{u, u, u} σ)) (zero_add (m + n)) =
      (CochainComplex.HomComplex.Cochain.tensor
        (f.map (ModuleCat.extendScalars.{u, u, u} σ))
        (g.map (ModuleCat.extendScalars.{u, u, u} σ))).comp
        (CochainComplex.HomComplex.Cochain.ofHom
          (mapTensorComparison (ModuleCat.extendScalars.{u, u, u} σ) A₁ A₂))
        (add_zero (m + n)) :=
  CochainComplex.HomComplex.Cochain.map_tensor_comparison
    (ModuleCat.extendScalars.{u, u, u} σ) f g

end ScalarExtension

end HomologicalComplex
