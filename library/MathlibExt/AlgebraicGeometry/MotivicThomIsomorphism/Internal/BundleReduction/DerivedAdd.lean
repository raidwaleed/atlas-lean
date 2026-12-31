/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Products.CupNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# External products are additive in each variable

The external product of two classes is additive in each of them (`externalCup_add`,
`externalCup_add_right`). The resolutions used for the derived tensor product need not be additive
on complexes, so a sum of two maps in the derived category is first written with a common
denominator.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes PointedMotivicModels ReducedMotivicCohomologyModels
open EffectiveMotivicComplexModels MotivicRealizationComparisons
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open PointedMotivicQuotients HomologicalComplex

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)
  (H : DerivedTensorShifts N F₀ D)

section
open DerivedCategory
variable {X X' Y Y' : CochainComplex (NisModules (k := k)) ℤ}

theorem total_add (a b : X ⟶ X') (c : Y ⟶ Y') :
    mapBifunctorMap (a + b) c N.functor (.up ℤ) =
    mapBifunctorMap a c N.functor (.up ℤ) + mapBifunctorMap b c N.functor (.up ℤ) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply mapBifunctor.hom_ext
  intro i j hj
  simp only [add_f_apply, Preadditive.comp_add, ι_mapBifunctorMap, Functor.map_add,
    NatTrans.app_add, Preadditive.add_comp]

/- The chosen resolution need not be additive on complexes. Use a common denominator
for the first two fractions and clear the right-hand input independently. -/
private theorem derived_comp_add (a b : Q.obj X ⟶ Q.obj X') (c : Q.obj Y ⟶ Q.obj Y') :
    derivedTensorMap N F₀ D (a + b) c ≫ tensorComparison N F₀ D X' Y' =
    derivedTensorMap N F₀ D a c ≫ tensorComparison N F₀ D X' Y' +
    derivedTensorMap N F₀ D b c ≫ tensorComparison N F₀ D X' Y' := by
  obtain ⟨A, i, hi, f, hf⟩ := right_fac a
  obtain ⟨B, j, hj, g, hg⟩ := right_fac (Q.map i ≫ b)
  obtain ⟨C, l, hl, h, hh⟩ := right_fac c
  have ea : Q.map (j ≫ i) ≫ a = Q.map (j ≫ f) := by
    rw [hf, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]
  have eb : Q.map (j ≫ i) ≫ b = Q.map g := by
    rw [Functor.map_comp, Category.assoc, hg, IsIso.hom_inv_id_assoc]
  have ec : Q.map l ≫ c = Q.map h := by rw [hh, IsIso.hom_inv_id_assoc]
  have : IsIso (Q.map (j ≫ i)) := by rw [Functor.map_comp]; infer_instance
  have : IsIso (derivedTensorMap N F₀ D (Q.map (j ≫ i)) (Q.map l)) := by
    unfold derivedTensorMap
    infer_instance
  apply (cancel_epi (derivedTensorMap N F₀ D (Q.map (j ≫ i)) (Q.map l))).mp
  simp only [Preadditive.comp_add, dtensor_comp_assoc, ea, eb, ec]
  rw [← Q.map_add, comparison_natural, comparison_natural, comparison_natural,
    total_add, Q.map_add, Preadditive.comp_add]

private theorem shifted_add (p r : ℤ) (a b : Q.obj X ⟶ (Q.obj X')⟦p⟧)
    (c : Q.obj Y ⟶ (Q.obj Y')⟦r⟧) :
    let tail := (H.iso (Q.obj X') (Q.obj Y') p r).hom ≫
      (tensorComparison N F₀ D X' Y')⟦p + r⟧'
    derivedTensorMap N F₀ D (a+b) c ≫ tail =
      derivedTensorMap N F₀ D a c ≫ tail + derivedTensorMap N F₀ D b c ≫ tail := by
  dsimp only
  rw [H.normalization]
  simp only [dtensor_comp_assoc, Preadditive.add_comp]
  rw [← Category.assoc, derived_comp_add, Preadditive.add_comp, Category.assoc, Category.assoc]

private theorem total_add_right (a b : Y ⟶ Y') (c : X ⟶ X') :
    mapBifunctorMap c (a + b) N.functor (.up ℤ) =
    mapBifunctorMap c a N.functor (.up ℤ) + mapBifunctorMap c b N.functor (.up ℤ) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply mapBifunctor.hom_ext
  intro i j hj
  simp only [add_f_apply, Preadditive.comp_add, ι_mapBifunctorMap, Functor.map_add,
    Preadditive.add_comp]

/- The same roof calculation for the second tensor variable. -/
private theorem derived_comp_add_right (a b : Q.obj Y ⟶ Q.obj Y') (c : Q.obj X ⟶ Q.obj X') :
    derivedTensorMap N F₀ D c (a + b) ≫ tensorComparison N F₀ D X' Y' =
    derivedTensorMap N F₀ D c a ≫ tensorComparison N F₀ D X' Y' +
    derivedTensorMap N F₀ D c b ≫ tensorComparison N F₀ D X' Y' := by
  obtain ⟨A, i, hi, f, hf⟩ := right_fac a
  obtain ⟨B, j, hj, g, hg⟩ := right_fac (Q.map i ≫ b)
  obtain ⟨C, l, hl, h, hh⟩ := right_fac c
  have ea : Q.map (j ≫ i) ≫ a = Q.map (j ≫ f) := by
    rw [hf, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, Functor.map_comp]
  have eb : Q.map (j ≫ i) ≫ b = Q.map g := by
    rw [Functor.map_comp, Category.assoc, hg, IsIso.hom_inv_id_assoc]
  have ec : Q.map l ≫ c = Q.map h := by rw [hh, IsIso.hom_inv_id_assoc]
  have : IsIso (Q.map (j ≫ i)) := by rw [Functor.map_comp]; infer_instance
  have : IsIso (derivedTensorMap N F₀ D (Q.map l) (Q.map (j ≫ i))) := by
    unfold derivedTensorMap
    infer_instance
  apply (cancel_epi (derivedTensorMap N F₀ D (Q.map l) (Q.map (j ≫ i)))).mp
  simp only [Preadditive.comp_add, dtensor_comp_assoc, ea, eb, ec]
  rw [← Q.map_add, comparison_natural, comparison_natural, comparison_natural,
    total_add_right, Q.map_add, Preadditive.comp_add]

private theorem shifted_add_right (p r : ℤ) (a b : Q.obj Y ⟶ (Q.obj Y')⟦r⟧)
    (c : Q.obj X ⟶ (Q.obj X')⟦p⟧) :
    let tail := (H.iso (Q.obj X') (Q.obj Y') p r).hom ≫
      (tensorComparison N F₀ D X' Y')⟦p + r⟧'
    derivedTensorMap N F₀ D c (a+b) ≫ tail =
      derivedTensorMap N F₀ D c a ≫ tail + derivedTensorMap N F₀ D c b ≫ tail := by
  dsimp only
  rw [H.normalization]
  simp only [dtensor_comp_assoc, Preadditive.add_comp]
  rw [← Category.assoc, derived_comp_add_right, Preadditive.add_comp, Category.assoc,
      Category.assoc]
end

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R)}
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  {J₀ : TorusConcatenation A} {M₀ : SingularCycleProduct (S := S) N T J₀}
  {Z : EilenbergZilberModel N} {V₀ : NegativeTensorComparison N}
  (K : CoefficientMultiplicationSystem N T B M₀ Z V₀)
  (F : ReducedFreeNisSystem k) (M₁ : ReducedSmashComultiplication N F)
  (hF : IsFreeTensorComparison N F₀ D F)

theorem externalCup_add (X Y : PointedSpaces (k := k)) (p q r s : ℤ)
    (A₁ A₂ A₃ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₂ →ₗ[ℤ] A₃)
    (u u' : ReducedCohomology B F X p q A₁) (v : ReducedCohomology B F Y r s A₂) :
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ (u+u') v =
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ u v +
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ u' v := by
  have h := shifted_add N F₀ D H p r u u' v
  dsimp only at h
  unfold externalCup derivedCoefficientMultiplication
  simp only [CategoryTheory.Functor.map_comp, ← Category.assoc] at h ⊢
  simp only [Category.assoc] at h ⊢
  rw [← Category.assoc (H.iso _ _ _ _).hom, ← Category.assoc (derivedTensorMap _ _ _ _ _), h]
  simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

theorem externalCup_add_right (X Y : PointedSpaces (k := k)) (p q r s : ℤ)
    (A₁ A₂ A₃ : ModuleCat.{1} ℤ) (μ : TensorProduct ℤ A₁ A₂ →ₗ[ℤ] A₃)
    (u : ReducedCohomology B F X p q A₁) (v v' : ReducedCohomology B F Y r s A₂) :
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ u (v+v') =
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ u v +
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ u v' := by
  have h := shifted_add_right N F₀ D H p r v v' u
  dsimp only at h
  unfold externalCup derivedCoefficientMultiplication
  simp only [CategoryTheory.Functor.map_comp, ← Category.assoc] at h ⊢
  simp only [Category.assoc] at h ⊢
  rw [← Category.assoc (H.iso _ _ _ _).hom, ← Category.assoc (derivedTensorMap _ _ _ _ _), h]
  simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
