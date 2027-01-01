/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.CupBoundary
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.LevelwiseSquare
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.DerivedAdd

/-!
# Products and the boundary map of an exact square

The product with a fixed class commutes with the boundary maps of two exact squares of complexes
that are related by chain-level products.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open HomologicalComplex CochainComplex DerivedCategory MayerVietorisRows

section General
variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

private theorem good_biprod {Y Y' : CochainComplex C₂ ℤ} (ε : Y ⟶ Y') {A B : CochainComplex C₁ ℤ}
    (hA : QuasiIso (totMap F (𝟙 A) ε)) (hB : QuasiIso (totMap F (𝟙 B) ε)) :
    QuasiIso (totMap F (𝟙 (A ⊞ B)) ε) := by
  let S : ShortComplex (CochainComplex C₁ ℤ) :=
    ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) biprod.snd (by simp)
  let σ (n : ℤ) : (S.map (HomologicalComplex.eval C₁ (ComplexShape.up ℤ) n)).Splitting :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct A B).map _
  let φ : totSeq F S Y ⟶ totSeq F S Y' := {
    τ₁ := totMap F (𝟙 A) ε
    τ₂ := totMap F (𝟙 (A ⊞ B)) ε
    τ₃ := totMap F (𝟙 B) ε
    comm₁₂ := by
      change totMap F (𝟙 A) ε ≫ totMap F biprod.inl (𝟙 Y') =
        totMap F biprod.inl (𝟙 Y) ≫ totMap F (𝟙 (A ⊞ B)) ε
      rw [totMap_comp, totMap_comp]
      simp only [Category.comp_id, Category.id_comp]
    comm₂₃ := by
      change totMap F (𝟙 (A ⊞ B)) ε ≫ totMap F biprod.snd (𝟙 Y') =
        totMap F biprod.snd (𝟙 Y) ≫ totMap F (𝟙 B) ε
      rw [totMap_comp, totMap_comp]
      simp only [Category.comp_id, Category.id_comp] }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ (totSeq_shortExact F S σ Y)
    (totSeq_shortExact F S σ Y') hA hB

end General

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {N : NisTensorSystem k} [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)

theorem comparison_biprod {A B Y : CochainComplex (NisModules (k := k)) ℤ}
    (hA : IsIso (tensorComparison N F₀ D A Y))
    (hB : IsIso (tensorComparison N F₀ D B Y)) : IsIso (tensorComparison N F₀ D (A ⊞ B) Y) :=
  comparison_isIso F₀ D (good_biprod N.functor (F₀.augmentation.app Y)
    (good_of_comparison F₀ D hA) (good_of_comparison F₀ D hB))

/- The map of tensor complexes induced by a map `a` in the first variable and by the identity
of `Y`. -/
abbrev tm {X X' : CochainComplex (NisModules (k := k)) ℤ} (a : X ⟶ X')
    (Y : CochainComplex (NisModules (k := k)) ℤ) : cochainTensor N X Y ⟶ cochainTensor N X' Y :=
  mapBifunctorMap a (𝟙 Y) N.functor (ComplexShape.up ℤ)

private lemma tm_comp {X X' X'' : CochainComplex (NisModules (k := k)) ℤ} (a : X ⟶ X')
    (b : X' ⟶ X'') (Y : CochainComplex (NisModules (k := k)) ℤ) :
    tm (N := N) a Y ≫ tm b Y = tm (a ≫ b) Y := by
  rw [← mapBifunctorMap_comp, Category.comp_id]

private lemma tm_sub {X X' : CochainComplex (NisModules (k := k)) ℤ} (a b : X ⟶ X')
    (Y : CochainComplex (NisModules (k := k)) ℤ) :
    tm (N := N) (a - b) Y = tm a Y - tm b Y := by
  apply eq_sub_of_add_eq
  rw [← total_add, sub_add_cancel]

lemma δ_eq_connect {S : ShortComplex (CochainComplex (NisModules (k := k)) ℤ)} (hS : S.ShortExact)
    (hq : IsIso (Q.map (mappingCone.desc S.f 0 S.g (by simp)))) :
    triangleOfSESδ hS =
      connect S.f S.g S.zero hq ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁ :=
  (Category.assoc _ _ _).symm

private lemma desc_isIso {S : ShortComplex (CochainComplex (NisModules (k := k)) ℤ)}
    (hS : S.ShortExact) :
    IsIso (Q.map (mappingCone.desc S.f 0 S.g (by simp))) :=
  (isIso_Q_map_iff_quasiIso _ _).2 (mappingCone.quasiIso_descShortComplex hS)

section ChainSquare
variable {A B₁ B₂ Z Y A' B₁' B₂' Z' : CochainComplex (NisModules (k := k)) ℤ}
  {a₁ : A ⟶ B₁} {a₂ : A ⟶ B₂} {b₁ : B₁ ⟶ Z} {b₂ : B₂ ⟶ Z}
  {a₁' : A' ⟶ B₁'} {a₂' : A' ⟶ B₂'} {b₁' : B₁' ⟶ Z'} {b₂' : B₂' ⟶ Z'}
  {φ₀ : A' ⟶ cochainTensor N A Y} {φ₁ : B₁' ⟶ cochainTensor N B₁ Y}
  {φ₂ : B₂' ⟶ cochainTensor N B₂ Y} {φ₃ : Z' ⟶ cochainTensor N Z Y}

/- The chain-level product at the middle term of the square. -/
def middle (φ₁ : B₁' ⟶ cochainTensor N B₁ Y) (φ₂ : B₂' ⟶ cochainTensor N B₂ Y) :
    B₁' ⊞ B₂' ⟶ cochainTensor N (B₁ ⊞ B₂) Y :=
  biprod.desc (φ₁ ≫ tm biprod.inl Y) (φ₂ ≫ tm biprod.inr Y)

private lemma tm_assoc {X X' X'' W : CochainComplex (NisModules (k := k)) ℤ}
    (φ : W ⟶ cochainTensor N X Y)
    (a : X ⟶ X') (b : X' ⟶ X'') : (φ ≫ tm a Y) ≫ tm b Y = φ ≫ tm (a ≫ b) Y := by
  rw [Category.assoc, tm_comp]

lemma middle_lift (n₁ : a₁' ≫ φ₁ = φ₀ ≫ tm a₁ Y) (n₂ : a₂' ≫ φ₂ = φ₀ ≫ tm a₂ Y) :
    biprod.lift a₁' (-a₂') ≫ middle φ₁ φ₂ = φ₀ ≫ tm (biprod.lift a₁ (-a₂)) Y := by
  have e : biprod.lift a₁ (-a₂) = a₁ ≫ biprod.inl - a₂ ≫ biprod.inr := by
    rw [biprod.lift_eq, Preadditive.neg_comp, sub_eq_add_neg]
  have e₁ : a₁' ≫ φ₁ ≫ tm biprod.inl Y = φ₀ ≫ tm (a₁ ≫ (biprod.inl : B₁ ⟶ B₁ ⊞ B₂)) Y := by
    rw [← Category.assoc, n₁, tm_assoc]
  have e₂ : a₂' ≫ φ₂ ≫ tm biprod.inr Y = φ₀ ≫ tm (a₂ ≫ (biprod.inr : B₂ ⟶ B₁ ⊞ B₂)) Y := by
    rw [← Category.assoc, n₂, tm_assoc]
  unfold middle
  rw [e, tm_sub, biprod.lift_desc, Preadditive.neg_comp, ← sub_eq_add_neg, e₁, e₂,
    Preadditive.comp_sub]

lemma middle_desc (m₁ : b₁' ≫ φ₃ = φ₁ ≫ tm b₁ Y) (m₂ : b₂' ≫ φ₃ = φ₂ ≫ tm b₂ Y) :
    biprod.desc b₁' b₂' ≫ φ₃ = middle φ₁ φ₂ ≫ tm (biprod.desc b₁ b₂) Y := by
  unfold middle
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc, m₁, tm_assoc, biprod.inl_desc]
  · rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc, m₂, tm_assoc, biprod.inr_desc]

end ChainSquare

/- **Products commute with the connecting maps of short exact sequences.** -/
theorem ses_boundary {S S' : ShortComplex (CochainComplex (NisModules (k := k)) ℤ)}
    {Y P L R : CochainComplex (NisModules (k := k)) ℤ} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S'.X₁ ⟶ cochainTensor N S.X₁ Y) (ψ : S'.X₂ ⟶ cochainTensor N S.X₂ Y)
    (χ : S'.X₃ ⟶ cochainTensor N S.X₃ Y) (w : S'.f ≫ ψ = φ ≫ tm S.f Y)
    (w' : S'.g ≫ χ = ψ ≫ tm S.g Y) (hA : IsIso (tensorComparison N F₀ D S.X₁ Y))
    (hB : IsIso (tensorComparison N F₀ D S.X₂ Y)) (hZ : IsIso (tensorComparison N F₀ D S.X₃ Y))
    (μ : cochainTensor N P L ⟶ R) (r : ℤ) (v : Q.obj Y ⟶ (Q.obj L)⟦r⟧) {m n : ℤ} (h : m + 1 = n)
    (h' : m + r + 1 = n + r) (x : Q.obj S.X₁ ⟶ (Q.obj P)⟦m⟧) :
    cupWith F₀ D μ r v hZ χ n (triangleOfSESδ hS ≫ x⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' _ m 1 n h).inv.app (Q.obj P)) =
      triangleOfSESδ hS' ≫ (cupWith F₀ D μ r v hA φ m x)⟦(1 : ℤ)⟧' ≫
        (CategoryTheory.shiftFunctorAdd' _ (m + r) 1 (n + r) h').inv.app (Q.obj R) := by
  rw [δ_eq_connect hS (desc_isIso hS), δ_eq_connect hS' (desc_isIso hS')]
  exact cup_connect F₀ D S.f S.g S.zero (desc_isIso hS) S'.f S'.g S'.zero (desc_isIso hS') φ ψ χ w
      w'
    hA hB hZ μ r v h h' x

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
