/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactSequenceColimit
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.FreeCylinder
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.LevelwiseSquare
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.ReducedFreeSquare
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashSection
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Sections of the reduced free sequence of a square

For a square of pointed spaces that is a square of injections with intersection in each degree,
the presheaves of reduced free modules form a left exact sequence.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits
open MathlibExt.SpectraSource
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels EffectiveMotivicComplexModels
open Cylinder (basePt_map val_map)

/- Elementwise exactness of the sequence of a square of modules. -/
private theorem module_sequence_exact {M₀ M₁ M₂ M₃ : ModuleCat.{1} ℤ} (f₁ : M₀ ⟶ M₁) (f₂ : M₀ ⟶ M₂)
    (g₁ : M₁ ⟶ M₃) (g₂ : M₂ ⟶ M₃) (w : f₁ ≫ g₁ = f₂ ≫ g₂)
    (h : ∀ u v, g₁ u + g₂ v = 0 → ∃ x, f₁ x = u ∧ f₂ x = -v) :
    (sequence f₁ f₂ g₁ g₂ w).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro (x : (M₁ ⊞ M₂ : ModuleCat.{1} ℤ)) hx
  have hd : g₁ ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) x) + g₂ ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) x) = 0 := by
    have e : (biprod.desc g₁ g₂) x = 0 := hx
    rw [biprod.desc_eq] at e
    exact e
  obtain ⟨y, h₁, h₂⟩ := h _ _ hd
  refine ⟨y, ?_⟩
  change (biprod.lift f₁ (-f₂)) y = x
  have ht : (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) ((biprod.fst : M₁ ⊞ M₂ ⟶ M₁) x) +
      (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) ((biprod.snd : M₁ ⊞ M₂ ⟶ M₂) x) = x :=
    ConcreteCategory.congr_hom (biprod.total (X := M₁) (Y := M₂)) x
  have hl : (biprod.lift f₁ (-f₂)) y = (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) (f₁ y) +
      (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) (-(f₂ y)) := by
    rw [biprod.lift_eq]
    rfl
  rw [hl, h₁, h₂, neg_neg, ht]

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (F : ReducedFreeNisSystem k) (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)

/- A square of injections of pointed spaces with intersection in each degree. -/
structure IntersectionSquare {X₀ X₁ X₂ X₃ : PointedSpaces (k := k)} (a₁ : X₀ ⟶ X₁) (a₂ : X₀ ⟶ X₂)
    (b₁ : X₁ ⟶ X₃) (b₂ : X₂ ⟶ X₃) : Prop where
  comm : a₁ ≫ b₁ = a₂ ≫ b₂
  inj₁ : ∀ n U, Function.Injective ((a₁.right.app U).app n)
  inj₂ : ∀ n U, Function.Injective ((a₂.right.app U).app n)
  inl : ∀ n U, Function.Injective ((b₁.right.app U).app n)
  inr : ∀ n U, Function.Injective ((b₂.right.app U).app n)
  pull : ∀ n U x y, (b₁.right.app U).app n x = (b₂.right.app U).app n y →
    ∃ w, (a₁.right.app U).app n w = x ∧ (a₂.right.app U).app n w = y

variable {X₀ X₁ X₂ X₃ : PointedSpaces (k := k)} {a₁ : X₀ ⟶ X₁} {a₂ : X₀ ⟶ X₂}
  {b₁ : X₁ ⟶ X₃} {b₂ : X₂ ⟶ X₃} (h : IntersectionSquare a₁ a₂ b₁ b₂)

lemma value_injective {X Y : PointedSpaces (k := k)} (a : X ⟶ Y)
    (ha : Function.Injective ((a.right.app U).app n)) :
    Function.Injective (((F.functor.map a).app n).app U) := by
  intro u v e
  have hi : Function.Injective (F.valueIso X n U PUnit.unit).hom :=
    (ConcreteCategory.bijective_of_isIso (F.valueIso X n U PUnit.unit).hom).1
  apply hi
  apply map_injective ℤ _ ha (basePt_map n U a)
  rw [← val_map, ← val_map, e]

include h in
/- The presheaf sequence of the square is exact in the middle. -/
theorem presheaf_exact (w : (F.functor.map a₁).app n ≫ (F.functor.map b₁).app n =
      (F.functor.map a₂).app n ≫ (F.functor.map b₂).app n) :
    (sequence ((F.functor.map a₁).app n) ((F.functor.map a₂).app n) ((F.functor.map b₁).app n)
      ((F.functor.map b₂).app n) w).Exact := by
  rw [ComposableArrows.functorCategory_shortComplex_exact_iff]
  intro U
  refine (ShortComplex.exact_iff_of_iso (sequenceMapIso _ _ _ _
    ((evaluation (SmoothScheme k)ᵒᵖ (ModuleCat.{1} ℤ)).obj U) w
      (congrArg (fun f => NatTrans.app f U) w))).mpr ?_
  apply module_sequence_exact
  intro u v e
  have hi (X : PointedSpaces (k := k)) : Function.Injective (F.valueIso X n U PUnit.unit).hom :=
    (ConcreteCategory.bijective_of_isIso (F.valueIso X n U PUnit.unit).hom).1
  have e' := congrArg (F.valueIso X₃ n U PUnit.unit).hom e
  rw [map_add, map_zero] at e'
  have e₁ := val_map F n U b₁ u
  have e₂ := val_map F n U b₂ v
  obtain ⟨y, h₁, h₂⟩ := square_exact ℤ (basePt_map n U a₁) (basePt_map n U a₂) (basePt_map n U b₁)
    (basePt_map n U b₂) (fun x => congrArg (fun f => (f.right.app U).app n x) h.comm) (h.inj₂ n U)
    (h.inl n U) (h.pull n U) (h.inj₁ n U) (h.inr n U) _ _
    ((congrArg₂ (· + ·) e₁.symm e₂.symm).trans e')
  have hy : (F.valueIso X₀ n U PUnit.unit).hom ((F.valueIso X₀ n U PUnit.unit).inv y) = y :=
    (F.valueIso X₀ n U PUnit.unit).inv_hom_id_apply y
  refine ⟨(F.valueIso X₀ n U PUnit.unit).inv y, hi X₁ ?_, hi X₂ ?_⟩
  · exact (val_map F n U a₁ _).trans ((congrArg _ hy).trans h₁)
  · refine (val_map F n U a₂ _).trans ((congrArg _ hy).trans (h₂.trans ?_))
    exact (map_neg (F.valueIso X₂ n U PUnit.unit).hom.hom v).symm

include h in
/- The first map of the presheaf sequence is a monomorphism. -/
theorem presheaf_mono (w : (F.functor.map a₁).app n ≫ (F.functor.map b₁).app n =
      (F.functor.map a₂).app n ≫ (F.functor.map b₂).app n) :
    Mono (sequence ((F.functor.map a₁).app n) ((F.functor.map a₂).app n) ((F.functor.map b₁).app n)
      ((F.functor.map b₂).app n) w).f := by
  have hm (U) : Mono (((F.functor.map a₁).app n).app U) :=
    ConcreteCategory.mono_of_injective _ (value_injective F n U a₁ (h.inj₁ n U))
  have : Mono ((F.functor.map a₁).app n) := NatTrans.mono_of_mono_app _
  have h' : biprod.lift ((F.functor.map a₁).app n) (-(F.functor.map a₂).app n) ≫ biprod.fst =
      (F.functor.map a₁).app n := biprod.lift_fst _ _
  have : Mono (biprod.lift ((F.functor.map a₁).app n) (-(F.functor.map a₂).app n) ≫
      biprod.fst) := by rw [h']; exact this
  exact mono_of_mono _ biprod.fst

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
