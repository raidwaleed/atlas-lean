/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Retract

/-!
# Exactness of the normalized Moore complex

A sequence of simplicial objects of an abelian category that is short exact in every simplicial
degree stays short exact after normalization, because the normalized complex is a natural retract
of the simplicial object in each degree.
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial

variable {A : Type*} [Category* A] [Abelian A]

/- A retract of a short exact sequence is short exact. -/
private theorem shortExact_of_retract {S T : ShortComplex A} (r : Retract S T) (hT : T.ShortExact) :
    S.ShortExact := by
  have hf := hT.mono_f
  have hg := hT.epi_g
  have h₁ : r.i.τ₁ ≫ r.r.τ₁ = 𝟙 _ := congrArg ShortComplex.Hom.τ₁ r.retract
  have h₃ : r.i.τ₃ ≫ r.r.τ₃ = 𝟙 _ := congrArg ShortComplex.Hom.τ₃ r.retract
  have mono : Mono S.f := by
    have : Mono (S.f ≫ r.i.τ₂) := by
      have hi : Mono r.i.τ₁ := (SplitMono.mk r.r.τ₁ h₁).mono
      rw [← r.i.comm₁₂]
      exact mono_comp _ _
    exact mono_of_mono S.f r.i.τ₂
  have epi : Epi S.g := by
    have : Epi (r.r.τ₂ ≫ S.g) := by
      have hr : Epi r.r.τ₃ := (SplitEpi.mk r.i.τ₃ h₃).epi
      rw [r.r.comm₂₃]
      exact epi_comp _ _
    exact epi_of_epi r.r.τ₂ S.g
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have hz := (ShortComplex.exact_iff_isZero_homology T).mp hT.exact
  rw [← ShortComplex.homologyMap_id, ← r.retract, ShortComplex.homologyMap_comp,
    hz.eq_of_tgt (ShortComplex.homologyMap r.i) 0, zero_comp]

instance preservesZeroMorphisms_normalizedMooreComplex :
    (normalizedMooreComplex A).PreservesZeroMorphisms where
  map_zero X Y := by
    apply (cancel_mono (inclusionOfMooreComplexMap Y)).mp
    have h : (alternatingFaceMapComplex A).map (0 : X ⟶ Y) = 0 := by ext n; rfl
    refine ((inclusionOfMooreComplex A).naturality (0 : X ⟶ Y)).trans ?_
    rw [h, comp_zero, zero_comp]

/- Normalization is exact. -/
theorem moore_shortExact (S : ShortComplex (SimplicialObject A))
    (hS : ∀ n : SimplexCategoryᵒᵖ, (S.map ((evaluation _ _).obj n)).ShortExact) :
    (S.map (normalizedMooreComplex A)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have hi {X Y : SimplicialObject A} (f : X ⟶ Y) :
      ((normalizedMooreComplex A).map f).f n ≫ (inclusionOfMooreComplexMap Y).f n =
        (inclusionOfMooreComplexMap X).f n ≫ f.app (op ⦋n⦌) :=
    congrArg (fun a => HomologicalComplex.Hom.f a n) ((inclusionOfMooreComplex A).naturality f)
  have hr {X Y : SimplicialObject A} (f : X ⟶ Y) :
      f.app (op ⦋n⦌) ≫ (PInftyToNormalizedMooreComplex Y).f n =
        (PInftyToNormalizedMooreComplex X).f n ≫ ((normalizedMooreComplex A).map f).f n :=
    congrArg (fun a => HomologicalComplex.Hom.f a n) (PInftyToNormalizedMooreComplex_naturality f)
  have he (X : SimplicialObject A) :
      (inclusionOfMooreComplexMap X).f n ≫ (PInftyToNormalizedMooreComplex X).f n = 𝟙 _ :=
    congrArg (fun a => HomologicalComplex.Hom.f a n) (splitMonoInclusionOfMooreComplexMap X).id
  refine shortExact_of_retract (T := S.map ((evaluation _ _).obj (op ⦋n⦌))) ?_ (hS _)
  exact {
    i := {
      τ₁ := (inclusionOfMooreComplexMap S.X₁).f n
      τ₂ := (inclusionOfMooreComplexMap S.X₂).f n
      τ₃ := (inclusionOfMooreComplexMap S.X₃).f n
      comm₁₂ := (hi S.f).symm
      comm₂₃ := (hi S.g).symm }
    r := {
      τ₁ := (PInftyToNormalizedMooreComplex S.X₁).f n
      τ₂ := (PInftyToNormalizedMooreComplex S.X₂).f n
      τ₃ := (PInftyToNormalizedMooreComplex S.X₃).f n
      comm₁₂ := (hr S.f).symm
      comm₂₃ := (hr S.g).symm }
    retract := ShortComplex.hom_ext _ _ (he _) (he _) (he _) }

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
