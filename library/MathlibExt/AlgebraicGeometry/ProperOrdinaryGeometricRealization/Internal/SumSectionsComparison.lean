/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SumSections
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.FiniteSupport

/-!
# Preservation of direct sums by a module-valued functor

The comparison is injective by finite support in the source module. Conversely, finite
support at the image of the coproduct implies surjectivity. For both directions the same
finite sum of coordinate projections gives an inverse on the chosen element.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport

universe u v w

variable {C : Type w} [Category.{v} C] [Preadditive C] {R : Type u} [Ring R]
    (F : C ⥤ ModuleCat.{u} R) [F.Additive]
    {I : Type u} [HasColimitsOfShape (Discrete I) C] (V : I → C)

private abbrev images (i : I) := F.obj (V i)

variable (p : ∀ i, (∐ V) ⟶ V i) (hp : ∀ i, Sigma.ι V i ≫ p i = 𝟙 _)
    (hz : ∀ i j, i ≠ j → Sigma.ι V i ≫ p j = 0)

private def partialMap (s : Finset I) : F.obj (∐ V) ⟶ ∐ images F V :=
  ∑ i ∈ s, F.map (p i) ≫ Sigma.ι (images F V) i

include hp hz in
private theorem partial_ι (s : Finset I) (i : I) (hi : i ∈ s) :
    F.map (Sigma.ι V i) ≫ partialMap F V p s =
    Sigma.ι (images F V) i := by
  rw [partialMap, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi,
    ← F.map_comp_assoc, hp, F.map_id, Category.id_comp]
  intro j _ hj
  rw [← F.map_comp_assoc, hz i j (Ne.symm hj), F.map_zero, zero_comp]

private theorem injective : Mono (sigmaComparison F V) := by
  obtain ⟨p, hp, hz⟩ := coordinates_of_sum _ (coproductIsCoproduct V)
  rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro x hx
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let U := (∐ images F V : ModuleCat R)
  obtain ⟨s, hs⟩ := supported (fun i => G.map (Sigma.ι (images F V) i)) (G.obj U)
    (isColimitOfHasCoproductOfPreservesColimit G (images F V)) x
  let a := partialMap F V p s
  have h := hs (G.map (𝟙 U - sigmaComparison F V ≫ a)) (by
    intro i hi
    rw [← G.map_comp, Preadditive.comp_sub, Category.comp_id, ι_comp_sigmaComparison_assoc,
      partial_ι F V p hp hz s i hi, sub_self, G.map_zero])
  change x - a.hom ((sigmaComparison F V).hom x) = 0 at h
  rw [hx, map_zero, sub_zero] at h
  exact h

private theorem surjective (small : ∀ x : F.obj (∐ V), ∃ s : Finset I, ∀ a : (∐ V) ⟶ (∐ V),
    (∀ i ∈ s, Sigma.ι V i ≫ a = 0) → (F.map a).hom x = 0) : Epi (sigmaComparison F V) := by
  obtain ⟨p, hp, hz⟩ := coordinates_of_sum _ (coproductIsCoproduct V)
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨s, hs⟩ := small x
  let a := partialMap F V p s
  let f := ∑ i ∈ s, p i ≫ Sigma.ι V i
  have he : F.map f = a ≫ sigmaComparison F V := by
    unfold a f partialMap
    rw [F.map_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, ι_comp_sigmaComparison, F.map_comp]
  have h := hs (𝟙 _ - f) (by
    intro i hi
    rw [Preadditive.comp_sub, Category.comp_id]
    unfold f
    rw [Preadditive.comp_sum, Finset.sum_eq_single_of_mem i hi, ← Category.assoc,
      hp, Category.id_comp, sub_self]
    intro j _ hj
    rw [← Category.assoc, hz i j (Ne.symm hj), zero_comp])
  rw [F.map_sub, F.map_id, he] at h
  change x - (sigmaComparison F V).hom (a.hom x) = 0 at h
  exact ⟨a.hom x, (sub_eq_zero.mp h).symm⟩

/- If the elements of `F.obj (∐ V)` have finite support, `F` preserves the coproduct of `V`. -/
theorem preserves (small : ∀ x : F.obj (∐ V), ∃ s : Finset I, ∀ a : (∐ V) ⟶ (∐ V),
    (∀ i ∈ s, Sigma.ι V i ≫ a = 0) → (F.map a).hom x = 0) :
    PreservesColimit (Discrete.functor V) F := by
  have := injective F V
  have := surjective F V small
  have := isIso_of_mono_of_epi (sigmaComparison F V)
  exact PreservesCoproduct.of_iso_comparison F V

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections
