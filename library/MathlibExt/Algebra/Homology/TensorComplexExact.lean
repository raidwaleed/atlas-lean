/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FlatTensorFunctor
public import MathlibExt.Algebra.Homology.TotalComplexExact
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal

/-!
# Exactness of tensoring by nonnegative flat complexes

The native tensor bicomplex of a short exact complex sequence is short
exact in each bidegree when the second complex has flat terms. Exact
finite-fiber totalization then proves short exactness of the actual
chain tensor sequence. The tensor product and signs are the canonical
module and nonnegative chain structures.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex

variable {R : Type u} [CommRing R]

local instance instModuleCatHasFiniteBiproducts :
    HasFiniteBiproducts (ModuleCat.{max u v} R) :=
  CategoryTheory.Abelian.hasFiniteBiproducts
local instance instModuleCatMonoidalClosed : MonoidalClosed (ModuleCat.{max u v} R) :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

/-- The native tensor bicomplex functor with the second complex fixed. -/
def tensorBicomplexRight (L : ChainComplex (ModuleCat.{max u v} R) ℕ) :
    ChainComplex (ModuleCat.{max u v} R) ℕ ⥤
      HomologicalComplex₂ (ModuleCat.{max u v} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ((curriedTensor (ModuleCat.{max u v} R)).mapBifunctorHomologicalComplex
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)).flip.obj L

/-- The native fixed-complex tensor bicomplex preserves zero morphisms. -/
instance tensorBicomplexRight_preservesZeroMorphisms
    (L : ChainComplex (ModuleCat.{max u v} R) ℕ) :
    (tensorBicomplexRight L).PreservesZeroMorphisms where
  map_zero K K' := by
    apply HomologicalComplex.hom_ext
    intro p
    apply HomologicalComplex.hom_ext
    intro q
    change (0 : K.X p ⟶ K'.X p) ▷ L.X q = 0
    simp only [MonoidalPreadditive.zero_whiskerRight]

/-- Flat second-factor terms make the actual tensor bicomplex sequence short exact. -/
theorem tensorBicomplexRight_map_shortExact
    (S : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ)) (hS : S.ShortExact)
    (L : ChainComplex (ModuleCat.{max u v} R) ℕ)
    (hL : ∀ n : ℕ, Module.Flat R (L.X n)) :
    (S.map (tensorBicomplexRight L)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  change ((S.map (HomologicalComplex.eval (ModuleCat.{max u v} R)
    (ComplexShape.down ℕ) p)).map (tensorRight (L.X q))).ShortExact
  letI : Module.Flat R (L.X q) := hL q
  letI : PreservesFiniteLimits (tensorRight (L.X q)) :=
    ModuleCat.universeTensorRight_preservesFiniteLimits (L.X q)
  have hp := hS.map_of_exact
    (HomologicalComplex.eval (ModuleCat.{max u v} R) (ComplexShape.down ℕ) p)
  exact hp.map_of_exact (tensorRight (L.X q))

/-- Totalizing the native tensor bicomplex gives the canonical right chain tensor functor. -/
def tensorBicomplexRightTotalIso (L : ChainComplex (ModuleCat.{max u v} R) ℕ) :
    tensorBicomplexRight L ⋙
        HomologicalComplex₂.totalFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (ComplexShape.down ℕ) ≅ tensorRight L :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro K K' f
    let F := curriedTensor (ModuleCat.{max u v} R)
    let B := F.mapBifunctorHomologicalComplex (ComplexShape.down ℕ) (ComplexShape.down ℕ)
    let g := (B.map f).app L
    change HomologicalComplex₂.total.map g (ComplexShape.down ℕ) ≫ 𝟙 _ =
      𝟙 _ ≫ mapBifunctorMap f (𝟙 L) F (ComplexShape.down ℕ)
    simp only [Category.id_comp, Category.comp_id]
    change HomologicalComplex₂.total.map g (ComplexShape.down ℕ) =
      HomologicalComplex₂.total.map (g ≫ (B.obj K').map (𝟙 L)) (ComplexShape.down ℕ)
    have h : g ≫ (B.obj K').map (𝟙 L) = g :=
      (congrArg (fun k => g ≫ k) ((B.obj K').map_id L)).trans (Category.comp_id g)
    exact congrArg (fun k => HomologicalComplex₂.total.map k (ComplexShape.down ℕ)) h.symm)

local instance instChainComplexRightTensorPreservesZeroMorphisms
    (L : ChainComplex (ModuleCat.{max u v} R) ℕ) :
    (tensorRight L).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (tensorBicomplexRightTotalIso L)

/-- Tensoring with a nonnegative flat complex preserves the actual short exact sequence. -/
theorem tensorRight_map_shortExact_of_flat_terms
    (S : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ)) (hS : S.ShortExact)
    (L : ChainComplex (ModuleCat.{max u v} R) ℕ)
    (hL : ∀ n : ℕ, Module.Flat R (L.X n)) :
    (S.map (tensorRight L)).ShortExact := by
  have hBi := tensorBicomplexRight_map_shortExact S hS L hL
  letI : GradedObject.FiniteFibers
      ((ComplexShape.down ℕ).π (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :=
    fun n => inferInstanceAs (Finite ((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n}))
  have hTot := HomologicalComplex₂.totalFunctor_map_shortExact
    (C := ModuleCat.{max u v} R)
    (c₁ := ComplexShape.down ℕ) (c₂ := ComplexShape.down ℕ) (c₁₂ := ComplexShape.down ℕ)
    (S.map (tensorBicomplexRight L)) hBi
  exact ShortComplex.shortExact_of_iso
    (S.mapNatIso (tensorBicomplexRightTotalIso L)) hTot

end HomologicalComplex
