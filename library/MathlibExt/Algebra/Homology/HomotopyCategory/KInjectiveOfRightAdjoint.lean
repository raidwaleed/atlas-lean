/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# K-injectivity is preserved by a right adjoint

Let `F : C ⥤ D` be an additive functor between abelian categories which
preserves homology, let `G : D ⥤ C` be an additive functor, and let
`adj : F ⊣ G`. If `I` is a K-injective cochain complex in `D`, then the
literal complex `(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I`
is K-injective in `C`.

The proof is the usual mate argument at the level of actual cochain
complexes. Given `f : K ⟶ G I` with `K` acyclic, its degreewise mate
`f♭ : F K ⟶ I` is a map out of the acyclic complex `F K` (acyclicity
uses only that `F` preserves homology), so `f♭` is null-homotopic.
Applying `G` to that null-homotopy and precomposing with the unit of
the adjunction, lifted degreewise to complexes, gives a
null-homotopy of `f`, because the unit recovers `f` from its mate.

No boundedness assumption is made on either complex, and no existence
of K-injective resolutions is asserted.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- The unit of an adjunction `F ⊣ G`, lifted degreewise to a map of
cochain complexes `K ⟶ G (F K)`, where both functors act by the literal
`Functor.mapHomologicalComplex`. -/
def unitHomologicalComplex (adj : F ⊣ G) (K : CochainComplex C ℤ) :
    K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) where
  f i := adj.unit.app (K.X i)
  comm' i j _ := (adj.unit.naturality (K.d i j)).symm

@[simp]
lemma unitHomologicalComplex_f (adj : F ⊣ G) (K : CochainComplex C ℤ) (i : ℤ) :
    (adj.unitHomologicalComplex K).f i = adj.unit.app (K.X i) :=
  rfl

/-- The degreewise mate of a map `f : K ⟶ G I` of cochain complexes:
a map `F K ⟶ I` whose component in degree `i` is the adjunction mate
of `f.f i`. -/
def mateHomologicalComplex (adj : F ⊣ G) {K : CochainComplex C ℤ}
    {I : CochainComplex D ℤ}
    (f : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ I where
  f i := (adj.homEquiv (K.X i) (I.X i)).symm (f.f i)
  comm' i j hij := by
    have hmate : ∀ (n : ℤ), adj.homEquiv (K.X n) (I.X n)
        ((adj.homEquiv (K.X n) (I.X n)).symm (f.f n)) = f.f n :=
      fun n => Equiv.apply_symm_apply _ _
    apply (adj.homEquiv (K.X i) (I.X j)).injective
    have e1 : adj.homEquiv (K.X i) (I.X j)
        ((adj.homEquiv (K.X i) (I.X i)).symm (f.f i) ≫ I.d i j) =
        f.f i ≫ G.map (I.d i j) := by
      rw [adj.homEquiv_naturality_right, hmate i]
    have e2 : adj.homEquiv (K.X i) (I.X j)
        (F.map (K.d i j) ≫ (adj.homEquiv (K.X j) (I.X j)).symm (f.f j)) =
        K.d i j ≫ f.f j := by
      rw [adj.homEquiv_naturality_left, hmate j]
    rw [e1]
    change f.f i ≫ G.map (I.d i j) =
      adj.homEquiv (K.X i) (I.X j)
        (F.map (K.d i j) ≫ (adj.homEquiv (K.X j) (I.X j)).symm (f.f j))
    rw [e2]
    exact f.comm i j

@[simp]
lemma mateHomologicalComplex_f (adj : F ⊣ G) {K : CochainComplex C ℤ}
    {I : CochainComplex D ℤ}
    (f : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) (i : ℤ) :
    (adj.mateHomologicalComplex f).f i =
      (adj.homEquiv (K.X i) (I.X i)).symm (f.f i) :=
  rfl

/-- The unit of the adjunction recovers a map `f : K ⟶ G I` from
`G` applied to its mate. -/
lemma unit_comp_map_mateHomologicalComplex (adj : F ⊣ G)
    {K : CochainComplex C ℤ} {I : CochainComplex D ℤ}
    (f : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :
    adj.unitHomologicalComplex K ≫
        (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (adj.mateHomologicalComplex f) = f := by
  ext i
  change adj.unit.app (K.X i) ≫ G.map ((adj.mateHomologicalComplex f).f i) = f.f i
  rw [mateHomologicalComplex_f]
  have h : adj.homEquiv (K.X i) (I.X i)
      ((adj.homEquiv (K.X i) (I.X i)).symm (f.f i)) = f.f i :=
    Equiv.apply_symm_apply _ _
  rwa [Adjunction.homEquiv_apply] at h

end CategoryTheory.Adjunction

namespace CochainComplex

open CategoryTheory

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- A functor preserving homology sends acyclic cochain complexes to
acyclic cochain complexes under the literal
`Functor.mapHomologicalComplex`. -/
lemma acyclic_mapHomologicalComplex_of_preservesHomology
    [F.PreservesHomology] {K : CochainComplex C ℤ} (hK : K.Acyclic) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic :=
  fun i => (hK i).map F

/-- An additive right adjoint sends K-injective cochain complexes to
K-injective cochain complexes, when its left adjoint is additive and
preserves homology. The conclusion is about the literal complex
`(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I`. -/
theorem isKInjective_mapHomologicalComplex_of_rightAdjoint
    (adj : F ⊣ G) [F.PreservesHomology]
    (I : CochainComplex D ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hK := by
    obtain ⟨h⟩ := IsKInjective.nonempty_homotopy_zero
      (adj.mateHomologicalComplex f)
      (acyclic_mapHomologicalComplex_of_preservesHomology hK)
    have hG : Homotopy
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (adj.mateHomologicalComplex f)) 0 := by
      have h' := G.mapHomotopy h
      rwa [Functor.map_zero] at h'
    refine ⟨?_⟩
    have hcomp := hG.compLeft (adj.unitHomologicalComplex K)
    rw [adj.unit_comp_map_mateHomologicalComplex f] at hcomp
    simpa using hcomp

end CochainComplex
