/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests.ComplexTest
public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.Comparison
public import MathlibExt.AlgebraicTopology.NerveLocalizationForFamilies.CocartesianEdgeCancellation

/-!
# Comparing the target of a cocartesian edge with coefficient transport

The ordinary localization comparison commutes with projection because
it does so on source arrows. Transfer vertical factorization and cancellation
across that comparison, then test at every cohomological degree.
-/

open CategoryTheory CategoryTheory.Localization.Construction AlgebraicGeometry Opposite
open SSet SSet.HomotopyCategory CategoryTheory.Pseudofunctor.Grothendieck
open MathlibExt.AlgebraicGeometry GeneralArcCoverModels GeneralEtaleCoefficientModels
open GeneralEtaleCoherentFamilies GeneralEtalePullbackCoherence
open MathlibExt.AlgebraicTopology NerveLocalization CategoricalCocartesianSections
open scoped Simplicial

namespace MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests

variable (Λ : Type) [Ring Λ]
  [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
  (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
  (U : ∀ X : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource X)
  (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)

local notation "W" => weak Λ S U C

private lemma inverts : (W).IsInvertedBy (generators _ ⋙ mapHomotopyCategory D.source) :=
  fun x y f hf ↦
    ((D.invert x y f hf).nonempty_invStruct (e := (nerve.edgeMk f).map D.source)).some.isEquivalence

private lemma projects : (W).IsInvertedBy (Pseudofunctor.Grothendieck.forget C.functor) :=
  fun _ _ _ hf ↦ hf.1

local notation "Jf" => lift _ (inverts Λ S U C D)
local notation "Pf" => lift _ (projects Λ S U C)
local notation "J" => liftMap _ (inverts Λ S U C D)
local notation "P" => localizedBase (projects Λ S U C)
local notation "B" => baseFunctor D.projection

private lemma projection_eq : Jf ⋙ B = Pf := by
  apply uniq
  rw [← CategoryTheory.Functor.assoc, fac, fac]
  have h (x y : CoefficientFamilies Λ S U C) (f : x ⟶ y) :
      Arrow.mk ((B).map (homMk ((nerve.edgeMk f).map D.source))) = Arrow.mk f.base := by
    apply ComposableArrows.arrowEquiv.symm.injective
    change ComposableArrows.mk₁ ((B).map (homMk ((nerve.edgeMk f).map D.source))) =
      ComposableArrows.mk₁ f.base
    erw [baseFunctor_mk₁]
    refine (congrArg (fun s ↦ (s.app (op ⦋1⦌) (nerve.edgeMk f).edge).down) D.base_eq).trans ?_
    exact (ComposableArrows.mk₁_hom _).symm
  refine CategoryTheory.Functor.ext (fun x ↦ congrArg Arrow.left (h x x (𝟙 x)))
    (fun x y f ↦ ?_)
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).mp (h x y f)
  change (B).map ((mapHomotopyCategory D.source).map (homMk (nerve.edgeMk f))) = _
  erw [mapHomotopyCategory_map_homMk]
  exact e

private lemma mk₁_eqToHom {K : Type*} [Category K] {a a' b b' : K} (p : a = a') (f : a' ⟶ b')
    (q : b' = b) :
    ComposableArrows.mk₁ (eqToHom p ≫ f ≫ eqToHom q) = ComposableArrows.mk₁ f := by
  subst p q
  simp

private lemma project_map {X Y : CoefficientFamilies Λ S U C} (h : (W).Q.obj X ⟶ (W).Q.obj Y) :
    ComposableArrows.mk₁ ((B).map (J h)) = ComposableArrows.mk₁ (P h) := by
  have e := congrArg (fun F ↦ ComposableArrows.mk₁ (F.map h)) (projection_eq Λ S U C D)
  rw [liftMap, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map,
    eqToHom_map, mk₁_eqToHom]
  exact e.trans (mk₁_eqToHom _ _ _).symm

private lemma divides [(Jf).Full] [(Jf).Faithful]
    {X Y : CoefficientFamilies Λ S U C}
    {e : D.total.Edge (D.source.app (op ⦋0⦌) (nerveEquiv.symm X))
      (D.source.app (op ⦋0⦌) (nerveEquiv.symm Y))}
    (he : IsCocartesianEdge D.projection e.edge)
    {h : (W).Q.obj X ⟶ (W).Q.obj Y} (hh : J h = homMk e) :
    ∃ l : (W).Q.obj Y ⟶ (W).Q.obj (X.transport (P h)),
      P l = 𝟙 Y.base ∧ h ≫ l = (W).Q.map (X.transportHom (P h)) := by
  have := D.quasicategory
  let Z := X.transport (P h)
  let d : (W).Q.obj X ⟶ (W).Q.obj Z := (W).Q.map (X.transportHom (P h))
  have hd : P d = P h := localizedBase_Q _ _
  have eq : ComposableArrows.mk₁ ((B).map (homMk e)) =
      ComposableArrows.mk₁ ((B).map (J d)) :=
    (congrArg (fun a ↦ ComposableArrows.mk₁ ((B).map a)) hh.symm).trans
      ((project_map Λ S U C D h).trans ((congrArg ComposableArrows.mk₁ hd.symm).trans
        (project_map Λ S U C D d).symm))
  obtain ⟨u, hu, eu⟩ := factor_over_identity D.projection (e := e) he
    (z := D.source.app _ (nerveEquiv.symm Z)) (J d) eq
  obtain ⟨l, el⟩ := liftMap_surjective _ (inverts Λ S U C D) (X := Y) (Y := Z) u
  refine ⟨l, ?_, liftMap_injective _ (inverts Λ S U C D) ?_⟩
  · have h1 := project_map Λ S U C D (𝟙 ((W).Q.obj Y))
    rw [liftMap_id, CategoryTheory.Functor.map_id, localizedBase_id] at h1
    have eq := (project_map Λ S U C D l).symm.trans
      ((congrArg (fun a ↦ ComposableArrows.mk₁ ((B).map a)) el).trans (hu.trans h1))
    exact (Arrow.mk_inj _ _).mp (congrArg ComposableArrows.arrowEquiv eq)
  · rw [liftMap_comp, el, hh]
    exact eu

private lemma cancels [(Jf).Faithful]
    {X Y : CoefficientFamilies Λ S U C}
    {e : D.total.Edge (D.source.app (op ⦋0⦌) (nerveEquiv.symm X))
      (D.source.app (op ⦋0⦌) (nerveEquiv.symm Y))}
    (he : IsCocartesianEdge D.projection e.edge)
    {h : (W).Q.obj X ⟶ (W).Q.obj Y} (hh : J h = homMk e)
    (u : (W).Q.obj Y ⟶ (W).Q.obj Y)
    (hu : P u = 𝟙 Y.base) (eu : h ≫ u = h) : u = 𝟙 _ := by
  have := D.quasicategory
  apply liftMap_injective _ (inverts Λ S U C D)
  rw [liftMap_id]
  apply cancel_endomorphism D.projection (e := e) he
  · have h1 := project_map Λ S U C D (𝟙 ((W).Q.obj Y))
    rw [liftMap_id, CategoryTheory.Functor.map_id, localizedBase_id] at h1
    have eq := project_map Λ S U C D u
    rw [hu] at eq
    exact (Arrow.mk_inj _ _).mp (congrArg ComposableArrows.arrowEquiv (eq.trans h1.symm))
  · rw [← hh]
    exact (liftMap_comp _ _ h u).symm.trans (congrArg _ eu)

/-- For a cocartesian edge between the images of two actual source
objects, one base arrow gives isomorphisms between the cohomology of
the transported complex and that of the target in every integer degree. -/
public lemma exists_transport {X Y : CoefficientFamilies Λ S U C}
    (e : D.total.Edge (D.source.app _ (nerveEquiv.symm X)) (D.source.app _ (nerveEquiv.symm Y)))
    (he : IsCocartesianEdge D.projection e.edge) :
    ∃ g : X.base ⟶ Y.base, ∀ n : ℤ,
      Nonempty ((sourceComplex Λ S U C (X.transport g)).homology n ≅
        (sourceComplex Λ S U C Y).homology n) := by
  have hi : (Jf).IsEquivalence :=
    localization_comparison.{2, 1} D.source W D.source_objects (inverts Λ S U C D)
      (fun T _ ↦ D.universal (nerve T))
  obtain ⟨h, hh⟩ := liftMap_surjective _ (inverts Λ S U C D) (X := X) (Y := Y) (homMk e)
  refine ⟨P h, fun n ↦ ?_⟩
  exact localized_test_iso (projects Λ S U C) h (fun _ _ f hf _ g ↦ weak_vertical Λ S U C f hf g)
    (divides Λ S U C D he hh) (cancels Λ S U C D he hh) _ (weak_test Λ S U C Y.base n)

end MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests
