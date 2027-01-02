/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.Homotopy
public import MathlibExt.CategoryTheory.NerveHomotopy
public import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Maps of simplicial sets which realize to homotopy equivalences

We say that a map of simplicial sets is a realization equivalence if its realization is the
underlying map of a homotopy equivalence of topological spaces. Such maps are weak equivalences
(`SSet.IsRealizationEquiv.weakEquivalence`). They are closed under composition and can be cancelled
on the right (`SSet.IsRealizationEquiv.of_comp`). Simplicial homotopy equivalences are realization
equivalences. We show that the following maps are simplicial
homotopy equivalences:

* the trivial Kan fibrations (`SSet.isHomotopyEquiv_of_rlp`);
* the nerves of equivalences of categories (`SSet.isHomotopyEquiv_nerveMap`).
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v

namespace SSet

/-- A map of simplicial sets is a *realization equivalence* if its realization is the underlying map
of a homotopy equivalence of topological spaces. -/
def IsRealizationEquiv {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv (toTop.obj X) (toTop.obj Y), e.toFun = (toTop.map f).hom

/-- A homotopy equivalence on geometric realizations gives a weak equivalence. -/
theorem IsRealizationEquiv.weakEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsRealizationEquiv f) :
    MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.WeakEquivalence f := by
  obtain ⟨e, he⟩ := hf
  have h := MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.IsWeakHomotopyEquivalence.ofEquiv e
  rwa [he] at h

/-- Realization equivalences are closed under composition. -/
theorem IsRealizationEquiv.comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsRealizationEquiv f) (hg : IsRealizationEquiv g) : IsRealizationEquiv (f ≫ g) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', he'⟩ := hg
  refine ⟨e.trans e', ?_⟩
  rw [toTop.map_comp, TopCat.hom_comp, ← he, ← he']
  rfl

/-- A map with an inverse up to simplicial homotopies is a realization equivalence. -/
theorem isRealizationEquiv_of_homotopies {X Y : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (F : Homotopy (f ≫ g) (𝟙 X)) (G : Homotopy (g ≫ f) (𝟙 Y)) : IsRealizationEquiv f := by
  have h₁ := F.homotopic_toTop
  have h₂ := G.homotopic_toTop
  rw [toTop.map_comp, toTop.map_id] at h₁ h₂
  exact ⟨⟨(toTop.map f).hom, (toTop.map g).hom, h₁, h₂⟩, rfl⟩

/-- Realization equivalences can be cancelled on the right. -/
theorem IsRealizationEquiv.of_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : IsRealizationEquiv (f ≫ g)) (hg : IsRealizationEquiv g) : IsRealizationEquiv f := by
  obtain ⟨e, he⟩ := hfg
  obtain ⟨e', he'⟩ := hg
  have h : ((toTop.map f).hom).Homotopic (e.trans e'.symm).toFun := by
    have h₁ : (e.trans e'.symm).toFun = (e'.invFun.comp e'.toFun).comp (toTop.map f).hom := by
      change e'.invFun.comp e.toFun = _
      rw [he, he', toTop.map_comp]
      rfl
    rw [h₁]
    exact (ContinuousMap.Homotopic.comp e'.left_inv (.refl _)).symm
  exact ⟨⟨(toTop.map f).hom, (e.trans e'.symm).invFun,
    (ContinuousMap.Homotopic.comp (.refl _) h).trans (e.trans e'.symm).left_inv,
    (ContinuousMap.Homotopic.comp h (.refl _)).trans (e.trans e'.symm).right_inv⟩, rfl⟩

/-! ### Simplicial homotopy equivalences -/

/-- A simplicial homotopy given by a map out of the prism. -/
def homotopyOfPrism {X Y : SSet.{u}} {f g : X ⟶ Y} (F : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ F = f)
    (h₁ : ι₁ ≫ F = g) : Homotopy f g where
  h := F
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- A map of simplicial sets with an inverse up to simplicial homotopy. -/
def IsHomotopyEquiv {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y))

/-- A simplicial homotopy equivalence realizes to a homotopy equivalence. -/
theorem IsHomotopyEquiv.isRealizationEquiv {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquiv f) : IsRealizationEquiv f := by
  obtain ⟨g, ⟨F⟩, ⟨G⟩⟩ := hf
  exact isRealizationEquiv_of_homotopies F G

/-- A simplicial homotopy equivalence induces an equivalence of fundamental groupoids. -/
theorem IsHomotopyEquiv.isEquivalence_mapFundamentalGroupoid {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsHomotopyEquiv f) : (mapFundamentalGroupoid f).IsEquivalence := by
  have hid (Z : SSet.{u}) : mapFundamentalGroupoid (𝟙 Z) = 𝟭 _ :=
    Truncated.mapFundamentalGroupoid_id _
  have hcomp {Z Z' Z'' : SSet.{u}} (a : Z ⟶ Z') (b : Z' ⟶ Z'') :
      mapFundamentalGroupoid (a ≫ b) = mapFundamentalGroupoid a ⋙ mapFundamentalGroupoid b :=
    Truncated.mapFundamentalGroupoid_comp ((truncation 2).map a) ((truncation 2).map b)
  obtain ⟨g, ⟨F⟩, ⟨G⟩⟩ := hf
  exact (CategoryTheory.Equivalence.mk (mapFundamentalGroupoid f) (mapFundamentalGroupoid g)
    ((congrMapFundamentalGroupoid F).symm.trans (eqToIso (hcomp f g))
      |> (eqToIso (hid X).symm).trans)
    ((eqToIso (hcomp g f).symm).trans
      ((congrMapFundamentalGroupoid G).trans (eqToIso (hid Y))))).isEquivalence_functor

/-! ### Trivial Kan fibrations -/

section TrivialFibration

/-- The constant simplicial set on two points. -/
def twoPoints : SSet.{u} := (CategoryTheory.Functor.const _).obj (ULift.{u} Bool)

/-- The inclusion of the two endpoints of the interval. -/
def endpoints : twoPoints.{u} ⟶ Δ[1] where
  app n := ↾fun b ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.const n.unop ⦋1⦌ (if b.down then 1 else 0))
  naturality n m θ := by
    ext b
    apply stdSimplex.objEquiv.injective
    rfl

private theorem endpoints_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective (endpoints.{u}.app n) := by
  rintro ⟨b⟩ ⟨b'⟩ h
  have h' : (if b then (1 : Fin 2) else 0) = if b' then 1 else 0 :=
    congrArg (fun z : (Δ[1] : SSet.{u}).obj n ↦ (stdSimplex.objEquiv z).toOrderHom 0) h
  revert h'
  rcases b <;> rcases b' <;> simp

private instance mono_whiskerLeft_endpoints (X : SSet.{u}) : Mono (X ◁ endpoints) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨x, b⟩ ⟨y, b'⟩ h
  exact Prod.ext (congrArg (fun z : (X ⊗ Δ[1]).obj n ↦ z.1) h)
    (endpoints_app_injective n (congrArg (fun z : (X ⊗ Δ[1]).obj n ↦ z.2) h))

/-- The map out of two copies of a simplicial set given by two maps. -/
def twoMaps {X Y : SSet.{u}} (f g : X ⟶ Y) : X ⊗ twoPoints ⟶ Y where
  app n := ↾fun z ↦ if z.2.down then g.app n z.1 else f.app n z.1
  naturality n m θ := by
    ext ⟨x, ⟨b⟩⟩
    rcases b
    · exact NatTrans.naturality_apply f θ x
    · exact NatTrans.naturality_apply g θ x

/-- **Trivial Kan fibrations are homotopy equivalences.** -/
theorem isHomotopyEquiv_of_rlp {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι p) : IsHomotopyEquiv p := by
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hp n
  -- a section of `p`
  have hY : HasLiftingProperty (⊥ : Y.Subcomplex).ι p := hp' _ (inferInstanceAs (Mono _))
  let sq₀ : CommSq (Subcomplex.isInitialBot.to X) (⊥ : Y.Subcomplex).ι p (𝟙 Y) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq₀.lift ≫ p = 𝟙 Y := sq₀.fac_right
  -- a homotopy from the composite with the section to the identity
  have hX : HasLiftingProperty (X ◁ endpoints) p := hp' _ (inferInstanceAs (Mono _))
  let sq₁ : CommSq (twoMaps (p ≫ sq₀.lift) (𝟙 X)) (X ◁ endpoints) p
      (SemiCartesianMonoidalCategory.fst X Δ[1] ≫ p) := ⟨by
    ext n ⟨x, ⟨b⟩⟩
    rcases b
    · exact congrArg (fun f ↦ f.app n (p.app n x)) hs
    · rfl⟩
  have hF (n) (z : (X ⊗ twoPoints).obj n) : sq₁.lift.app n ((X ◁ endpoints).app n z) =
      (twoMaps (p ≫ sq₀.lift) (𝟙 X)).app n z :=
    congrArg (fun f ↦ f.app n z) sq₁.fac_left
  refine ⟨sq₀.lift, ⟨homotopyOfPrism sq₁.lift ?_ ?_⟩,
    ⟨homotopyOfPrism (SemiCartesianMonoidalCategory.fst Y Δ[1]) hs.symm rfl⟩⟩
  · ext n x
    exact hF n (x, ⟨false⟩)
  · ext n x
    exact hF n (x, ⟨true⟩)

end TrivialFibration

/-! ### Nerves of equivalences -/

/-- **The nerve of an equivalence of categories is a homotopy equivalence.** -/
theorem isHomotopyEquiv_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    [F.IsEquivalence] : IsHomotopyEquiv (nerveMap F) := by
  refine ⟨nerveMap F.inv, ?_, ?_⟩
  · rw [nerveMap_comp, ← nerveMap_id]
    exact ⟨NatTrans.nerveHomotopy F.asEquivalence.unitIso.inv⟩
  · rw [nerveMap_comp, ← nerveMap_id]
    exact ⟨NatTrans.nerveHomotopy F.asEquivalence.counitIso.hom⟩

end SSet
