/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.PartialTotalConnectingHorizontal
public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.ShiftHomology
public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.FirstPageCoordinates
public import MathlibExt.Algebra.Homology.PartialTotalFirstPageDifferential
public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeCompHomology
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomology


/-!
# Internal homology-coordinate transport

Transport identities for homology factorization, cochain shifts and cone spectral maps.
They retain the original category hypotheses and are shared by the first-page differential
and signed-row coordinate proofs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

namespace PartialTotalSecondPageInternal


private theorem partialTotalIsoCancelTail
    {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ : D}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (e : X₃ ≅ X₂)
    (f : X₂ ⟶ X₄) (g : X₄ ⟶ X₅) :
    ((a ≫ b ≫ e.inv) ≫ e.hom) ≫ f ≫ g = a ≫ b ≫ f ≫ g := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Inverse homology-factorization coordinates transport homology maps naturally. -/
theorem partialTotalHomologyFactors_inv_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app K ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map f =
      HomologicalComplex.homologyMap f n ≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.app L := by
  simpa only [HomologicalComplex.homologyFunctor_map] using
    ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).inv.naturality f).symm

/-- Homology-factorization coordinates transport homology maps naturally. -/
theorem partialTotalHomologyFactors_hom_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map f ≫
        (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app L =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app K ≫
        HomologicalComplex.homologyMap f n := by
  simpa only [HomologicalComplex.homologyFunctor_map] using
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality f

/-- The cone spectral homology map agrees with the homotopy-category homology map. -/
theorem partialTotalConeSpectralHMap
    {D E : ComposableArrows (CochainComplex C ℤ) 1} (φ : D ⟶ E) (n : ℤ) :
    (((HomotopyCategory.spectralObjectMappingCone C).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)).H n).map φ =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n).map
          ((HomotopyCategory.composableArrowsFunctor C).map φ) := rfl

/-- A spectral connecting map commutes with precomposition of its source coordinate. -/
theorem partialTotalSpectralδ_precompose
    {J : Type*} [Category J] (Y : CategoryTheory.Abelian.SpectralObject C J)
    {i j k i' j' k' a b : J}
    (f : i ⟶ j) (g : j ⟶ k) (f' : i' ⟶ j') (g' : j' ⟶ k')
    (α : ComposableArrows.mk₁ f ⟶ ComposableArrows.mk₁ f')
    (β : ComposableArrows.mk₁ g ⟶ ComposableArrows.mk₁ g') {c : a ⟶ b}
    (s : ComposableArrows.mk₁ c ⟶ ComposableArrows.mk₁ g)
    (t : ComposableArrows.mk₁ c ⟶ ComposableArrows.mk₁ g') (ht : t = s ≫ β)
    (n n' : ℤ) (hαβ : α.app 1 = β.app 0) (hn : n + 1 = n') :
    (Y.H n).map s ≫ Y.δ f g n n' hn ≫ (Y.H n').map α =
      (Y.H n).map t ≫ Y.δ f' g' n n' hn := by
  have hδ := Y.δ_naturality f g f' g' α β n n' hαβ hn
  have h := congrArg
    (fun z : (Y.H n).obj (ComposableArrows.mk₁ g) ⟶
        (Y.H n').obj (ComposableArrows.mk₁ f') => (Y.H n).map s ≫ z) hδ.symm
  simpa only [ht, Functor.map_comp, Category.assoc] using h

omit [Abelian C] in
/-- Equality at one index transports along an equality of indices. -/
theorem partialTotalTransportHomEquality
    {ι : Type*} {X Y : ι → C} (f g : ∀ i, X i ⟶ Y i)
    {i j : ι} (h : i = j) (hj : f j = g j) : f i = g i := by
  subst j
  exact hj

/-- A functor maps an equality isomorphism to its object equality isomorphism. -/
theorem partialTotalMapEqToIso
    {D E : Type*} [Category D] [Category E] (F : D ⥤ E) {X Y : D} (h : X = Y) :
    F.mapIso (eqToIso h) = eqToIso (congrArg F.obj h) := by
  subst Y
  apply Iso.ext
  simp

/-- Equality coordinates conjugated by a common isomorphism give the identity isomorphism. -/
theorem partialTotalEqTransportConjugation
    {D : Type*} [Category D] {A A' M N : D}
    (hA : A = M) (hA' : A' = M) (hAA' : A = A') (e : M ≅ N) :
    (eqToIso hA ≪≫ e).symm ≪≫ eqToIso hAA' ≪≫ (eqToIso hA' ≪≫ e) =
      Iso.refl N := by
  subst A
  subst A'
  apply Iso.ext
  simp

/-- Naturality commutes with the specified source and target coordinate composites. -/
theorem partialTotalPrePostNaturality
    {D : Type*} [Category D] {X Y A B₀ B₁ Z C₀ U V W : D}
    (pre : X ⟶ A) (post : Z ⟶ Y)
    {s₀ : A ⟶ B₀} {δ₀ : B₀ ⟶ B₁} {s₂ : B₁ ⟶ Z}
    {t₀ : A ⟶ C₀} {δ₁ : C₀ ⟶ Z}
    {u₀ : X ⟶ U} {u₁ : U ⟶ B₀} {v₀ : B₁ ⟶ V} {v₁ : V ⟶ Y}
    {w₀ : X ⟶ W} {w₁ : W ⟶ C₀}
    (hpre : pre ≫ s₀ = u₀ ≫ u₁) (hpost : s₂ ≫ post = v₀ ≫ v₁)
    (ht : pre ≫ t₀ = w₀ ≫ w₁) (h : s₀ ≫ δ₀ ≫ s₂ = t₀ ≫ δ₁) :
    u₀ ≫ u₁ ≫ δ₀ ≫ v₀ ≫ v₁ = w₀ ≫ w₁ ≫ δ₁ ≫ post := by
  have h' : pre ≫ s₀ ≫ δ₀ ≫ s₂ ≫ post = pre ≫ t₀ ≫ δ₁ ≫ post := by
    simpa only [Category.assoc] using
      congrArg (fun k : A ⟶ Z => pre ≫ k ≫ post) h
  rw [reassoc_of% hpre, hpost, reassoc_of% ht] at h'
  exact h'

private theorem partialTotalFourSandwichEq
    {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : D}
    {f₀ : X₀ ⟶ X₁} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {f₃ : X₃ ⟶ X₄} {f₄ : X₄ ⟶ X₅} {f₅ : X₅ ⟶ X₆} {k : X₀ ⟶ X₆}
    (h : f₀ ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = k) :
    (f₀ ≫ (f₁ ≫ f₂ ≫ f₃ ≫ f₄)) ≫ f₅ = k := by
  simpa only [Category.assoc] using h

/-- Three successive target coordinates preserve the given equality of composites. -/
theorem partialTotalThreePostEq
    {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ : D}
    {f₀ : X₀ ⟶ X₁} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {f₃ : X₃ ⟶ X₄} {k : X₀ ⟶ X₄}
    (h : f₀ ≫ f₁ ≫ f₂ ≫ f₃ = k) :
    (f₀ ≫ (f₁ ≫ f₂)) ≫ f₃ = k := by
  simpa only [Category.assoc] using h

/-- A four-coordinate middle composite preserves the given morphism equality. -/
theorem partialTotalFourMiddleEq
    {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : D}
    {f₀ : X₀ ⟶ X₁} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {f₃ : X₃ ⟶ X₄} {f₄ : X₄ ⟶ X₅} {f₅ : X₅ ⟶ X₆} {k : X₀ ⟶ X₆}
    (h : f₀ ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = k) :
    f₀ ≫ (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ = k := by
  simpa only [Category.assoc] using h

/-- An identity left coordinate preserves the specified inverse-coordinate composite. -/
theorem partialTotalLeftIdentityEq
    {D : Type*} [Category D] {X Y : D}
    (a : X ⟶ X) (f : X ⟶ Y) (ha : a = 𝟙 X) : f = a ≫ f := by
  rw [ha, Category.id_comp]

/-- Source-factorization and naturality equations determine the full coordinate composite. -/
theorem partialTotalSourceCoordinateEq
    {D : Type*} [Category D] {X A B C₀ U V W : D}
    {s : X ⟶ A} {p : A ⟶ B} {g g₀ : B ⟶ C₀}
    {hm : X ⟶ U} {fac : U ⟶ A} {inv : X ⟶ V} {step : V ⟶ A}
    {a : A ⟶ W} {b : W ⟶ B} {u : V ⟶ C₀} {k : X ⟶ C₀}
    (hs : s = hm ≫ fac) (hp : p = a ≫ b) (hg : g = g₀)
    (hnat : hm ≫ fac = inv ≫ step)
    (hu : step ≫ a ≫ b ≫ g₀ = u) (hk : inv ≫ u = k) :
    s ≫ p ≫ g = k := by
  rw [hs, hp, hg]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, hu]
  exact hk

/-- Target-factorization and naturality equations determine the full coordinate composite. -/
theorem partialTotalTargetCoordinateEq
    {D : Type*} [Category D] {X A B C₀ Y : D}
    {map : X ⟶ A} {t : A ⟶ Y} {fac : A ⟶ B} {post : B ⟶ Y}
    {fac₀ : X ⟶ C₀} {bridge : C₀ ⟶ B} {target : C₀ ⟶ Y}
    (ht : t = fac ≫ post) (hnat : map ≫ fac = fac₀ ≫ bridge)
    (hc : bridge ≫ post = target) : map ≫ t = fac₀ ≫ target := by
  rw [ht, ← Category.assoc, hnat, Category.assoc, hc]

/--
Source and target factorizations reduce a conjugated differential to its normalized composite.
-/
theorem partialTotalConjugateCoordinatesEq
    {D : Type*} [Category D] {X A B C₀ Y U V S T : D}
    {a : X ⟶ A} {b : A ⟶ B} {c : B ⟶ C₀} {d : C₀ ⟶ Y}
    {u : B ⟶ U} {delta delta₀ : U ⟶ V} {v : V ⟶ C₀}
    {s₀ : X ⟶ S} {s₁ : S ⟶ U} {t₀ : V ⟶ T} {t₁ : T ⟶ Y}
    {k : X ⟶ Y}
    (hc : c = u ≫ delta ≫ v) (hs : a ≫ b ≫ u = s₀ ≫ s₁)
    (ht : v ≫ d = t₀ ≫ t₁) (hdelta : delta = delta₀)
    (hk : s₀ ≫ s₁ ≫ delta₀ ≫ t₀ ≫ t₁ = k) :
    a ≫ b ≫ c ≫ d = k := by
  rw [hc, hdelta]
  simp only [Category.assoc]
  rw [reassoc_of% hs, ht]
  exact hk

/-- The sevenfold coordinate composite has the stated reassociation. -/
theorem partialTotalSevenReassoc
    {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : D}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄)
    (e : X₄ ⟶ X₅) (f : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) :
    (a ≫ b) ≫ (c ≫ d) ≫ e ≫ (f ≫ g) = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g := by
  simp only [Category.assoc]

/-- A signed coordinate square transports the given equality of morphisms. -/
theorem partialTotalSignedCoordinateSquare
    {D : Type*} [Category D] [Preadditive D] [Linear ℤ D]
    {A₀ A₁ B₀ B₁ C₀ C₁ : D}
    (u : ℤˣ) (h : A₀ ⟶ A₁) (e₀ : A₀ ≅ B₀) (e₁ : A₁ ≅ B₁)
    (r₀ : B₀ ⟶ C₀) (r₁ : B₁ ⟶ C₁) (f : B₀ ⟶ B₁) (g : C₀ ⟶ C₁)
    (hh : h ≫ e₁.hom = u • (e₀.hom ≫ f)) (hf : f ≫ r₁ = r₀ ≫ g) :
    h ≫ (e₁.hom ≫ r₁) = (e₀.hom ≫ r₀) ≫ (u • g) := by
  calc
    h ≫ (e₁.hom ≫ r₁) = (u • (e₀.hom ≫ f)) ≫ r₁ := by
      rw [← Category.assoc, hh]
    _ = u • ((e₀.hom ≫ f) ≫ r₁) := by
      change ((u : ℤ) • (e₀.hom ≫ f)) ≫ r₁ =
        (u : ℤ) • ((e₀.hom ≫ f) ≫ r₁)
      exact Preadditive.zsmul_comp (f := e₀.hom ≫ f) (g := r₁) (u : ℤ)
    _ = u • ((e₀.hom ≫ r₀) ≫ g) := by
      congr 1
      rw [Category.assoc, hf, ← Category.assoc]
    _ = (e₀.hom ≫ r₀) ≫ (u • g) := by
      change (u : ℤ) • ((e₀.hom ≫ r₀) ≫ g) =
        (e₀.hom ≫ r₀) ≫ ((u : ℤ) • g)
      exact (Preadditive.comp_zsmul (f := e₀.hom ≫ r₀) (g := g) (u : ℤ)).symm

/-- An isomorphism coordinate preserves the stated commuting composite. -/
theorem partialTotalIsoCoordinateComm
    {D : Type*} [Category D] {A₀ A₁ B₀ B₁ C₀ C₁ : D}
    (e₀ : A₀ ≅ B₀) (e₁ : A₁ ≅ B₁) (r₀ : B₀ ≅ C₀) (r₁ : B₁ ≅ C₁)
    (f : B₀ ⟶ B₁) (g : C₀ ⟶ C₁) (h : f ≫ r₁.hom = r₀.hom ≫ g) :
    (e₀.hom ≫ r₀.hom) ≫ g =
      (e₀.hom ≫ f ≫ e₁.inv) ≫ (e₁.hom ≫ r₁.hom) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun k : B₀ ⟶ C₁ => e₀.hom ≫ k) h.symm

/-- The specified cone coordinates cancel from the middle of a composite. -/
theorem partialTotalConeCoordinateCollapse
    {D : Type*} [Category D] {A B C₀ D₀ E F G H : D}
    (a : A ⟶ B) (b : B ⟶ C₀) (z : C₀ ⟶ D₀) (t : D₀ ⟶ H)
    (dT : D₀ ⟶ G) (r₀ : G ⟶ H) (s : C₀ ⟶ F) (g : F ⟶ G)
    (dR : C₀ ⟶ E) (δR : E ⟶ F) (dS : B ⟶ E) (r₁ : A ⟶ E)
    (ht : t = dT ≫ r₀) (hz : z ≫ dT = s ≫ g) (hs : s = dR ≫ δR)
    (hb : b ≫ dR = dS) (ha : a ≫ dS = r₁) :
    a ≫ b ≫ z ≫ t = r₁ ≫ δR ≫ g ≫ r₀ := by
  rw [ht]
  rw [reassoc_of% hz, hs]
  simp only [Category.assoc]
  rw [reassoc_of% hb, reassoc_of% ha]

/-- Unfolding a threefold middle composite preserves its equality. -/
theorem partialTotalUnfoldMiddleThreeEq
    {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : D}
    {f₀ : X₀ ⟶ X₁} {f₁ : X₁ ⟶ X₂} {f₂ : X₂ ⟶ X₃}
    {f₃ : X₃ ⟶ X₄} {f₄ : X₄ ⟶ X₅} {f₅ : X₅ ⟶ X₆} {k : X₀ ⟶ X₆}
    (h : f₀ ≫ f₁ ≫ (f₂ ≫ f₃ ≫ f₄) ≫ f₅ = k) :
    f₀ ≫ f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = k := by
  simpa only [Category.assoc] using h


end PartialTotalSecondPageInternal

end HomologicalComplex₂

end
