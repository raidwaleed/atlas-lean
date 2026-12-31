/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.FineSaturated
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.GlobalCharts
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModels

/-!
# Small charts and maps to spectra of monoid algebras

A scheme morphism to the spectrum of `ℤ[P]` is a homomorphism from `P` to the regular functions.
Small charts are the homomorphisms to the global sections that are charts at every geometric
point, and chart morphisms are the homomorphisms compatible with the pullback of global sections.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts NativeKummerFlatModels

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

section MonoidScheme

variable {P Q : CommMonCat.{0}}

/- The regular function on the spectrum of `ℤ[P]` given by an element of `P`. -/
def monomial (p : P) : Γ(monoidScheme P, ⊤) :=
  (Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ P))).inv (MonoidAlgebra.of ℤ P p)

/- The morphism to the spectrum of `ℤ[P]` given by a homomorphism from `P`. -/
def toMonoidScheme {T : Scheme.{0}} (a : P →* Γ(T, ⊤)) : T ⟶ monoidScheme P :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MonoidAlgebra.lift ℤ Γ(T, ⊤) P a).toRingHom)

theorem toMonoidScheme_appTop {T : Scheme.{0}} (a : P →* Γ(T, ⊤)) (p : P) :
    (toMonoidScheme a).appTop (monomial p) = a p := by
  let r : CommRingCat.of (MonoidAlgebra ℤ P) ⟶ Γ(T, ⊤) :=
    CommRingCat.ofHom (MonoidAlgebra.lift ℤ Γ(T, ⊤) P a).toRingHom
  have h : (Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ P))).inv ≫ (toMonoidScheme a).appTop = r := by
    change _ ≫ (T.toSpecΓ ≫ Spec.map r).appTop = r
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality]
    simp
  have h₁ : (toMonoidScheme a).appTop (monomial p) = r (MonoidAlgebra.of ℤ P p) := by
    rw [← h, CommRingCat.comp_apply]
    rfl
  rw [h₁]
  exact MonoidAlgebra.lift_of (R := ℤ) (A := Γ(T, ⊤)) a p

/- Morphisms to the spectrum of `ℤ[P]` are determined by the pullbacks of the elements of `P`. -/
theorem monoidScheme_hom_ext {T : Scheme.{0}} {g h : T ⟶ monoidScheme P}
    (e : ∀ p : P, g.appTop (monomial p) = h.appTop (monomial p)) : g = h := by
  have : IsAffine (monoidScheme P) := inferInstanceAs (IsAffine (Spec _))
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ P))).inv]
  apply CommRingCat.hom_ext
  apply MonoidAlgebra.ringHom_ext
  · intro n
    have h₁ : (MonoidAlgebra.single 1 n : MonoidAlgebra ℤ P) = (n : MonoidAlgebra ℤ P) :=
      (MonoidAlgebra.intCast_def n).symm
    rw [h₁, map_intCast, map_intCast]
  · intro p
    exact e p

theorem monoidSchemeMap_appTop (a : P →* Q) (p : P) :
    (monoidSchemeMap a).appTop (monomial p) = monomial (a p) := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (monoidRingMap a))
  refine (ConcreteCategory.congr_hom h (MonoidAlgebra.of ℤ P p)).symm.trans ?_
  refine congrArg (Scheme.ΓSpecIso (.of (MonoidAlgebra ℤ Q))).inv ?_
  exact MonoidAlgebra.lift_of (R := ℤ) (A := MonoidAlgebra ℤ Q) ((MonoidAlgebra.of ℤ Q).comp a) p

end MonoidScheme

section SmallChart

variable (D : RegularSectionComparisons) {X Y : LogScheme.{0}}

/- The homomorphism from the monoid of a small chart to the global sections. -/
def chartHom (C : SmallChart X) : C.monoid →* GlobalSections X :=
  (logGenerator C).hom.comp (MulEquiv.ulift.symm : C.monoid ≃* ULift.{1} C.monoid).toMonoidHom

theorem isChartOver_logGenerator (C : SmallChart X) : IsChartOver (logGenerator C) :=
  isChartOver_chartSections C.chart

theorem schemeMap_appTop (C : SmallChart X) (p : C.monoid) :
    (schemeMap D C).appTop (monomial p) = globalValue D X (chartHom C p) :=
  toMonoidScheme_appTop (coefficientMap D C) p

/- A homomorphism from a small monoid to the global sections, with the source lifted to the
universe of the sections. -/
abbrev liftHom {P : CommMonCat.{0}} (φ : P →* GlobalSections X) :
    liftedMonoid P ⟶ GlobalSections X :=
  CommMonCat.ofHom (φ.comp (MulEquiv.ulift : ULift.{1} P ≃* P).toMonoidHom)

/- The small chart given by a homomorphism from a fine monoid to the global sections that is a
chart at every geometric point. -/
def smallChartOf (P : CommMonCat.{0}) (hP : IsFineMonoid (liftedMonoid P))
    (φ : P →* GlobalSections X) (h : IsChartOver (liftHom φ)) : SmallChart X :=
  ⟨P, hP, (exists_chart _ h).choose⟩

theorem chartHom_smallChartOf (P : CommMonCat.{0}) (hP : IsFineMonoid (liftedMonoid P))
    (φ : P →* GlobalSections X) (h : IsChartOver (liftHom φ)) (p : P) :
    chartHom (smallChartOf P hP φ h) p = φ p :=
  ConcreteCategory.congr_hom (exists_chart _ h).choose_spec (ULift.up p)

theorem isFineMonoid_liftedMonoid_iff (P : CommMonCat.{0}) :
    IsFineMonoid (liftedMonoid P) ↔ IsCancelMul P ∧ IsMulFG P := by
  let e : ULift.{1} P ≃* P := MulEquiv.ulift
  constructor
  · rintro ⟨h₁, h₂⟩
    have : IsCancelMul (ULift.{1} P) := isIntegralMonoid_iff.mp h₁
    have : IsMulFG (ULift.{1} P) := h₂
    exact ⟨e.symm.injective.isCancelMul _ e.symm.map_mul,
      IsMulFG.of_surjective e.toMonoidHom e.surjective⟩
  · rintro ⟨_, _⟩
    exact ⟨isIntegralMonoid_iff.mpr (e.injective.isCancelMul _ e.map_mul),
      IsMulFG.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

theorem hasRoots_liftedMonoid {P : CommMonCat.{0}} (h : HasRoots P) :
    HasRoots (liftedMonoid P) := by
  rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ n hn e
  obtain ⟨w, hw⟩ := h x y z n hn (congrArg ULift.down e)
  exact ⟨⟨w⟩, congrArg ULift.up hw⟩

end SmallChart

section ChartMorphism

variable (D : RegularSectionComparisons) {X Y : LogScheme.{0}}
  {f : EtaleLogSchemes.Hom X Y} {CX : SmallChart X} {CY : SmallChart Y}

theorem chartMorphism_globalPull (A : ChartMorphism D f CX CY)
    (p : CY.monoid) :
    globalPull f (chartHom CY p) = chartHom CX (A.monoidMap p) :=
  A.log_generators p

/- A homomorphism of the monoids of two charts that is compatible with the pullback of global
sections is a chart morphism. -/
def chartMorphismOfGlobalPull (a : CY.monoid →* CX.monoid)
    (h : ∀ p, globalPull f (chartHom CY p) = chartHom CX (a p)) : ChartMorphism D f CX CY where
  monoidMap := a
  log_generators := h
  square := by
    apply monoidScheme_hom_ext
    intro p
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, schemeMap_appTop, monoidSchemeMap_appTop, schemeMap_appTop, ← h,
      globalValue_globalPull]

end ChartMorphism

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
