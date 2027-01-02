/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasTuples
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasTrace

/-!
# Equalizer idempotents on an atlas

A pair of maps to the chart need not be maps over any particular affine base. Pairing
each map with the same reference map instead gives two arrows over the chart to its
self-intersection. The equalizer idempotent for this affine étale morphism then tests
whether the original two arrows agree after any further affine base change.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open Algebra.FormallyUnramified
open scoped AlgebraicGeometry

universe u

section Algebra

variable {R S D : Type u} [CommRing R] [CommRing S] [CommRing D] (p : R →+* S)
    (hp : p.Etale) (a b : S →+* D) (e : a.comp p = b.comp p)

include hp e in
private theorem equalizer_exists : ∃ d : D, IsIdempotentElem d ∧
    ∀ (A : Type u) [CommRing A] (f : D →+* A), f d = 1 ↔ f.comp a = f.comp b := by
  let := p.toAlgebra
  have h := hp.toAlgebra
  let := (a.comp p).toAlgebra
  let g : S →ₐ[R] D := { toRingHom := a, commutes' := fun _ => rfl }
  let g' : S →ₐ[R] D := { toRingHom := b, commutes' := fun x => congrArg (fun t => t x) e.symm }
  refine ⟨equalizerIdempotent g g', isIdempotentElem_equalizerIdempotent g g', ?_⟩
  intro A _ f
  let := (f.comp (a.comp p)).toAlgebra
  let q : D →ₐ[R] A := { toRingHom := f, commutes' := fun _ => rfl }
  change q (equalizerIdempotent g g') = 1 ↔ _
  rw [map_equalizerIdempotent, equalizerIdempotent_eq_one_iff]
  exact ⟨fun h => congrArg AlgHom.toRingHom h,
    fun h => AlgHom.ext fun x => congrArg (fun t => t x) h⟩

end Algebra

section Scheme

variable {X Y Z : Scheme.{u}} (p : X ⟶ Y) [IsAffine X] [IsAffine Y] [Etale p]
    (a b : Z ⟶ X) (e : a ≫ p = b ≫ p)

include e in
private theorem relative_equalizer : ∃ d : Γ(Z, ⊤), IsIdempotentElem d ∧
    ∀ {T : Scheme.{u}} (f : T ⟶ Z), f.appTop.hom d = 1 ↔ f ≫ a = f ≫ b := by
  have h : p.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) p inferInstance
  have he : a.appTop.hom.comp p.appTop.hom = b.appTop.hom.comp p.appTop.hom := by
    have h' := congrArg Scheme.Hom.appTop e
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h'
    exact congrArg CommRingCat.Hom.hom h'
  obtain ⟨d, hd, eq⟩ := equalizer_exists p.appTop.hom h a.appTop.hom b.appTop.hom he
  refine ⟨d, hd, fun {T} f => ?_⟩
  rw [eq]
  have iff' : f ≫ a = f ≫ b ↔ (f ≫ a).appTop = (f ≫ b).appTop :=
    ⟨congrArg Scheme.Hom.appTop, ext_of_isAffine⟩
  rw [iff', Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  exact ⟨fun h => by ext x; exact congrArg (fun φ => φ x) h, congrArg CommRingCat.Hom.hom⟩

end Scheme

variable {X : SourceSpace.{u}} {U W : EtaleChart X} [IsAffine U.scheme] [IsAffine (pair U U).scheme]

/- Two maps of charts agree exactly where a certain idempotent `d` is equal to `1`. -/
theorem chart_equalizer (a b : W ⟶ U) : ∃ d : Γ(W.scheme, ⊤), IsIdempotentElem d ∧
    ∀ {T : Scheme.{u}} (f : T ⟶ W.scheme), f.appTop.hom d = 1 ↔ f ≫ a.schemeMap = f ≫
      b.schemeMap := by
  let p := (snd U U).schemeMap
  have h : Etale p := ChartHom.etale (snd U U)
  have e₁ (x : W ⟶ U) : (pairing x a).schemeMap ≫ (fst U U).schemeMap = x.schemeMap :=
    congrArg ChartHom.schemeMap (pairing_fst x a)
  have e₂ (x : W ⟶ U) : (pairing x a).schemeMap ≫ p = a.schemeMap :=
    congrArg ChartHom.schemeMap (pairing_snd x a)
  obtain ⟨d, hd, eq⟩ := relative_equalizer p (pairing a a).schemeMap (pairing b a).schemeMap
    ((e₂ a).trans (e₂ b).symm)
  refine ⟨d, hd, fun {T} f => ?_⟩
  rw [eq]
  constructor
  · intro hx
    rw [← e₁ a, ← e₁ b, ← Category.assoc, ← Category.assoc, hx]
  · intro hx
    apply pair_ext
    · rw [Category.assoc, Category.assoc, e₁, e₁, hx]
    · change _ ≫ p = _ ≫ p
      rw [Category.assoc, Category.assoc, e₂, e₂]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
