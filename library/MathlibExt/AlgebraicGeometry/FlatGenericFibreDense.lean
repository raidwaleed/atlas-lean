/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import MathlibExt.RingTheory.DiscreteValuationRing.LocalizationAway

/-!
# The generic fibre of a flat scheme over a domain is dense

Let `R` be a domain with fraction field `K` and let `f : X ⟶ Spec R` be flat. The generic fibre
`X_K = X ×_{Spec R} Spec K`, with its projection `X_K ⟶ X`, is scheme-theoretically dense in `X`:
the projection is scheme-theoretically dominant, so it is injective on sections over every open of
`X`, and it is dominant. Topologically, the fibre of `f` over the generic point of `Spec R` is dense
in `X`; for this it suffices that `Spec R` be irreducible, a domain being the special case. When
`R` is a discrete valuation ring, the projection `X_K ⟶ X` is moreover an open
immersion.

The proof: `Spec K ⟶ Spec R` hits the generic point of the integral scheme `Spec R`, so it is
dominant and hence scheme-theoretically dominant (`Spec R` is reduced); scheme-theoretic dominance
of a quasi-compact morphism is preserved by flat base change
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.pullbackFst`, Stacks Lemma 29.26.15, Tag 081H).

## Main results

* `AlgebraicGeometry.range_specMap_algebraMap_fractionRing`: `Spec K ⟶ Spec R` has image the
  generic point.
* `AlgebraicGeometry.isSchemeTheoreticallyDominant_pullback_fst_fractionRing`: `X_K ⟶ X` is
  scheme-theoretically dominant.
* `AlgebraicGeometry.dense_preimage_genericPoint_of_flat`: for `Spec R` irreducible, the fibre of
  `f` over the generic point of `Spec R` is dense in `X` (flat morphisms are generalizing).
* `AlgebraicGeometry.isOpenImmersion_and_isSchemeTheoreticallyDominant_pullback_fst`: for `R` a
  discrete valuation ring, `X_K ⟶ X` is a scheme-theoretically dominant open immersion (hence
  dominant, and injective on sections over every open: Mathlib's instance for quasi-compact
  morphisms and `Scheme.Hom.app_injective`). Its proof uses that the fraction field of a
  discrete valuation ring is its localization away from a uniformizer
  (`IsDiscreteValuationRing.isLocalization_away_of_irreducible`).

## References

* B. Conrad, *Minimal models for elliptic curves*, notes (version of 21 November 2015),
  Example 2.5, p. 2: the density step in its argument ("`R`-flatness forces the `K`-fibers to be
  dense"), strengthened here to scheme-theoretic density.
* The Stacks project, Lemma 31.14.4 (Tag 07ZU) and Lemma 29.26.15 (Tag 081H).
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

section FractionRing

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- For a domain `R` with fraction field `K`, the morphism `Spec K ⟶ Spec R` sends the point of
`Spec K` to the generic point of `Spec R`. (`[IsDomain R]` follows from `[IsFractionRing R K]`; it
is taken as an instance argument only because the statement's `genericPoint (Spec R)` needs it.) -/
theorem specMap_algebraMap_fractionRing_apply [IsDomain R] (y : Spec (CommRingCat.of K)) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) y = genericPoint (Spec (CommRingCat.of R)) := by
  have : IsDomain (CommRingCat.of R) := ‹_›
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  have hy : (y : PrimeSpectrum K).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime _ _ _ (PrimeSpectrum.isPrime (y : PrimeSpectrum K))
  have e : ((Spec.map (CommRingCat.ofHom (algebraMap R K))) y).asIdeal =
      Ideal.comap (CommRingCat.ofHom (algebraMap R K)).hom y.asIdeal :=
    Submodule.toSubMulAction_inj.mp rfl
  rw [e, hy, CommRingCat.hom_ofHom, PrimeSpectrum.asIdeal_bot]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)

/-- For a domain `R` with fraction field `K`, the image of `Spec K ⟶ Spec R` is the generic
point of `Spec R`. (`[IsDomain R]` follows from `[IsFractionRing R K]`; it is taken as an instance
argument only because the statement's `genericPoint (Spec R)` needs it.) -/
theorem range_specMap_algebraMap_fractionRing [IsDomain R] :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      {genericPoint (Spec (CommRingCat.of R))} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact specMap_algebraMap_fractionRing_apply K y
  · rintro rfl
    obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
    exact ⟨y, specMap_algebraMap_fractionRing_apply K y⟩

/-- For a ring `R` with fraction field `K` (`R` is then a domain), the morphism
`Spec K ⟶ Spec R` is dominant. -/
instance isDominant_specMap_algebraMap_fractionRing :
    IsDominant (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  have : IsDomain (CommRingCat.of R) := ‹_›
  refine ⟨?_⟩
  rw [DenseRange, range_specMap_algebraMap_fractionRing, Dense, ← Set.eq_univ_iff_forall]
  exact genericPoint_spec _

/-- Let `R` be a ring with fraction field `K` (so `R` is a domain) and `f : X ⟶ Spec R` a flat
morphism. Then the projection `X ×_{Spec R} Spec K ⟶ X` from the generic fibre is
scheme-theoretically dominant: its kernel ideal sheaf is zero, i.e. its scheme-theoretic image is
all of `X`.

This is the density step in the argument of B. Conrad, *Minimal models for elliptic curves*,
Example 2.5, p. 2 ("`R`-flatness forces the `K`-fibers to be dense"), strengthened to
scheme-theoretic density, proved as in Stacks Lemma 31.14.4 (Tag 07ZU)
and Lemma 29.26.15 (Tag 081H); the latter is Mathlib's
`AlgebraicGeometry.IsSchemeTheoreticallyDominant.pullbackFst`. The source states it for `R` a
discrete valuation ring; here `R` is any domain. For a discrete valuation ring the projection is a
quasi-compact open immersion (`isOpenImmersion_and_isSchemeTheoreticallyDominant_pullback_fst`),
for which scheme-theoretic dominance is the scheme-theoretic density of the source. -/
theorem isSchemeTheoreticallyDominant_pullback_fst_fractionRing {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    IsSchemeTheoreticallyDominant
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  have : IsDomain (CommRingCat.of R) := ‹_›
  have := isDominant_specMap_algebraMap_fractionRing (R := R) K
  have := IsSchemeTheoreticallyDominant.of_isDominant
    (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  exact IsSchemeTheoreticallyDominant.pullbackFst _ _

end FractionRing

/-- Let `R` be a ring whose spectrum is irreducible and `f : X ⟶ Spec R` a flat morphism. Then
the fibre of `f` over the generic point of `Spec R` is dense in `X`: flat morphisms are
generalizing, so every point of `X` is a specialization of a point over the generic point.

This is the topological form of the density step in the argument of B. Conrad, *Minimal models
for elliptic curves*, Example 2.5, p. 2 (stated there for `R` a discrete valuation ring); that case,
and more generally the case of a domain `R`, is the special case. -/
theorem dense_preimage_genericPoint_of_flat {R : Type u} [CommRing R]
    [IrreducibleSpace (Spec (CommRingCat.of R))]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    Dense (f ⁻¹' {genericPoint (Spec (CommRingCat.of R))}) := by
  intro x
  obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f (genericPoint_specializes (f x))
  exact closure_mono (Set.singleton_subset_iff.mpr hfx') (specializes_iff_mem_closure.mp hx')

/-- Let `R` be a discrete valuation ring with fraction field `K` and `f : X ⟶ Spec R` a flat
morphism. Then the projection `X ×_{Spec R} Spec K ⟶ X` from the generic fibre is an open
immersion which is scheme-theoretically dominant: the generic fibre is a scheme-theoretically
dense open subscheme of `X`. (It is then dominant, and injective on sections over every open, by
Mathlib's instance for quasi-compact morphisms and `Scheme.Hom.app_injective`.)

This is the density step in the argument of B. Conrad, *Minimal models for elliptic curves*,
Example 2.5, p. 2, strengthened to scheme-theoretic density, with the proof of Stacks
Lemma 31.14.4 (Tag 07ZU) and Lemma 29.26.15 (Tag 081H). Scheme-theoretic density is expressed by
Mathlib's `IsSchemeTheoreticallyDominant` (zero kernel ideal sheaf). -/
theorem isOpenImmersion_and_isSchemeTheoreticallyDominant_pullback_fst {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    IsOpenImmersion (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      IsSchemeTheoreticallyDominant
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := IsDiscreteValuationRing.isLocalization_away_of_irreducible K hϖ
  have := IsOpenImmersion.of_isLocalization (S := K) ϖ
  exact ⟨inferInstance, isSchemeTheoreticallyDominant_pullback_fst_fractionRing K f⟩

end AlgebraicGeometry
