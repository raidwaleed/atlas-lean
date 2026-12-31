/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryCharts
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryFamilyCharts
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryAffineSections
public import MathlibExt.AlgebraicGeometry.GeometricPerfectChartSite

/-!
# A single conservative affine chart

The epimorphic affine chart in the quasi-compactness assumption becomes a surjection of
schemes over every other chart. Hence restriction to this one chart is faithful on modules.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open Restriction

universe u

section Atlas

variable {X : SourceSpace.{u}} {U : EtaleChart X} (hU : Epi U.map) (W : EtaleChart X)

include hU in
/- If `U.map` is an epimorphism, the fibre product with `U` maps onto `W`. -/
theorem atlas_surjective (P : SchemeFibreModel W.map U.map) : Surjective P.fst := by
  let J := Scheme.fppfTopology.{u}
  let y := J.uliftYonedaEquiv.{u + 1} W.map
  have h : Presheaf.IsLocallySurjective J U.map.hom :=
    (Sheaf.isLocallySurjective_iff_epi U.map).2 hU
  have hs := Presheaf.imageSieve_mem J U.map.hom y
  have hj : J ≤ Scheme.grothendieckTopology (@Flat) :=
    Precoverage.toGrothendieck_mono (Scheme.fppfPrecoverage_eq_inf.le.trans inf_le_left)
  obtain ⟨V, hV⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Flat)).1 (hj _ hs)
  constructor
  intro w
  obtain ⟨i, z, hz⟩ := V.exists_eq w
  obtain ⟨a, ha⟩ := hV _ (V.f i) ⟨i⟩
  have he : represented.map (V.f i) ≫ W.map = represented.map a.down ≫ U.map := by
    apply J.uliftYonedaEquiv.{u + 1}.injective
    refine (J.uliftYonedaEquiv_naturality W.map (V.f i)).symm.trans ?_
    exact ha.symm
  let b := P.lift _ _ he
  have hb : b ≫ P.fst = V.f i := P.lift_fst _ _ he
  refine ⟨b z, ?_⟩
  change (b ≫ P.fst) z = w
  rw [hb, hz]

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O)

include C hU in
/- The counits of `siteAdj` generate a covering sieve of `W`. -/
theorem atlas_cover :
    let R := C.chart _ U
    Sieve.ofArrows (fun _ : Unit => R.reindex.obj (target (U := U) W))
      (fun _ => (siteAdj R).counit.app W) ∈ smallEtaleTopology X W := by
  let R := C.chart _ U
  let V := target (U := U) W
  let g := (siteAdj R).counit.app W
  have hg : Surjective g.schemeMap := by
    let P := (fiber (U := U) W).choose
    have := atlas_surjective hU W P
    unfold g
    rw [siteAdj_counit]
    change Surjective (down R V ≫ 𝟙 _ ≫ P.fst)
    rw [Category.id_comp]
    infer_instance
  have he := ChartHom.etale g
  apply base_cover (C.chart _ W)
  let B := g.schemeMap.cover (P := @Etale) he
  apply Scheme.mem_grothendieckTopology_iff.2
  refine ⟨B, ?_⟩
  rintro _ _ ⟨i⟩
  exact ⟨R.reindex.obj V, g, 𝟙 _, (Sieve.mem_ofArrows_iff _ _ g).2
    ⟨(), 𝟙 _, (Category.id_comp _).symm⟩, (Category.id_comp _).symm⟩

include hU in
/- Restriction to a covering chart is faithful. -/
theorem atlas_faithful : (chartModuleRestriction (C.chart _ U)).Faithful :=
  (grothendieckOfEpiChart C U).1

end Atlas

/- The family space has an étale atlas by an affine scheme. -/
theorem exists_atlas (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D) :
    ∃ (S : CommRingCat.{u}) (f : represented.obj (Spec S) ⟶ (familySpace D B.test).sheaf),
      IsRepresentablyEtale f ∧ Epi f := by
  have : IsAffine B.test.scheme := by rw [B.scheme_eq]; infer_instance
  obtain ⟨U, hU, e⟩ := D.quasiCompact B.test.scheme B.test.map
  let i := U.scheme.isoSpec.inv
  refine ⟨_, represented.map i ≫ U.map, EtaleChart.etale_precomp U i, ?_⟩
  infer_instance

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
