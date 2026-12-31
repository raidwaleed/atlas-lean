/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EtaleChartPullbacks
public import MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
public import MathlibExt.AlgebraicGeometry.SpaceFamilyCartesianCharts

/-!
# Source charts and direct images along an ordinary family map

Pullback of source charts, direct image of modules, and detection on affine source charts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Pulling source charts through an ordinary family map

The chart over a new family is given by a scheme pullback. Its represented sheaf makes a
cartesian square over the original family, so it is again representably étale. This gives a
functor on the actual chart categories, compatible with the structural maps and the projection.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

universe u

/- Represented sheaves send fibre products of schemes to cartesian squares. -/
theorem represented_cartesian {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (represented.map (pullback.fst f g)) (represented.map (pullback.snd f g))
      (represented.map f) (represented.map g) := by
  refine IsPullback.of_map (sheafToPresheaf Scheme.fppfTopology (Type (u+1)))
    (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]) ?_
  exact ((IsPullback.of_hasPullback f g).map yoneda).map
    ((Functor.whiskeringRight Scheme.{u}ᵒᵖ _ _).obj uliftFunctor.{u+1,u})

private def model_of_cartesian {F : FppfSheaf.{u}} {U V W : Scheme.{u}}
    {a : represented.obj U ⟶ F} {b : represented.obj V ⟶ F} (p : W ⟶ U) (q : W ⟶ V)
    (h : IsPullback (represented.map p) (represented.map q) a b) : SchemeFibreModel a b where
  scheme := W
  fst := p
  snd := q
  commutes := h.w
  comparison_iso := by
    have he : (SchemeFibreSquare.mk W p q h.w).comparison = h.isoPullback.hom := by
      apply pullback.hom_ext <;> simp [SchemeFibreSquare.comparison]
    rw [he]
    infer_instance

/- A base change of a representably étale map is representably étale. -/
theorem base_etale {X Y : SourceSpace.{u}} (f : X ⟶ Y) {V U : Scheme.{u}}
    (a : represented.obj V ⟶ X.sheaf) (b : represented.obj U ⟶ Y.sheaf) (p : V ⟶ U)
    (hb : IsRepresentablyEtale b)
    (h : IsPullback (represented.map p) a b (sheafMap f)) : IsRepresentablyEtale a := by
  intro W g
  obtain ⟨P, hP⟩ := hb W (g ≫ sheafMap f)
  let q := represented.preimage (h.lift (represented.map P.fst) (represented.map P.snd ≫ g)
    (by rw [Category.assoc]; exact P.commutes))
  have hf : represented.map q ≫ represented.map p = represented.map P.fst := by
    unfold q; rw [Functor.map_preimage, IsPullback.lift_fst]
  have hs : represented.map q ≫ a = represented.map P.snd ≫ g := by
    unfold q; rw [Functor.map_preimage, IsPullback.lift_snd]
  have hg : IsPullback (represented.map q) (represented.map P.snd) a g :=
    IsPullback.of_right (by rw [hf]; exact P.isPullback) hs h
  exact ⟨model_of_cartesian q P.snd hg, hP⟩

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)

variable (U : EtaleChart (familySpace D T))

/- The structure map of the chart `U` over the base of the family. -/
abbrev structural := chartStructuralMap (familyProjection D T) U

/- The scheme of the chart `U` pulled back along `f`. -/
abbrev chartScheme := pullback (structural U) f.schemeMap

/- The projection of the pulled-back chart to the chart `U`. -/
abbrev projection : chartScheme f U ⟶ U.scheme := pullback.fst _ _

/- The projection of the pulled-back chart to `T'`. -/
abbrev other : chartScheme f U ⟶ T'.scheme := pullback.snd _ _

/- The map from the scheme of the pulled-back chart to the pulled-back space. -/
def chartMap : represented.obj (chartScheme f U) ⟶ (familySpace D T').sheaf :=
  (SpaceFamily.familySquare f).flip.lift (represented.map (projection f U) ≫ U.map)
    (represented.map (other f U))
    (by
    rw [Category.assoc, ← chartStructuralMap_normalized, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg represented.map (pullback.condition (f := structural U) (g := f.schemeMap)))

/- The pulled-back chart forms a cartesian square with `U`. -/
theorem chart_cartesian : IsPullback (represented.map (projection f U)) (chartMap f U)
    U.map (sheafMap (familyMap f)) := by
  refine IsPullback.of_bot ?_ (by rw [chartMap, IsPullback.lift_fst])
    (SpaceFamily.familySquare f).flip
  rw [chartMap, IsPullback.lift_snd, ← chartStructuralMap_normalized]
  exact represented_cartesian (structural U) f.schemeMap

/- The pullback of the chart `U` along `f`, as a chart. -/
def chart : EtaleChart (familySpace D T') where
  scheme := chartScheme f U
  map := chartMap f U
  etale := base_etale (familyMap f) _ _ _ U.etale (chart_cartesian f U)

/- The map of the pulled-back chart commutes with the projection to `U`. -/
theorem chart_commutes : (chart f U).map ≫ sheafMap (familyMap f) =
    represented.map (projection f U) ≫ U.map := (chart_cartesian f U).w.symm

variable {U} {V : EtaleChart (familySpace D T)} {X : EtaleChart (familySpace D T')}

/- The map to the pulled-back chart given by a map to the chart `U` over `f`. -/
def lift (h : X.scheme ⟶ U.scheme)
    (e : X.map ≫ sheafMap (familyMap f) = represented.map h ≫ U.map) : X ⟶ chart f U where
  schemeMap := represented.preimage ((chart_cartesian f U).lift (represented.map h) X.map e.symm)
  commutes := by rw [Functor.map_preimage]; exact (chart_cartesian f U).lift_snd _ _ _

/- The map `lift f h e` followed by the projection is `h`. -/
@[reassoc]
theorem lift_projection (h : X.scheme ⟶ U.scheme)
    (e : X.map ≫ sheafMap (familyMap f) = represented.map h ≫ U.map) :
    (lift f h e).schemeMap ≫ projection f U = h := by
  apply represented.map_injective
  rw [Functor.map_comp, lift, Functor.map_preimage, IsPullback.lift_fst]

/- Maps to the pulled-back chart are equal if their projections to `U` are. -/
theorem lift_unique (a b : X ⟶ chart f U)
    (h : a.schemeMap ≫ projection f U = b.schemeMap ≫ projection f U) : a = b := by
  have he : a.schemeMap = b.schemeMap := by
    apply represented.map_injective
    refine (chart_cartesian f U).hom_ext ?_ (a.commutes.trans b.commutes.symm)
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  exact ChartHom.ext he

/- The map of pulled-back charts induced by a map of charts. -/
def map (h : U ⟶ V) : chart f U ⟶ chart f V :=
  lift f (projection f U ≫ h.schemeMap) (by
    rw [chart_commutes, Functor.map_comp, Category.assoc, h.commutes])

/- The map of pulled-back charts commutes with the projections. -/
@[reassoc]
theorem map_projection (h : U ⟶ V) :
    (map f h).schemeMap ≫ projection f V = projection f U ≫ h.schemeMap :=
  lift_projection f _ _

/- The base change of charts along `f`, as a functor. -/
def baseChange : EtaleChart (familySpace D T) ⥤ EtaleChart (familySpace D T') where
  obj := chart f
  map := map f
  map_id U := by
    apply lift_unique
    rw [map_projection]
    change projection f U ≫ 𝟙 U.scheme = 𝟙 _ ≫ _
    simp
  map_comp {U V W} a b := by
    apply lift_unique
    rw [map_projection]
    change projection f U ≫ a.schemeMap ≫ b.schemeMap =
      ((map f a).schemeMap ≫ (map f b).schemeMap) ≫ projection f W
    rw [Category.assoc, map_projection, ← Category.assoc, ← Category.assoc, map_projection]

/- The pullback square of the chart `U` along `f`. -/
def square (U : EtaleChart (familySpace D T)) : PullbackChart (familyMap f) where
  source := chart f U
  target := U
  schemeMap := projection f U
  commutes := chart_commutes f U

private def squareMap (h : U ⟶ V) : PullbackChartHom (square f U) (square f V) where
  source := map f h
  target := h
  commutes := map_projection f h

/- The map from a pullback square to the chosen one. -/
def comparison (P : PullbackChart (familyMap f)) : PullbackChartHom P (square f P.target) where
  source := lift f P.schemeMap P.commutes
  target := 𝟙 _
  commutes := (lift_projection f _ _).trans (Category.comp_id _).symm

private theorem comparison_naturality {P Q : PullbackChart (familyMap f)}
    (a : PullbackChartHom P Q) :
    a.source ≫ (comparison f Q).source = (comparison f P).source ≫ map f a.target := by
  apply lift_unique
  change (a.source.schemeMap ≫ (lift f Q.schemeMap Q.commutes).schemeMap) ≫ projection f Q.target =
    ((lift f P.schemeMap P.commutes).schemeMap ≫ (map f a.target).schemeMap) ≫ projection f Q.target
  rw [Category.assoc, lift_projection, Category.assoc, map_projection, ← Category.assoc,
    lift_projection, a.commutes]

private theorem factor_leg {R Y : EtaleChart (familySpace D T)} (u : R ⟶ Y)
    (t : X ⟶ chart f R) (a : X ⟶ chart f Y)
    (h : t.schemeMap ≫ projection f R ≫ u.schemeMap = a.schemeMap ≫ projection f Y) :
    t ≫ map f u = a := by
  refine lift_unique f _ _ ?_
  change (t.schemeMap ≫ (map f u).schemeMap) ≫ projection f Y = _
  rw [Category.assoc, map_projection]
  exact h

private theorem factor {Y₁ Y₂ Z : EtaleChart (familySpace D T)}
    (a : X ⟶ chart f Y₁) (b : X ⟶ chart f Y₂) {g : Y₁ ⟶ Z} {h : Y₂ ⟶ Z}
    (e : a ≫ map f g = b ≫ map f h) :
    ∃ (R : EtaleChart (familySpace D T)) (u : R ⟶ Y₁) (v : R ⟶ Y₂) (t : X ⟶ chart f R),
      u ≫ g = v ≫ h ∧ t ≫ map f u = a ∧ t ≫ map f v = b := by
    let a₁ := a.schemeMap ≫ projection f Y₁
    let a₂ := b.schemeMap ≫ projection f Y₂
    have he : a₁ ≫ g.schemeMap = a₂ ≫ h.schemeMap := by
      have he := congrArg (fun k => k.schemeMap ≫ projection f Z) e
      change (a.schemeMap ≫ (map f g).schemeMap) ≫ _ =
        (b.schemeMap ≫ (map f h).schemeMap) ≫ _ at he
      rw [Category.assoc, Category.assoc, map_projection, map_projection,
        ← Category.assoc, ← Category.assoc] at he
      exact he
    let p := pullback.fst g.schemeMap h.schemeMap
    let q := pullback.snd g.schemeMap h.schemeMap
    have : Etale h.schemeMap := ChartHom.etale h
    let R : EtaleChart (familySpace D T) :=
      ⟨_, represented.map p ≫ Y₁.map, EtaleChart.etale_precomp Y₁ p⟩
    let u : R ⟶ Y₁ := ⟨p, rfl⟩
    let v : R ⟶ Y₂ := ⟨q, by
      change represented.map q ≫ Y₂.map = represented.map p ≫ Y₁.map
      rw [← g.commutes, ← h.commutes, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun m => represented.map m ≫ Z.map) pullback.condition.symm⟩
    have eu : u ≫ g = v ≫ h := ChartHom.ext pullback.condition
    let l := pullback.lift a₁ a₂ he
    have el : X.map ≫ sheafMap (familyMap f) = represented.map l ≫ R.map := by
      change _ = represented.map l ≫ represented.map p ≫ Y₁.map
      rw [← Category.assoc, ← Functor.map_comp, show l ≫ p = a₁ by simp [l, p]]
      unfold a₁
      rw [Functor.map_comp, Category.assoc, ← chart_commutes, ← Category.assoc]
      exact congrArg (fun φ => φ ≫ sheafMap (familyMap f)) a.commutes.symm
    let t := lift f (U := R) (X := X) l el
    have ht : t.schemeMap ≫ projection f R = l := lift_projection f (U := R) (X := X) l el
    refine ⟨R, u, v, t, eu, factor_leg f u t a ?_, factor_leg f v t b ?_⟩
    · rw [← Category.assoc, ht]
      exact pullback.lift_fst a₁ a₂ he
    · rw [← Category.assoc, ht]
      exact pullback.lift_snd a₁ a₂ he

private theorem compatible_factor {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    (K : GrothendieckTopology D) (fac : ∀ {Y₁ Y₂ Z : C} {X : D}
      (a : X ⟶ G.obj Y₁) (b : X ⟶ G.obj Y₂) {g : Y₁ ⟶ Z} {h : Y₂ ⟶ Z},
      a ≫ G.map g = b ≫ G.map h →
      ∃ (R : C) (u : R ⟶ Y₁) (v : R ⟶ Y₂) (t : X ⟶ G.obj R),
        u ≫ g = v ≫ h ∧ t ≫ G.map u = a ∧ t ≫ G.map v = b) : CompatiblePreserving.{u+1} K G where
  compatible ℱ Z S x hx Y₁ Y₂ X a b g h hg hh e := by
    obtain ⟨R, u, v, t, eu, rfl, rfl⟩ := fac a b e
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply]
    exact congrArg (ℱ.obj.map t.op) (hx u v hg hh eu)

private theorem compatible : CompatiblePreserving.{u+1} (smallEtaleTopology (familySpace D T'))
    (baseChange f) := compatible_factor _ _ fun {_ _ _ _} a b {g h} e => factor f a b (g := g) (h :=
      h) e

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

end

/-!
## Continuity of ordinary family chart base change

A covering sieve on an étale chart is detected by its image on schemes, using the given
continuous reindexing from the small étale site of that chart. Base-changing the sieve along
the projection proves cover preservation on the two chart sites.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

section Sites

variable {X : SourceSpace.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    [SiteSource X] {U : EtaleChart X} (R : ChartRestrictionSource O U)

omit [SiteSource X] in
private theorem transport_scheme {Y Y' : Scheme.{u}} (h : Y = Y')
    (a : represented.obj Y ⟶ X.sheaf) (b : represented.obj Y' ⟶ X.sheaf) (e : HEq a b) :
    a = represented.map (eqToHom h) ≫ b := by
  subst Y'
  simp [eq_of_heq e]

private theorem transport_arrow {Y Y' Z Z' : Scheme.{u}} (p : Y = Y') (q : Z = Z')
    (a : Y ⟶ Z) (b : Y' ⟶ Z') (e : HEq a b) : a ≫ eqToHom q = eqToHom p ≫ b := by
  subst Y' Z'
  simp [eq_of_heq e]

private abbrev top (U : EtaleChart X) : U.scheme.Etale := Scheme.Etale.mk (𝟙 _)

private theorem top_commutes : (R.reindex.obj (top U)).map =
    represented.map (eqToHom (R.scheme_eq (top U))) ≫ U.map := by
  refine (transport_scheme (R.scheme_eq (top U)) _ _ (R.object_map (top U))).trans ?_
  change represented.map _ ≫ represented.map (𝟙 U.scheme) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private def topTo : R.reindex.obj (top U) ⟶ U :=
  ⟨eqToHom (R.scheme_eq (top U)), (top_commutes R).symm⟩

private def toTop : U ⟶ R.reindex.obj (top U) :=
  ⟨eqToHom (R.scheme_eq (top U)).symm, by
    rw [top_commutes, ← Category.assoc, ← Functor.map_comp]
    simp⟩

private theorem inverse_top : toTop R ≫ topTo R = 𝟙 U := by
  apply ChartHom.ext
  change eqToHom (R.scheme_eq (top U)).symm ≫ eqToHom (R.scheme_eq (top U)) = 𝟙 _
  simp

omit [SiteSource X] in
private theorem cover_image {U : EtaleChart X} (S : Sieve U) (h : S ∈ smallEtaleTopology X U) :
    S.functorPushforward (chartForget X) ∈ Scheme.etaleTopology U.scheme :=
  (CoverPreserving.of_isContinuous (chartForget X) ((chartForget X).inducedTopology
    Scheme.etaleTopology) Scheme.etaleTopology).cover_preserve h

include R in
/- A sieve on `U` is covering if its image covers the scheme of `U`. -/
theorem base_cover (S : Sieve U)
    (h : S.functorPushforward (chartForget X) ∈ Scheme.etaleTopology U.scheme) :
    S ∈ smallEtaleTopology X U := by
  obtain ⟨V, hV⟩ := Scheme.mem_grothendieckTopology_iff.1 h
  let A (i : V.I₀) : U.scheme.Etale := Scheme.Etale.mk (V.f i)
  let g (i : V.I₀) : A i ⟶ top U := MorphismProperty.Over.homMk (V.f i) (Category.comp_id _)
  have hcov : Sieve.ofArrows A g ∈ U.scheme.smallEtaleTopology (top U) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, y, hy⟩ := V.exists_eq x
    exact Set.mem_iUnion.2 ⟨i, y, hy⟩
  have hcont := R.continuous
  have hh := (CoverPreserving.of_isContinuous R.reindex U.scheme.smallEtaleTopology
    (smallEtaleTopology X)).cover_preserve hcov
  have hmem (i : V.I₀) : S (R.reindex.map (g i) ≫ topTo R) := by
    obtain ⟨W, k, q, hk, he⟩ := hV _ (V.f i) ⟨i⟩
    have he' : q ≫ k.schemeMap = V.f i := he.symm
    let a := R.reindex.map (g i) ≫ topTo R
    let b := eqToHom (R.scheme_eq (A i)) ≫ q
    have hb : a.schemeMap = b ≫ k.schemeMap := by
      change (R.reindex.map (g i)).schemeMap ≫ eqToHom (R.scheme_eq (top U)) = _
      unfold b
      rw [Category.assoc, he']
      exact transport_arrow _ _ _ _ (R.map_eq _ _ (g i))
    let l : R.reindex.obj (A i) ⟶ W := ⟨b, by
      rw [← k.commutes, ← Category.assoc, ← Functor.map_comp, ← hb, a.commutes]⟩
    rw [show R.reindex.map (g i) ≫ topTo R = l ≫ k from ChartHom.ext hb]
    exact S.downward_closed hk l
  have hp : Sieve.pullback (topTo R) S ∈ smallEtaleTopology X (R.reindex.obj (top U)) := by
    refine (smallEtaleTopology X).superset_covering ?_ hh
    rintro Y _ ⟨W, k, q, hk, rfl⟩
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff A g k).1 hk
    change S ((q ≫ R.reindex.map (a ≫ g i)) ≫ topTo R)
    rw [Functor.map_comp, ← Category.assoc, Category.assoc]
    exact S.downward_closed (hmem i) _
  have h' := (smallEtaleTopology X).pullback_stable (toTop R) hp
  simpa only [← Sieve.pullback_comp, inverse_top, Sieve.pullback_id] using h'

private theorem eq_at_chart {M N : Modules X} {f g : M ⟶ N}
    (h : (chartModuleRestriction R).map f = (chartModuleRestriction R).map g) :
    ((SheafOfModules.toSheaf _).map f).hom.app (op U) =
      ((SheafOfModules.toSheaf _).map g).hom.app (op U) := by
  let a := ((SheafOfModules.toSheaf _).map f).hom
  let b := ((SheafOfModules.toSheaf _).map g).hom
  have e : a.app (op (R.reindex.obj (top U))) = b.app (op (R.reindex.obj (top U))) :=
    congrArg (fun k => ((SheafOfModules.toSheaf _).map k).hom.app (op (top U))) h
  let p := (topTo R).op
  let q := (toTop R).op
  have ep : p ≫ q = 𝟙 _ := by unfold p q; rw [← op_comp, inverse_top, op_id]
  have h₁ := a.naturality p
  have h₂ := b.naturality p
  rw [e] at h₁
  have h₃ := congrArg (fun k => k ≫ N.val.presheaf.map q) (h₁.symm.trans h₂)
  change a.app (op U) ≫ N.val.presheaf.map p ≫ N.val.presheaf.map q =
    b.app (op U) ≫ N.val.presheaf.map p ≫ N.val.presheaf.map q at h₃
  rw [← Functor.map_comp, ep, CategoryTheory.Functor.map_id] at h₃
  exact (Category.comp_id _).symm.trans (h₃.trans (Category.comp_id _))

include R in
private theorem affine_covering : ∃ (I : Type u) (W : I → EtaleChart X) (s : ∀ i, W i ⟶ U),
    (∀ i, ∃ A : CommRingCat.{u}, (W i).scheme = Spec A) ∧
      Sieve.ofArrows W s ∈ smallEtaleTopology X U := by
  let V := U.scheme.affineOpenCover
  let W (i : V.I₀) : EtaleChart X :=
    ⟨Spec (V.X i), represented.map (V.f i) ≫ U.map, EtaleChart.etale_precomp U (V.f i)⟩
  let s (i : V.I₀) : W i ⟶ U := ⟨V.f i, rfl⟩
  refine ⟨V.I₀, W, s, fun i => ⟨V.X i, rfl⟩, base_cover R _ ?_⟩
  refine Scheme.etaleTopology.superset_covering ?_
    (Scheme.zariskiTopology_le_etaleTopology _ V.openCover.mem_grothendieckTopology)
  apply (Sieve.generate_le_iff _ _).2
  rintro _ _ ⟨i⟩
  exact ⟨W i, s i, 𝟙 _, (Sieve.mem_ofArrows_iff W s _).2
    ⟨i, 𝟙 _, (Category.id_comp _).symm⟩, (Category.id_comp _).symm⟩

end Sites

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}] (C : ChartRestrictionSystem O)

include C in
private theorem preserves_covers : CoverPreserving (smallEtaleTopology (familySpace D T))
    (smallEtaleTopology (familySpace D T')) (baseChange f) where
  cover_preserve {U S} h := by
    apply base_cover (C.chart _ (chart f U))
    refine Scheme.etaleTopology.superset_covering ?_
      (Scheme.etaleTopology.pullback_stable (projection f U) (cover_image S h))
    intro X a ha
    obtain ⟨Y, g, b, hg, he⟩ := ha
    have he' : a ≫ projection f U = b ≫ g.schemeMap := he
    have h' : (represented.map a ≫ (chart f U).map) ≫ sheafMap (familyMap f) =
        represented.map b ≫ Y.map := by
      rw [Category.assoc, chart_commutes, ← Category.assoc, ← Functor.map_comp, he',
        Functor.map_comp, Category.assoc, g.commutes]
    let l := represented.preimage ((chart_cartesian f Y).lift (represented.map b)
      (represented.map a ≫ (chart f U).map) h'.symm)
    refine ⟨chart f Y, map f g, l, ⟨Y, g, 𝟙 _, hg, (Category.id_comp _).symm⟩, ?_⟩
    change a = l ≫ (map f g).schemeMap
    apply represented.map_injective
    rw [Functor.map_comp]
    apply (chart_cartesian f U).hom_ext
    · rw [Category.assoc, ← Functor.map_comp (f := (map f g).schemeMap), map_projection,
        Functor.map_comp, ← Category.assoc, show represented.map l =
          _ from represented.map_preimage _,
        IsPullback.lift_fst, ← Functor.map_comp, ← Functor.map_comp, he']
    · change represented.map a ≫ (chart f U).map = _
      erw [Category.assoc, (map f g).commutes, show represented.map l =
        _ from represented.map_preimage _]
      exact (IsPullback.lift_snd _ _ _ _).symm

include C in
/- Base change of charts is continuous for the small étale topologies. -/
theorem continuous : (baseChange f).IsContinuous (smallEtaleTopology (familySpace D T))
    (smallEtaleTopology (familySpace D T')) :=
  Functor.isContinuous_of_coverPreserving (compatible f) (preserves_covers f C)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

end

/-!
## Detecting quasi-isomorphisms on affine source charts

The given chart restrictions are exact. They are jointly faithful even on charts whose scheme
is literally a spectrum, since every chart has a covering by such charts. Thus they also
jointly detect isomorphisms on all homology objects, without a boundedness hypothesis.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

universe u v w

section Modules

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {X : SourceSpace.{u}} {M N : Modules X}

/- Restriction of modules to the affine chart `U`. -/
abbrev restrictChart (U : AffineSourceChart X) := chartModuleRestriction (C.chart X U.chart)

private theorem affine_ext {f g : M ⟶ N}
    (h : ∀ U : AffineSourceChart X, (restrictChart C U).map f = (restrictChart C U).map g) :
    f = g := by
  apply (SheafOfModules.toSheaf _).map_injective
  ext1
  let a := ((SheafOfModules.toSheaf _).map f).hom
  let b := ((SheafOfModules.toSheaf _).map g).hom
  refine NatTrans.ext (funext fun U => ?_)
  obtain ⟨I, W, s, hW, hs⟩ := affine_covering (C.chart X U.unop)
  refine Presheaf.IsSheaf.hom_ext_ofArrows N.isSheaf s hs fun i => ?_
  obtain ⟨A, e⟩ := hW i
  have hi : a.app (op (W i)) = b.app (op (W i)) :=
    eq_at_chart (C.chart X (W i)) (h ⟨W i, A, e⟩)
  exact (a.naturality (s i).op).symm.trans
    ((congrArg (fun t => M.val.presheaf.map (s i).op ≫ t) hi).trans (b.naturality (s i).op))

private theorem affine_isIso (f : M ⟶ N) (h : ∀ U : AffineSourceChart X, IsIso
    ((restrictChart C U).map f)) :
    IsIso f := by
  have hm : Mono f := ⟨fun a b e => affine_ext C fun U => by
    have he := (restrictChart C U).congr_map e
    rw [Functor.map_comp, Functor.map_comp, cancel_mono] at he
    exact he⟩
  have he : Epi f := ⟨fun a b e => affine_ext C fun U => by
    have he := (restrictChart C U).congr_map e
    rw [Functor.map_comp, Functor.map_comp, cancel_epi] at he
    exact he⟩
  exact isIso_of_mono_of_epi _

end Modules

/- If the exact functor `F` makes `f` a quasi-isomorphism, it inverts `f` on homology. -/
theorem iso_mapped_homology {C : Type v} {D : Type w} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    (h : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f)) :
    IsIso (F.map (HomologicalComplex.homologyMap f n)) := by
  let φ := (HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map f
  have h' : IsIso (ShortComplex.homologyMap (F.mapShortComplex.map φ)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 h n)
  exact IsIso.of_isIso_fac_left (ShortComplex.mapHomologyIso_hom_naturality φ F).symm

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {X : SourceSpace.{u}}
    {K L : CochainComplex (Modules X) ℤ}

/- A map is a quasi-isomorphism if it is one on every affine source chart. -/
theorem affine_quasiIso (f : K ⟶ L)
    (h : ∀ U : AffineSourceChart X,
      QuasiIso (((restrictChart C U).mapHomologicalComplex (.up ℤ)).map f)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).2
  exact affine_isIso C _ fun U => iso_mapped_homology (restrictChart C U) f n (h U)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

end

/-!
## Direct image of modules along ordinary family maps

The direct image evaluates a module on the base-changed chart and restricts scalars along the
projection. Its adjunction with the given module pullback follows from the compatible family
of local semilinear maps in the definition of that pullback.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies

universe u

variable {D : ProperSpaceSituation.{u}} {T' T : FamilyTest D} (f : T' ⟶ T)
    {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} [SourceTheory.{u}] (C : ChartRestrictionSystem O)

omit [SourceTheory] in
/- The ring maps of the charts commute with restriction along `h`. -/
theorem ring_projection {U V : EtaleChart (familySpace D T)} (h : V ⟶ U) :
    (structurePresheaf (familySpace D T)).map h.op ≫ (square f V).ringMap =
      (square f U).ringMap ≫ (structurePresheaf (familySpace D T')).map (map f h).op := by
  let F := Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  change F.map h.schemeMap.op ≫ F.map (projection f V).op =
    F.map (projection f U).op ≫ F.map (map f h).schemeMap.op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, map_projection]

/- The map from the structure ring of the base space to the pushforward along `f`. -/
def ringMap : letI := continuous f C
    structureRing (familySpace D T) ⟶
      ((baseChange f).sheafPushforwardContinuous RingCat.{u} (smallEtaleTopology (familySpace D T))
        (smallEtaleTopology (familySpace D T'))).obj (structureRing (familySpace D T')) :=
  letI := continuous f C
  ⟨{ app U := (square f U.unop).ringMap
     naturality _ _ h := ring_projection f h.unop }⟩

/- The direct image of modules along `f`. -/
def direct : Modules (familySpace D T') ⥤ Modules (familySpace D T) :=
  letI := continuous f C
  SheafOfModules.pushforward (F := baseChange f) (ringMap f C)

/- The direct image of modules along `f` is additive. -/
instance direct_additive : (direct f C).Additive where
  map_add {_ _} a b := by apply SheafOfModules.hom_ext; ext; rfl

variable {M : Modules (familySpace D T)} {N : Modules (familySpace D T')}

/- The map to the direct image given by compatible local maps. -/
def descend (a : CompatibleLocalMaps (familyMap f) M N) : M ⟶ (direct f C).obj N :=
  ⟨{ app U := a.map (square f U.unop)
     naturality := by
       intro U V h
       ext x
       exact congrArg (fun g => g.hom x) (a.naturality _ _ (squareMap f h.unop)) }⟩

private theorem at_square (a : CompatibleLocalMaps (familyMap f) M N)
    (P : PullbackChart (familyMap f)) (x : M.val.obj (op P.target)) :
    (a.map P).hom x = N.val.presheaf.map (comparison f P).source.op
      ((a.map (square f P.target)).hom x) := by
  have h := a.naturality P (square f P.target) (comparison f P)
  change M.val.presheaf.map (𝟙 P.target).op ≫ _ = _ at h
  rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact congrArg (fun g => g.hom x) h

/- The map `descend f C` is injective. -/
theorem descend_injective : Function.Injective (descend f C (M := M) (N := N)) := by
  intro a b h
  have h' : a.map = b.map := by
    funext P
    ext x
    rw [at_square, at_square f b]
    exact congrArg (fun g : M ⟶ (direct f C).obj N => N.val.presheaf.map
      (comparison f P).source.op ((g.val.app (op P.target)).hom x)) h
  cases a; cases b; congr

omit [SourceTheory] in
/- The ring map of `P` factors through that of the chosen square. -/
theorem ring_comparison (P : PullbackChart (familyMap f)) :
    (square f P.target).ringMap ≫ (structurePresheaf (familySpace D T')).map
      (comparison f P).source.op = P.ringMap := by
  let G := Scheme.Γ ⋙ forget₂ CommRingCat RingCat
  change G.map (projection f P.target).op ≫ G.map (comparison f P).source.schemeMap.op =
    G.map P.schemeMap.op
  rw [← Functor.map_comp, ← op_comp]
  have h := (comparison f P).commutes
  change (comparison f P).source.schemeMap ≫ projection f P.target = P.schemeMap ≫ 𝟙 _ at h
  rw [h, Category.comp_id]

omit [SourceTheory] in
private theorem comparison_square (U : EtaleChart (familySpace D T)) :
    (comparison f (square f U)).source = 𝟙 (chart f U) := by
  apply lift_unique f (U := U)
  have e := (comparison f (square f U)).commutes
  change _ ≫ projection f U = projection f U ≫ 𝟙 _ at e
  rw [e, Category.comp_id]
  exact (Category.id_comp _).symm

/- Composition of semilinear maps along composable maps of rings. -/
def restrictTwice {R S T : RingCat.{u}} (r : R ⟶ S) (s : S ⟶ T) (t : R ⟶ T)
    (h : r ≫ s = t) {U : ModuleCat.{u} R} {V : ModuleCat.{u} S} {Z : ModuleCat.{u} T}
    (a : U ⟶ (ModuleCat.restrictScalars r.hom).obj V)
    (b : V ⟶ (ModuleCat.restrictScalars s.hom).obj Z) :
    U ⟶ (ModuleCat.restrictScalars t.hom).obj Z :=
  a ≫ (ModuleCat.restrictScalars r.hom).map b ≫
    (ModuleCat.restrictScalarsComp' r.hom s.hom t.hom (by subst t; rfl)).inv.app Z

/- The value on a pullback square of a map to the direct image. -/
def extendAt (a : M ⟶ (direct f C).obj N) (P : PullbackChart (familyMap f)) :
    M.val.obj (op P.target) ⟶
      (ModuleCat.restrictScalars P.ringMap.hom).obj (N.val.obj (op P.source)) :=
  restrictTwice (square f P.target).ringMap _ _ (ring_comparison f P)
    (a.val.app (op P.target)) (N.val.map (comparison f P).source.op)

/- The compatible local maps given by a map to the direct image. -/
def extend (a : M ⟶ (direct f C).obj N) : CompatibleLocalMaps (familyMap f) M N where
  map := extendAt f C a
  naturality P Q h := by
    ext x
    let y : N.val.obj (op (chart f Q.target)) := (a.val.app (op Q.target)).hom x
    have e : (a.val.app (op P.target)).hom ((M.val.map h.target.op).hom x) =
        (N.val.map (map f h.target).op).hom y :=
          PresheafOfModules.naturality_apply a.val h.target.op x
    change (N.val.map (comparison f P).source.op).hom
        ((a.val.app (op P.target)).hom ((M.val.map h.target.op).hom x)) =
      (N.val.map h.source.op).hom ((N.val.map (comparison f Q).source.op).hom y)
    rw [e]
    exact (N.val.map_comp_apply (map f h.target).op (comparison f P).source.op y).symm.trans
      ((congrArg (fun g => N.val.presheaf.map g y) (by rw [← op_comp, ← op_comp,
        comparison_naturality f h])).trans (N.val.map_comp_apply _ _ y))

/- The map `descend` undoes `extend`. -/
theorem descend_extend (a : M ⟶ (direct f C).obj N) : descend f C (extend f C a) = a := by
  apply SheafOfModules.hom_ext
  ext U x
  let y : N.val.obj (op (chart f U.unop)) := (a.val.app U).hom x
  change N.val.presheaf.map (comparison f (square f U.unop)).source.op y = y
  erw [comparison_square, op_id, CategoryTheory.Functor.map_id]
  rfl

/- Compatible local maps from `M` to `N` are maps from `M` to the direct image of `N`. -/
def compatibleEquiv (M : Modules (familySpace D T)) (N : Modules (familySpace D T')) :
    CompatibleLocalMaps (familyMap f) M N ≃ (M ⟶ (direct f C).obj N) where
  toFun := descend f C
  invFun := extend f C
  left_inv a := descend_injective f C (descend_extend f C (descend f C a))
  right_inv := descend_extend f C

variable (P : ModulePullbackSource (familyMap f))

/- Maps out of the pullback of `M` are maps from `M` to the direct image. -/
def mate (M : Modules (familySpace D T)) (N : Modules (familySpace D T')) :
    (P.functor.obj M ⟶ N) ≃ (M ⟶ (direct f C).obj N) :=
  (P.homEquiv M N).trans (compatibleEquiv f C M N)

private theorem mate_app (a : P.functor.obj M ⟶ N) (U : EtaleChart (familySpace D T)) :
    (mate f C P M N a).val.app (op U) = (P.unit M).map (square f U) ≫
      (ModuleCat.restrictScalars (square f U).ringMap.hom).map (a.val.app (op (chart f U))) :=
  P.hom_formula M N a (square f U)

private theorem mate_left {M' : Modules (familySpace D T)} (a : M' ⟶ M) (b : P.functor.obj M ⟶ N) :
    mate f C P M' N (P.functor.map a ≫ b) = a ≫ mate f C P M N b := by
  apply SheafOfModules.hom_ext
  ext U x
  let V := U.unop
  have e := congrArg (fun g => g.hom x) (P.unit_naturality M' M a (square f V))
  have h := congrArg (fun g => g.hom x) (mate_app f C P (P.functor.map a ≫ b) V)
  have h' := congrArg (fun g => g.hom ((a.val.app U).hom x)) (mate_app f C P b V)
  exact h.trans ((congrArg (b.val.app (op (chart f V))).hom e.symm).trans h'.symm)

/- The bijection `mate` is natural in the second module. -/
theorem mate_right {N' : Modules (familySpace D T')} (a : P.functor.obj M ⟶ N) (b : N ⟶ N') :
    mate f C P M N' (a ≫ b) = mate f C P M N a ≫ (direct f C).map b := by
  apply SheafOfModules.hom_ext
  ext U x
  have h := congrArg (fun g => g.hom x) (mate_app f C P (a ≫ b) U.unop)
  have h' := congrArg (fun g => g.hom x) (mate_app f C P a U.unop)
  exact h.trans (congrArg (b.val.app (op (chart f U.unop))).hom h'.symm)

/- Pullback along `f` is left adjoint to the direct image. -/
def adjunction : P.functor ⊣ direct f C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := mate f C P
      homEquiv_naturality_left_symm := fun {M M' N} a b => by
        apply (mate f C P M N).injective
        rw [Equiv.apply_symm_apply, mate_left, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun a b => mate_right f C P a b }

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts

end
