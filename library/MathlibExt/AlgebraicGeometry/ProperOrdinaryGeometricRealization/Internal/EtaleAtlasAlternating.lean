/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasEqualizer
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryConservativeChart
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.TupleChains

/-!
# The alternating resolution of an étale atlas

The distinct locus of an ordered chart, its weights, and the alternating resolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## The distinct locus of an ordered tuple chart

The product of the complements of the pairwise equalizer idempotents detects the locus of
pairwise distinct legs. It is invariant under permutations and is zero above the width of
the chart. Field-valued points suffice to check these equalities of idempotents.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open scoped AlgebraicGeometry

universe u

section Idempotents

variable {R : Type u} [CommRing R] {d e : R}

private theorem zero_by_fields (hd : IsIdempotentElem d)
    (h : ∀ (K : Type u) [Field K] (a : R →+* K), a d = 0) : d = 0 := by
  by_contra hn
  have ht : Ideal.span {1 - d} ≠ ⊤ := by
    rw [ne_eq, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨x, hx⟩
    apply hn
    calc
      d = d * ((1 - d) * x) := by rw [hx, mul_one]
      _ = 0 := by rw [← mul_assoc, mul_sub, mul_one, hd.eq, sub_self, zero_mul]
  obtain ⟨P, hp, he⟩ := Ideal.exists_le_maximal _ ht
  let := Ideal.Quotient.field P
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (he (Ideal.subset_span (Set.mem_singleton (1 - d))))
  rw [map_sub, map_one, h _ (Ideal.Quotient.mk P), sub_zero] at hz
  exact one_ne_zero hz

private theorem idempotent_ext (hd : IsIdempotentElem d) (he : IsIdempotentElem e)
    (h : ∀ (K : Type u) [Field K] (a : R →+* K), a d ≠ 0 ↔ a e ≠ 0) : d = e := by
  have step {x y : R} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
      (hxy : ∀ (K : Type u) [Field K] (a : R →+* K), a x ≠ 0 → a y ≠ 0) : x = x * y := by
    have z : x * (1 - y) = 0 := by
      apply zero_by_fields (hx.mul hy.one_sub)
      intro K _ a
      rw [map_mul, map_sub, map_one]
      by_cases ha : a x = 0
      · rw [ha, zero_mul]
      rw [(hy.map a).eq_zero_or_one.resolve_left (hxy K a ha), sub_self, mul_zero]
    rwa [mul_sub, mul_one, sub_eq_zero] at z
  exact (step hd he (fun K _ a => (h K a).mp)).trans
    ((mul_comm _ _).trans (step he hd (fun K _ a => (h K a).mpr)).symm)

private theorem product_idempotent {I : Type*} (s : Finset I) (a : I → R)
    (h : ∀ i, IsIdempotentElem (a i)) : IsIdempotentElem (∏ i ∈ s, a i) := by
  unfold IsIdempotentElem
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (h i).eq

end Idempotents

section Points

variable {Z : Scheme.{u}} [IsAffine Z] {K : Type u} [Field K]

private def point (f : Γ(Z, ⊤) →+* K) : Spec (.of K) ⟶ Z :=
  Spec.map (CommRingCat.ofHom f) ≫ Z.isoSpec.inv

private theorem point_app (f : Γ(Z, ⊤) →+* K) :
    (point f).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom = CommRingCat.ofHom f := by
  have he : Z.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(Z, ⊤)).hom = 𝟙 _ := by
    rw [← Scheme.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    simp
  rw [point, Scheme.Hom.comp_appTop, Category.assoc,
    Scheme.ΓSpecIso_naturality (show Γ(Z, ⊤) ⟶ CommRingCat.of K from CommRingCat.ofHom f),
    ← Category.assoc, he, Category.id_comp]

private theorem point_one (f : Γ(Z, ⊤) →+* K) (d : Γ(Z, ⊤)) :
    f d = 1 ↔ (point f).appTop.hom d = 1 := by
  let e := Scheme.ΓSpecIso (.of K)
  have h : e.hom.hom ((point f).appTop.hom d) = f d := congrArg (fun a => a.hom d) (point_app f)
  rw [← h, ← map_one e.hom.hom]
  exact (ConcreteCategory.bijective_of_isIso e.hom).1.eq_iff

end Points

variable {X : SourceSpace.{u}} (U : EtaleChart X) [IsAffine U.scheme] [IsAffine (pair U U).scheme]
    (n : ℕ)

/- The idempotent chosen by `chart_equalizer` for the entries `i` and `j`. -/
def same (i j : Fin (n + 1)) : sections U n := (chart_equalizer (leg U n i) (leg U n j)).choose

private theorem same_idempotent (i j : Fin (n + 1)) : IsIdempotentElem (same U n i j) :=
  (chart_equalizer (leg U n i) (leg U n j)).choose_spec.1

/- The product over `a.1 ≠ a.2` of the idempotents `1 - same U n a.1 a.2`. -/
def distinct : sections U n :=
  ∏ a ∈ Finset.univ.filter (fun a : Fin (n + 1) × Fin (n + 1) => a.1 ≠ a.2),
    (1 - same U n a.1 a.2)

/- The element `distinct U n` is idempotent. -/
theorem distinct_idempotent : IsIdempotentElem (distinct U n) :=
  product_idempotent _ _ fun _ => (same_idempotent U n _ _).one_sub

variable [IsAffine (tuple U n).scheme]

private def atLeg {K : Type u} [Field K] (f : sections U n →+* K) (i : Fin (n + 1)) :=
  point (Z := (tuple U n).scheme) f ≫ (leg U n i).schemeMap

private theorem distinct_iff {K : Type u} [Field K] (f : sections U n →+* K) :
    f (distinct U n) ≠ 0 ↔ Function.Injective (atLeg U n f) := by
  have eq (i j : Fin (n + 1)) : f (same U n i j) = 1 ↔ atLeg U n f i = atLeg U n f j :=
    (point_one (Z := (tuple U n).scheme) f _).trans
      ((chart_equalizer (leg U n i) (leg U n j)).choose_spec.2 (point f))
  rw [distinct, map_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j e
    by_contra hn
    have hx := h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    exact hx (by rw [map_sub, map_one, (eq i j).mpr e, sub_self])
  · intro h a ha
    rw [map_sub, map_one, ne_eq, sub_eq_zero, eq_comm, eq]
    exact fun e => (Finset.mem_filter.mp ha).2 (h e)

/- The element `distinct U n` is zero if `n + 1` exceeds a bound for the width of `U`. -/
theorem distinct_zero {b : ℕ} (h : Width U b) (hn : b < n + 1) : distinct U n = 0 := by
  apply zero_by_fields (distinct_idempotent U n)
  intro K _ f
  by_contra hf
  let z := point (Z := (tuple U n).scheme) f
  refine (Nat.not_le.mpr hn) (h K (represented.map z ≫ (tuple U n).map) (n + 1)
    (atLeg U n f) ?_ ((distinct_iff U n f).mp hf))
  intro i
  rw [atLeg, Functor.map_comp, Category.assoc, (leg U n i).commutes]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

end

/-!
## Restricting a module section to an idempotent summand

A section of a sheaf of modules on the chart site which vanishes wherever an idempotent is
one is annihilated by that idempotent. The check uses the two complementary basic opens.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open scoped AlgebraicGeometry

universe u

section Opens

variable {Y : Scheme.{u}} (d : Γ(Y, ⊤))

/- An idempotent `d` restricts to `1` on its basic open. -/
theorem basic_one (hd : IsIdempotentElem d) : (Y.basicOpen d).ι.appTop.hom d = 1 := by
  let V := Y.basicOpen d
  let Z : Scheme.{u} := V
  have h : Z.basicOpen (V.ι.appTop.hom d) = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top]
    exact V.ι_preimage_self
  have hu : IsUnit (V.ι.appTop.hom d) := by
    apply Z.toRingedSpace.isUnit_of_isUnit_germ
    intro z hz
    exact (Z.mem_basicOpen _ z hz).mp (h.symm ▸ hz)
  exact hu.mul_right_cancel ((hd.map V.ι.appTop.hom).eq.trans (one_mul _).symm)

private def pieces : Bool → Y.Opens
  | false => Y.basicOpen d
  | true => Y.basicOpen (1 - d)

private theorem pieces_cover : TopologicalSpace.IsOpenCover (pieces d) := by
  have h := Y.basicOpen_add_le d (1 - d)
  rw [add_sub_cancel, Scheme.basicOpen_one] at h
  exact top_unique (h.trans (sup_le (le_iSup (pieces d) false) (le_iSup (pieces d) true)))

end Opens

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} [SourceTheory.{u}]
    (C : ChartRestrictionSystem O) {X : SourceSpace.{u}} {W : EtaleChart X} (N : Modules X)

include C in
private theorem zero_on_opens (s : N.val.obj (op W)) (Z : Bool → W.scheme.Opens)
    (hz : TopologicalSpace.IsOpenCover Z)
    (hs : ∀ (V : EtaleChart X) (g : V ⟶ W), (∃ i, ∃ p : V.scheme ⟶ (Z i : Scheme),
      g.schemeMap = p ≫ (Z i).ι) → (N.val.map g.op).hom s = 0) : s = 0 := by
  let B := W.scheme.openCoverOfIsOpenCover Z hz
  let charts (i : B.I₀) : EtaleChart X := ⟨B.X i, represented.map (B.f i) ≫ W.map,
    EtaleChart.etale_precomp W (B.f i)⟩
  let k (i : B.I₀) : charts i ⟶ W := ⟨B.f i, rfl⟩
  have he : Sieve.ofArrows charts k ∈ smallEtaleTopology X W := by
    apply base_cover (C.chart _ W)
    refine Scheme.etaleTopology.superset_covering ?_
      (Scheme.zariskiTopology_le_etaleTopology _ B.mem_grothendieckTopology)
    apply (Sieve.generate_le_iff _ _).2
    rintro _ _ ⟨i⟩
    exact ⟨charts i, k i, 𝟙 _, (Sieve.mem_ofArrows_iff charts k _).2
      ⟨i, 𝟙 _, (Category.id_comp _).symm⟩, (Category.id_comp _).symm⟩
  have h : Presieve.IsSheaf (smallEtaleTopology X) (N.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (((sheafCompose (smallEtaleTopology X)
      (forget AddCommGrpCat.{u})).obj ((SheafOfModules.toSheaf _).obj N)).property)
  apply (h _ he).isSeparatedFor.ext (t₁ := s) (t₂ := (0 : N.val.obj (op W)))
  intro V g hg
  obtain ⟨_, a, _, ⟨i⟩, rfl⟩ := hg
  change (N.val.map (a ≫ k i).op).hom s = (N.val.map (a ≫ k i).op).hom 0
  rw [map_zero]
  exact hs V _ ⟨i, a.schemeMap, rfl⟩

private theorem scale_map {V : EtaleChart X} (f : V ⟶ W) (d : Γ(W.scheme, ⊤))
    (s : N.val.obj (op W)) :
    (N.val.map f.op).hom (d • s) = f.schemeMap.appTop.hom d •
      (show N.val.obj (op V) from (N.val.map f.op).hom s) := N.val.map_smul f.op d s

include C in
private theorem idempotent_vanish (d : Γ(W.scheme, ⊤)) (hd : IsIdempotentElem d)
    (s : N.val.obj (op W))
    (hs : ∀ (V : EtaleChart X) (f : V ⟶ W), f.schemeMap.appTop.hom d = 1 →
      (N.val.map f.op).hom s = 0) : d • s = 0 := by
  apply zero_on_opens C N _ (pieces d) (pieces_cover d)
  rintro V f ⟨i, p, hp⟩
  rw [scale_map]
  cases i with
  | false =>
    have h : f.schemeMap.appTop.hom d = 1 := by
      rw [hp, Scheme.Hom.comp_appTop]
      change p.appTop.hom ((W.scheme.basicOpen d).ι.appTop.hom d) = 1
      rw [basic_one d hd, map_one]
    rw [hs V f h, smul_zero]
  | true =>
    have h : f.schemeMap.appTop.hom (1 - d) = 1 := by
      rw [hp, Scheme.Hom.comp_appTop]
      change p.appTop.hom ((W.scheme.basicOpen (1 - d)).ι.appTop.hom (1 - d)) = 1
      rw [basic_one _ hd.one_sub, map_one]
    rw [map_sub, map_one, sub_eq_self] at h
    rw [h, zero_smul]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

end

/-!
## Weights on the ordered charts of distinct lifts

Permutations act freely on tuples of distinct lifts. On the ring of sections their translates
of a suitable function therefore sum to the idempotent of this locus. The function can be
taken to vanish on every tuple with a repeated leg.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open scoped AlgebraicGeometry

universe u

private theorem point_natural {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (a : X ⟶ Y)
    {K : Type u} [Field K] (f : Γ(X, ⊤) →+* K) :
    point (Z := Y) (f.comp a.appTop.hom) = point f ≫ a := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (.of K)).hom, point_app, Scheme.Hom.comp_appTop,
    Category.assoc, point_app]
  rfl

variable {X : SourceSpace.{u}} (U : EtaleChart X) [IsAffine U.scheme] [IsAffine (pair U U).scheme]
    (n : ℕ) [IsAffine (tuple U n).scheme]

omit [IsAffine U.scheme] [IsAffine (pair U U).scheme] in
private theorem leg_permute {K : Type u} [Field K] (f : sections U n →+* K)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    atLeg U n (f.comp (permute U σ)) i = atLeg U n f (σ i) := by
  have e : (reindex U σ).schemeMap ≫ (leg U n i).schemeMap = (leg U n (σ i)).schemeMap :=
    congrArg ChartHom.schemeMap (reindex_leg U σ i)
  rw [atLeg, permute, point_natural, Category.assoc, e]
  rfl

private theorem distinct_fixed (σ : Equiv.Perm (Fin (n + 1))) :
    permute U σ (distinct U n) = distinct U n := by
  apply idempotent_ext ((distinct_idempotent U n).map (permute U σ)) (distinct_idempotent U n)
  intro K _ f
  change f.comp (permute U σ) (distinct U n) ≠ 0 ↔ _
  rw [distinct_iff, distinct_iff]
  have e : atLeg U n (f.comp (permute U σ)) = atLeg U n f ∘ σ := funext (leg_permute U n f σ)
  rw [e]
  constructor
  · intro h i j he
    exact σ.symm.injective (h (by simpa using he))
  · exact fun h => h.comp σ.injective

private theorem distinct_free {K : Type u} [Field K] (f : sections U n →+* K)
    (hf : f (distinct U n) ≠ 0) :
    Function.Injective (fun σ : Equiv.Perm (Fin (n + 1)) => f.comp (permute U σ)) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  apply (distinct_iff U n f).mp hf
  rw [← leg_permute, ← leg_permute]
  exact congrArg (fun k => atLeg U n k i) he

/- There is a section `a` fixed by `distinct U n` whose permutations add up to it. -/
theorem exists_weight : ∃ a : sections U n, distinct U n * a = a ∧
    ∑ σ : Equiv.Perm (Fin (n + 1)), permute U σ a = distinct U n := by
  let := permutationAction U n
  exact trace_weight (Equiv.Perm (Fin (n + 1))) (distinct U n)
    (fun _ _ f => distinct_free U n f) (distinct_fixed U n) (distinct_idempotent U n)

/- The function chosen by `exists_weight`. -/
def weight := (exists_weight U n).choose

private theorem weight_support : distinct U n * weight U n = weight U n :=
    (exists_weight U n).choose_spec.1

/- The permutations of `weight U n` add up to `distinct U n`. -/
theorem weight_sum : ∑ σ : Equiv.Perm (Fin (n + 1)), permute U σ (weight U n) = distinct U n :=
  (exists_weight U n).choose_spec.2

private theorem weight_repeat {W : Scheme.{u}} (f : W ⟶ (tuple U n).scheme) {i j : Fin (n + 1)}
    (hij : i ≠ j) (e : f ≫ (leg U n i).schemeMap = f ≫ (leg U n j).schemeMap) :
    f.appTop.hom (weight U n) = 0 := by
  have he : f.appTop.hom (same U n i j) = 1 :=
    ((chart_equalizer (leg U n i) (leg U n j)).choose_spec.2 f).mpr e
  have hd : f.appTop.hom (distinct U n) = 0 := by
    rw [distinct, map_prod]
    exact Finset.prod_eq_zero (i := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      (by rw [map_sub, map_one, he, sub_self])
  rw [← weight_support, map_mul, hd, zero_mul]

/- The element `weight U n` is zero if `n + 1` exceeds a bound for the width of `U`. -/
theorem weight_zero {b : ℕ} (h : Width U b) (hn : b < n + 1) : weight U n = 0 := by
  rw [← weight_support, distinct_zero U n h hn, zero_mul]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

end

/-!
## The alternating resolution of an étale atlas

The trace weights from the tuple chart yield a retract of the extension from that chart.
The equalizer idempotents annihilate the alternating symbols in every sheaf, so that the
weight sum acts as one without an assumption of globally distinct legs.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} (U : EtaleChart X) (n : ℕ)

/- The chart `tuple U n` represents tuples of `n + 1` maps to `U`. -/
def tuples : Tuples U (tuple U n) (n + 1) where
  leg := leg U n
  assemble := assemble
  project := assemble_leg
  unique _ _ := tuple_ext

private theorem assemble_permute {W : EtaleChart X} (x : Fin (n + 1) → (W ⟶ U))
    (σ : Equiv.Perm (Fin (n + 1))) : assemble (x ∘ σ) = assemble x ≫ EtaleAtlas.reindex U σ := by
  apply tuple_ext
  intro i
  rw [Category.assoc, reindex_leg, assemble_leg, assemble_leg]
  rfl

variable [IsAffine U.scheme] [IsAffine (pair U U).scheme] [IsAffine (tuple U n).scheme]
    [SourceTheory.{u}]

/- The weights on tuples of lifts given by `weight U n`. -/
def weights : Weights (structureRing X).obj U (n + 1) where
  value _ x := (assemble x).schemeMap.appTop.hom (weight U n)
  comm W r s := mul_comm (show Γ(W.unop.scheme, ⊤) from r) s
  repeated W x i j h e := by
    apply weight_repeat U n (assemble x).schemeMap h
    exact congrArg ChartHom.schemeMap ((assemble_leg x i).trans (e.trans (assemble_leg x j).symm))
  natural {W Z} f x := by
    have h : f.unop.schemeMap ≫ (assemble x).schemeMap =
        (assemble fun i => f.unop ≫ x i).schemeMap :=
      congrArg ChartHom.schemeMap ((tuples U n).pre f.unop x)
    change f.unop.schemeMap.appTop.hom ((assemble x).schemeMap.appTop.hom _) = _
    rw [← h, Scheme.Hom.comp_appTop]
    rfl

private theorem weights_sum (W : EtaleChart X) (x : Fin (n + 1) → (W ⟶ U)) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), (weights U n).value (op W) (x ∘ σ) =
      (assemble x).schemeMap.appTop.hom (distinct U n) := by
  rw [← weight_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (assemble (x ∘ σ)).schemeMap.appTop.hom (weight U n) = _
  rw [assemble_permute]
  change (Scheme.Hom.appTop ((assemble x).schemeMap ≫ (EtaleAtlas.reindex U σ).schemeMap)).hom _ = _
  rw [Scheme.Hom.comp_appTop]
  rfl

variable {O : ∀ S : Scheme.{u}, EtaleStructureSource S} (C : ChartRestrictionSystem O)
    (M : PresheafOfModules.{u} (structureRing X).obj) (N : Modules X)
    (a : arrows U M (n + 1) ⟶ N.val)

include C in
omit [IsAffine (tuple U n).scheme] in
private theorem same_vanish (W : EtaleChart X) (x : Fin (n + 1) → (W ⟶ U)) (m : M.obj (op W))
    (i j : Fin (n + 1)) (h : i ≠ j) :
    (assemble x).schemeMap.appTop.hom (same U n i j) •
      (a.app (op W)).hom (vector (M.obj (op W)) m x) = 0 := by
  apply idempotent_vanish C N _ ((same_idempotent U n i j).map (assemble x).schemeMap.appTop.hom)
  intro V f hf
  have e : (f.schemeMap ≫ (assemble x).schemeMap).appTop.hom (same U n i j) = 1 := by
    rw [Scheme.Hom.comp_appTop]
    exact hf
  have eq : f ≫ x i = f ≫ x j := by
    have he := ((chart_equalizer (leg U n i) (leg U n j)).choose_spec.2
      (f.schemeMap ≫ (assemble x).schemeMap)).mp e
    rw [← assemble_leg x i, ← assemble_leg x j, ← Category.assoc, ← Category.assoc]
    exact ChartHom.ext he
  let y (k : Fin (n + 1)) := f ≫ x k
  have hv : vector (M.obj (op V)) ((M.map f.op).hom m) y = 0 :=
    (alternating _ _).repeated y i j h eq
  refine (PresheafOfModules.naturality_apply a f.op (vector (M.obj (op W)) m x)).symm.trans ?_
  refine (congrArg (a.app (op V)).hom (restrict_generator U M (n + 1) f.op x m)).trans ?_
  exact (congrArg (a.app (op V)).hom hv).trans (map_zero _)

omit [SourceTheory] in
private theorem prod_fixes {A B I : Type*} [CommRing A] [AddCommGroup B] [Module A B] (s : Finset I)
    (f : I → A) (m : B) (h : ∀ i ∈ s, f i • m = 0) : (∏ i ∈ s, (1 - f i)) • m = m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, one_smul]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_smul, ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      sub_smul, one_smul, h i (Finset.mem_insert_self _ _), sub_zero]

include C in
/- The weights `weights U n` are normalized. -/
theorem normalized : Normalized (structureRing X) (weights U n) := by
  intro M N a W x m
  rw [weights_sum U n W.unop, distinct, map_prod]
  simp only [map_sub, map_one]
  exact prod_fixes (A := Γ(W.unop.scheme, ⊤)) _
    (fun b : Fin (n + 1) × Fin (n + 1) => (assemble x).schemeMap.appTop.hom (same U n b.1 b.2))
    _ (fun b hb => same_vanish U n C M N a W.unop x m b.1 b.2 (Finset.mem_filter.mp hb).2)

include C in
omit [IsAffine U.scheme] [IsAffine (pair U U).scheme] in
/- If `U.map` is an epimorphism, the chart `U` covers `X`. -/
theorem covered (h : Epi U.map) : Covered (smallEtaleTopology X) U := by
  intro W
  let R := C.chart X U
  let V := Restriction.target (U := U) W
  refine ⟨R.reindex.obj V, (Restriction.siteAdj R).counit.app W, ⟨?_⟩, atlas_cover h W C⟩
  refine ⟨Restriction.down R V ≫ V.hom, ?_⟩
  rw [Functor.map_comp, Category.assoc, ← Restriction.up_map R V, ← Category.assoc,
    ← Functor.map_comp, Restriction.down_up, CategoryTheory.Functor.map_id, Category.id_comp]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

end
