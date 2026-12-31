/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.EtaleAtlasBaseChange

/-!
# Charts of distinct ordered lifts

Inside the tuple chart the locus where the legs are pairwise distinct is
open and closed. Above the width this locus is empty. A family of legs
factors through it if no two coincide at any field-valued point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open scoped AlgebraicGeometry

universe u

variable {X : SourceSpace.{u}} (U : EtaleChart X) (n : ℕ)
    [IsAffine U.scheme] [IsAffine (pair U U).scheme]

/- The open of the tuple chart where all entries are distinct. -/
abbrev locus := (tuple U n).scheme.basicOpen (distinct U n)

/- The chart of tuples of `n + 1` distinct lifts. -/
def orderedChart : EtaleChart X where
  scheme := locus U n
  map := represented.map (locus U n).ι ≫ (tuple U n).map
  etale := EtaleChart.etale_precomp _ _

/- The inclusion of the ordered chart into the tuple chart. -/
def into : orderedChart U n ⟶ tuple U n := ⟨(locus U n).ι, rfl⟩

/- The `i`-th entry of the ordered chart. -/
def entry (i : Fin (n + 1)) : orderedChart U n ⟶ U := into U n ≫ leg U n i

private instance mono_into : Mono (into U n) where
  right_cancellation _ _ e := ChartHom.ext ((cancel_mono (locus U n).ι).mp
    (congrArg ChartHom.schemeMap e))

/- The ordered chart is affine if the tuple chart is. -/
theorem ordered_affine [IsAffine (tuple U n).scheme] : IsAffine (orderedChart U n).scheme :=
  (isAffineOpen_top (tuple U n).scheme).basicOpen (distinct U n)

/- The ordered chart is empty if `n + 1` exceeds a bound for the width of `U`. -/
theorem ordered_empty [IsAffine (tuple U n).scheme] {b : ℕ} (hb : Width U b) (hn : b < n + 1) :
    IsEmpty (orderedChart U n).scheme := by
  change IsEmpty (locus U n : Scheme)
  rw [locus, distinct_zero U n hb hn, Scheme.basicOpen_zero]
  exact ⟨fun z => z.property.elim⟩

section Field

variable {K : Type u} [Field K] (f : Spec (.of K) ⟶ (tuple U n).scheme)

/- A field-valued point satisfies `distinct U n = 1` iff its entries are distinct. -/
theorem distinct_at : f.appTop.hom (distinct U n) = 1 ↔
    Function.Injective (fun i => f ≫ (leg U n i).schemeMap) := by
  let e := Scheme.ΓSpecIso (.of K)
  let a : sections U n →+* K := e.hom.hom.comp f.appTop.hom
  have h (i j : Fin (n + 1)) : a (same U n i j) = 1 ↔
      f ≫ (leg U n i).schemeMap = f ≫ (leg U n j).schemeMap := by
    change e.hom.hom (f.appTop.hom (same U n i j)) = 1 ↔ _
    rw [← map_one e.hom.hom, (ConcreteCategory.bijective_of_isIso e.hom).1.eq_iff]
    exact (chart_equalizer (leg U n i) (leg U n j)).choose_spec.2 f
  rw [← (ConcreteCategory.bijective_of_isIso e.hom).1.eq_iff, map_one]
  change a (distinct U n) = 1 ↔ _
  have hn : a (distinct U n) = 1 ↔ a (distinct U n) ≠ 0 :=
    ⟨fun e => by
      rw [e]; exact one_ne_zero, ((distinct_idempotent U n).map a).eq_zero_or_one.resolve_left⟩
  rw [hn, distinct, map_prod, Finset.prod_ne_zero_iff]
  constructor
  · intro ha i j he
    by_contra hne
    exact ha (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      (by rw [map_sub, map_one, (h i j).mpr he, sub_self])
  · intro hi b hb
    rw [map_sub, map_one, ne_eq, sub_eq_zero, eq_comm, h]
    exact fun e => (Finset.mem_filter.mp hb).2 (hi e)

/- The entries of a field-valued point of the ordered chart are distinct. -/
theorem entries_injective (g : Spec (.of K) ⟶ (orderedChart U n).scheme) :
    Function.Injective (fun i => g ≫ (entry U n i).schemeMap) := by
  have he : (g ≫ (locus U n).ι).appTop.hom (distinct U n) = 1 := by
    rw [Scheme.Hom.comp_appTop]
    change g.appTop.hom ((locus U n).ι.appTop.hom (distinct U n)) = 1
    rw [basic_one _ (distinct_idempotent U n), map_one]
  intro i j h
  apply (distinct_at U n _).mp he
  dsimp only
  erw [Category.assoc, Category.assoc]
  exact h

end Field

variable {U n} {W : EtaleChart X} (a : Fin (n + 1) → (W ⟶ U))

/- The maps `a i` are distinct at every field-valued point. -/
def Apart : Prop := ∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ W.scheme),
  Function.Injective (fun i => x ≫ (a i).schemeMap)

private theorem range_locus (ha : Apart a) : Set.range (assemble a).schemeMap ⊆ locus U n := by
  rintro _ ⟨x, rfl⟩
  let f := W.scheme.fromSpecResidueField x
  have he : (f ≫ (assemble a).schemeMap).appTop.hom (distinct U n) = 1 := by
    apply (distinct_at U n _).mpr
    have h (i : Fin (n + 1)) : (assemble a).schemeMap ≫ (leg U n i).schemeMap = (a i).schemeMap :=
      congrArg ChartHom.schemeMap (assemble_leg a i)
    simp only [Category.assoc, h]
    exact ha _ f
  have hx : (default : Spec (.of (W.scheme.residueField x))) ∈
      (f ≫ (assemble a).schemeMap) ⁻¹ᵁ locus U n := by
    rw [locus, Scheme.preimage_basicOpen_top, he, Scheme.basicOpen_one]
    trivial
  rw [Scheme.Hom.mem_preimage] at hx
  simpa only [f, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using! hx

/- The map to the ordered chart given by maps that are distinct at every point. -/
def order (ha : Apart a) : W ⟶ orderedChart U n := by
  let k := IsOpenImmersion.lift (locus U n).ι (assemble a).schemeMap (by
    rw [Scheme.Opens.range_ι]
    exact range_locus a ha)
  refine ⟨k, ?_⟩
  change represented.map k ≫ represented.map (locus U n).ι ≫ (tuple U n).map = _
  rw [← Category.assoc, ← Functor.map_comp, IsOpenImmersion.lift_fac, (assemble a).commutes]

/- The entries of `order a ha` are the maps `a i`. -/
theorem order_entry (ha : Apart a) (i : Fin (n + 1)) : order a ha ≫ entry U n i = a i := by
  have he : order a ha ≫ into U n = assemble a := ChartHom.ext (IsOpenImmersion.lift_fac _ _ _)
  rw [entry, ← Category.assoc, he, assemble_leg]

/- Maps to the ordered chart are equal if their entries are. -/
theorem order_ext (f g : W ⟶ orderedChart U n) (h : ∀ i, f ≫ entry U n i = g ≫ entry U n i) :
    f = g := by
  rw [← cancel_mono (into U n)]
  apply tuple_ext
  intro i
  rw [Category.assoc, Category.assoc]
  exact h i

variable (U n)

/- The map that forgets the first entry. -/
def forgetLeg : orderedChart U (n + 1) ⟶ orderedChart U n :=
  order (fun i => entry U (n + 1) i.succ)
    (fun _ _ f => (entries_injective U (n + 1) f).comp (Fin.succ_injective _))

/- The chart `U`, as the ordered chart with one entry. -/
def singleton : U ⟶ orderedChart U 0 :=
  order (fun _ => 𝟙 U) (fun _ _ _ _ _ _ => by omega)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
