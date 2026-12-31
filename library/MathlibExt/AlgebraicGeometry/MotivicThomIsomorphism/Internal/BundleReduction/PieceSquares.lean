/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.Reduction
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Suspension.ThomSquare
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.CoveringSquare

/-!
# Exact squares for the pieces of a bundle over two opens

For two opens, the pieces of a bundle over them, over their intersection and over their union give
exact squares of reduced complexes, before and after passage to Thom spaces, and the Thom action
commutes with the restriction maps of these squares.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels GeneralMotivicBundleFrameMaps
open PointedMotivicModels PointedMotivicQuotients ReducedMotivicCohomologyModels
open EffectiveMotivicComplexModels MotivicRealizationComparisons
open MotivicAffineQuotientModels MotivicAffineTateComparisons PointedMotivicQuotientMaps
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open MotivicPointedProducts MotivicTateThomModels MotivicTorusClassModels
open MotivicCofiberComparisons GeneralMotivicBundleThom
open FiniteBundleCycleRealization FiniteBundleThomComparisons

variable {k : Type} [Field k] {d : ℕ}

section Lift
variable {X Y Z : SmoothScheme k} {M : X.scheme.left.Modules} {L : Y.scheme.left.Modules}
  {M' : Z.scheme.left.Modules} {G : BundleGeometry X M d} {H : BundleGeometry Y L d}
  {I : BundleGeometry Z M' d} {j : X ⟶ Y} {i : Z ⟶ Y}

/- An open pair over a smaller open factors through one over a larger open, by an open pair. -/
private theorem pair_lift {a : PairOver G H j} (ha : OpenPair a) {b : PairOver I H i}
    (hb : OpenPair b) (hi : Set.range i.left ⊆ Set.range j.left) :
    ∃ (u : Z ⟶ X) (r : PairOver I G u), u ≫ j = i ∧ r.total ≫ a.total = b.total ∧ OpenPair r ∧
      r.map ≫ a.map = b.map := by
  obtain ⟨u, hu⟩ := factor_open i j ha.baseOpen hi
  obtain ⟨v, hv⟩ := factor_open b.total a.total ha.totalOpen (by
    rw [ha.totalRange]
    rintro _ ⟨y, rfl⟩
    apply hi
    exact ⟨I.projection.left y, congrArg (fun f : I.smoothTotal ⟶ Y => f.left y) b.over.symm⟩)
  obtain ⟨w, hw⟩ := factor_open b.openMap a.openMap ha.openOpen (by
    rw [ha.openRange]
    rintro _ ⟨y, rfl⟩
    apply hi
    have he : I.complementInclusion ≫ I.projection ≫ i =
        b.openMap ≫ H.complementInclusion ≫ H.projection := by
      rw [← b.over, ← Category.assoc, b.square, Category.assoc]
    exact ⟨I.projection.left (I.complementInclusion.left y),
      congrArg (fun f : I.complement ⟶ Y => f.left y) he⟩)
  have h₁ : v ≫ G.projection = I.projection ≫ u := by
    apply open_mono j ha.baseOpen
    rw [Category.assoc, ← a.over, ← Category.assoc, hv, b.over, Category.assoc, hu]
  have h₂ : I.complementInclusion ≫ v = w ≫ G.complementInclusion := by
    apply open_mono a.total ha.totalOpen
    rw [Category.assoc, hv, b.square, Category.assoc, a.square, ← Category.assoc, hw]
  have io₁ := ha.totalOpen
  have io₂ := ha.openOpen
  have opn {A B C : SmoothScheme k} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (e : f ≫ g = h)
      (hg : IsOpenImmersion g.left) (hh : IsOpenImmersion h.left) : IsOpenImmersion f.left := by
    have e' : f.left ≫ g.left = h.left := congrArg (fun t : A ⟶ C => t.left) e
    have : IsOpenImmersion (f.left ≫ g.left) := e' ▸ hh
    exact IsOpenImmersion.of_comp f.left g.left
  let r : PairOver I G u := ⟨v, h₁, w, h₂⟩
  refine ⟨u, r, hu, hv, ⟨opn u j i hu ha.baseOpen hb.baseOpen,
    opn v a.total b.total hv ha.totalOpen hb.totalOpen,
    opn w a.openMap b.openMap hw ha.openOpen hb.openOpen, ?_, ?_⟩, ?_⟩
  · ext e
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨I.projection.left y, congrArg (fun f : I.smoothTotal ⟶ X => f.left y) h₁.symm⟩
    · rintro ⟨z, hz⟩
      have h : a.total.left e ∈ Set.range b.total.left := by
        rw [hb.totalRange]
        refine ⟨z, ?_⟩
        have e₁ : H.projection.left (a.total.left e) = j.left (G.projection.left e) :=
          congrArg (fun f : G.smoothTotal ⟶ Y => f.left e) a.over
        have e₂ : j.left (u.left z) = i.left z := congrArg (fun f : Z ⟶ Y => f.left z) hu
        rw [e₁, ← hz, e₂]
      obtain ⟨y, hy⟩ := h
      refine ⟨y, a.total.left.isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : I.smoothTotal ⟶ H.smoothTotal => f.left y) hv).trans hy
  · ext e
    constructor
    · rintro ⟨y, rfl⟩
      have h : I.complementInclusion ≫ I.projection ≫ u =
          w ≫ G.complementInclusion ≫ G.projection := by
        rw [← h₁, ← Category.assoc, h₂, Category.assoc]
      exact ⟨I.projection.left (I.complementInclusion.left y),
        congrArg (fun f : I.complement ⟶ X => f.left y) h⟩
    · rintro ⟨z, hz⟩
      have h : a.openMap.left e ∈ Set.range b.openMap.left := by
        rw [hb.openRange]
        refine ⟨z, ?_⟩
        have e₀ : a.openMap ≫ H.complementInclusion ≫ H.projection =
            G.complementInclusion ≫ G.projection ≫ j := by
          rw [← a.over, ← Category.assoc, ← a.square, Category.assoc]
        have e₁ : H.projection.left (H.complementInclusion.left (a.openMap.left e)) =
            j.left (G.projection.left (G.complementInclusion.left e)) :=
          congrArg (fun f : G.complement ⟶ Y => f.left e) e₀
        have e₂ : j.left (u.left z) = i.left z := congrArg (fun f : Z ⟶ Y => f.left z) hu
        have hz' : u.left z = G.projection.left (G.complementInclusion.left e) := hz
        exact e₂.symm.trans ((congrArg j.left hz').trans e₁.symm)
      obtain ⟨y, hy⟩ := h
      refine ⟨y, a.openMap.left.isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : I.complement ⟶ H.complement => f.left y) hw).trans hy
  · rw [← PairOver.map_comp]
    apply PairOver.ext_on_total
    rw [PairOver.after_quotient, PairOver.after_quotient]
    change (representedMap (v ≫ a.total)).right ≫ _ = _
    rw [hv]

/- Diagonals are natural for maps of pairs. -/
theorem pair_diagonal_natural {u : Z ⟶ X} (r : PairOver I G u) (Δ : BundleThomDiagonals I)
    (Δ' : BundleThomDiagonals G) (W : PointedSpaces (k := k)) :
    smashMap (𝟙 W) r.map ≫ Δ'.map W =
      Δ.map W ≫ smashMap (smashMap (𝟙 W) (representedMap u)) r.map := by
  have ht (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) (v : U.unop ⟶ I.smoothTotal) :
      (r.map.right.app U).app n (totalThomSection I n U v) =
        totalThomSection G n U (v ≫ r.total) := on_thom r n U v
  apply thom_ext I
  intro n U x v
  change ((Δ'.map W).right.app U).app n (((smashMap (𝟙 W) r.map).right.app U).app n _) =
    ((smashMap (smashMap (𝟙 W) (representedMap u)) r.map).right.app U).app n
      (((Δ.map W).right.app U).app n _)
  rw [smashSection_map, ht, Δ'.normalization, Δ.normalization, smashSection_map,
    smashSection_map, ht, Category.assoc, r.over, ← Category.assoc]
  rfl

end Lift

section Pieces
variable {X : SmoothScheme k} {M : X.scheme.left.Modules} {G : BundleGeometry X M d}

/- The maps of pairs between four pieces over two opens, their intersection and their union. -/
structure PieceSquare (y₀ y₁ y₂ y₃ : Piece G) where
  {u₁ : y₀.base ⟶ y₁.base}
  {u₂ : y₀.base ⟶ y₂.base}
  {v₁ : y₁.base ⟶ y₃.base}
  {v₂ : y₂.base ⟶ y₃.base}
  r₁ : PairOver y₀.bundle y₁.bundle u₁
  r₂ : PairOver y₀.bundle y₂.bundle u₂
  s₁ : PairOver y₁.bundle y₃.bundle v₁
  s₂ : PairOver y₂.bundle y₃.bundle v₂
  open₁ : OpenPair r₁
  open₂ : OpenPair r₂
  open₁' : OpenPair s₁
  open₂' : OpenPair s₂
  map₁ : r₁.map ≫ y₁.map = y₀.map
  map₂ : r₂.map ≫ y₂.map = y₀.map
  map₁' : s₁.map ≫ y₃.map = y₁.map
  map₂' : s₂.map ≫ y₃.map = y₂.map
  base : PointSquare u₁ u₂ v₁ v₂
  total : PointSquare r₁.total r₂.total s₁.total s₂.total

theorem pieceSquare_exists {Δ : BundleThomDiagonals G} (aa : OpenAtlas G Δ)
    (U V : X.scheme.left.Opens) : Nonempty (PieceSquare (aa.part (U ⊓ V)) (aa.part U)
      (aa.part V) (aa.part (U ⊔ V))) := by
  obtain ⟨a₀, h₀, m₀⟩ := aa.restricted (U ⊓ V)
  obtain ⟨a₁, h₁, m₁⟩ := aa.restricted U
  obtain ⟨a₂, h₂, m₂⟩ := aa.restricted V
  obtain ⟨a₃, h₃, m₃⟩ := aa.restricted (U ⊔ V)
  have R₀ := aa.range (U ⊓ V)
  have R₁ := aa.range U
  have R₂ := aa.range V
  have R₃ := aa.range (U ⊔ V)
  have le₀₁ : Set.range (aa.part (U ⊓ V)).j.left ⊆ Set.range (aa.part U).j.left := by
    rw [R₀, R₁]; exact inf_le_left
  have le₀₂ : Set.range (aa.part (U ⊓ V)).j.left ⊆ Set.range (aa.part V).j.left := by
    rw [R₀, R₂]; exact inf_le_right
  have le₁₃ : Set.range (aa.part U).j.left ⊆ Set.range (aa.part (U ⊔ V)).j.left := by
    rw [R₁, R₃]; exact le_sup_left
  have le₂₃ : Set.range (aa.part V).j.left ⊆ Set.range (aa.part (U ⊔ V)).j.left := by
    rw [R₂, R₃]; exact le_sup_right
  obtain ⟨u₁, r₁, eu₁, et₁, hr₁, hm₁⟩ := pair_lift h₁ h₀ le₀₁
  obtain ⟨u₂, r₂, eu₂, et₂, hr₂, hm₂⟩ := pair_lift h₂ h₀ le₀₂
  obtain ⟨v₁, s₁, ev₁, es₁, hs₁, hn₁⟩ := pair_lift h₃ h₁ le₁₃
  obtain ⟨v₂, s₂, ev₂, es₂, hs₂, hn₂⟩ := pair_lift h₃ h₂ le₂₃
  have inter : Set.range (aa.part U).j.left ∩ Set.range (aa.part V).j.left ⊆
      Set.range (aa.part (U ⊓ V)).j.left := by rw [R₀, R₁, R₂]; exact fun _ h => h
  have union : Set.range (aa.part (U ⊔ V)).j.left ⊆
      Set.range (aa.part U).j.left ∪ Set.range (aa.part V).j.left := by
    rw [R₁, R₂, R₃]; exact (TopologicalSpace.Opens.coe_sup U V).le
  exact ⟨{
    r₁ := r₁
    r₂ := r₂
    s₁ := s₁
    s₂ := s₂
    open₁ := hr₁
    open₂ := hr₂
    open₁' := hs₁
    open₂' := hs₂
    map₁ := by rw [← m₀, ← m₁, hm₁]
    map₂ := by rw [← m₀, ← m₂, hm₂]
    map₁' := by rw [← m₁, ← m₃, hn₁]
    map₂' := by rw [← m₂, ← m₃, hn₂]
    base := pointSquare_of_opens h₀.baseOpen h₁.baseOpen h₂.baseOpen h₃.baseOpen eu₁ eu₂ ev₁ ev₂
      inter union
    total := pointSquare_of_opens h₀.totalOpen h₁.totalOpen h₂.totalOpen h₃.totalOpen et₁ et₂
      es₁ es₂ (by
        rw [h₀.totalRange, h₁.totalRange, h₂.totalRange, ← Set.preimage_inter]
        exact Set.preimage_mono inter) (by
        rw [h₁.totalRange, h₂.totalRange, h₃.totalRange, ← Set.preimage_union]
        exact Set.preimage_mono union) }⟩

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] (F : ReducedFreeNisSystem k)
  (W : PointedSpaces (k := k)) {y₀ y₁ y₂ y₃ : Piece G} (q : PieceSquare y₀ y₁ y₂ y₃)

/- The reduced complex of `W ∧ Y₊` for a piece `Y`, in the derived category. -/
abbrev baseComplex (y : Piece G) :=
  DerivedCategory.Q.obj ((reducedComplexFunctor F).obj (smash W (representedPointed y.base)))

/- The reduced complex of `W ∧ Th(Y)` for a piece `Y`, in the derived category. -/
abbrev thomComplex (y : Piece G) :=
  DerivedCategory.Q.obj ((reducedComplexFunctor F).obj (smash W y.bundle.thom))

/- The exact square of the base schemes. -/
def PieceSquare.baseSquare : Square (baseComplex F W y₀) (baseComplex F W y₁)
    (baseComplex F W y₂) (baseComplex F W y₃) :=
  coveringSquare F ((IntersectionSquare.const W).smashSquare q.base.represented)
    (q.base.represented_cover.smash_left W)

/- The exact square of the Thom spaces. -/
def PieceSquare.thomSquare : Square (thomComplex F W y₀) (thomComplex F W y₁)
    (thomComplex F W y₂) (thomComplex F W y₃) :=
  coveringSquare F ((IntersectionSquare.const W).smashSquare
    (q.total.thom q.open₁ q.open₂ q.open₁' q.open₂')) (q.total.thom_cover.smash_left W)

end Pieces

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
