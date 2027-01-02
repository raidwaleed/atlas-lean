/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LocalCharts
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.LocalPullback
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.TargetCharts
import MathlibExt.AlgebraicGeometry.FinitePresentationOfComp

/-!
# Local charts of a base change

Let `W` be the pullback of `f : X ⟶ Z` and `g : Y ⟶ Z` in the category of fine saturated log
schemes, and let `X' ⟶ Z'` be a member of an atlas of `f`. The projection of `W` to `Y` has local
charts above the pullbacks of `X'` and `Z'`.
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

variable [InverseImageTheory.{0}] [N : NativeCategoryModel.{0}] (D : RegularSectionComparisons)

omit [InverseImageTheory.{0}] in
private theorem isIso_map {X Y : LogScheme.{0}} (f : X ⟶ Y) [IsIso f] : IsIso f.map :=
  ⟨(inv f).map, by rw [← comp_map, IsIso.hom_inv_id, id_map],
    by rw [← comp_map, IsIso.inv_hom_id, id_map]⟩

variable {W X Y Z X' Z' W' Y' : FineSaturatedSchemes} {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z}
  {g : Y ⟶ Z} {a : X' ⟶ X} {b : Z' ⟶ Z} {f' : X' ⟶ Z'} {a' : W' ⟶ X'} {r₀ : W' ⟶ W}
  {b' : Y' ⟶ Z'} {c : Y' ⟶ Y} {d : W' ⟶ Y'}

/- The local charts of the projection `q`, above a point of the pullback of `Z'`. -/
private theorem exists_localChart (hd : IsPullback a' d f' b') (hw : d ≫ c = r₀ ≫ q)
    (hr₀ : IsStrict r₀.hom) (hc : IsStrict c.hom)
    (hr₀f : Flat r₀.hom.map) (hr₀p : LocallyOfFinitePresentation r₀.hom.map)
    (hcf : Flat c.hom.map) (hcp : LocallyOfFinitePresentation c.hom.map)
    (hf' : LocallyOfFinitePresentation f'.hom.map) {CX : SmallChart X'.obj}
    {CZ : SmallChart Z'.obj} (A : ChartMorphism D f'.hom CX CZ)
    (hK : IsKummerMonoidMap (CommMonCat.ofHom A.monoidMap)) (hflat : Flat (chartComparison D A))
    (y : Y'.obj.scheme) :
    ∃ C : LocalChart D q.hom, (∃ t, C.targetMap.map t = c.hom.map y) ∧
      ∀ w : W'.obj.scheme, d.hom.map w = y → ∃ v, C.sourceMap.map v = r₀.hom.map w := by
  obtain ⟨T, s, CT, B, hs, hse, hR, t, ht⟩ := exists_target_chart D Y'.property b'.hom CZ y
  let T' : FineSaturatedSchemes := ⟨T, isFineSaturated_of_isStrict hs Y'.property⟩
  let s' : T' ⟶ Y' := ObjectProperty.homMk s
  obtain ⟨V, pV, qV, CV, M, hV, hM, hMf, hqV⟩ :=
    exists_local_pullback D f' (s' ≫ b') A B hK hflat hR hf'
  obtain ⟨V', e₁, e₂, hV', he₂, hV's⟩ := exists_strict_pullback D s' hs d
  let φ : V ≅ V' := hV.isoIsPullback _ _ (hV'.flip.paste_horiz hd)
  have hφ : φ.hom ≫ e₁ = qV := IsPullback.isoIsPullback_hom_snd _ _ _ _
  let r : V ⟶ W := φ.hom ≫ e₂ ≫ r₀
  have hφi : IsIso φ.hom.hom.map := isIso_map φ.hom.hom
  have hrm : r.hom.map = φ.hom.hom.map ≫ e₂.hom.map ≫ r₀.hom.map := by
    change (φ.hom.hom ≫ e₂.hom ≫ r₀.hom).map = _
    rw [comp_map, comp_map]
  have hsm : (s ≫ c.hom).map = s.map ≫ c.hom.map := comp_map _ _
  have he₂e : Etale e₂.hom.map := MorphismProperty.of_isPullback hV's hse
  have hsq : qV ≫ s' ≫ c = r ≫ q := by
    rw [← hφ, Category.assoc, ← Category.assoc e₁, hV'.w, Category.assoc, hw]
    simp only [r, Category.assoc]
  refine ⟨{
    source := V.obj
    target := T
    sourceMap := r.hom
    targetMap := s ≫ c.hom
    localMap := qV.hom
    w := congrArg InducedCategory.Hom.hom hsq
    source_strict := isStrict_comp (isStrict_of_isIso φ.hom.hom) (isStrict_comp he₂ hr₀)
    target_strict := isStrict_comp hs hc
    source_flat := by rw [hrm]; infer_instance
    source_lfp := by rw [hrm]; infer_instance
    target_flat := by rw [hsm]; infer_instance
    target_lfp := by rw [hsm]; infer_instance
    local_lfp := hqV
    sourceChart := CV
    targetChart := CT
    chartMap := M
    chart_kummer := hM
    comparison_flat := hMf }, ⟨t, ?_⟩, fun w hw' ↦ ?_⟩
  · refine (congrArg (fun k : T.scheme ⟶ Y.obj.scheme ↦ k t) hsm).trans ?_
    rw [Scheme.Hom.comp_apply, ht]
  · obtain ⟨v', -, hv'⟩ := Scheme.exists_preimage_of_isPullback hV's t w (ht.trans hw'.symm)
    refine ⟨(inv φ.hom.hom.map) v', ?_⟩
    have hv : φ.hom.hom.map ((inv φ.hom.hom.map) v') = v' := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    refine (congrArg (fun k : V.obj.scheme ⟶ W.obj.scheme ↦ k ((inv φ.hom.hom.map) v'))
      hrm).trans ?_
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv, hv']

/- The projection of a pullback of a Kummer-flat morphism in the category of fine saturated log
schemes is Kummer-flat. -/
theorem isKummerFlat_of_isPullback (h : IsPullback p q f g) (hf : IsKummerFlat D f.hom) :
    IsKummerFlat D q.hom := by
  obtain ⟨hf⟩ := hf
  let 𝒜 := hf.log_flat
  -- The members of the atlas as morphisms of fine saturated log schemes.
  let X' (i : 𝒜.index) : FineSaturatedSchemes :=
    ⟨𝒜.source i, isFineSaturated_of_isStrict (𝒜.source_strict i) X.property⟩
  let Z' (i : 𝒜.index) : FineSaturatedSchemes :=
    ⟨𝒜.target i, isFineSaturated_of_isStrict (𝒜.target_strict i) Z.property⟩
  let a (i : 𝒜.index) : X' i ⟶ X := ObjectProperty.homMk (𝒜.sourceMap i)
  let b (i : 𝒜.index) : Z' i ⟶ Z := ObjectProperty.homMk (𝒜.targetMap i)
  let f' (i : 𝒜.index) : X' i ⟶ Z' i := ObjectProperty.homMk (𝒜.localMap i)
  have hsq (i : 𝒜.index) : a i ≫ f = f' i ≫ b i :=
    ObjectProperty.hom_ext _ ((nonempty_square_iff _ _ _ _).mp ⟨𝒜.log_square i⟩)
  have hf' (i : 𝒜.index) : LocallyOfFinitePresentation (f' i).hom.map := by
    have := 𝒜.source_lfp i
    have := 𝒜.target_lfp i
    have := hf.locally_finite_presentation
    refine locallyOfFinitePresentation_of_comp_of_locallyOfFiniteType (g := (b i).hom.map) ?_ ?_
    · have e : (f' i).hom.map ≫ (b i).hom.map = (a i).hom.map ≫ f.hom.map := by
        rw [← comp_map, ← comp_map]
        exact congrArg (fun k : X' i ⟶ Z ↦ k.hom.map) (hsq i).symm
      rw [e]
      change LocallyOfFinitePresentation ((𝒜.sourceMap i).map ≫ _)
      infer_instance
    · change LocallyOfFiniteType (𝒜.targetMap i).map
      infer_instance
  choose W' a' r₀ hW hr₀ hWs using fun i ↦ exists_strict_pullback D (a i) (𝒜.source_strict i) p
  choose Y' b' c hY hc hYs using fun i ↦ exists_strict_pullback D (b i) (𝒜.target_strict i) g
  have hdw (i : 𝒜.index) : (a' i ≫ f' i) ≫ b i = (r₀ i ≫ q) ≫ g := by
    rw [Category.assoc, ← hsq, ← Category.assoc, (hW i).w, Category.assoc, h.w, Category.assoc]
  let d (i : 𝒜.index) : W' i ⟶ Y' i := (hY i).lift (a' i ≫ f' i) (r₀ i ≫ q) (hdw i)
  have hd₁ (i : 𝒜.index) : d i ≫ b' i = a' i ≫ f' i := (hY i).lift_fst _ _ _
  have hd₂ (i : 𝒜.index) : d i ≫ c i = r₀ i ≫ q := (hY i).lift_snd _ _ _
  have hd (i : 𝒜.index) : IsPullback (a' i) (d i) (f' i) (b' i) := by
    refine IsPullback.of_bot ?_ (hd₁ i).symm (hY i)
    rw [hd₂, ← hsq]
    exact (hW i).paste_vert h
  have hC (i : 𝒜.index) (y : (Y' i).obj.scheme) := exists_localChart D (hd i) (hd₂ i) (hr₀ i) (hc i)
    (MorphismProperty.of_isPullback (hWs i) (𝒜.source_flat i))
    (MorphismProperty.of_isPullback (hWs i) (𝒜.source_lfp i))
    (MorphismProperty.of_isPullback (hYs i) (𝒜.target_flat i))
    (MorphismProperty.of_isPullback (hYs i) (𝒜.target_lfp i)) (hf' i) (𝒜.chartMap i)
    (𝒜.chart_kummer i) (𝒜.comparison_flat i) y
  refine isKummerFlat_of_localCharts W.property Y.property (fun w ↦ ?_) (fun y ↦ ?_)
  · obtain ⟨i, x, hx⟩ := 𝒜.source_cover (p.hom.map w)
    obtain ⟨w', -, hw'⟩ := Scheme.exists_preimage_of_isPullback (hWs i) x w hx
    obtain ⟨C, -, hC⟩ := hC i ((d i).hom.map w')
    obtain ⟨v, hv⟩ := hC w' rfl
    exact ⟨C, v, hv.trans hw'⟩
  · obtain ⟨i, z, hz⟩ := 𝒜.target_cover (g.hom.map y)
    obtain ⟨y', -, hy'⟩ := Scheme.exists_preimage_of_isPullback (hYs i) z y hz
    obtain ⟨C, ⟨t, ht⟩, -⟩ := hC i y'
    exact ⟨C, t, ht.trans hy'⟩

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
