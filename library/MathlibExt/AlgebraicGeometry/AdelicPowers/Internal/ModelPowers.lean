/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.FibrePowers
public import MathlibExt.AlgebraicGeometry.CompactificationMetricExtensions
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.LineBundlePullback

/-!
# Powers of arithmetic models and of their adelic metrics

Let `X` be a scheme over a field `K` with a family of places, let `L` and `Q` be line bundles on `X`
and let `ψ` be a homogeneous map of degree `r` from the sections of `L` to those of `Q`, such as the
tensor power `s ↦ s ^ ⊗ r` for `Q = L ^ ⊗ r`.

## Main definitions and results

* `modelPower`: the arithmetic model of `Q` with the same schemes as a given arithmetic model of `L`
  and the `r`-th tensor power of its line bundle.
* `metricPower`: the metrics on `Q` at all places for which `‖ψ z‖ = ‖z‖ ^ r`.
* `integralModelPower`: the power of a metric on `L` given by integral frames of an arithmetic model
  is given by integral frames of the power of the model.
* `nonempty_extension_modelPower`: if a metric on `L` extends to the generic compactification of a
  model, then its power extends to that of the power of the model.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.AdelicArithmeticModelFrames
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CompactificationMetricExtensions
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres (CompletedResidue NonArchPoint evaluateSection)
open AlgebraicGeometry.Scheme.Modules (IsFrameOn)
open AlgebraicGeometry.Scheme.Modules.TestSection (exists_frame)

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L Q : X.left.Modules} {r : ℕ}

local notation "pbo" => localPullbackOn

/-! ### The power of an arithmetic model -/

section Model

variable (M : ArithmeticModel A X L)

-- The morphism from `X` to an arithmetic model of a line bundle on `X`.
abbrev toModel : X.left ⟶ M.scheme := M.openMap.left ≫ M.genericMap

private theorem placeModelLine_localPullbackOn (v : A.places) (U : M.scheme.Opens)
    (W : (placeScheme A X v).left.Opens) (h : W ≤ placeModelMap M v ⁻¹ᵁ U) (s : Γ(M.line, U)) :
    (placeModelLine M v).hom.app W (pbo (placeModelMap M v) M.line U W h s) =
      pbo (placeProjection A X v) L (toModel M ⁻¹ᵁ U) W h (M.genericLine.hom.app (toModel M ⁻¹ᵁ U)
        (pbo (toModel M) M.line U (toModel M ⁻¹ᵁ U) le_rfl s)) := by
  refine (congrArg (((Scheme.Modules.pullback (placeProjection A X v)).map M.genericLine.hom).app W)
    (comp_inv_localPullbackOn (toModel M) le_rfl (placeProjection A X v) h s)).trans ?_
  exact map_localPullbackOn (placeProjection A X v) h M.genericLine.hom _

private theorem pullModelSection_eq (v : A.places) (U : M.scheme.Opens) (s : Γ(M.line, U)) :
    pullModelSection M v s = pbo (placeProjection A X v) L (toModel M ⁻¹ᵁ U)
      (placeModelMap M v ⁻¹ᵁ U) le_rfl (M.genericLine.hom.app (toModel M ⁻¹ᵁ U)
        (pbo (toModel M) M.line U (toModel M ⁻¹ᵁ U) le_rfl s)) := by
  rw [← placeModelLine_localPullbackOn M v U (placeModelMap M v ⁻¹ᵁ U) le_rfl s,
    localPullbackOn_self]
  rfl

private theorem exists_genericLine (ψ : HomogeneousMap L Q r) :
    ∃ e : (Scheme.Modules.pullback (toModel M)).obj (power M.line r) ≅ Q,
      ∀ (U : M.scheme.Opens) (W : X.left.Opens) (h : W ≤ toModel M ⁻¹ᵁ U) (s : Γ(M.line, U)),
        e.hom.app W (pbo (toModel M) (power M.line r) U W h (powerSectionAt M.line U s r)) =
          ψ.map W (M.genericLine.hom.app W (pbo (toModel M) M.line U W h s)) := by
  obtain ⟨e, he⟩ := exists_iso_of_homogeneousMaps (M.isLine.pullback (toModel M))
    ((HomogeneousMap.tensorPow M.line r).pullback (toModel M) M.isLine)
    (ψ.precompIso M.genericLine)
  exact ⟨e, fun U W h s ↦ (congrArg _ ((HomogeneousMap.tensorPow M.line r).pullback_map (toModel M)
    M.isLine U W h s).symm).trans (he W _)⟩

-- Let `M` be an arithmetic model of a line bundle `L` on `X`, with line bundle `𝓛`, and let `ψ` be
-- a homogeneous map of degree `r` from the sections of `L` to those of a sheaf of modules `Q`. This
-- is the isomorphism from the pullback of `𝓛 ^ ⊗ r` to `X` to `Q` which sends `s ^ ⊗ r` to `ψ s`.
def genericLinePower (ψ : HomogeneousMap L Q r) :
    (Scheme.Modules.pullback (toModel M)).obj (power M.line r) ≅ Q :=
  (exists_genericLine M ψ).choose

-- Let `M` be an arithmetic model of a line bundle `L` on `X`, with line bundle `𝓛`, and let `ψ` be
-- a homogeneous map of degree `r` from the sections of `L` to those of a sheaf of modules `Q`. The
-- `r`-th power of `M` along `ψ` is the arithmetic model of `Q` with the same schemes and morphisms
-- as `M`, with the line bundle `𝓛 ^ ⊗ r`, and with the identification of the pullback of `𝓛 ^ ⊗ r`
-- to `X` with `Q` which sends `s ^ ⊗ r` to `ψ s`.
@[expose] def modelPower (ψ : HomogeneousMap L Q r) : ArithmeticModel A X Q :=
  { base := M.base
    scheme := M.scheme
    structureMap := M.structureMap
    proper := M.proper
    flat := M.flat
    presentation := M.presentation
    compactification := M.compactification
    generic_proper := M.generic_proper
    openMap := M.openMap
    openImmersion := M.openImmersion
    dense := M.dense
    genericMap := M.genericMap
    genericSquare := M.genericSquare
    line := power M.line r
    isLine := M.isLine.power r
    genericLine := genericLinePower M ψ }

variable (ψ : HomogeneousMap L Q r)

private theorem modelPower_genericLine (U : M.scheme.Opens) (W : X.left.Opens)
    (h : W ≤ toModel M ⁻¹ᵁ U) (s : Γ(M.line, U)) :
    (modelPower M ψ).genericLine.hom.app W
      (pbo (toModel M) (power M.line r) U W h (powerSectionAt M.line U s r)) =
        ψ.map W (M.genericLine.hom.app W (pbo (toModel M) M.line U W h s)) :=
  (exists_genericLine M ψ).choose_spec U W h s

theorem modelPower_pullModelSection (hL : IsLineBundle L) (v : A.places) (U : M.scheme.Opens)
    (s : Γ(M.line, U)) :
    pullModelSection (modelPower M ψ) v (U := U) (powerSectionAt M.line U s r) =
      (ψ.pullback (placeProjection A X v) hL).map _ (pullModelSection M v s) := by
  rw [pullModelSection_eq M v U s, HomogeneousMap.pullback_map]
  refine (pullModelSection_eq (modelPower M ψ) v U (powerSectionAt M.line U s r)).trans ?_
  exact congrArg _ (modelPower_genericLine M ψ U _ le_rfl s)

end Model

/-! ### Powers of metrics at all places -/

theorem norm_smul_fibre (N : MetrizedLine A X L) (v : A.places)
    (p : ValuedLineFibres.Point (A.completion v) (placeScheme A X v))
    (c : CompletedResidue (A.completion v) (placeScheme A X v) p) (z : Fibre N v p) :
    norm N v p (c • z) = ‖c‖ * norm N v p z :=
  ((N.metric v).fibreNorm p).homogeneous c z

private theorem exists_metricPower (N : MetrizedLine A X L) (ψ : HomogeneousMap L Q r)
    (hQ : IsLineBundle Q) : ∃ P : MetrizedLine A X Q, ∀ (v : A.places)
      (p : ValuedLineFibres.Point (A.completion v) (placeScheme A X v)) (z : Fibre N v p),
        norm P v p ((ψ.pullback (placeProjection A X v) N.line).fibre p (N.metric v).line z) =
          norm N v p z ^ r := by
  choose P hP using fun v ↦ exists_metrizedLine (ψ.pullback (placeProjection A X v) N.line)
    (N.metric v) (hQ.pullback (placeProjection A X v))
  exact ⟨⟨hQ, P⟩, hP⟩

-- Let `N` be a family of metrics on a line bundle `L` at all places of `K`, and let `ψ` be a
-- homogeneous map of degree `r` from the sections of `L` to those of a line bundle `Q`. The `r`-th
-- power of `N` along `ψ` is the family of metrics on `Q` for which `‖ψ z‖ = ‖z‖ ^ r` for every
-- vector `z` of a completed fibre of `L` at any place.
def metricPower (N : MetrizedLine A X L) (ψ : HomogeneousMap L Q r) (hQ : IsLineBundle Q) :
    MetrizedLine A X Q :=
  (exists_metricPower N ψ hQ).choose

theorem norm_metricPower (N : MetrizedLine A X L) (ψ : HomogeneousMap L Q r) (hQ : IsLineBundle Q)
    (hL : IsLineBundle L) (v : A.places)
    (p : ValuedLineFibres.Point (A.completion v) (placeScheme A X v))
    (hL' : IsLineBundle (placeLine A X L v)) (z : Fibre N v p) :
    norm (metricPower N ψ hQ) v p ((ψ.pullback (placeProjection A X v) hL).fibre p hL' z) =
      norm N v p z ^ r :=
  (exists_metricPower N ψ hQ).choose_spec v p z

/-! ### Powers of integral frames -/

section Frame

variable {M : ArithmeticModel A X L} (hL : IsLineBundle L) (ψ : HomogeneousMap L Q r)
  (hQ : IsLineBundle Q) {v : A.places} {h : ∀ a b : A.completion v, ‖a + b‖ ≤ max ‖a‖ ‖b‖}
  {p : NonArchPoint (A.completion v) (placeScheme A X v)}

-- The centre of an arithmetic model at a nonarchimedean point, as a centre of a power of the model.
@[expose] def centrePower (C : Centre M v h p) : Centre (modelPower M ψ) v h p :=
  ⟨C.map, C.base, C.generic⟩

include hQ in
private theorem exists_framePower {C : Centre M v h p} (F : FrameAt M C) :
    ∃ F' : FrameAt (modelPower M ψ) (centrePower ψ C), F'.fibreBasis () =
      (ψ.pullback (placeProjection A X v) hL).fibre p.val (hL.pullback (placeProjection A X v))
        (F.fibreBasis ()) := by
  have h1 (y : M.scheme) (hy : y ∈ F.openSet) := exists_basis_of_bijective
    ((HomogeneousMap.tensorPow M.line r).bijective_smul_germ M.isLine hy F.sectionValue (by
      have := bijective_smul_of_basis (F.basis y hy)
      rwa [F.local_generator y hy] at this))
  choose b hb using h1
  have hw : (ψ.pullback (placeProjection A X v) hL).fibre p.val
      (hL.pullback (placeProjection A X v)) (F.fibreBasis ()) ≠ 0 :=
    fibre_ne_zero _ _ _ (F.fibreBasis.ne_zero ())
  obtain ⟨c, hc⟩ := exists_basis_of_ne_zero p.val (hQ.pullback (placeProjection A X v)) hw
  refine ⟨{ openSet := F.openSet, centre_mem := F.centre_mem, point_mem := F.point_mem
            sectionValue := powerSectionAt M.line F.openSet F.sectionValue r
            basis := b, local_generator := hb, fibreBasis := c, fibre_generator := ?_ }, hc⟩
  refine hc.trans ((congrArg ((ψ.pullback (placeProjection A X v) hL).fibre p.val
    (hL.pullback (placeProjection A X v))) F.fibre_generator).trans ?_)
  refine (fibre_evaluateSection p.val _ _ _ F.point_mem).trans ?_
  exact congrArg (fun s ↦ evaluateSection _ _ _ s p.val F.point_mem)
    (modelPower_pullModelSection M ψ hL v F.openSet F.sectionValue).symm

-- The integral frame of the `r`-th power of an arithmetic model given by the `r`-th tensor power of
-- the section of an integral frame of the model.
def framePower {C : Centre M v h p} (F : FrameAt M C) :
    FrameAt (modelPower M ψ) (centrePower ψ C) :=
  (exists_framePower hL ψ hQ F).choose

private theorem norm_eq_frameNorm {M : ArithmeticModel A X L} {C : Centre M v h p}
    (F : FrameAt M C) (N : MetrizedLine A X L) (hN : norm N v p.val (F.fibreBasis ()) = 1)
    (z : Fibre N v p.val) : norm N v p.val z = frameNorm M F z := by
  have h1 : F.fibreBasis.repr z () • F.fibreBasis () = z := by
    have := F.fibreBasis.sum_repr z
    rwa [Finset.univ_unique, Finset.sum_singleton] at this
  refine (congrArg (norm N v p.val) h1).symm.trans ?_
  rw [norm_smul_fibre, hN, mul_one]
  rfl

private theorem norm_framePower {C : Centre M v h p} (F : FrameAt M C) (N : MetrizedLine A X L)
    (hN : ∀ z : Fibre N v p.val, norm N v p.val z = frameNorm M F z)
    (z : Fibre (metricPower N ψ hQ) v p.val) :
    norm (metricPower N ψ hQ) v p.val z =
      frameNorm (modelPower M ψ) (framePower hL ψ hQ F) z := by
  have h1 : norm N v p.val (F.fibreBasis ()) = 1 := by
    rw [hN, frameNorm, Basis.repr_self, Finsupp.single_eq_same, norm_one]
  apply norm_eq_frameNorm
  rw [framePower, (exists_framePower hL ψ hQ F).choose_spec, norm_metricPower, h1, one_pow]

end Frame

-- Suppose that a family of metrics on a line bundle `L` is given at every nonarchimedean place by
-- integral frames of an arithmetic model `M` of `L`, and let `ψ` be a homogeneous map of degree `r`
-- from the sections of `L` to those of a line bundle `Q`. Then the `r`-th power of this family of
-- metrics along `ψ` is given at every nonarchimedean place by integral frames of the `r`-th power
-- of `M`.
@[expose] def integralModelPower
    (M : AdelicModelMetricSequences.ModelMetric (A := A) (X := X) (L := L))
    (ψ : HomogeneousMap L Q r) (hQ : IsLineBundle Q) :
    AdelicModelMetricSequences.ModelMetric (A := A) (X := X) (L := Q) where
  model := modelPower M.model ψ
  metric := metricPower M.metric ψ hQ
  centre v h p := centrePower ψ (M.centre v h p)
  frame v h p := framePower M.metric.line ψ hQ (M.frame v h p)
  normalized v h p z := by
    exact norm_framePower M.metric.line ψ hQ (M.frame v h p) M.metric (M.normalized v h p) z

/-! ### Extension to the generic compactification -/

section Extension

section Schemes

variable {X₀ X₁ X₂ X₃ Y : Scheme.{0}} (g : X₁ ⟶ X₀) (p : X₂ ⟶ X₁) (o : X₃ ⟶ X₂) (q : X₃ ⟶ Y)
  (j : Y ⟶ X₀) (e : o ≫ p ≫ g = q ≫ j)

private def openIso {F : X₀.Modules} {L : Y.Modules}
    (i : (Scheme.Modules.pullback j).obj F ≅ L) : (Scheme.Modules.pullback o).obj
      ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback g).obj F)) ≅
        (Scheme.Modules.pullback q).obj L :=
  (Scheme.Modules.pullback o).mapIso ((Scheme.Modules.pullbackComp p g).app F) ≪≫
    (Scheme.Modules.pullbackComp o (p ≫ g)).app F ≪≫
      eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj F) e) ≪≫
        ((Scheme.Modules.pullbackComp q j).app F).symm ≪≫ (Scheme.Modules.pullback q).mapIso i

private def openSection (F : X₀.Modules) (U : X₀.Opens) (s : Γ(F, U)) :
    Γ((Scheme.Modules.pullback o).obj ((Scheme.Modules.pullback p).obj
      ((Scheme.Modules.pullback g).obj F)), o ⁻¹ᵁ p ⁻¹ᵁ g ⁻¹ᵁ U) :=
  pbo o _ (p ⁻¹ᵁ g ⁻¹ᵁ U) _ le_rfl (pbo p _ (g ⁻¹ᵁ U) _ le_rfl (pbo g F U _ le_rfl s))

include e in
private theorem preimage_le_of_comp_eq (U : X₀.Opens) :
    o ⁻¹ᵁ p ⁻¹ᵁ g ⁻¹ᵁ U ≤ q ⁻¹ᵁ j ⁻¹ᵁ U := by
  change (o ≫ p ≫ g) ⁻¹ᵁ U ≤ (q ≫ j) ⁻¹ᵁ U
  rw [e]

private theorem openIso_openSection {F : X₀.Modules} {L : Y.Modules}
    (i : (Scheme.Modules.pullback j).obj F ≅ L) (U : X₀.Opens) (s : Γ(F, U)) :
    (openIso g p o q j e i).hom.app _ (openSection g p o F U s) =
      pbo q L (j ⁻¹ᵁ U) _ (preimage_le_of_comp_eq g p o q j e U)
        (i.hom.app (j ⁻¹ᵁ U) (pbo j F U _ le_rfl s)) := by
  let T := o ⁻¹ᵁ p ⁻¹ᵁ g ⁻¹ᵁ U
  have hT : T ≤ q ⁻¹ᵁ j ⁻¹ᵁ U := preimage_le_of_comp_eq g p o q j e U
  have e1 : ((Scheme.Modules.pullback o).map ((Scheme.Modules.pullbackComp p g).hom.app F)).app T
      (openSection g p o F U s) = pbo o _ (p ⁻¹ᵁ g ⁻¹ᵁ U) T le_rfl (pbo (p ≫ g) F U _ le_rfl s) :=
    (map_localPullbackOn o le_rfl _ _).trans
      (congrArg _ (comp_hom_localPullbackOn g le_rfl p le_rfl s))
  exact (congrArg (((Scheme.Modules.pullback q).map i.hom).app T) ((congrArg
    ((squareIso F e).hom.app T) e1).trans (squareIso_localPullbackOn e le_rfl le_rfl le_rfl hT
      s))).trans (map_localPullbackOn q hT i.hom _)

private theorem openIso_pullback {F : X₀.Modules} (hF : IsLineBundle F) {L Q : Y.Modules}
    (hL : IsLineBundle L) (ψ : HomogeneousMap L Q r)
    (i : (Scheme.Modules.pullback j).obj F ≅ L)
    (i' : (Scheme.Modules.pullback j).obj (power F r) ≅ Q)
    (hi : ∀ (U : X₀.Opens) (W : Y.Opens) (h : W ≤ j ⁻¹ᵁ U) (s : Γ(F, U)),
      i'.hom.app W (pbo j (power F r) U W h (powerSectionAt F U s r)) =
        ψ.map W (i.hom.app W (pbo j F U W h s)))
    (h₁ : IsLineBundle ((Scheme.Modules.pullback g).obj F)) (h₂ : IsLineBundle
      ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback g).obj F)))
    (U : X₀.Opens) (s : Γ(F, U)) :
    ((((HomogeneousMap.tensorPow F r).pullback g hF).pullback p h₁).pullback o h₂).CorrespondsOn
      (ψ.pullback q hL) (openIso g p o q j e i) (openIso g p o q j e i')
        (openSection g p o F U s) := by
  have h : ((((HomogeneousMap.tensorPow F r).pullback g hF).pullback p h₁).pullback o h₂).map _
      (openSection g p o F U s) = openSection g p o (power F r) U (powerSectionAt F U s r) :=
    (HomogeneousMap.pullback_map _ _ h₂ _ _ le_rfl _).trans (congrArg _
      ((HomogeneousMap.pullback_map _ _ h₁ _ _ le_rfl _).trans
        (congrArg _ (HomogeneousMap.pullback_map _ _ hF _ _ le_rfl _))))
  rw [HomogeneousMap.correspondsOn_iff, h, openIso_openSection, openIso_openSection,
    HomogeneousMap.pullback_map]
  exact congrArg _ (hi U _ le_rfl s)

end Schemes

private theorem isLineBundle_compactLine (M : ArithmeticModel A X L) :
    IsLineBundle (compactLine M) :=
  M.isLine.pullback M.genericMap

private def compactPower (M : ArithmeticModel A X L) (ψ : HomogeneousMap L Q r) :
    HomogeneousMap (compactLine M) (compactLine (modelPower M ψ)) r :=
  (HomogeneousMap.tensorPow M.line r).pullback M.genericMap M.isLine

private theorem placeOpen_comp (M : ArithmeticModel A X L) (v : A.places) :
    (placeOpen M v).left ≫ placeProjection A M.compactification v ≫ M.genericMap =
      placeProjection A X v ≫ toModel M := by
  rw [← Category.assoc, placeOpen_projection, Category.assoc]

variable {M : ArithmeticModel A X L} (ψ : HomogeneousMap L Q r)

private theorem norm_lineFibre_modelPower {N : MetrizedLine A X L} (E : Extension M N)
    (hQ : IsLineBundle Q) (v : A.places)
    {P : ValuedLineFibres.MetrizedLine (A.completion v) (placeScheme A X v)
      ((Scheme.Modules.pullback (placeOpen M v).left).obj
        (placeLine A M.compactification (compactLine (modelPower M ψ)) v))}
    (hP : ∀ p z, (P.fibreNorm p).norm ((((compactPower M ψ).pullback
      (placeProjection A M.compactification v) (isLineBundle_compactLine M)).pullback
        (placeOpen M v).left (E.metric.metric v).line).fibre p (E.pullback v).metric.line z) =
          ((E.pullback v).metric.fibreNorm p).norm z ^ r)
    (G : MetrizedLineOperationModels.FibreIso (A.completion v) (placeScheme A X v)
      ((Scheme.Modules.pullback (placeOpen M v).left).obj
        (placeLine A M.compactification (compactLine (modelPower M ψ)) v))
      (placeLine A X Q v) (placeOpenLine (modelPower M ψ) v))
    (p : ValuedLineFibres.Point (A.completion v) (placeScheme A X v))
    (z : ValuedLineFibres.Fibre (A.completion v) (placeScheme A X v)
      ((Scheme.Modules.pullback (placeOpen M v).left).obj
        (placeLine A M.compactification (compactLine (modelPower M ψ)) v)) p) :
    norm (metricPower N ψ hQ) v p (G.map p z) = (P.fibreNorm p).norm z := by
  obtain ⟨U, hU, l, hl⟩ := exists_frame M.isLine (M.genericMap
    (placeProjection A M.compactification v ((placeOpen M v).left p.schemePoint)))
  have hl' : IsFrameOn (openSection M.genericMap (placeProjection A M.compactification v)
      (placeOpen M v).left M.line U l) _ := frame_localPullbackOn _ _
    (frame_localPullbackOn _ _ (frame_localPullbackOn _ _ hl))
  exact norm_fibreIso_map (E.lineFibre v) G p (E.norm_normalized v p) (hP p)
    (norm_metricPower N ψ hQ N.line v p _) hU hl'
      (openIso_pullback M.genericMap (placeProjection A M.compactification v) (placeOpen M v).left
        (placeProjection A X v) (toModel M) (placeOpen_comp M v) M.isLine N.line ψ M.genericLine
          (modelPower M ψ).genericLine (modelPower_genericLine M ψ) (isLineBundle_compactLine M)
            (E.metric.metric v).line U l) z

-- Let `N` be a family of metrics on a line bundle `L` at all places, which extends to the generic
-- compactification of an arithmetic model `M` of `L`, and let `ψ` be a homogeneous map of degree
-- `r` from the sections of `L` to those of a line bundle `Q`. Then the `r`-th power of `N` along
-- `ψ` extends to the generic compactification of the `r`-th power of `M`.
theorem nonempty_extension_modelPower {N : MetrizedLine A X L} (E : Extension M N)
    (hQ : IsLineBundle Q) : Nonempty (Extension (modelPower M ψ) (metricPower N ψ hQ)) := by
  let φ := compactPower M ψ
  have hL := isLineBundle_compactLine M
  have hQ' : IsLineBundle (compactLine (modelPower M ψ)) := isLineBundle_compactLine _
  choose F hF using fun v ↦ exists_pullbackFibre (E.fibre v)
    (hQ'.pullback (placeProjection A M.compactification v))
  choose P hP using fun v ↦ exists_metrizedLine
    ((φ.pullback (placeProjection A M.compactification v) hL).pullback (placeOpen M v).left
      (E.metric.metric v).line) (E.pullback v).metric
        ((hQ'.pullback (placeProjection A M.compactification v)).pullback (placeOpen M v).left)
  exact ⟨{
    metric := metricPower E.metric φ hQ'
    fibre := F
    pullback := fun v ↦ ⟨P v, norm_comparison_tmul (E.pullback v) (F v) (hF v)
      (φ.pullback (placeProjection A M.compactification v) hL)
      ((metricPower E.metric φ hQ').metric v)
      (fun p z ↦ norm_metricPower E.metric φ hQ' hL v p _ z) (P v) (hP v)⟩
    lineFibre := fun v ↦ WantedExt.AlgebraicGeometry.MetrizedLineOperations.lineFibreIso _ _ _ _ _
    norm_normalized := fun v p z ↦ norm_lineFibre_modelPower ψ E hQ v (hP v) _ p z }⟩

end Extension

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
