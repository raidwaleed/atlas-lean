/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.ModelPowers
public import MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.DFLineMapDescent
import MathlibExt.AlgebraicGeometry.DFLineTests

/-!
# Tensor powers of Hermitian line bundles on arithmetic models

Let `Y` be a scheme and `L` a line bundle on `Y`, and let `H` be a Hermitian metric on `L`: a
continuous metric on the complexification of `L` which is invariant under complex conjugation.

## Main definitions and results

* `hermitianPower`: the Hermitian metric on `L ^ ⊗ r` for which `‖z ^ ⊗ r‖ = ‖z‖ ^ r`.
* `isModelMetric_power`: if the Hermitian metric of a model induces the metrics at the archimedean
  places of a family of metrics, then its tensor power induces those of the power of the family.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicArithmeticModelFrames
open MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels (AdelicField placeProjection
  placeScheme)
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open AlgebraicGeometry.Scheme.Modules (IsFrameOn isFrameOn_iso_app)
open AlgebraicGeometry.Scheme.Modules.TestSection (exists_frame)

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

local notation "pbo" => localPullbackOn
local notation "ev" => evaluateSection _ _ _

/-! ### Norms of pulled-back sections -/

section Norms

variable {Z : Scheme.{0}} {L M : Z.Modules} {r : ℕ} {K : Type} [NormedField K]
  {X : Over (Spec (.of K))} (j : X.left ⟶ Z) {L' M' Q' : X.left.Modules}

private def pullbackNorm (e : (Scheme.Modules.pullback j).obj M ≅ M') (N : MetrizedLine K X M')
    (p : Point K X) (U : Z.Opens) (s : Γ(M, U)) (hp : j p.schemePoint ∈ U) : ℝ :=
  (N.fibreNorm p).norm (ev (e.hom.app (j ⁻¹ᵁ U) (pbo j M U (j ⁻¹ᵁ U) le_rfl s)) p hp)

variable (e : (Scheme.Modules.pullback j).obj M ≅ M') (N : MetrizedLine K X M') (p : Point K X)

private theorem pullbackNorm_map {U V : Z.Opens} (i : V ⟶ U) (s : Γ(M, U))
    (hp : j p.schemePoint ∈ V) :
    pullbackNorm j e N p V (M.presheaf.map i.op s) hp = pullbackNorm j e N p U s (i.le hp) := by
  have h1 : e.hom.app (j ⁻¹ᵁ V) (pbo j M V (j ⁻¹ᵁ V) le_rfl (M.presheaf.map i.op s)) =
      M'.presheaf.map (homOfLE (show j ⁻¹ᵁ V ≤ j ⁻¹ᵁ U from fun _ hx ↦ i.le hx)).op
        (e.hom.app (j ⁻¹ᵁ U) (pbo j M U (j ⁻¹ᵁ U) le_rfl s)) := by
    rw [← app_res, res_localPullbackOn]
    exact congrArg _ (localPullbackOn_res j le_rfl i.le s)
  unfold pullbackNorm
  rw [h1]
  exact congrArg _ (evaluateSection_map p _ _ hp)

private theorem pullbackNorm_smul (U : Z.Opens) (a : Γ(Z, U)) (s : Γ(M, U))
    (hp : j p.schemePoint ∈ U) : pullbackNorm j e N p U (a • s) hp =
      ‖completionUnit K X p (X.left.evaluation (j ⁻¹ᵁ U) p.schemePoint hp (j.app U a))‖ *
        pullbackNorm j e N p U s hp := by
  have h1 : e.hom.app (j ⁻¹ᵁ U) (pbo j M U (j ⁻¹ᵁ U) le_rfl (a • s)) =
      j.app U a • e.hom.app (j ⁻¹ᵁ U) (pbo j M U (j ⁻¹ᵁ U) le_rfl s) := by
    rw [localPullbackOn_smul, e.hom.app_smul, Scheme.Hom.appLE_eq_app]
  unfold pullbackNorm
  rw [h1]
  exact (congrArg _ (evaluateSection_smul K X M' _ _ p hp)).trans ((N.fibreNorm p).homogeneous _ _)

private theorem pullbackNorm_ne_zero {U : Z.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U)
    (hp : j p.schemePoint ∈ U) : pullbackNorm j e N p U s hp ≠ 0 := fun h ↦
  evaluateSection_ne_zero p (isFrameOn_iso_app e.hom (frame_localPullbackOn j le_rfl hs))
    hp (((N.fibreNorm p).zero _).1 h)

private theorem pullbackNorm_power_congr (hL : IsLineBundle L) {K₂ : Type} [NormedField K₂]
    {X₂ : Over (Spec (.of K₂))} (j₂ : X₂.left ⟶ Z) {L₂ Q₂ : X₂.left.Modules}
    (e : (Scheme.Modules.pullback j).obj L ≅ L') (e₂ : (Scheme.Modules.pullback j₂).obj L ≅ L₂)
    (e' : (Scheme.Modules.pullback j).obj (power L r) ≅ Q')
    (e₂' : (Scheme.Modules.pullback j₂).obj (power L r) ≅ Q₂)
    (N : MetrizedLine K X L') (N' : MetrizedLine K X Q')
    (N₂ : MetrizedLine K₂ X₂ L₂) (N₂' : MetrizedLine K₂ X₂ Q₂) (p : Point K X) (p₂ : Point K₂ X₂)
    (hx : ∀ U : Z.Opens, j p.schemePoint ∈ U ↔ j₂ p₂.schemePoint ∈ U)
    (hN : ∀ (U : Z.Opens) (s : Γ(L, U)) (hp : j p.schemePoint ∈ U),
      pullbackNorm j e' N' p U (powerSectionAt L U s r) hp = pullbackNorm j e N p U s hp ^ r)
    (hN₂ : ∀ (U : Z.Opens) (s : Γ(L, U)) (hp : j₂ p₂.schemePoint ∈ U),
      pullbackNorm j₂ e₂' N₂' p₂ U (powerSectionAt L U s r) hp =
        pullbackNorm j₂ e₂ N₂ p₂ U s hp ^ r)
    (h : ∀ (U : Z.Opens) (s : Γ(L, U)) (hp : j p.schemePoint ∈ U) (hp₂ : j₂ p₂.schemePoint ∈ U),
      pullbackNorm j e N p U s hp = pullbackNorm j₂ e₂ N₂ p₂ U s hp₂)
    (U : Z.Opens) (t : Γ(power L r, U)) (hp : j p.schemePoint ∈ U)
    (hp₂ : j₂ p₂.schemePoint ∈ U) :
    pullbackNorm j e' N' p U t hp = pullbackNorm j₂ e₂' N₂' p₂ U t hp₂ := by
  obtain ⟨V₀, hV₀, l₀, hl₀⟩ := exists_frame hL (j p.schemePoint)
  let V := U ⊓ V₀
  have hV : j p.schemePoint ∈ V := ⟨hp, hV₀⟩
  have hV₂ : j₂ p₂.schemePoint ∈ V := (hx V).1 hV
  let l := L.presheaf.map (homOfLE (inf_le_right : V ≤ V₀)).op l₀
  have hl : IsFrameOn l V := (hl₀.map _).mono inf_le_right
  let i : V ⟶ U := homOfLE inf_le_left
  obtain ⟨a, ha⟩ := ((HomogeneousMap.tensorPow L r).frame hl).bijective_self.2
    ((power L r).presheaf.map i.op t)
  have ha' : (power L r).presheaf.map i.op t = a • powerSectionAt L V l r := ha.symm
  have h1 := h V l hV hV₂
  have h2 := h V (a • l) hV hV₂
  rw [pullbackNorm_smul, pullbackNorm_smul, h1] at h2
  have h3 := mul_right_cancel₀ (pullbackNorm_ne_zero j₂ e₂ N₂ p₂ hl hV₂) h2
  rw [← pullbackNorm_map j e' N' p i t hV, ← pullbackNorm_map j₂ e₂' N₂' p₂ i t hV₂, ha',
    pullbackNorm_smul, pullbackNorm_smul, hN, hN₂, h1, h3]

end Norms

/-! ### Tensor powers of Hermitian metrics -/

section Power

variable {Y : Scheme.{0}} {L : Y.Modules} {r : ℕ}

-- The tensor power map from the complexification of a line bundle to that of its `r`-th tensor
-- power, as a homogeneous map of sections.
abbrev complexPowerMap (hL : IsLineBundle L) (r : ℕ) :
    HomogeneousMap (complexLine L) (complexLine (power L r)) r :=
  (HomogeneousMap.tensorPow L r).pullback (complexProjection Y) hL

theorem complexSection_eq (V : Y.Opens) (s : Γ(L, V)) :
    complexSection V s = pbo (complexProjection Y) L V (complexProjection Y ⁻¹ᵁ V) le_rfl s :=
  localPullbackSection_eq (complexProjection Y) L V s

private theorem complexPowerMap_complexSection (hL : IsLineBundle L) (r : ℕ) (V : Y.Opens)
    (s : Γ(L, V)) :
    (complexPowerMap hL r).map _ (complexSection V s) =
      complexSection V (powerSectionAt L V s r) := by
  rw [complexSection_eq, complexSection_eq]
  exact HomogeneousMap.pullback_map _ _ hL _ _ _ _

private theorem conjugatePoint_mem_iff (p : ComplexPoints (complexScheme Y).hom) (V : Y.Opens) :
    (conjugatePoint Y p).Mem (complexProjection Y ⁻¹ᵁ V) ↔ p.Mem (complexProjection Y ⁻¹ᵁ V) := by
  have h : (conjugatePoint Y p).hom ≫ complexProjection Y =
      Spec.map (CommRingCat.ofHom Complex.conjAe.toRingEquiv.toRingHom) ≫
        p.hom ≫ complexProjection Y := pullback.lift_fst _ _ _
  let x : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  rw [ComplexPoints.mem_iff x, ComplexPoints.mem_iff x]
  change ((conjugatePoint Y p).hom ≫ complexProjection Y) x ∈ V ↔ _
  rw [h]
  change (p.hom ≫ complexProjection Y) (Spec.map _ x) ∈ V ↔ (p.hom ≫ complexProjection Y) x ∈ V
  rw [Subsingleton.elim (Spec.map (CommRingCat.ofHom Complex.conjAe.toRingEquiv.toRingHom) x) x]

private theorem norm_complexSection (N : MetrizedLine ℂ (complexScheme Y) (complexLine L))
    (p : Point ℂ (complexScheme Y)) (V : Y.Opens) (s : Γ(L, V))
    (hp : complexProjection Y p.schemePoint ∈ V) :
    (N.fibreNorm p).norm (ev (complexSection V s) p hp) =
      pullbackNorm (complexProjection Y) (Iso.refl _) N p V s hp := by
  rw [complexSection_eq]
  rfl

private theorem pullbackNorm_complex_power (hL : IsLineBundle L)
    (N : MetrizedLine ℂ (complexScheme Y) (complexLine L))
    (N' : MetrizedLine ℂ (complexScheme Y) (complexLine (power L r)))
    (hN : ∀ p z, (N'.fibreNorm p).norm ((complexPowerMap hL r).fibre p N.line z) =
      (N.fibreNorm p).norm z ^ r)
    (p : Point ℂ (complexScheme Y)) (V : Y.Opens) (s : Γ(L, V))
    (hp : complexProjection Y p.schemePoint ∈ V) :
    pullbackNorm (complexProjection Y) (Iso.refl _) N' p V (powerSectionAt L V s r) hp =
      pullbackNorm (complexProjection Y) (Iso.refl _) N p V s hp ^ r := by
  rw [← norm_complexSection, ← norm_complexSection, ← hN, fibre_evaluateSection,
    complexPowerMap_complexSection]

private theorem exists_hermitianPower (H : HermitianLine L) (hL : IsLineBundle L) (r : ℕ) :
    ∃ H' : HermitianLine (power L r), H'.dictionary = H.dictionary ∧
      ∀ p z, (H'.metric.fibreNorm p).norm ((complexPowerMap hL r).fibre p H.metric.line z) =
        (H.metric.fibreNorm p).norm z ^ r := by
  obtain ⟨N', hN'⟩ := exists_metrizedLine (complexPowerMap hL r) H.metric
    ((hL.power r).pullback (complexProjection Y))
  refine ⟨⟨H.dictionary, N', fun V s p hp hq ↦ ?_⟩, rfl, hN'⟩
  have hx (q : ComplexPoints (complexScheme Y).hom) (U : Y.Opens) :
      complexProjection Y (H.dictionary.point q).schemePoint ∈ U ↔
        q.Mem (complexProjection Y ⁻¹ᵁ U) :=
    ComplexPoints.schemePoint_mem_iff q (complexProjection Y ⁻¹ᵁ U)
  have h := pullbackNorm_power_congr (r := r) (complexProjection Y) hL (complexProjection Y)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) H.metric N' H.metric N'
    (H.dictionary.point (conjugatePoint Y p)) (H.dictionary.point p)
    (fun U ↦ (hx _ U).trans ((conjugatePoint_mem_iff p U).trans (hx p U).symm))
    (pullbackNorm_complex_power hL H.metric N' hN' _)
    (pullbackNorm_complex_power hL H.metric N' hN' _)
    (fun U t h₁ h₂ ↦ by
      rw [← norm_complexSection, ← norm_complexSection]
      exact H.conjugation U t p ((hx p U).1 h₂) ((hx _ U).1 h₁))
    V s ((hx _ V).2 hq) ((hx p V).2 hp)
  rw [← norm_complexSection, ← norm_complexSection] at h
  exact h

-- Let `H` be a Hermitian metric on a line bundle `L`. Its `r`-th tensor power is the Hermitian
-- metric on `L ^ ⊗ r` with the same identification of the residue fields at complex points with
-- `ℂ`, for which `‖z ^ ⊗ r‖ = ‖z‖ ^ r` for every vector `z` of a completed fibre of the
-- complexification of `L`.
def hermitianPower (H : HermitianLine L) (hL : IsLineBundle L) (r : ℕ) :
    HermitianLine (power L r) :=
  (exists_hermitianPower H hL r).choose

theorem hermitianPower_dictionary (H : HermitianLine L) (hL : IsLineBundle L) (r : ℕ) :
    (hermitianPower H hL r).dictionary = H.dictionary :=
  (exists_hermitianPower H hL r).choose_spec.1

theorem norm_hermitianPower (H : HermitianLine L) (hL : IsLineBundle L) (r : ℕ)
    (p : Point ℂ (complexScheme Y)) (hL' : IsLineBundle (complexLine L))
    (z : Fibre ℂ (complexScheme Y) (complexLine L) p) :
    ((hermitianPower H hL r).metric.fibreNorm p).norm ((complexPowerMap hL r).fibre p hL' z) =
      (H.metric.fibreNorm p).norm z ^ r :=
  (exists_hermitianPower H hL r).choose_spec.2 p z

theorem norm_hermitianPower_complexSection (H : HermitianLine L) (hL : IsLineBundle L) (r : ℕ)
    (p : Point ℂ (complexScheme Y)) (V : Y.Opens) (s : Γ(L, V))
    (hp : p.schemePoint ∈ complexProjection Y ⁻¹ᵁ V) :
    ((hermitianPower H hL r).metric.fibreNorm p).norm
      (ev (complexSection V (powerSectionAt L V s r)) p hp) =
        (H.metric.fibreNorm p).norm (ev (complexSection V s) p hp) ^ r := by
  rw [← norm_hermitianPower H hL r p H.metric.line, fibre_evaluateSection,
    complexPowerMap_complexSection]

end Power

/-! ### Compatibility with adelic metrics -/

section ModelMetric

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L Q : X.left.Modules} {r : ℕ}

private theorem norm_pullModelSection {M : ArithmeticModel A X L}
    (N : PlacewiseMetrizedLineModels.MetrizedLine A X L) (v : A.places)
    (p : Point (A.completion v) (placeScheme A X v)) (U : M.scheme.Opens) (s : Γ(M.line, U))
    (hp : placeModelMap M v p.schemePoint ∈ U) :
    PlacewiseMetrizedLineModels.norm N v p (ev (pullModelSection M v s) p hp) =
      pullbackNorm (placeModelMap M v) (placeModelLine M v) (N.metric v) p U s hp := by
  unfold pullbackNorm pullModelSection
  rw [localPullbackOn_self]
  rfl

-- Let `M` be an arithmetic model of a line bundle `L`, let `H` be a Hermitian metric on the line
-- bundle of `M` and let `N` be a family of metrics on `L` whose members at archimedean places are
-- induced by `H`. Let `ψ` be a homogeneous map of degree `r` from the sections of `L` to those of a
-- line bundle `Q`. Then the members at archimedean places of the `r`-th power of `N` along `ψ` are
-- induced by the `r`-th tensor power of `H` on the `r`-th power of `M`.
theorem isModelMetric_power {M : ArithmeticModel A X L} {H : HermitianLine M.line}
    {N : PlacewiseMetrizedLineModels.MetrizedLine A X L} (h : IsModelMetric M H N)
    (ψ : HomogeneousMap L Q r) (hQ : IsLineBundle Q) :
    IsModelMetric (modelPower M ψ) (hermitianPower H M.isLine r) (metricPower N ψ hQ) := by
  intro v hv p E U s hp hq
  let q := H.dictionary.point (E.modelPoint M)
  have hx (V : M.scheme.Opens) : placeModelMap M v p.schemePoint ∈ V ↔
      complexProjection M.scheme q.schemePoint ∈ V :=
    (E.modelPoint_mem M V).symm.trans
      (ComplexPoints.schemePoint_mem_iff (E.modelPoint M) (complexProjection M.scheme ⁻¹ᵁ V)).symm
  have h1 := pullbackNorm_power_congr (r := r) (placeModelMap M v) M.isLine
    (complexProjection M.scheme) (placeModelLine M v) (Iso.refl _)
    (placeModelLine (modelPower M ψ) v) (Iso.refl _) (N.metric v) ((metricPower N ψ hQ).metric v)
    H.metric (hermitianPower H M.isLine r).metric p q hx
    (fun V t ht ↦ by
      refine (norm_pullModelSection (M := modelPower M ψ) (metricPower N ψ hQ) v p V _
        ht).symm.trans (Eq.trans ?_ (congrArg (· ^ r) (norm_pullModelSection N v p V t ht)))
      refine (congrArg (fun z ↦ PlacewiseMetrizedLineModels.norm (metricPower N ψ hQ) v p
        (ev z p ht)) (modelPower_pullModelSection M ψ N.line v V t)).trans ?_
      exact (congrArg _ (fibre_evaluateSection p (ψ.pullback (placeProjection A X v) N.line)
        (N.metric v).line (pullModelSection M v t) ht)).symm.trans
          (norm_metricPower N ψ hQ N.line v p (N.metric v).line _))
    (pullbackNorm_complex_power M.isLine H.metric _
      (fun p z ↦ norm_hermitianPower H M.isLine r p H.metric.line z) q)
    (fun V t h₁ h₂ ↦ by
      rw [← norm_pullModelSection N v p V t h₁, ← norm_complexSection]
      exact h v hv p E V t h₁ ((E.modelPoint_mem M V).2 h₁))
    U s hp ((hx U).1 hp)
  rw [hermitianPower_dictionary]
  refine (norm_pullModelSection (M := modelPower M ψ) (metricPower N ψ hQ) v p U s hp).trans
    (h1.trans ?_)
  exact (norm_complexSection _ q U s _).symm

end ModelMetric

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
