/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.HermitianPowers
public import MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.SectionIndex
import MathlibExt.AlgebraicGeometry.CurveVectorBundles
import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.HermitianLinePullback
import MathlibExt.AlgebraicGeometry.HorizontalDegreeIndependent
import MathlibExt.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Arithmetic degrees of tensor powers on horizontal curves

Let `H` be a Hermitian metric on a line bundle `L` on a scheme `Y`, and let `C` be a horizontal
curve in `Y`, a closed integral curve which is finite and flat over `Spec ℤ`. The arithmetic degree
of the restriction of `L` to `C`, for a restriction of `H`, is the logarithm of the index of a
nonzero global section minus the sum of the logarithms of its norms at the complex points of `C`.

## Main results

* `nonempty_horizontalSection`: the restriction of a line bundle to a horizontal curve has a section
  which computes the arithmetic degree.
* `horizontalDegree_hermitianPower_nonneg`: if the arithmetic degrees of `L` on `C` are nonnegative,
  then so are those of the tensor powers of `L`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
open MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.GenericSectionMaps
open MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
open MathlibExt.AlgebraicGeometry.LineSectionScalars (fromTop)
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open _root_.AlgebraicGeometry.Scheme.Modules.TestSection (exists_frame)

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

local notation "pbo" => localPullbackOn
local notation "ev" => evaluateSection _ _ _

/-! ### Values of nonzero global sections at complex points -/

private theorem pointDictionary_eq {T : Over (Spec (.of ℂ))} (D D' : PointDictionary T) :
    D = D' := by
  obtain ⟨d, h, h'⟩ := D
  obtain ⟨d', g, g'⟩ := D'
  obtain rfl : d = d' := by
    funext p
    ext x
    obtain ⟨a, rfl⟩ : ∃ a, BerkovichAnalytification.scalarMap ℂ T p.schemePoint a = x :=
      ⟨d p x, (d p).injective (h p _)⟩
    rw [h, g]
  rfl

private theorem ringHom_injective {R F : Type*} [CommRing R] [IsDomain R] [Module.Finite ℤ R]
    [Field F] [CharZero F] (σ : R →+* F) : Function.Injective σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsIntegral ℤ R := Algebra.IsIntegral.of_finite ℤ R
  exact Algebra.IsAlgebraic.injective_tower_top R
    (show Function.Injective (algebraMap ℤ F) from Int.cast_injective)

private theorem evaluateSection_complexSection_ne_zero {S : Scheme.{0}} [IsIntegral S] [IsAffine S]
    [Module.Finite ℤ Γ(S, ⊤)] {E : S.Modules} (hE : IsLineBundle E) {w : Γ(E, ⊤)} (hw : w ≠ 0)
    (q : Point ℂ (complexScheme S)) : ev (complexSection ⊤ w) q trivial ≠ 0 := by
  let H := CompletedResidue ℂ (complexScheme S) q
  let x := complexProjection S q.schemePoint
  let τ : S.presheaf.stalk x →+* H := (localScalarMap ℂ (complexScheme S) q).comp
    ((complexProjection S).stalkMap q.schemePoint).hom
  have : CharZero H := charZero_of_injective_ringHom ((completionUnit ℂ (complexScheme S) q).comp
    (BerkovichAnalytification.scalarMap ℂ (complexScheme S) q.schemePoint)).injective
  obtain ⟨V, hV, l, hl⟩ := exists_frame hE x
  obtain ⟨a, ha⟩ := exists_germ_eq_smul hl hV (E.presheaf.germ ⊤ x trivial w)
  have h1 : ev (complexSection ⊤ w) q trivial = τ a • ev (complexSection V l) q hV := by
    rw [complexSection_eq, complexSection_eq]
    exact evaluateSection_of_germ q trivial hV (germ_localPullbackOn _ trivial hV ha)
  have h2 : ev (complexSection V l) q hV ≠ 0 := by
    rw [complexSection_eq]
    exact evaluateSection_ne_zero q (frame_localPullbackOn _ le_rfl hl) hV
  rw [h1]
  refine smul_ne_zero (fun h0 ↦ hw ?_) h2
  -- The germ `a` is a fraction of functions on `S`, and these embed into `H`.
  let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨x, trivial⟩ : (⊤ : S.Opens))
  have := (isAffineOpen_top S).isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj
    ((isAffineOpen_top S).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl a
  have hr : r = 0 := ringHom_injective (τ.comp (algebraMap Γ(S, ⊤) (S.presheaf.stalk x))) (by
    rw [map_zero, RingHom.comp_apply, ← hrs, map_mul, h0, zero_mul])
  rw [hr, map_zero] at hrs
  rw [(IsLocalization.map_units (S.presheaf.stalk x) s).mul_left_eq_zero.1 hrs, zero_smul] at ha
  exact Scheme.Modules.eq_zero_of_germ_eq_zero
    ((CurveVectorBundles.isVectorBundle_one_iff E).2 hE) w trivial ha

/-! ### Restrictions of Hermitian metrics -/

section Pullback

-- Stated through a definition, so that the comparison below is checked argument by argument.
private def MapsTo {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N) {U : X.Opens} (s : Γ(M, U))
    (t : Γ(N, U)) : Prop :=
  e.hom.app U s = t

private theorem mapsTo_squareIso {X Y Z T : Scheme.{0}} {a : T ⟶ Z} {u : Z ⟶ X} {w : T ⟶ Y}
    {f : Y ⟶ X} (e : a ≫ u = w ≫ f) {M : X.Modules} {j : (Scheme.Modules.pullback a).obj
      ((Scheme.Modules.pullback u).obj M) ≅ (Scheme.Modules.pullback w).obj
        ((Scheme.Modules.pullback f).obj M)} (hj : j = squareIso M e) {U : X.Opens} {V : Z.Opens}
    {W : Y.Opens} {S : T.Opens} (hV : V ≤ u ⁻¹ᵁ U) (hS : S ≤ a ⁻¹ᵁ V) (hW : W ≤ f ⁻¹ᵁ U)
    (hS' : S ≤ w ⁻¹ᵁ W) (s : Γ(M, U)) :
    MapsTo j (pbo a _ V S hS (pbo u M U V hV s)) (pbo w _ W S hS' (pbo f M U W hW s)) :=
  hj ▸ squareIso_localPullbackOn e hV hS hW hS' s

variable {S Y : Scheme.{0}} (f : S ⟶ Y) {L : Y.Modules}

private theorem norm_hermitianPullback {H : HermitianLine L} (P : HermitianPullback f H)
    (q : Point ℂ (complexScheme S)) (U : Y.Opens) (s : Γ(L, U))
    (hq : f (complexProjection S q.schemePoint) ∈ U)
    (hq' : complexProjection Y ((complexMap f).left q.schemePoint) ∈ U) :
    (P.hermitian.metric.fibreNorm q).norm
      (ev (complexSection (f ⁻¹ᵁ U) (pbo f L U (f ⁻¹ᵁ U) le_rfl s)) q hq) =
        (H.metric.fibreNorm (mapPoint ℂ (complexScheme S) (complexMap f) q)).norm
          (ev (complexSection U s) (mapPoint ℂ (complexScheme S) (complexMap f) q) hq') := by
  let g := (complexMap f).left
  let pY := complexProjection Y
  let W := g ⁻¹ᵁ (pY ⁻¹ᵁ U)
  have hW : W ≤ complexProjection S ⁻¹ᵁ (f ⁻¹ᵁ U) := fun x hx ↦ by
    have : (g ≫ pY) x ∈ U := hx
    rwa [complexMap_projection] at this
  have hqW : q.schemePoint ∈ W := hq'
  let z := pbo g (complexLine L) (pY ⁻¹ᵁ U) W le_rfl (complexSection U s)
  have h1 : MapsTo (complexPullbackLine f L) z (pbo (complexProjection S) _ (f ⁻¹ᵁ U) W hW
      (pbo f L U (f ⁻¹ᵁ U) le_rfl s)) := by
    have h := mapsTo_squareIso (complexMap_projection f) (M := L) (j := complexPullbackLine f L)
      rfl (S := W) (U := U) le_rfl le_rfl le_rfl hW s
    rwa [← complexSection_eq U s] at h
  have h2 : P.lineFibre.map q (ev z q hqW) =
      ev (complexSection (f ⁻¹ᵁ U) (pbo f L U (f ⁻¹ᵁ U) le_rfl s)) q hq := by
    refine (P.lineFibre.section_normalized W z q hqW).trans
      ((congrArg (fun t ↦ ev t q hqW) h1).trans ?_)
    rw [complexSection_eq (f ⁻¹ᵁ U), ← res_localPullbackOn (complexProjection S) le_rfl hW]
    exact evaluateSection_map q (homOfLE hW) _ hqW
  let _ := (P.fibre.embedding q).toAlgebra
  have h3 : P.fibre.comparison q ((1 : CompletedResidue ℂ (complexScheme S) q) ⊗ₜ
      (ev (complexSection U s) (mapPoint ℂ (complexScheme S) (complexMap f) q) hq')) =
        ev z q hqW := by
    refine (P.fibre.section_normalized (pY ⁻¹ᵁ U) (complexSection U s) q hq').trans ?_
    rw [localPullbackSection_eq]
  rw [← h2, P.normalized, ← h3, P.pullback.normalized, norm_one, one_mul]

private theorem norm_hermitianPullback_power {H : HermitianLine L} (hL : IsLineBundle L) {r : ℕ}
    (P : HermitianPullback f (hermitianPower H hL r)) (P₀ : HermitianPullback f H)
    (q : Point ℂ (complexScheme S)) (V : S.Opens) (t : Γ((Scheme.Modules.pullback f).obj L, V))
    (hq : complexProjection S q.schemePoint ∈ V) :
    (P.hermitian.metric.fibreNorm q).norm
      (ev (complexSection V (((HomogeneousMap.tensorPow L r).pullback f hL).map V t)) q hq) =
        (P₀.hermitian.metric.fibreNorm q).norm (ev (complexSection V t) q hq) ^ r := by
  let χ := (HomogeneousMap.tensorPow L r).pullback f hL
  let pS := complexProjection S
  obtain ⟨U, hU, l, hl⟩ := exists_frame hL (f (pS q.schemePoint))
  have hU' : complexProjection Y ((complexMap f).left q.schemePoint) ∈ U := by
    change ((complexMap f).left ≫ complexProjection Y) q.schemePoint ∈ U
    rw [complexMap_projection]
    exact hU
  obtain ⟨a, ha⟩ := exists_germ_eq_smul (frame_localPullbackOn f le_rfl hl) hU
    (((Scheme.Modules.pullback f).obj L).presheaf.germ V _ hq t)
  have key {E : S.Modules} {V₁ V₂ : S.Opens} (h₁ : pS q.schemePoint ∈ V₁)
      (h₂ : pS q.schemePoint ∈ V₂) {x : Γ(E, V₁)} {y : Γ(E, V₂)} {c}
      (h : E.presheaf.germ V₁ _ h₁ x = c • E.presheaf.germ V₂ _ h₂ y) :
      ev (complexSection V₁ x) q h₁ = localScalarMap ℂ (complexScheme S) q
        (pS.stalkMap q.schemePoint c) • ev (complexSection V₂ y) q h₂ := by
    rw [complexSection_eq, complexSection_eq]
    exact evaluateSection_of_germ q h₁ h₂ (germ_localPullbackOn pS h₁ h₂ h)
  have h2 := key hq hU (χ.germ_smul hU hq ha)
  rw [HomogeneousMap.pullback_map f (.tensorPow L r) hL U (f ⁻¹ᵁ U) le_rfl l] at h2
  refine (congrArg _ h2).trans (Eq.trans ?_
    (congrArg (fun z ↦ (P₀.hermitian.metric.fibreNorm q).norm z ^ r) (key hq hU ha)).symm)
  rw [(P.hermitian.metric.fibreNorm q).homogeneous, (P₀.hermitian.metric.fibreNorm q).homogeneous,
    norm_hermitianPullback f P₀ q U l hU hU', mul_pow, map_pow, map_pow, norm_pow]
  congr 1
  exact (norm_hermitianPullback f P q U _ hU hU').trans
    (norm_hermitianPower_complexSection H hL r
      (mapPoint ℂ (complexScheme S) (complexMap f) q) U l hU')

end Pullback

/-! ### Horizontal curves -/

section Horizontal

variable {Y : Scheme.{0}} {C : ModelCurve Y} {L : Y.Modules}

private theorem isAffine_of_horizontal (Q : Horizontal C) : IsAffine C.scheme := by
  have := Q.finite
  exact isAffine_of_isAffineHom (integerMap C.scheme)

private theorem finite_int_of_horizontal (Q : Horizontal C) :
    Module.Finite ℤ Γ(C.scheme, ⊤) := by
  have := Q.finite
  exact (integerMap C.scheme).moduleFinite_appTop (Subsingleton.elim _ _)

private theorem app_eq_smul_value (s : structureModule C.scheme ⟶ curveLine C L)
    (a : Γ(C.scheme, ⊤)) : (s.val.app (op ⊤)).hom a = a • value s :=
  (congrArg (s.val.app (op ⊤)).hom (mul_one a).symm).trans
    ((s.val.app (op ⊤)).hom.map_smul a (1 : Γ(C.scheme, ⊤)))

private theorem range_eq_span_value (s : structureModule C.scheme ⟶ curveLine C L) :
    LinearMap.range ((s.val.app (op ⊤)).hom) = (Γ(C.scheme, ⊤) ∙ value s) := by
  ext y
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (app_eq_smul_value s a).symm.trans ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (app_eq_smul_value s a).trans ha⟩⟩

private theorem horizontalDegree_eq [Fintype (ComplexPoints (complexScheme C.scheme).hom)]
    (Q : Horizontal C) (H : HermitianLine (curveLine C L)) (s : HorizontalSection C L) :
    horizontalDegree C L Q H s = Real.log (Γ(C.scheme, ⊤) ∙ value s.sectionMap).cardQuot -
      ∑ p : ComplexPoints (complexScheme C.scheme).hom, horizontalLogNorm C L H s p := by
  unfold horizontalDegree sectionCokernel
  rw [Submodule.cardQuot_apply, range_eq_span_value]
  congr!

private theorem exists_horizontalSection (Q : Horizontal C) (hE : IsLineBundle (curveLine C L))
    {t : Γ(curveLine C L, ⊤)} (ht : t ≠ 0) :
    ∃ s : HorizontalSection C L, value s.sectionMap = t := by
  have := isAffine_of_horizontal Q
  have := finite_int_of_horizontal Q
  have := invertible_sections hE
  let σ := fromTop (curveLine C L) t
  have hσ : value σ = t := value_fromTop t
  exact ⟨{
    sectionMap := σ
    injective := fun a b hab ↦ smul_left_injective Γ(C.scheme, ⊤) ht (by
      rw [app_eq_smul_value, app_eq_smul_value, hσ] at hab
      exact hab)
    finite_cokernel := by
      unfold sectionCokernel
      rw [range_eq_span_value, hσ]
      exact finite_quotient_span_singleton ht
    nonzero := fun p D ↦ by
      have h0 : homSection (Over.mk (integerMap C.scheme)) σ = t := hσ
      rw [h0]
      exact evaluateSection_complexSection_ne_zero hE ht _ }, hσ⟩

private theorem exists_section_ne_zero (Q : Horizontal C) (hE : IsLineBundle (curveLine C L)) :
    ∃ t : Γ(curveLine C L, ⊤), t ≠ 0 := by
  have := isAffine_of_horizontal Q
  have := invertible_sections hE
  by_contra! h
  exact zero_ne_one (α := Γ(C.scheme, ⊤)) (FaithfulSMul.eq_of_smul_eq_smul
    fun t : Γ(curveLine C L, ⊤) ↦ by rw [h t, smul_zero, smul_zero])

-- The restriction of a line bundle to a horizontal curve has a global section which is injective
-- with finite cokernel and does not vanish at the complex points.
theorem nonempty_horizontalSection (Q : Horizontal C) (hL : IsLineBundle L) :
    Nonempty (HorizontalSection C L) :=
  have hE : IsLineBundle (curveLine C L) := hL.pullback C.inclusion
  let ⟨_, ht⟩ := exists_section_ne_zero Q hE
  let ⟨s, _⟩ := exists_horizontalSection Q hE ht
  ⟨s⟩

-- Let `H` be a Hermitian metric on a line bundle `L` on a scheme `Y` and let `C` be a closed
-- integral curve in `Y` which is horizontal: finite and flat over `Spec ℤ`, with a ring of
-- functions of characteristic zero and finitely many complex points. Suppose that the arithmetic
-- degree of the restriction of `L` to `C` is nonnegative for every restriction of `H` to `C` and
-- every section computing the degree. Then the same holds for `L ^ ⊗ r` with the `r`-th tensor
-- power of `H`, for every natural number `r`.
theorem horizontalDegree_hermitianPower_nonneg (hL : IsLineBundle L) {H : HermitianLine L}
    (Q : Horizontal C)
    (h : ∀ (P : HermitianPullback C.inclusion H) (s : HorizontalSection C L),
      0 ≤ horizontalDegree C L Q P.hermitian s) (r : ℕ)
    (P : HermitianPullback C.inclusion (hermitianPower H hL r))
    (s : HorizontalSection C (power L r)) :
    0 ≤ horizontalDegree C (power L r) Q P.hermitian s := by
  have := isAffine_of_horizontal Q
  have := finite_int_of_horizontal Q
  have := Q.complex_finite
  let _ := Fintype.ofFinite (ComplexPoints (complexScheme C.scheme).hom)
  have hE : IsLineBundle (curveLine C L) := hL.pullback C.inclusion
  have hE' : IsLineBundle (curveLine C (power L r)) := (hL.power r).pullback C.inclusion
  obtain ⟨t, ht⟩ := exists_section_ne_zero Q hE
  let P₀ := WantedExt.AlgebraicGeometry.HermitianModels.hermitianPullback C.inclusion H
  let χ := (HomogeneousMap.tensorPow L r).pullback C.inclusion hL
  obtain ⟨s₀, hs₀⟩ := exists_horizontalSection Q hE ht
  obtain ⟨s₁, hs₁⟩ := exists_horizontalSection Q hE' (χ.map_ne_zero hE ht)
  obtain ⟨e, he⟩ := exists_iso_of_homogeneousMaps hE χ (.tensorPow (curveLine C L) r)
  have h1 : (Γ(C.scheme, ⊤) ∙ (χ.map ⊤ t)).cardQuot = (Γ(C.scheme, ⊤) ∙ t).cardQuot ^ r := by
    rw [← cardQuot_span_powerSectionAt hE ht r, ← cardQuot_span_app_iso e]
    exact congrArg (fun z ↦ (Γ(C.scheme, ⊤) ∙ z).cardQuot) (he ⊤ t)
  have h2 (p : ComplexPoints (complexScheme C.scheme).hom) :
      horizontalLogNorm C (power L r) P.hermitian s₁ p =
        r * horizontalLogNorm C L P₀.hermitian s₀ p := by
    have h₀ : homSection (Over.mk (integerMap C.scheme)) s₀.sectionMap = t := hs₀
    have h₁ : homSection (Over.mk (integerMap C.scheme)) s₁.sectionMap = χ.map ⊤ t := hs₁
    unfold horizontalLogNorm
    rw [h₀, h₁, pointDictionary_eq P.hermitian.dictionary P₀.hermitian.dictionary, ← Real.log_pow]
    exact congrArg Real.log (norm_hermitianPullback_power C.inclusion hL P P₀ _ ⊤ t trivial)
  have h3 := h P₀ s₀
  rw [horizontalDegree_eq, hs₀] at h3
  rw [WantedExt.AlgebraicGeometry.HermitianModels.horizontalDegreeIndependent C _ Q P.hermitian s
    s₁, horizontalDegree_eq, hs₁, h1, Nat.cast_pow, Real.log_pow,
    Finset.sum_congr rfl fun p _ ↦ h2 p, ← Finset.mul_sum, ← mul_sub]
  exact mul_nonneg (Nat.cast_nonneg r) h3

end Horizontal

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
