/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.AdjoinRoot
import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
import MathlibExt.AlgebraicGeometry.DFSectionPullback
import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.TwoAffineCohomologyVanishing
import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialMaps.ProjectiveLine
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCharts
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates
public import MathlibExt.AlgebraicGeometry.VanishingIdeal

/-!
# 9. Polynomial solutions are rational curves

Let `X` be proper over an algebraically closed field `k`, embedded as a closed subscheme in
projective space, and let `E` be homogeneous polynomials of positive degrees whose common zeros lie
in `X`. The key statement `realize_degree` says: for a tuple `p` of polynomials in one variable
without common zero, whose largest degree is `d` and whose values, with all their multiples, satisfy
`E`, there is a curve of genus zero on `X` on which the line bundle of the coordinates has degree
exactly `d`. The curve is a morphism from the projective line to `X`; it is constant if `d = 0`, and
it need not be injective.

**The morphism** (this file). On the chart of the projective line where the first coordinate is not
zero, `p` defines a morphism to projective space, because the polynomials generate the unit ideal
(`chartToProj`). Each equation of `E` becomes the zero polynomial when `p` is inserted, since it
vanishes at all values of `p` and `k` is infinite; so the image lies in `X` (`range_chartToProj`).
Since the chart is reduced, the morphism factors through the closed subscheme `X` (`chartMap`). A
morphism from a nonempty open part of the projective line to a proper scheme extends to the whole
line, because the local rings are valuation rings
(`IsProper.existsUnique_extension_of_valuationRing_stalk`). The outcome is `exists_line_map`.

**The degree** (this file). Pull the coordinates of projective space back to the line; they are
sections of one line bundle without common zero, and on the chart they are proportional to the
polynomials `p i` (`pulled_coordinates`). Since the `p i` generate the unit ideal, a combination of
the sections is a frame on the chart in which their coefficients are the `p i` themselves. One of
these, say `p i`, has degree `d`. The section that belongs to it has no zero outside the chart:
there the coordinates are proportional to the coefficients of `t^d` in the polynomials, and that of
`p i` is not zero (`notMem_zeroSet_of_coeff`). For a section whose zeros all lie in an affine open
set on which the functions are the polynomials in one variable, the degree of the line bundle is the
degree of the polynomial that gives the section in a frame (`degree_eq_natDegree`): by chapter A it
is the dimension of the quotient of the functions by this polynomial. This gives
`degree_of_coordinates`.

**The projective line** (`PolynomialMaps/ProjectiveLine.lean`). It is an integral proper curve, and
its genus is zero (`genus_projectiveLine`; over any field `isZero_cohomology_one_projectiveLine`).
The two standard charts are affine, and every function on their intersection is a difference of
functions on the charts (`exists_resR_sub`). This suffices, because on a scheme over a field covered
by two affine open sets the first cohomology of a quasi-coherent module is the space of its sections
over the intersection modulo the differences of sections over the two sets (this is a theorem of
Atlas, `nonempty_cohomology_one_equiv_cech`).

The map of the whole proof stands in `MoriCone/ConeTheorem.lean`.
-/

open CategoryTheory HomogeneousLocalization AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (app_res)

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialMaps

open LineBundleSections CurveDegrees ProjectiveCoordinates ProjectiveCharts PolynomialTuples

section

/-! ### Polynomials as functions on a chart of the projective line -/

section

open MvPolynomial ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open scoped AlgebraicGeometry.ProjSpace

variable (k : Type u) [Field k]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k

private theorem aeval_ratio_surjective :
    Function.Surjective (Polynomial.aeval (R := k) (ProjSpace.ratio k 1 0 1)) := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← ProjSpace.adjoin_range_ratio k 1 0]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨l, rfl⟩
  induction l using Fin.cases with
  | zero =>
    rw [ProjSpace.ratio_self]
    exact one_mem _
  | succ l =>
    rw [Subsingleton.elim l 0]
    exact ⟨Polynomial.X, Polynomial.aeval_X _⟩

private theorem aeval_ratio_injective :
    Function.Injective (Polynomial.aeval (R := k) (ProjSpace.ratio k 1 0 1)) := by
  let φ := (Polynomial.aeval (R := k) (ProjSpace.ratio k 1 0 1)).toRingHom
  change Function.Injective φ
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  have hmax : (RingHom.ker φ).IsMaximal := (RingHom.ker_isPrime φ).isMaximal h
  have hX : Polynomial.X ∉ RingHom.ker φ := fun hX ↦ ratio_ne_zero k (by
    rw [← Polynomial.aeval_X (R := k) (ProjSpace.ratio k 1 0 1)]
    exact hX)
  obtain ⟨q, i, hi, hq⟩ := hmax.exists_inv hX
  refine ratio_not_isUnit k (IsUnit.of_mul_eq_one (φ q) ?_)
  have h1 := congrArg φ hq
  rw [map_add, map_mul, (RingHom.mem_ker).mp hi, add_zero, map_one, mul_comm] at h1
  rw [← h1]
  congr 1
  exact (Polynomial.aeval_X (R := k) (ProjSpace.ratio k 1 0 1)).symm

/-- The functions on the chart `D₊(X₀)` of `ℙ¹` are the polynomials in `X₁ / X₀`. -/
private def chartPolynomial : Polynomial k ≃+* Γ(Proj 𝒜, Proj.basicOpen 𝒜 (X 0)) :=
  (RingEquiv.ofBijective (Polynomial.aeval (R := k) (ProjSpace.ratio k 1 0 1))
    (by exact ⟨aeval_ratio_injective k, aeval_ratio_surjective k⟩)).trans
      (Proj.basicOpenIsoAway 𝒜 (X 0) (ProjSpace.X_mem_one k 1 0)
        one_pos).commRingCatIsoToRingEquiv

/-- The function on the chart `D₊(X₀)` of `ℙ¹` given by a polynomial is the value of this polynomial
at `X₁ / X₀`. -/
private theorem chartPolynomial_apply (q : Polynomial k) : chartPolynomial k q =
    Standard.image k 1 0 (Polynomial.aeval (ProjSpace.ratio k 1 0 1) q) := rfl

/-- A constant polynomial gives the constant function on the chart `D₊(X₀)` of `ℙ¹`. -/
private theorem chartPolynomial_C (c : k) : chartPolynomial k (Polynomial.C c) =
    secScalar (projectiveSpace k 1).hom (Proj.basicOpen 𝒜 (X 0)) c := by
  rw [chartPolynomial_apply, Polynomial.aeval_C, Standard.image_const, hom_eq_π]
  rfl

end

/-! ### Degree of a line bundle from a section whose zeros lie in one affine chart -/

section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite CurveCohomologyCalculus

variable {X : Scheme.{u}} [IsIntegral X]

/-- On an integral scheme, if the zeros of a nonzero section `s` of a line bundle `M` lie in an
affine open `U` on which the line bundles `L` and `M` are trivial, then the global sections of the
cokernel of multiplication by `s` on `L` are the functions on `U` modulo the coordinate of `s`. -/
private theorem exists_quotient_of_affine {L M : X.Modules} (hL : IsLineBundle L)
    (hM : IsLineBundle M)
    {s : Γ(M, ⊤)} (hs : s ≠ 0) {U : X.Opens} (hU : IsAffineOpen U) (hT : ∀ x ∈ zeroSet s, x ∈ U)
    {e : Γ(L, U)} (he : IsFrameOn e U) {t : Γ(M, U)} (ht : IsFrameOn t U) {h : Γ(X, U)}
    (hst : resM le_top s = h • t) :
    ∃ Λ : Γ(X, U) → Γ(cokernel (mulSection L s), ⊤),
      (∀ b b', Λ (b + b') = Λ b + Λ b') ∧
      (∀ (c : Γ(X, ⊤)) b, Λ (resR le_top c * b) = c • Λ b) ∧
      Function.Surjective Λ ∧ ∀ b, Λ b = 0 ↔ h ∣ b := by
  let Q := cokernel (mulSection L s)
  let π : L ⊗ M ⟶ Q := cokernel.π (mulSection L s)
  let D : X.Opens := ⟨(zeroSet s)ᶜ, (isClosed_zeroSet s).isOpen_compl⟩
  have hcov : U ⊔ D = ⊤ := top_unique fun x _ ↦ by
    by_cases hx : x ∈ zeroSet s
    · exact Or.inl (hT x hx)
    · exact Or.inr hx
  have hQ : ∀ W ≤ D, ∀ q : Γ(Q, W), q = 0 := fun W hW q ↦
    cokernel_section_eq_zero hL s W (fun x hx hxW ↦ hW hxW hx) q
  have hmono := mono_mulSection hL hM hs
  have hS : (ShortComplex.mk (mulSection L s) π (cokernel.condition _)).ShortExact := .mk'
    (ShortComplex.exact_cokernel _) hmono (inferInstanceAs (Epi π))
  have huniq : ∀ {a b : Γ(Q, ⊤)}, resM (le_top : U ≤ ⊤) a = resM le_top b → a = b := fun h ↦
    (abSheaf Q).eq_of_locally_eq₂ (homOfLE le_top) (homOfLE le_top) hcov.ge _ _ h
      ((hQ D le_rfl _).trans (hQ D le_rfl _).symm)
  have hlift : ∀ q : Γ(Q, U), ∃ g : Γ(Q, ⊤), resM (le_top : U ≤ ⊤) g = q := fun q ↦ by
    obtain ⟨g, hg, -⟩ := CurveCohomologyCalculus.Internal.exists_glue_two Q hcov q (0 : Γ(Q, D))
      ((hQ _ inf_le_right _).trans (hQ _ inf_le_right _).symm)
    exact ⟨g, hg⟩
  have hfr : IsFrameOn (tensorSections e t) U := he.tensorSections ht
  let q (b : Γ(X, U)) : Γ(Q, U) := π.app U (b • tensorSections e t)
  choose Λ hΛ using fun b ↦ hlift (q b)
  refine ⟨Λ, fun b b' ↦ huniq ?_, fun c b ↦ huniq ?_, fun g ↦ ?_, fun b ↦ ?_⟩
  · rw [hΛ]
    change _ = Q.presheaf.map _ (_ + _)
    rw [map_add]
    change _ = resM _ (Λ b) + resM _ (Λ b')
    rw [hΛ, hΛ]
    simp only [q, add_smul, map_add]
  · rw [hΛ, resM_smul, hΛ]
    simp only [q, mul_smul, Hom.app_smul]
  · -- surjectivity, by surjectivity on affine opens
    obtain ⟨m, hm⟩ := ModulesCohomology.IsQC.app_surjective hS (isQC_of_isLineBundle hL) hU
      (resM le_top g)
    obtain ⟨b, hb⟩ := exists_coeff hfr m
    refine ⟨b, huniq ?_⟩
    rw [hΛ, ← hm, hb]
  · have h1 : Λ b = 0 ↔ q b = 0 := by
      constructor
      · intro h0
        rw [← hΛ, h0]
        exact map_zero _
      · intro h0
        refine huniq ?_
        rw [hΛ, h0]
        exact (map_zero _).symm
    rw [h1]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · -- a section in the kernel comes from `L`
      obtain ⟨a, ha⟩ := exists_app_eq_of_shortExact hS U _ h0
      change (mulSection L s).app U a = b • tensorSections e t at ha
      obtain ⟨c, hc⟩ := exists_coeff he a
      have h6 := mulSection_frame L s le_rfl e t h hst c
      rw [resM_refl, ← hc, ha, resR_refl, resM_refl] at h6
      have h7 : b = c * h := by
        apply smul_frame_injective hfr le_rfl
        rw [resM_refl, h6]
      exact ⟨c, by rw [h7, mul_comm]⟩
    · rintro ⟨c, hc⟩
      have h6 := mulSection_frame L s le_rfl e t h hst c
      rw [resM_refl, resR_refl, resM_refl] at h6
      change π.app U (b • tensorSections e t) = 0
      rw [hc, mul_comm, ← h6]
      exact congrArg (fun φ ↦ Hom.app φ U (c • e)) (cokernel.condition (mulSection L s))

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProperCurve f]

/-- Let `M` be a line bundle on an integral proper curve over `k`, and `s` a nonzero section of `M`
whose zeros lie in an affine open `U` on which `M` is trivial and the functions are the polynomials
over `k` in one coordinate. The degree of `M` is the degree of the polynomial that gives `s` on `U`.
-/
private theorem degree_eq_natDegree {M : X.Modules} (hM : IsLineBundle M) {s : Γ(M, ⊤)} (hs : s ≠ 0)
    {U : X.Opens} (hU : IsAffineOpen U)
    (hT : ∀ x ∈ zeroSet s, x ∈ U) {t : Γ(M, U)} (ht : IsFrameOn t U)
    (τ : Polynomial k ≃+* Γ(X, U)) (hτ : ∀ c, τ (Polynomial.C c) = secScalar f U c)
    {p : Polynomial k} (hst : resM le_top s = τ p • t) :
    degree f M hM = p.natDegree := by
  have hOl := isLineBundle_structureModule X
  obtain ⟨Λ, h1, h2, h3, h4⟩ :=
    exists_quotient_of_affine hOl hM hs hU hT (isFrameOn_one U) ht hst
  let Q := cokernel (mulSection (structureModule X) s)
  let Φ : Polynomial k →ₗ[k] (sectionsFunctor f).obj Q :=
    { toFun := fun b ↦ Λ (τ b)
      map_add' := fun b b' ↦ by rw [map_add, h1]; rfl
      map_smul' := fun c b ↦ by
        rw [Polynomial.smul_eq_C_mul, map_mul, hτ]
        exact h2 (globalScalarMap f c) (τ b) }
  have hsurj : Function.Surjective Φ := h3.comp τ.surjective
  have hker : LinearMap.ker Φ = (Ideal.span {p}).restrictScalars k := by
    ext b
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    exact (h4 (τ b)).trans (map_dvd_iff τ)
  have e : structureModule X ⊗ M ≅ M := λ_ M
  have he := euler_tensor f hOl hM hs
  rw [finrankEuler01_eq_of_iso f e] at he
  rw [degree_eq_finrankEuler01_sub, he, add_sub_cancel_left,
    ← (Φ.quotKerEquivOfSurjective hsurj).finrank_eq, hker]
  exact congrArg Nat.cast finrank_quotient_span_eq_natDegree

end

/-! ### Degree of a line bundle on the projective line from polynomial coordinates -/

section

open Opposite

section Frames

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- A global section that is a frame on `V` restricts to a frame on `V` over any open. -/
private theorem isFrameOn_res {s : Γ(M, ⊤)} {V : X.Opens}
    (h : IsFrameOn (resM (le_top : V ≤ ⊤) s) V) : IsFrameOn (resM (le_top : U ≤ ⊤) s) V := by
  intro W hWU hWV
  have hb : Function.Bijective fun g : Γ(X, W) ↦ g • resM hWV (resM (le_top : V ≤ ⊤) s) :=
    h hWV hWV
  change Function.Bijective fun g : Γ(X, W) ↦ g • resM hWU (resM (le_top : U ≤ ⊤) s)
  rw [resM_resM] at hb ⊢
  exact hb

end Frames

section Line

open HomogeneousLocalization MvPolynomial ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open scoped AlgebraicGeometry.ProjSpace

variable {k : Type u} [Field k]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k

/-- The restriction of a polynomial in a function `r` on the chart `D₊(Xᵢ)` of `ℙ¹` is the
polynomial in the restriction of `r`. -/
private theorem res_image_aeval (i : Fin (1 + 1)) (r : Away 𝒜 (X i)) {W : (Proj 𝒜).Opens}
    (hW : W ≤ Proj.basicOpen 𝒜 (X i)) (q : Polynomial k) :
    resR hW (Standard.image k 1 i (Polynomial.aeval r q)) =
      q.eval₂ (secScalar (ProjSpace.π k 1) W) (resR hW (Standard.image k 1 i r)) := by
  let ρ := ((Proj 𝒜).presheaf.map (homOfLE hW).op).hom.comp (Standard.image k 1 i)
  change ρ (Polynomial.aeval r q) = q.eval₂ _ (ρ r)
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun c ↦ ?_
  change resR hW (Standard.image k 1 i (algebraMap k _ c)) = _
  rw [Standard.image_const, resR_resR]
  rfl

variable {M : (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k)).Modules} {n d : ℕ}
  {p : Fin n → Polynomial k} {σ : Fin n → Γ(M, ⊤)}

/-- Let `σ` be sections without common zeros of a module on `ℙ¹` that are proportional on the
chart `D₊(X₀)` to polynomials of degree at most `d`. A section whose polynomial has a nonzero
coefficient in degree `d` does not vanish outside this chart. -/
private theorem notMem_zeroSet_of_coeff (hb : ∀ i, (p i).natDegree ≤ d)
    (hσ : ∀ x : Proj 𝒜, ∃ i, x ∉ zeroSet (σ i))
    (hcross : ∀ i j, chartPolynomial k (p i) •
      resM (le_top : Proj.basicOpen 𝒜 (X 0) ≤ ⊤) (σ j) =
        chartPolynomial k (p j) • resM (le_top : Proj.basicOpen 𝒜 (X 0) ≤ ⊤) (σ i))
    {i : Fin n} (hi : (p i).coeff d ≠ 0) {x : Proj 𝒜} (hx : x ∉ Proj.basicOpen 𝒜 (X 0)) :
    x ∉ zeroSet (σ i) := by
  let U₀ : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (X 0)
  let U₁ : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (X 1)
  have hx1 : x ∈ U₁ := by
    have h : x ∈ Proj.basicOpen 𝒜 (X 0) ⊔ Proj.basicOpen 𝒜 (X 1) := by
      rw [basicOpen_sup_basicOpen]; trivial
    exact h.resolve_left hx
  obtain ⟨l, hl⟩ := hσ x
  obtain ⟨V, hxV, hV⟩ := (not_mem_zeroSet_iff _ _).mp hl
  let W := V ⊓ U₁
  have hxW : x ∈ W := ⟨hxV, hx1⟩
  have hW : IsFrameOn (resM (le_top : W ≤ ⊤) (σ l)) W := (isFrameOn_res hV).mono inf_le_left
  obtain ⟨a, ha⟩ := exists_coeff hW (resM le_top (σ i))
  rw [frame_iff hW ha x hxW, ← (Proj 𝒜).evaluation_ne_zero_iff_mem_basicOpen x hxW]
  -- the coordinates near infinity
  let r : Away 𝒜 (X 1) := ProjSpace.ratio k 1 1 0
  let q (j : Fin n) : Γ(Proj 𝒜, U₁) :=
    Standard.image k 1 1 (Polynomial.aeval r ((p j).reflect d))
  have key : resR (inf_le_right : W ≤ U₁) (q l) * a = resR inf_le_right (q i) := by
    have hne : ((U₀ : (Proj 𝒜).Opens) : Set (Proj 𝒜)).Nonempty := by
      have h := Set.range_nonempty (Proj.awayι 𝒜 (X 0) (ProjSpace.X_mem_one k 1 0) one_pos)
      rwa [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι] at h
    have : IsIntegral (Proj 𝒜) := inferInstanceAs (IsIntegral (projectiveSpace k 1).left)
    have : Nonempty (W ⊓ U₀ : (Proj 𝒜).Opens) := nonempty_inf ⟨x, hxW⟩ hne
    apply map_injective_of_isIntegral _ (homOfLE (inf_le_left : W ⊓ U₀ ≤ W))
    change resR _ _ = resR _ _
    let D := W ⊓ U₀
    have hD : D ≤ W := inf_le_left
    have hD0 : D ≤ U₀ := inf_le_right
    have hD1 : D ≤ U₁ := hD.trans inf_le_right
    let T : Γ(Proj 𝒜, D) := resR hD0 (Standard.image k 1 0 (ProjSpace.ratio k 1 0 1))
    let R : Γ(Proj 𝒜, D) := resR hD1 (Standard.image k 1 1 r)
    have hTR : T * R = 1 := by
      have h := Standard.transition k 1 0 1 0 D hD0 hD1
      rw [ProjSpace.ratio_self, map_one, show resR hD0 1 = 1 from map_one _] at h
      exact h.symm
    have hq (j : Fin n) : resR hD1 (q j) * T ^ d = resR hD0 (chartPolynomial k (p j)) := by
      rw [chartPolynomial_apply, res_image_aeval, res_image_aeval]
      let : Invertible T := ⟨R, by rw [mul_comm, hTR], hTR⟩
      exact Polynomial.eval₂_reflect_mul_pow _ T d (p j) (hb j)
    have h1 : resR hD0 (chartPolynomial k (p l)) * resR hD a =
        resR hD0 (chartPolynomial k (p i)) := by
      apply smul_frame_injective hW hD
      have h2 := congrArg (resM hD) ha
      have h3 := congrArg (resM hD0) (hcross l i)
      rw [resM_smul, resM_resM, resM_resM] at h2
      rw [resM_smul, resM_smul, resM_resM, resM_resM, h2, smul_smul] at h3
      rw [resM_resM]
      exact h3
    rw [← hq, ← hq] at h1
    have h4 : T ^ d * R ^ d = 1 := by rw [← mul_pow, hTR, one_pow]
    change resR hD (_ * a) = resR hD _
    rw [show resR hD (resR (inf_le_right : W ≤ U₁) (q l) * a) =
      resR hD (resR inf_le_right (q l)) * resR hD a from map_mul _ _ _, resR_resR, resR_resR]
    linear_combination R ^ d * h1 - (resR hD1 (q l) * resR hD a - resR hD1 (q i)) * h4
  have hqi : ((Proj 𝒜).evaluation U₁ x hx1).hom (q i) ≠ 0 := by
    let ε := ((Proj 𝒜).evaluation U₁ x hx1).hom.comp (Standard.image k 1 1)
    have hr : ε r = 0 := by
      refine ((Proj 𝒜).evaluation_eq_zero_iff_notMem_basicOpen x hx1 _).mpr fun h ↦ hx ?_
      rw [Standard.domain] at h
      exact h.2
    change ε (Polynomial.aeval r _) ≠ 0
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hr, Polynomial.eval₂_at_zero,
      Polynomial.coeff_reflect, Polynomial.revAt_zero]
    exact (map_ne_zero _).mpr hi
  intro h0
  apply hqi
  have h1 := congrArg ((Proj 𝒜).evaluation W x hxW).hom key
  rw [map_mul, eval_res, eval_res, show ((Proj 𝒜).evaluation W x hxW).hom a = 0 from h0,
    mul_zero] at h1
  exact h1.symm

/-- Let `σ` be sections without common zeros of a line bundle on `ℙ¹` that are proportional on the
chart `D₊(X₀)` to polynomials that generate the unit ideal and have maximal degree `d`. Then the
line bundle has degree `d`. -/
private theorem degree_of_coordinates (hM : IsLineBundle M) (hp : Primitive p d)
    (hσ : ∀ x : Proj 𝒜, ∃ i, x ∉ zeroSet (σ i))
    (hcross : ∀ i j, chartPolynomial k (p i) •
      resM (le_top : Proj.basicOpen 𝒜 (X 0) ≤ ⊤) (σ j) =
        chartPolynomial k (p j) • resM (le_top : Proj.basicOpen 𝒜 (X 0) ≤ ⊤) (σ i)) :
    degree (projectiveSpace k 1).hom M hM = d := by
  obtain ⟨w, hw⟩ := hp.unit
  obtain ⟨i, hi0, hid⟩ := hp.top
  let U : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (X 0)
  let τ := chartPolynomial k
  let e : Γ(M, U) := ∑ j, τ (w j) • resM le_top (σ j)
  have he (j : Fin n) : resM (le_top : U ≤ ⊤) (σ j) = τ (p j) • e := by
    rw [Finset.smul_sum]
    calc
      _ = (∑ l, τ (w l) * τ (p l)) • resM le_top (σ j) := by
        simp only [← map_mul, ← map_sum, hw, map_one, one_smul]
      _ = _ := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_smul, hcross l j, smul_comm]
  have hfr : IsFrameOn e U := isFrameOn_of_local fun x hx ↦ by
    obtain ⟨j, hj⟩ := hσ x
    obtain ⟨V, hxV, hV⟩ := (not_mem_zeroSet_iff _ _).mp hj
    exact ⟨V, hxV, isFrameOn_of_smul (he j) (isFrameOn_res hV)⟩
  have hs : σ i ≠ 0 := by
    intro h0
    have h1 := he i
    rw [h0, show resM (le_top : U ≤ ⊤) (0 : Γ(M, ⊤)) = 0 from map_zero _] at h1
    have h2 : τ (p i) = 0 := by
      apply smul_frame_injective hfr le_rfl
      rw [resM_refl, ← h1, zero_smul]
    exact hi0 ((map_eq_zero_iff τ τ.injective).mp h2)
  have hc : (p i).coeff d ≠ 0 := by
    rw [← hid, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hi0
  rw [← hid]
  refine degree_eq_natDegree (projectiveSpace k 1).hom hM hs
    (Proj.isAffineOpen_basicOpen 𝒜 (X 0) (ProjSpace.X_mem_one k 1 0) one_pos) (fun x hx ↦ ?_) hfr
    τ (chartPolynomial_C k) (he i)
  by_contra h
  exact notMem_zeroSet_of_coeff hp.bound hσ hcross hc h hx

end Line

end

end

/-! ### Rational curves from polynomial parametrizations -/

section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

open scoped AlgebraicGeometry.ProjSpace

variable (k : Type u) [Field k] {n : ℕ}

local notation "𝒜₁" => MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k
local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin n) k

/-- The ring of the chart `D₊(X₀)` of `ℙ¹`. -/
private abbrev ChartRing : CommRingCat.{u} := .of (Away 𝒜₁ (X 0))

/-- The coordinates `Yᵢ ↦ pᵢ(X₁ / X₀)` on the chart `D₊(X₀)` of `ℙ¹`. -/
private def coords (p : Fin n → Polynomial k) : MvPolynomial (Fin n) k →+* Away 𝒜₁ (X 0) :=
  (MvPolynomial.aeval fun i ↦ Polynomial.aeval (ProjSpace.ratio k 1 0 1) (p i)).toRingHom

/-- Substitution of the chart coordinates into a multivariate polynomial equals evaluation at
`X₁ / X₀` after substitution of the univariate polynomials. -/
private theorem coords_eq (p : Fin n → Polynomial k) (e : MvPolynomial (Fin n) k) :
    coords k p e = Polynomial.aeval (ProjSpace.ratio k 1 0 1) (MvPolynomial.aeval p e) := by
  rw [coords, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
    MvPolynomial.comp_aeval]

/-- The coordinates as global sections of the chart. -/
private def globalCoords (p : Fin n → Polynomial k) :
    MvPolynomial (Fin n) k →+* Γ(Spec (ChartRing k), ⊤) :=
  (Scheme.ΓSpecIso (ChartRing k)).inv.hom.comp (coords k p)

/-- If the coordinate polynomials have a linear combination equal to one, the homogeneous
irrelevant ideal maps to the unit ideal of global functions on the first chart of the projective
line. -/
private theorem map_irrelevant (p : Fin n → Polynomial k) (w : Fin n → Polynomial k)
    (hw : ∑ i, w i * p i = 1) :
    (HomogeneousIdeal.irrelevant ℬ).toIdeal.map (globalCoords k p) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hX (i : Fin n) : globalCoords k p (X i) ∈
      (HomogeneousIdeal.irrelevant ℬ).toIdeal.map (globalCoords k p) := by
    refine Ideal.mem_map_of_mem _ ?_
    rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff,
      GradedRing.proj_apply, DirectSum.decompose_of_mem_ne ℬ
      ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X k i)) one_ne_zero]
  have h1 : (1 : Γ(Spec (ChartRing k), ⊤)) = ∑ i, (Scheme.ΓSpecIso (ChartRing k)).inv.hom
      (Polynomial.aeval (ProjSpace.ratio k 1 0 1) (w i)) * globalCoords k p (X i) := by
    simp only [globalCoords, RingHom.coe_comp, Function.comp_apply, ← map_mul, ← map_sum]
    rw [coords, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [MvPolynomial.aeval_X, ← map_mul, ← map_sum, hw, map_one]
  rw [h1]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hX i)

variable {k} (p w : Fin n → Polynomial k) (hw : ∑ i, w i * p i = 1)

/-- The map to projective space on the first chart of the projective line given by a tuple of
univariate polynomials generating the unit ideal. -/
private def chartToProj : Spec (ChartRing k) ⟶ Proj ℬ :=
  Proj.fromOfGlobalSections ℬ (globalCoords k p) (map_irrelevant k p w hw)

private theorem chartToProj_notMem {e : MvPolynomial (Fin n) k} {m : ℕ} (hm : 0 < m) (hem : e ∈ ℬ m)
    (he : MvPolynomial.aeval p e = 0) (y : Spec (ChartRing k)) :
    chartToProj p w hw y ∉ Proj.basicOpen ℬ e := by
  intro hy
  have hy' : y ∈ chartToProj p w hw ⁻¹ᵁ Proj.basicOpen ℬ e := hy
  rw [chartToProj, Proj.fromOfGlobalSections_preimage_basicOpen ℬ _ _ hm hem] at hy'
  have h0 : globalCoords k p e = 0 := by
    rw [globalCoords, RingHom.comp_apply, coords_eq, he, map_zero, map_zero]
  rw [h0, Scheme.basicOpen_zero] at hy'
  exact hy'

variable {Y : Scheme.{u}} (ι : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) k))
  [IsClosedImmersion ι] {E : Set (MvPolynomial (Fin n) k)}
  (hE : ∀ e ∈ E, ∃ m, 0 < m ∧ e ∈ MvPolynomial.homogeneousSubmodule (Fin n) k m)
  (hcut : ∀ z : Proj (MvPolynomial.homogeneousSubmodule (Fin n) k),
    (∀ e ∈ E, z ∉ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) k) e) →
      z ∈ Set.range ι)
  (hp : ∀ e ∈ E, MvPolynomial.aeval p e = 0)

omit [IsClosedImmersion ι] in
include hE hcut hp in
/-- If a tuple generating the unit ideal annihilates positive-degree homogeneous equations whose
common zero locus lies in the image of `ι`, its projective chart map has image contained in the
image of `ι`. -/
private theorem range_chartToProj : Set.range (chartToProj p w hw) ⊆ Set.range ι := by
  rintro _ ⟨y, rfl⟩
  refine hcut _ fun e he ↦ ?_
  obtain ⟨m, hm, hem⟩ := hE e he
  exact chartToProj_notMem p w hw hm hem (hp e he) y

/-- The lift along a closed immersion `ι` of the chart map of a tuple generating the unit ideal
and annihilating positive-degree homogeneous equations whose common zeros lie in the image of
`ι`. -/
private def chartMap : Spec (ChartRing k) ⟶ Y :=
  (IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced ι (chartToProj p w hw)
    (range_chartToProj p w hw ι hE hcut hp)).exists.choose

/-- For a tuple generating the unit ideal and annihilating positive-degree homogeneous equations
whose common zeros lie in a closed immersion’s image, composing its lift with that immersion
recovers the original chart map. -/
private theorem chartMap_comp : chartMap p w hw ι hE hcut hp ≫ ι = chartToProj p w hw :=
  (IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced ι (chartToProj p w hw)
    (range_chartToProj p w hw ι hE hcut hp)).exists.choose_spec

private theorem chartToProj_comp_projToSpec :
    chartToProj p w hw ≫ ProjectiveSpace.projToSpec (MvPolynomial.homogeneousSubmodule (Fin n) k) =
      Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos ≫
        ProjectiveSpace.projToSpec 𝒜₁ := by
  rw [ProjectiveSpace.projToSpec, ProjectiveSpace.projToSpec, ← Category.assoc, ← Category.assoc,
    chartToProj, Proj.fromOfGlobalSections_toSpecZero, Proj.awayι_toSpecZero, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap k ↥(MvPolynomial.homogeneousSubmodule (Fin n) k 0)) ≫
      CommRingCat.ofHom ((globalCoords k p).comp (algebraMap _ _)) =
      CommRingCat.ofHom (algebraMap k (Away 𝒜₁ (X 0))) ≫ (Scheme.ΓSpecIso (ChartRing k)).inv := by
    refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, globalCoords,
      coords, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact congrArg _ ((MvPolynomial.aeval _).commutes c)
  rw [h, Spec.map_comp, ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]
  congr 2

omit [IsClosedImmersion ι] in
/-- Let `Y` be proper over `k` with a closed embedding in projective space over `k`. A tuple
generating the unit ideal and annihilating homogeneous equations of positive degree whose common
zeros lie in the image defines a map from the projective line to `Y` extending its chart map. -/
private theorem exists_line_map {Y : Over (Spec (.of k))} [IsProper Y.hom]
    (ι : Y.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin n) k)) [IsClosedImmersion ι]
    (hY : Y.hom = ι ≫ ProjectiveSpace.projToSpec (MvPolynomial.homogeneousSubmodule (Fin n) k))
    (hcut : ∀ z : Proj (MvPolynomial.homogeneousSubmodule (Fin n) k),
      (∀ e ∈ E, z ∉ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin n) k) e) →
        z ∈ Set.range ι) :
    ∃ g : ProjectiveSpace.projectiveSpace k 1 ⟶ Y,
      Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos ≫ g.left =
        chartMap p w hw ι hE hcut hp := by
  have hj : IsOpenImmersion (Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos) :=
    inferInstance
  exact @exists_extend k _ Y _ _
    (Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos) hj inferInstance
    (chartMap p w hw ι hE hcut hp)
    (by rw [hY, ← Category.assoc, chartMap_comp, chartToProj_comp_projToSpec]; rfl)

end

/-! ### Coordinates of a morphism from the projective line -/

section

section Pulled

open MvPolynomial CoherentCurveLinearSeries ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

open scoped AlgebraicGeometry.ProjSpace

variable {k : Type u} [Field k] {m : ℕ}

local notation "𝒜₁" => MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k
local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k

variable {p w : Fin (m + 1) → Polynomial k} (hw : ∑ i, w i * p i = 1)

/-- The ratio of two homogeneous coordinates pulls back along a morphism given by polynomials on
the chart `D₊(X₀)` of `ℙ¹` to the ratio of these polynomials. -/
private theorem ratio_pull {φ : Proj 𝒜₁ ⟶ Proj ℬ}
    (hφ : Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos ≫ φ = chartToProj p w hw)
    (i j : Fin (m + 1)) {V : (Proj 𝒜₁).Opens}
    (hV : V ≤ φ ⁻¹ᵁ Proj.basicOpen ℬ (X i)) (hV0 : V ≤ Proj.basicOpen 𝒜₁ (X 0)) :
    resR hV (φ.app _ (Standard.image k m i (ProjSpace.ratio k m i j))) *
        resR hV0 (chartPolynomial k (p i)) =
      resR hV0 (chartPolynomial k (p j)) := by
  let c := Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos
  let W := c ⁻¹ᵁ V
  have hrange : c.opensRange = Proj.basicOpen 𝒜₁ (X 0) := Proj.opensRange_awayι 𝒜₁ _ _ _
  have : IsIso (c.app V) := c.isIso_app V (hV0.trans hrange.ge)
  apply (ConcreteCategory.bijective_of_isIso (c.app V)).1
  have h1 (q : Polynomial k) : c.app V (resR hV0 (chartPolynomial k q)) =
      resR le_top ((Scheme.ΓSpecIso (ChartRing k)).inv
        (Polynomial.aeval (ProjSpace.ratio k 1 0 1) q)) := by
    have h : ⊤ ≤ c ⁻¹ᵁ Proj.basicOpen 𝒜₁ (X 0) := by
      rw [← hrange, Scheme.Hom.preimage_opensRange]
    have e : Proj.awayToSection 𝒜₁ (X 0) ≫ (Proj 𝒜₁).presheaf.map (homOfLE hV0).op ≫ c.app V =
        (Scheme.ΓSpecIso (ChartRing k)).inv ≫
          (Spec (ChartRing k)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, ← awayι_appLE 𝒜₁ _ one_pos h,
        Category.assoc, Scheme.Hom.appLE_map]
    exact ConcreteCategory.congr_hom e _
  have h2 (l : Fin (m + 1)) : globalCoords k p (X l) = (Scheme.ΓSpecIso (ChartRing k)).inv
      (Polynomial.aeval (ProjSpace.ratio k 1 0 1) (p l)) := by
    change (Scheme.ΓSpecIso (ChartRing k)).inv (coords k p (X l)) = _
    rw [coords_eq, MvPolynomial.aeval_X]
  have hW : W ≤ chartToProj p w hw ⁻¹ᵁ Proj.basicOpen ℬ (X i) := by
    rw [← hφ]
    exact c.preimage_mono hV
  have h3 : c.app V (resR hV (φ.app _ (Standard.image k m i (ProjSpace.ratio k m i j)))) =
      (chartToProj p w hw).appLE (Proj.basicOpen ℬ (X i)) W hW
        (Standard.image k m i (ProjSpace.ratio k m i j)) := by
    have e : φ.appLE _ V hV ≫ c.app V =
        (c ≫ φ).appLE (Proj.basicOpen ℬ (X i)) W (c.preimage_mono hV) := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [show c ≫ φ = _ from hφ] at e
    exact ConcreteCategory.congr_hom e _
  have h4 := fromOfGlobalSections_appLE_ratio ℬ (globalCoords k p) (map_irrelevant k p w hw)
    one_pos (ProjSpace.X_mem_one k m i) (a := X j) (by simpa using ProjSpace.X_mem_one k m j) hW
  rw [map_mul, h1, h1, h3, ← h2, ← h2]
  exact h4

/-- The pullbacks of two homogeneous coordinates differ by the pullback of their ratio. -/
private theorem pulled_ratio {X Y : Scheme.{u}} (g : X ⟶ Y) {n : ℕ} (A : Ratios Y n) (i j : Fin n) :
    resM (le_top : g ⁻¹ᵁ A.U i ≤ ⊤) (pullSection g (A.coordSection j)) =
      g.app (A.U i) (A.r i j) • resM (le_top : g ⁻¹ᵁ A.U i ≤ ⊤)
        (pullSection g (A.coordSection i)) := by
  let η : A.line.val ⟶ (pushforward g).obj ((pullback g).obj A.line.val) :=
    (pullbackPushforwardAdjunction g).unit.app A.line.val
  have h := congrArg (η.app (A.U i)) (A.coordSection_eq_smul i j)
  rw [Hom.app_smul, resM, resM, app_res, app_res] at h
  exact h

/-- The pullbacks of the homogeneous coordinates to the chart `D₊(X₀)` of `ℙ¹` are proportional to
the polynomials that give the morphism there. -/
private theorem pulled_coordinates {Y : Scheme.{u}} (g : Proj 𝒜₁ ⟶ Y) {f : Y ⟶ Proj ℬ}
    (hg : Proj.awayι 𝒜₁ (X 0) (ProjSpace.X_mem_one k 1 0) one_pos ≫ g ≫ f = chartToProj p w hw)
    (i j : Fin (m + 1)) :
    chartPolynomial k (p i) • resM (le_top : Proj.basicOpen 𝒜₁ (X 0) ≤ ⊤)
        (pullSection g (((Standard.ratios k m).pull f).coordSection j)) =
      chartPolynomial k (p j) • resM (le_top : Proj.basicOpen 𝒜₁ (X 0) ≤ ⊤)
        (pullSection g (((Standard.ratios k m).pull f).coordSection i)) := by
  let A := (Standard.ratios k m).pull f
  let U₀ : (Proj 𝒜₁).Opens := Proj.basicOpen 𝒜₁ (X 0)
  let V (l : Fin (m + 1)) : (Proj 𝒜₁).Opens := g ⁻¹ᵁ A.U l ⊓ U₀
  have hcov : U₀ ≤ ⨆ l, V l := fun x hx ↦ by
    obtain ⟨l, hl⟩ := A.cover (g x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨l, hl, hx⟩
  refine (abSheaf _).eq_of_locally_eq' V U₀ (fun _ ↦ homOfLE inf_le_right) hcov _ _ fun l ↦ ?_
  have h0 : V l ≤ U₀ := inf_le_right
  have h1 : V l ≤ g ⁻¹ᵁ A.U l := inf_le_left
  change resM h0 (_ • _) = resM h0 (_ • _)
  have hr (a : Fin (m + 1)) : resM (le_top : V l ≤ ⊤) (pullSection g (A.coordSection a)) =
      resR h1 (g.app (A.U l) (A.r l a)) •
        resM (le_top : V l ≤ ⊤) (pullSection g (A.coordSection l)) := by
    have h := congrArg (resM h1) (pulled_ratio g A l a)
    rw [resM_smul, resM_resM, resM_resM] at h
    exact h
  have hp (a : Fin (m + 1)) : resR h1 (g.app (A.U l) (A.r l a)) *
      resR h0 (chartPolynomial k (p l)) = resR h0 (chartPolynomial k (p a)) :=
    ratio_pull hw hg l a h1 h0
  rw [resM_smul, resM_smul, resM_resM, resM_resM, hr i, hr j, smul_smul, smul_smul,
    ← hp i, ← hp j]
  congr 1
  ring

end Pulled

end

/-! ### Rational curves from polynomial solutions of projective equations -/

section

open _root_.AlgebraicGeometry.ProjSpace ProjectiveLineSystems NumericalCurveCones

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/- Let `f` be a closed immersion of a proper scheme `X` over an algebraically closed field `k` into
projective space over `k`, and let `E` be a set of homogeneous polynomials of positive degrees whose
common zeros lie in the image of `f`. Let `p` be a primitive polynomial tuple of degree `d` such
that all scalar multiples of its values solve the equations `E`. Then there is a curve of genus zero
on `X` along which the pulled-back hyperplane line bundle has degree `d`. -/
theorem realize_degree [IsAlgClosed k] {X : Over (Spec (.of k))} [IsProper X.hom] {m : ℕ}
    (f : X.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)) [IsClosedImmersion f]
    (hf : X.hom = f ≫ π k m)
    {E : Set (MvPolynomial (Fin (m + 1)) k)}
    (hE : ∀ e ∈ E, ∃ w, 0 < w ∧ e ∈ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k w)
    (hcut : ∀ z : Proj (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k),
      (∀ e ∈ E, z ∉ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) e) →
        z ∈ Set.range f)
    {d : ℕ} {p : Fin (m + 1) → Polynomial k} (hp : Primitive p d)
    (hs : ∀ t c, Solves E (RingHom.id k) (fun i ↦ c * (p i).eval t)) :
    ∃ C : Curve X, genus C.source.hom = 0 ∧
      curveDegrees C ((Standard.ratios k m).pull f).line = d := by
  let A := (Standard.ratios k m).pull f
  obtain ⟨w, hw⟩ := hp.unit
  have hzero : ∀ e ∈ E, MvPolynomial.aeval p e = 0 := fun e he ↦ Polynomial.funext fun t ↦ by
    have h := hs t 1 e he
    simp only [one_mul] at h
    rw [Polynomial.eval_zero, ← h, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom,
      MvPolynomial.hom_eval₂]
    congr 1
    ext c
    simp
  have hπ : π k m = ProjectiveSpace.projToSpec _ := by
    rw [ProjectiveSpace.projToSpec, π]
    congr 3
  obtain ⟨g, hg⟩ := exists_line_map p w hw hE hzero f
      (hf.trans (by rw [hπ])) hcut
  refine ⟨lineCurve k g,
      genus_lineCurve k g, ?_⟩
  have hφ : Proj.awayι _ (MvPolynomial.X 0) (X_mem_one k 1 0) one_pos ≫ g.left ≫ f =
      chartToProj p w hw :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hg).trans
      (chartMap_comp p w hw f hE hcut hzero))
  have h := degree_of_coordinates (A.line.2.pullback g.left) hp
    (σ := fun i ↦ pullSection g.left (A.coordSection i))
    (fun x ↦ by
      obtain ⟨i, hi⟩ := A.cover (g.left x)
      exact ⟨i, not_mem_zeroSet_pullSection g.left ((A.coord_domain i _).mp hi)⟩)
    (pulled_coordinates hw g.left hφ)
  exact (congrArg (Int.cast : ℤ → ℝ) h).trans (Int.cast_natCast d)

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.PolynomialMaps
