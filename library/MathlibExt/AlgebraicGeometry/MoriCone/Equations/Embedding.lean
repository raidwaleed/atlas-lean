/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import MathlibExt.AlgebraicGeometry.DFLineTests
import MathlibExt.AlgebraicGeometry.DFSectionPullback
import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.MoriCone.CurveDegrees
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.MoriCone.PolynomialTuples
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCharts
public import MathlibExt.AlgebraicGeometry.MoriCone.ProjectiveCoordinates
public import MathlibExt.AlgebraicGeometry.MoriCone.RationalCoordinates
public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
import MathlibExt.AlgebraicGeometry.ProjHomExtBasicOpen

/-!
# Embedding

The embedding by the products of the coordinates of a given embedding with the sections of a
globally generated line bundle, its affine charts, and morphisms to projective space given by
ratios. This file belongs to chapter 8 of the proof of the cone theorem, which is told in
`MoriCone/Equations/NormalData.lean`.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (app_res)
open MathlibExt.AlgebraicGeometry.NumericalCurveCones
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations

open LineBundleSections CurveDegrees ProjectiveCoordinates ProjectiveCharts PolynomialTuples
open RationalCoordinates

/-! ### Embedding charts of a system of sections -/

section

section Frames

variable {Y : Scheme.{u}} {M : Y.Modules}

/- The restriction of the zero function is zero. -/
@[simp] theorem resR_zero {U V : Y.Opens} (h : V ≤ U) : resR h (0 : Γ(Y, U)) = 0 := map_zero _

/- The restriction of the constant function one is one. -/
@[simp] theorem resR_one {U V : Y.Opens} (h : V ≤ U) : resR h (1 : Γ(Y, U)) = 1 := map_one _

/- The restriction of the zero section of a sheaf of modules is zero. -/
@[simp] theorem resM_zero {U V : Y.Opens} (h : V ≤ U) : resM h (0 : Γ(M, U)) = 0 := map_zero _

end Frames

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/- The open set where a global section of a sheaf of modules is a local frame. -/
abbrev chart {M : X.left.Modules} (s : Γ(M, ⊤)) : X.left.Opens := frameLocus s

/- A point lies on the chart of a section exactly when it is no zero of the section. -/
theorem mem_chart_iff {M : X.left.Modules} {s : Γ(M, ⊤)} {x : X.left} :
    x ∈ chart s ↔ x ∉ zeroSet s := Set.notMem_compl_iff.symm

/- A global section of a sheaf of modules is a frame on its chart. -/
theorem isFrameOn_chart {M : X.left.Modules} (s : Γ(M, ⊤)) :
    IsFrameOn (resM (le_top : chart s ≤ ⊤) s) (chart s) :=
  (isFrameOn_frameLocus s).map (homOfLE le_top)

/-- The structure map of the functions over `U` sends a scalar to the restriction of the
corresponding global constant function. -/
private theorem algebraMap_sections (U : X.left.Opens) (c : k) :
    letI := X.hom.sectionsAlgebra U
    algebraMap k Γ(X.left, U) c = resR le_top (globalScalarMap X.hom c) := rfl

/- A basepoint-free system whose sections define affine charts, on which every function is a
polynomial with coefficients in `k` in the ratios `ρ c d` of the sections. -/
structure EmbeddingCharts {A : LineBundle X.left} (S : System (X := X) A) where
  /-- The ratio of the `d`th to the `c`th section on the chart of the `c`th section. -/
  ρ : ∀ c, Fin S.size → Γ(X.left, chart (S.s c))
  /-- On the chart of the `c`th section, the `d`th section is `ρ c d` times the `c`th one. -/
  ratio : ∀ c d, resM (le_top : chart (S.s c) ≤ ⊤) (S.s d) =
    ρ c d • resM (le_top : chart (S.s c) ≤ ⊤) (S.s c)
  /-- The charts are affine. -/
  affine : ∀ c, IsAffineOpen (chart (S.s c))
  /-- Every function on the chart of the `c`th section is a polynomial in the ratios `ρ c d`. -/
  generated : ∀ c, letI := X.hom.sectionsAlgebra (chart (S.s c))
    Function.Surjective (MvPolynomial.aeval (R := k) (ρ c))

namespace EmbeddingCharts

variable {A : LineBundle X.left} {S : System (X := X) A} (hS : EmbeddingCharts S)

/- The ratio of a section to itself is one. -/
theorem ρ_self (c : Fin S.size) : hS.ρ c c = 1 := by
  have h := hS.ratio c c
  apply smul_frame_injective (isFrameOn_chart (S.s c)) le_rfl
  rw [resM_refl, ← h, one_smul]

/- On an open set contained in the charts of the `c`th and `d`th sections, the ratios satisfy
`ρ c d * ρ d l = ρ c l`. -/
theorem ρ_mul {c d : Fin S.size} {V : X.left.Opens} (hc : V ≤ chart (S.s c))
    (hd : V ≤ chart (S.s d)) (l : Fin S.size) :
    resR hc (hS.ρ c d) * resR hd (hS.ρ d l) = resR hc (hS.ρ c l) := by
  apply smul_frame_injective (isFrameOn_chart (S.s c)) hc
  have e1 := congrArg (resM hc) (hS.ratio c l)
  have e2 := congrArg (resM hd) (hS.ratio d l)
  have e3 := congrArg (resM hc) (hS.ratio c d)
  simp only [resM_smul, resM_resM] at e1 e2 e3
  rw [resM_resM, mul_comm, mul_smul, ← e3, ← e2, e1]

/- The ratio `ρ c d` is invertible exactly on the intersection of the charts of the `c`th and
`d`th sections. -/
theorem basicOpen_ρ (c d : Fin S.size) :
    X.left.basicOpen (hS.ρ c d) = chart (S.s c) ⊓ chart (S.s d) := by
  ext x
  rw [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
  refine ⟨fun hx ↦ ⟨X.left.basicOpen_le _ hx, ?_⟩, fun hx ↦ ?_⟩
  · exact mem_chart_iff.mpr ((frame_iff (isFrameOn_chart (S.s c)) (hS.ratio c d) x
      (X.left.basicOpen_le _ hx)).mpr hx)
  · exact (frame_iff (isFrameOn_chart (S.s c)) (hS.ratio c d) x hx.1).mp (mem_chart_iff.mp hx.2)

end EmbeddingCharts

end

/-! ### The morphism to projective space given by a system of ratios -/

section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {m : ℕ}

local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k

section Ext

private theorem appLE_congr' {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens)
    (V : Y.Opens)
    (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h; rfl

private theorem ringHom_ext_away {B : Type*} [CommRing B] (l : Fin (m + 1))
    {f g : HomogeneousLocalization.Away ℬ (MvPolynomial.X l) →+* B}
    (hc : ∀ c : k, f (algebraMap k _ c) = g (algebraMap k _ c))
    (hr : ∀ l', f (ProjSpace.ratio k m l l') = g (ProjSpace.ratio k m l l')) : f = g := by
  ext x
  have hx : x ∈ Algebra.adjoin k (Set.range (ProjSpace.ratio k m l)) := by
    rw [ProjSpace.adjoin_range_ratio]; exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l', rfl⟩ := hx
    exact hr l'
  | algebraMap c => exact hc c
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

private theorem appLE_scalar {W : Scheme.{u}} (f : W ⟶ Proj ℬ) {U : (Proj ℬ).Opens} {V : W.Opens}
    (e : V ≤ f ⁻¹ᵁ U) (c : k) :
    f.appLE U V e (resR (le_top : U ≤ ⊤) (globalScalarMap (π k m) c)) =
      resR (le_top : V ≤ ⊤) (globalScalarMap (f ≫ π k m) c) := by
  have h := ConcreteCategory.congr_hom (Scheme.Hom.map_appLE f e (homOfLE (le_top : U ≤ ⊤)).op)
    (globalScalarMap (π k m) c)
  refine h.trans ?_
  rw [Scheme.Hom.appLE]
  rfl

/-- Two morphisms to projective space over `k` with the same preimages of the standard charts
along which the coordinate ratios pull back to the same functions are equal. -/
private theorem proj_hom_ext {W : Scheme.{u}} (a b : W ⟶ Proj ℬ) (hπ : a ≫ π k m = b ≫ π k m)
    (O : Fin (m + 1) → W.Opens)
    (ha : ∀ l, a ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l) = O l)
    (hb : ∀ l, b ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l) = O l)
    (hrat : ∀ l l', a.appLE (Proj.basicOpen ℬ (MvPolynomial.X l)) (O l) (ha l).ge
        (Standard.image k m l (ProjSpace.ratio k m l l')) =
      b.appLE (Proj.basicOpen ℬ (MvPolynomial.X l)) (O l) (hb l).ge
        (Standard.image k m l (ProjSpace.ratio k m l l'))) : a = b := by
  refine Proj.hom_ext_of_forall_exists_basicOpen ℬ a b fun w ↦ ?_
  obtain ⟨l, hl⟩ := Standard.cover k m (a w)
  have key (V : W.Opens) (hV : V = O l) (h₁ : V ≤ a ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l))
      (h₂ : V ≤ b ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l)) :
      (a.appLE _ V h₁).hom.comp (Standard.image k m l) =
        (b.appLE _ V h₂).hom.comp (Standard.image k m l) := by
    subst hV
    refine ringHom_ext_away l (fun c ↦ ?_) fun l' ↦ hrat l l'
    change a.appLE _ _ _ (Standard.image k m l (algebraMap k _ c)) =
      b.appLE _ _ _ (Standard.image k m l (algebraMap k _ c))
    rw [Standard.image_const, appLE_scalar, appLE_scalar, hπ]
  exact ⟨1, MvPolynomial.X l, one_pos, ProjSpace.X_mem_one k m l, (ha l).trans (hb l).symm, hl,
    fun x ↦ RingHom.congr_fun (key _ (ha l) _ _) x⟩

end Ext

section ToProj

variable (R : Ratios X.left (m + 1))

/- The homomorphism from the polynomials in the homogeneous coordinates to the functions on the
`c`th chart that sends the `l`th coordinate to the ratio `R.r c l`. -/
def chartHom (c : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) k →+* Γ((R.U c).toScheme, ⊤) :=
  letI := X.hom.sectionsAlgebra (R.U c)
  (R.U c).topIso.inv.hom.comp (MvPolynomial.aeval (R := k) (R.r c)).toRingHom

private theorem chartHom_X (c l : Fin (m + 1)) :
    chartHom R c (MvPolynomial.X l) = (R.U c).topIso.inv (R.r c l) := by
  simp only [chartHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_X]

/- The image of the irrelevant ideal under `chartHom R c` generates the unit ideal. -/
theorem chartHom_irrelevant (c : Fin (m + 1)) :
    (HomogeneousIdeal.irrelevant ℬ).toIdeal.map (chartHom R c) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : chartHom R c (MvPolynomial.X c) = 1 := by rw [chartHom_X, R.self, map_one]
  rw [← h1]
  refine Ideal.mem_map_of_mem _ ?_
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne ℬ (ProjSpace.X_mem_one k m c) one_ne_zero]

/- The morphism from the `c`th chart to projective space given by the ratios. -/
def chartMor (c : Fin (m + 1)) : (R.U c).toScheme ⟶ Proj ℬ :=
  Proj.fromOfGlobalSections ℬ (chartHom R c) (chartHom_irrelevant R c)

private theorem basicOpen_toScheme {U : X.left.Opens} {W : U.toScheme.Opens}
    (s : Γ(U.toScheme, W)) :
    U.toScheme.basicOpen s = U.ι ⁻¹ᵁ X.left.basicOpen (U := U.ι ''ᵁ W) s :=
  TopologicalSpace.Opens.ext (Set.ext fun _ ↦ Scheme.Opens.mem_basicOpen_toScheme)

private theorem chartMor_preimage (c l : Fin (m + 1)) :
    chartMor R c ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l) = (R.U c).ι ⁻¹ᵁ R.U l := by
  rw [chartMor, Proj.fromOfGlobalSections_preimage_basicOpen ℬ _ _ one_pos
    (ProjSpace.X_mem_one k m l), chartHom_X, basicOpen_toScheme]
  ext x
  change x.1 ∈ X.left.basicOpen (X.left.presheaf.map _ (R.r c l)) ↔ x.1 ∈ R.U l
  rw [Scheme.basicOpen_res, R.domain]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨by simpa using x.2, x.2, h⟩⟩

private theorem topIso_inv_apply (U : X.left.Opens) (a : Γ(X.left, U)) :
    U.topIso.inv a = resR (U := U) (V := U.ι ''ᵁ ⊤) (by simp) a := by
  change X.left.presheaf.map _ a = X.left.presheaf.map _ a
  congr 2

private theorem toScheme_resR {U : X.left.Opens} {W₁ W₂ : U.toScheme.Opens} (h : W₁ ≤ W₂)
    (s : Γ(U.toScheme, W₂)) :
    resR h s = resR (U := U.ι ''ᵁ W₂) (V := U.ι ''ᵁ W₁) (U.ι.image_mono h) s := rfl

private theorem homOfLE_chartMor_preimage {V : X.left.Opens} {c : Fin (m + 1)} (h : V ≤ R.U c)
    (l : Fin (m + 1)) :
    (X.left.homOfLE h ≫ chartMor R c) ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l) = V.ι ⁻¹ᵁ R.U l := by
  rw [Scheme.Hom.comp_preimage, chartMor_preimage, ← Scheme.Hom.comp_preimage,
    Scheme.homOfLE_ι]

private theorem homOfLE_chartMor_appLE {V : X.left.Opens} {c : Fin (m + 1)} (h : V ≤ R.U c)
    (l l' : Fin (m + 1)) :
    (X.left.homOfLE h ≫ chartMor R c).appLE (Proj.basicOpen ℬ (MvPolynomial.X l))
        (V.ι ⁻¹ᵁ R.U l) (homOfLE_chartMor_preimage R h l).ge
        (Standard.image k m l (ProjSpace.ratio k m l l')) =
      V.ι.appLE (R.U l) (V.ι ⁻¹ᵁ R.U l) le_rfl (R.r l l') := by
  let W' : (R.U c).toScheme.Opens := (R.U c).ι ⁻¹ᵁ R.U l
  have hW' : W' ≤ chartMor R c ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X l) :=
    (chartMor_preimage R c l).ge
  have hle : V.ι ⁻¹ᵁ R.U l ≤ X.left.homOfLE h ⁻¹ᵁ W' := by
    rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  have e0 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (X.left.homOfLE h)
    (chartMor R c) (Proj.basicOpen ℬ (MvPolynomial.X l)) W' (V.ι ⁻¹ᵁ R.U l) hW' hle)
    (Standard.image k m l (ProjSpace.ratio k m l l'))
  refine e0.symm.trans ?_
  have hq : (chartMor R c).appLE (Proj.basicOpen ℬ (MvPolynomial.X l)) W' hW'
      (Standard.image k m l (ProjSpace.ratio k m l l')) =
      (R.U c).ι.appLE (R.U l) W' le_rfl (R.r l l') := by
    have h1 := fromOfGlobalSections_appLE_ratio ℬ (chartHom R c)
      (chartHom_irrelevant R c) one_pos (ProjSpace.X_mem_one k m l) (a := MvPolynomial.X l')
      (by simpa using ProjSpace.X_mem_one k m l') hW'
    rw [chartHom_X, chartHom_X] at h1
    let V' : X.left.Opens := (R.U c).ι ''ᵁ W'
    have hVc : V' ≤ R.U c := ((R.U c).ι.image_le_opensRange W').trans (by simp)
    have hVl : V' ≤ R.U l := (R.U c).ι.image_preimage_le _
    have hVb : V' ≤ X.left.basicOpen (R.r c l) := by
      rw [R.domain]; exact le_inf hVc hVl
    have hu : IsUnit (resR hVc (R.r c l)) := by
      have := (X.left.toRingedSpace.isUnit_res_basicOpen (R.r c l)).map
        (X.left.presheaf.map (homOfLE hVb).op).hom
      rw [← resR_resR hVb (X.left.basicOpen_le _)]
      exact this
    have e1 : resR (le_top : W' ≤ ⊤) ((R.U c).topIso.inv (R.r c l)) = resR hVc (R.r c l) := by
      rw [toScheme_resR, topIso_inv_apply, resR_resR]
    have e2 : resR (le_top : W' ≤ ⊤) ((R.U c).topIso.inv (R.r c l')) = resR hVc (R.r c l') := by
      rw [toScheme_resR, topIso_inv_apply, resR_resR]
    have e3 : (R.U c).ι.appLE (R.U l) W' le_rfl (R.r l l') = resR hVl (R.r l l') := by
      rw [Scheme.Opens.ι_appLE]
      rfl
    rw [e1, e2] at h1
    rw [e3]
    apply hu.mul_right_cancel
    let u : Γ((R.U c).toScheme, W') := resR (X := X.left) hVc (R.r c l)
    let v : Γ((R.U c).toScheme, W') := resR (X := X.left) hVc (R.r c l')
    have h1' : (chartMor R c).appLE (Proj.basicOpen ℬ (MvPolynomial.X l)) W' hW'
        (Standard.image k m l (ProjSpace.ratio k m l l')) * u = v := h1
    exact h1'.trans ((R.cocycle c l l' V' hVc hVl).trans (mul_comm _ _))
  rw [ConcreteCategory.comp_apply, hq]
  have e1 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (X.left.homOfLE h)
    (R.U c).ι (R.U l) W' (V.ι ⁻¹ᵁ R.U l) le_rfl hle) (R.r l l')
  refine e1.trans ?_
  exact ConcreteCategory.congr_hom (appLE_congr' (Scheme.homOfLE_ι _ h) _ _ _) (R.r l l')

private theorem chartMor_over (c : Fin (m + 1)) : chartMor R c ≫ π k m = (R.U c).ι ≫ X.hom := by
  apply ext_of_isAffine
  rw [π, ← Category.assoc, chartMor, Proj.fromOfGlobalSections_toSpecZero, Category.assoc,
    ← Spec.map_comp, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k)).inv]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  ext a
  change chartHom R c (MvPolynomial.C a) = (R.U c).ι.appTop (globalScalarMap X.hom a)
  let _ := X.hom.sectionsAlgebra (R.U c)
  have h1 : chartHom R c (MvPolynomial.C a) =
      (R.U c).topIso.inv (algebraMap k Γ(X.left, R.U c) a) := by
    simp only [chartHom, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_C]
  rw [h1, algebraMap_sections, topIso_inv_apply, resR_resR, Scheme.Opens.ι_appTop]
  rfl

/- The charts of `R` cover `X`. -/
theorem iSup_U : ⨆ c, R.U c = ⊤ := top_unique fun x _ ↦ by
  obtain ⟨c, hc⟩ := R.cover x
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, hc⟩

/- The cover of `X` by the charts of `R`. -/
def chartCover : X.left.OpenCover := X.left.openCoverOfIsOpenCover R.U (.mk (iSup_U R))

/- The morphisms `chartMor R x` and `chartMor R y` agree on the fibre product of the two charts. -/
theorem chartMor_compat (x y : Fin (m + 1)) :
    CategoryTheory.Limits.pullback.fst (R.U x).ι (R.U y).ι ≫ chartMor R x =
      CategoryTheory.Limits.pullback.snd (R.U x).ι (R.U y).ι ≫ chartMor R y := by
  have hP := isPullback_opens_inf (R.U x) (R.U y)
  rw [← cancel_epi hP.isoPullback.hom, ← Category.assoc, ← Category.assoc,
    IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
  refine proj_hom_ext _ _ ?_ (fun l ↦ (R.U x ⊓ R.U y).ι ⁻¹ᵁ R.U l)
    (homOfLE_chartMor_preimage R inf_le_left) (homOfLE_chartMor_preimage R inf_le_right)
    (fun l l' ↦ (homOfLE_chartMor_appLE R inf_le_left l l').trans
      (homOfLE_chartMor_appLE R inf_le_right l l').symm)
  rw [Category.assoc, Category.assoc, chartMor_over, chartMor_over, ← Category.assoc,
    ← Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]

/- The morphism to projective space whose coordinate ratios are the ratios of `R`. -/
@[no_expose] def ratiosMap : X.left ⟶ Proj ℬ :=
  (chartCover R).glueMorphisms (chartMor R) fun x y ↦ chartMor_compat R x y

private theorem ι_ratiosMap (c : Fin (m + 1)) : (R.U c).ι ≫ ratiosMap R = chartMor R c :=
  (chartCover R).ι_glueMorphisms _ _ c

private theorem ratiosMap_preimage (c : Fin (m + 1)) :
    ratiosMap R ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X c) = R.U c := by
  ext x
  obtain ⟨d, hd⟩ := R.cover x
  have h := congrArg (fun O : (R.U d).toScheme.Opens ↦ (⟨x, hd⟩ : (R.U d).toScheme) ∈ O)
    ((congrArg (· ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X c)) (ι_ratiosMap R d)).trans
      (chartMor_preimage R d c))
  exact propext_iff.mp h

private theorem ratiosMap_appLE (c d : Fin (m + 1)) :
    (ratiosMap R).appLE (Proj.basicOpen ℬ (MvPolynomial.X c)) (R.U c) (ratiosMap_preimage R c).ge
      (Standard.image k m c (ProjSpace.ratio k m c d)) = R.r c d := by
  have hiso : IsIso ((R.U c).ι.app (R.U c)) := (R.U c).ι.isIso_app _ (by simp)
  have hinj : Function.Injective ((R.U c).ι.appLE (R.U c) ((R.U c).ι ⁻¹ᵁ R.U c) le_rfl) := by
    rw [Scheme.Hom.appLE_eq_app]
    exact (ConcreteCategory.bijective_of_isIso _).1
  apply hinj
  have e1 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (R.U c).ι (ratiosMap R)
    (Proj.basicOpen ℬ (MvPolynomial.X c)) (R.U c) ((R.U c).ι ⁻¹ᵁ R.U c)
    (ratiosMap_preimage R c).ge le_rfl) (Standard.image k m c (ProjSpace.ratio k m c d))
  have e3 : X.left.homOfLE (le_refl (R.U c)) ≫ chartMor R c = (R.U c).ι ≫ ratiosMap R := by
    rw [Scheme.homOfLE_rfl, Category.id_comp, ι_ratiosMap]
  refine e1.trans (Eq.trans ?_ (homOfLE_chartMor_appLE R (le_refl (R.U c)) c d))
  exact ConcreteCategory.congr_hom (appLE_congr' e3.symm _ _ _) _

/- The morphism given by a system of ratios is a morphism over the base field. -/
theorem ratiosMap_over : ratiosMap R ≫ π k m = X.hom := by
  refine Scheme.Cover.hom_ext (chartCover R) _ _ fun (c : Fin (m + 1)) ↦ ?_
  change (R.U c).ι ≫ ratiosMap R ≫ π k m = (R.U c).ι ≫ X.hom
  rw [← Category.assoc, ι_ratiosMap, chartMor_over]

/- When the charts of a system of ratios are affine and every function on them is a polynomial in
the ratios, the morphism given by the ratios is a closed immersion. -/
theorem isClosedImmersion_ratiosMap (haff : ∀ c, IsAffineOpen (R.U c))
    (hgen : ∀ c, letI := X.hom.sectionsAlgebra (R.U c)
      Function.Surjective (MvPolynomial.aeval (R := k) (R.r c))) :
    IsClosedImmersion (ratiosMap R) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun c ↦ Proj.basicOpen ℬ (MvPolynomial.X c))
    (Proj.iSup_basicOpen_eq_top ℬ _ (ProjSpace.irrelevant_le_span_X k m)) fun c ↦ ?_
  have : IsAffine (ratiosMap R ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X c)).toScheme := by
    rw [ratiosMap_preimage]; exact haff c
  have : IsAffine (Proj.basicOpen ℬ (MvPolynomial.X c)).toScheme :=
    Proj.isAffineOpen_basicOpen ℬ _ (ProjSpace.X_mem_one k m c) one_pos
  apply IsClosedImmersion.of_surjective_of_isAffine
  rw [Scheme.Hom.appTop, morphismRestrict_app']
  let f := ratiosMap R
  let U := Proj.basicOpen ℬ (MvPolynomial.X c)
  have hP : f ⁻¹ᵁ U = R.U c := ratiosMap_preimage R c
  have hW : (f ⁻¹ᵁ U).ι ''ᵁ ⊤ = R.U c := by rw [Scheme.Opens.ι_image_top, hP]
  have hU : U.ι ''ᵁ ⊤ = U := Scheme.Opens.ι_image_top U
  let _ := X.hom.sectionsAlgebra (R.U c)
  -- the functions on the chart obtained from degree zero fractions
  let φ : HomogeneousLocalization.Away ℬ (MvPolynomial.X c) →ₐ[k] Γ(X.left, R.U c) :=
    { (Proj.awayToSection ℬ (MvPolynomial.X c) ≫
        f.appLE U (R.U c) (ratiosMap_preimage R c).ge).hom with
      commutes' := fun a ↦ by
        change f.appLE U (R.U c) _ (Standard.image k m c (algebraMap k _ a)) = _
        rw [Standard.image_const, appLE_scalar, ratiosMap_over, algebraMap_sections] }
  have hφ (d : Fin (m + 1)) : φ (ProjSpace.ratio k m c d) = R.r c d := ratiosMap_appLE R c d
  intro t
  have hle : R.U c ≤ (f ⁻¹ᵁ U).ι ''ᵁ ⊤ := hW.ge
  obtain ⟨F, hF⟩ := hgen c (resR hle t)
  have hle' : U.ι ''ᵁ ⊤ ≤ U := hU.le
  refine ⟨resR (X := Proj ℬ) hle'
    (Standard.image k m c (MvPolynomial.aeval (ProjSpace.ratio k m c) F)), ?_⟩
  have hinj : Function.Injective (resR (X := X.left) hle) := by
    intro a b hab
    have := congrArg (resR (X := X.left) hW.le) hab
    rwa [resR_resR, resR_resR, resR_refl, resR_refl] at this
  apply hinj
  rw [← hF]
  have hz : MvPolynomial.aeval (R.r c) F = φ (MvPolynomial.aeval (ProjSpace.ratio k m c) F) := by
    rw [MvPolynomial.comp_aeval_apply _ φ F,
      show (fun i ↦ φ (ProjSpace.ratio k m c i)) = R.r c from funext fun d ↦ hφ d]
  rw [hz]
  have key : (Proj ℬ).presheaf.map (homOfLE hle').op ≫
      f.appLE (U.ι ''ᵁ ⊤) ((f ⁻¹ᵁ U).ι ''ᵁ ⊤) (image_morphismRestrict_preimage f U ⊤).le ≫
        X.left.presheaf.map (homOfLE hle).op = f.appLE U (R.U c) (ratiosMap_preimage R c).ge := by
    rw [← Category.assoc]
    erw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom key _

private theorem aeval_ratio_eq (c : Fin (m + 1)) {e : MvPolynomial (Fin (m + 1)) k} {w : ℕ}
    (he : e.IsHomogeneous w) (he' : e ∈ ℬ w) :
    MvPolynomial.aeval (ProjSpace.ratio k m c) e =
      HomogeneousLocalization.Away.isLocalizationElem (ProjSpace.X_mem_one k m c) he' := by
  let L := Localization.Away (MvPolynomial.X c : MvPolynomial (Fin (m + 1)) k)
  let ι : HomogeneousLocalization.Away ℬ (MvPolynomial.X c) →ₐ[k] L :=
    { algebraMap (HomogeneousLocalization.Away ℬ (MvPolynomial.X c)) L with
      commutes' := fun a ↦ by
        change (algebraMap k (HomogeneousLocalization.Away ℬ (MvPolynomial.X c)) a).val = _
        rw [ProjSpace.val_algebraMap]
        rfl }
  apply HomogeneousLocalization.val_injective
  change ι (MvPolynomial.aeval (ProjSpace.ratio k m c) e) = _
  let u : L := Localization.mk 1 ⟨MvPolynomial.X c, 1, pow_one _⟩
  have hr (d : Fin (m + 1)) : ι (ProjSpace.ratio k m c d) =
      u * algebraMap (MvPolynomial (Fin (m + 1)) k) L (MvPolynomial.X d) := by
    change (ProjSpace.ratio k m c d).val = _
    rw [ProjSpace.ratio, HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, one_mul, mul_one]
    congr 1
    exact Subtype.ext (pow_one _)
  have h1 : MvPolynomial.aeval (fun d ↦ algebraMap (MvPolynomial (Fin (m + 1)) k) L
      (MvPolynomial.X d)) e = algebraMap (MvPolynomial (Fin (m + 1)) k) L e := by
    have h := MvPolynomial.aeval_algebraMap_apply (R := k) L
      (MvPolynomial.X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k) e
    rw [MvPolynomial.aeval_X_left_apply] at h
    exact h
  rw [MvPolynomial.comp_aeval_apply _ ι e, funext hr, MvPolynomial.aeval_def,
    eval₂_const_mul_of_isHomogeneous he, ← MvPolynomial.aeval_def, h1,
    HomogeneousLocalization.Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul, one_pow,
    one_mul, mul_one, pow_one]
  congr 1

/- Let the charts of a system of ratios be affine, with every function a polynomial in the ratios,
and let `E` be homogeneous polynomials of positive degrees which generate, together with `X c - 1`,
an ideal containing the relations between the ratios on the `c`th chart, for every `c`. Every point
of projective space at which all polynomials of `E` vanish is in the image of the morphism given by
the ratios. -/
theorem range_ratiosMap (haff : ∀ c, IsAffineOpen (R.U c))
    (hgen : ∀ c, letI := X.hom.sectionsAlgebra (R.U c)
      Function.Surjective (MvPolynomial.aeval (R := k) (R.r c)))
    {E : Set (MvPolynomial (Fin (m + 1)) k)} (hE : ∀ e ∈ E, ∃ w, 0 < w ∧ e.IsHomogeneous w)
    (hker : ∀ c f, (letI := X.hom.sectionsAlgebra (R.U c)
      MvPolynomial.aeval (R.r c) f = 0) →
        f ∈ Ideal.span E ⊔ Ideal.span {MvPolynomial.X c - 1})
    (z : Proj ℬ) (hz : ∀ e ∈ E, z ∉ Proj.basicOpen ℬ e) : z ∈ Set.range (ratiosMap R) := by
  have := isClosedImmersion_ratiosMap R haff hgen
  let f := ratiosMap R
  obtain ⟨c, hc⟩ := Standard.cover k m z
  let U : (Proj ℬ).affineOpens := ⟨Proj.basicOpen ℬ (MvPolynomial.X c),
    Proj.isAffineOpen_basicOpen ℬ _ (ProjSpace.X_mem_one k m c) one_pos⟩
  have hrange : Set.range f = (f.ker.support : Set (Proj ℬ)) := by
    rw [Scheme.Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq]
  rw [hrange, SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hc,
    Scheme.mem_zeroLocus_iff]
  intro g hg
  rw [Scheme.Hom.ker_apply] at hg
  let _ := X.hom.sectionsAlgebra (R.U c)
  let φ : HomogeneousLocalization.Away ℬ (MvPolynomial.X c) →ₐ[k] Γ(X.left, R.U c) :=
    { (Proj.awayToSection ℬ (MvPolynomial.X c) ≫
        f.appLE (Proj.basicOpen ℬ (MvPolynomial.X c)) (R.U c) (ratiosMap_preimage R c).ge).hom with
      commutes' := fun a ↦ by
        change f.appLE _ (R.U c) _ (Standard.image k m c (algebraMap k _ a)) = _
        rw [Standard.image_const, appLE_scalar, ratiosMap_over, algebraMap_sections] }
  have hφ (d : Fin (m + 1)) : φ (ProjSpace.ratio k m c d) = R.r c d := ratiosMap_appLE R c d
  obtain ⟨y, rfl⟩ : ∃ y, Proj.awayToSection ℬ (MvPolynomial.X c) y = g :=
    (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway ℬ _ (ProjSpace.X_mem_one k m c) one_pos).hom).2 g
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := k) (ProjSpace.ratio k m c)) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval,
      ProjSpace.adjoin_range_ratio]
  obtain ⟨F, rfl⟩ := hsurj y
  have h0 : MvPolynomial.aeval (R.r c) F = 0 := by
    have e1 : φ (MvPolynomial.aeval (ProjSpace.ratio k m c) F) = MvPolynomial.aeval (R.r c) F := by
      rw [MvPolynomial.comp_aeval_apply _ φ F,
        show (fun i ↦ φ (ProjSpace.ratio k m c i)) = R.r c from funext fun d ↦ hφ d]
    rw [← e1]
    change f.appLE (Proj.basicOpen ℬ (MvPolynomial.X c)) (R.U c) _
      (Proj.awayToSection ℬ (MvPolynomial.X c) (MvPolynomial.aeval (ProjSpace.ratio k m c) F)) = 0
    rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, RingHom.mem_ker.mp hg, map_zero]
  have hF := hker c F h0
  let ι := Proj.awayι ℬ (MvPolynomial.X c) (ProjSpace.X_mem_one k m c) one_pos
  obtain ⟨p, rfl⟩ : z ∈ Set.range ι := by
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
    exact hc
  have hE' : ∀ e ∈ E, MvPolynomial.aeval (ProjSpace.ratio k m c) e ∈ p.asIdeal := by
    intro e he
    obtain ⟨w, hw, he'⟩ := hE e he
    have he'' : e ∈ ℬ w := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr he'
    have h1 : p ∉ ι ⁻¹ᵁ Proj.basicOpen ℬ e := hz e he
    rw [Proj.awayι_preimage_basicOpen ℬ (ProjSpace.X_mem_one k m c) one_pos he'' hw] at h1
    rw [aeval_ratio_eq c he' he'']
    exact not_not.mp h1
  have hy : MvPolynomial.aeval (ProjSpace.ratio k m c) F ∈ p.asIdeal := by
    have hle : Ideal.span E ⊔ Ideal.span {MvPolynomial.X c - 1} ≤
        p.asIdeal.comap (MvPolynomial.aeval (R := k) (ProjSpace.ratio k m c)).toRingHom := by
      refine sup_le (Ideal.span_le.mpr fun e he ↦ hE' e he) (Ideal.span_le.mpr ?_)
      rintro _ rfl
      change MvPolynomial.aeval (ProjSpace.ratio k m c) (MvPolynomial.X c - 1) ∈ p.asIdeal
      rw [map_sub, MvPolynomial.aeval_X, map_one, ProjSpace.ratio_self, sub_self]
      exact p.asIdeal.zero_mem
    exact hle hF
  intro hmem
  have h' : ⊤ ≤ ι ⁻¹ᵁ Proj.basicOpen ℬ (MvPolynomial.X c) := by
    rw [← Proj.opensRange_awayι ℬ _ (ProjSpace.X_mem_one k m c) one_pos,
      Scheme.Hom.preimage_opensRange]
  have h2 := Scheme.basicOpen_appLE ι ⊤ (Proj.basicOpen ℬ (MvPolynomial.X c)) h'
    (Proj.awayToSection ℬ (MvPolynomial.X c) (MvPolynomial.aeval (ProjSpace.ratio k m c) F))
  rw [show ι.appLE (Proj.basicOpen ℬ (MvPolynomial.X c)) ⊤ h'
      (Proj.awayToSection ℬ (MvPolynomial.X c) (MvPolynomial.aeval (ProjSpace.ratio k m c) F)) =
      (Scheme.ΓSpecIso _).inv (MvPolynomial.aeval (ProjSpace.ratio k m c) F) from
    ConcreteCategory.congr_hom
      (awayι_appLE ℬ (ProjSpace.X_mem_one k m c) one_pos h') _,
    basicOpen_eq_of_affine, top_inf_eq] at h2
  have h3 : p ∈ PrimeSpectrum.basicOpen (MvPolynomial.aeval (ProjSpace.ratio k m c) F) :=
    (SetLike.ext_iff.mp h2 p).mpr hmem
  exact h3 hy

end ToProj

/- Reindexing a primitive tuple of polynomials gives a primitive tuple of the same degree. -/
theorem primitive_comp {a b d : ℕ} {u : Fin a → Polynomial k} (hu : Primitive u d)
    (e : Fin a ≃ Fin b) : Primitive (u ∘ e.symm) d := by
  obtain ⟨w, hw⟩ := hu.unit
  obtain ⟨i, hi, hid⟩ := hu.top
  refine ⟨⟨w ∘ e.symm, ?_⟩, fun j ↦ hu.bound _, ⟨e i, by simpa using hi, by simpa using hid⟩⟩
  rw [← hw]
  exact Equiv.sum_comp e.symm (fun i ↦ w i * u i)

/-- Let the sections of two systems be frames, with the same ratios, on common open sets that
contain all points where the respective section of the first system is not zero. Then the projective
coordinates of a point in the first system are also its coordinates in the second one. -/
private theorem evaluates_of_frames {A B : LineBundle X.left} {S : System (X := X) A}
    {T : System (X := X) B} (e : Fin S.size ≃ Fin T.size) (U : Fin S.size → X.left.Opens)
    (hS : ∀ c, IsFrameOn (resM (le_top : U c ≤ ⊤) (S.s c)) (U c))
    (hT : ∀ c, IsFrameOn (resM (le_top : U c ≤ ⊤) (T.s (e c))) (U c))
    (a : ∀ c, Fin S.size → Γ(X.left, U c))
    (hSa : ∀ c d, resM (le_top : U c ≤ ⊤) (S.s d) = a c d • resM (le_top : U c ≤ ⊤) (S.s c))
    (hTa : ∀ c d, resM (le_top : U c ≤ ⊤) (T.s (e d)) =
      a c d • resM (le_top : U c ≤ ⊤) (T.s (e c)))
    (hmem : ∀ c x, x ∉ zeroSet (S.s c) → x ∈ U c) (x : X.left) (v : Fin S.size → k)
    (hv : Evaluates S x v) : Evaluates T x (v ∘ e.symm) := by
  obtain ⟨c, hc, hvc⟩ := hv.1
  have hx := hmem c x hc
  have hval (l : Fin S.size) := hv.ratio (hS c) hx l (hSa c l)
  refine ⟨⟨e c, (not_mem_zeroSet_iff _ x).mpr ⟨U c, hx, hT c⟩, by simpa using hvc⟩, fun i j ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  have h : resM (le_top : U c ≤ ⊤) (globalScalarMap X.hom (v i) • T.s (e j) -
      globalScalarMap X.hom (v j) • T.s (e i)) =
      (resR le_top (globalScalarMap X.hom (v i)) * a c j -
        resR le_top (globalScalarMap X.hom (v j)) * a c i) •
        resM (le_top : U c ≤ ⊤) (T.s (e c)) := by
    rw [show resM (le_top : U c ≤ ⊤) (globalScalarMap X.hom (v i) • T.s (e j) -
      globalScalarMap X.hom (v j) • T.s (e i)) =
      resM le_top (globalScalarMap X.hom (v i) • T.s (e j)) -
        resM le_top (globalScalarMap X.hom (v j) • T.s (e i)) from map_sub _ _ _,
      resM_smul, resM_smul, hTa c j, hTa c i, smul_smul, smul_smul, sub_smul]
  by_contra hn
  have h1 := (frame_iff (hT c) h x hx).mp hn
  rw [← X.left.evaluation_ne_zero_iff_mem_basicOpen x hx] at h1
  apply h1
  rw [map_sub, map_mul, map_mul, eval_res, eval_res]
  change scalarAt X x (v i) * _ - scalarAt X x (v j) * _ = 0
  have hc0 : scalarAt X x (v c) ≠ 0 := (map_ne_zero_iff _ (scalarAt X x).injective).mpr hvc
  apply mul_left_cancel₀ hc0
  calc scalarAt X x (v c) * (scalarAt X x (v i) * (X.left.evaluation (U c) x hx).hom (a c j) -
        scalarAt X x (v j) * (X.left.evaluation (U c) x hx).hom (a c i))
      = scalarAt X x (v i) * (scalarAt X x (v c) * (X.left.evaluation (U c) x hx).hom (a c j)) -
        scalarAt X x (v j) * (scalarAt X x (v c) * (X.left.evaluation (U c) x hx).hom (a c i)) := by
        ring
    _ = 0 := by rw [hval i, hval j, mul_comm, sub_self]
    _ = _ := (mul_zero _).symm

namespace EmbeddingCharts

variable {A : LineBundle X.left} {S : System (X := X) A} (hS : EmbeddingCharts S)

/- The ratios of the sections of a system with embedding charts, reindexed along `e`. -/
def ratios (e : Fin S.size ≃ Fin (m + 1)) : Ratios X.left (m + 1) where
  U c := chart (S.s (e.symm c))
  cover x := by
    obtain ⟨i, hi⟩ := S.free x
    exact ⟨e i, by rw [e.symm_apply_apply]; exact mem_chart_iff.mpr hi⟩
  r c d := hS.ρ (e.symm c) (e.symm d)
  self c := hS.ρ_self _
  domain c d := hS.basicOpen_ρ _ _
  cocycle c d l V hc hd := (hS.ρ_mul hc hd _).symm

/- Let a system with embedding charts have `m + 1` sections. A tuple gives the projective
coordinates of a point in this system exactly when, reindexed by `Fin (m + 1)`, it gives them in the
system of the coordinate sections pulled back along the morphism given by the ratios. -/
theorem evaluates_iff (hm : S.size = m + 1) (x : X.left) (v : Fin S.size → k) :
    Evaluates S x v ↔
      Evaluates ((Standard.ratios k m).pull (ratiosMap (hS.ratios (finCongr hm)))).system x
        (v ∘ (finCongr hm).symm) := by
  let e := finCongr hm
  let R := hS.ratios e
  let P := (Standard.ratios k m).pull (ratiosMap R)
  have hPU (c : Fin (m + 1)) : P.U c = R.U c := ratiosMap_preimage R c
  have hcoef (c d : Fin (m + 1)) : resM (le_top : R.U c ≤ ⊤) (P.coordSection d) =
      R.r c d • resM (le_top : R.U c ≤ ⊤) (P.coordSection c) := by
    have h := congrArg (resM (hPU c).ge) (P.coordSection_eq_smul c d)
    rw [resM_smul, resM_resM, resM_resM] at h
    rw [h]
    congr 1
    exact ratiosMap_appLE R c d
  have hPframe (c : Fin (m + 1)) :
      IsFrameOn (resM (le_top : R.U c ≤ ⊤) (P.coordSection c)) (R.U c) := by
    have h := (P.isFrameOn_coordSection c).map (homOfLE (hPU c).ge)
    have h2 : IsFrameOn (resM (le_top : R.U c ≤ ⊤) (P.coordSection c)) (P.U c) := by
      convert h using 1
      exact (resM_resM _ _ _).symm
    exact h2.mono (hPU c).ge
  constructor
  · refine evaluates_of_frames (T := P.system) e (fun c ↦ chart (S.s c)) (fun c ↦ isFrameOn_chart _)
      (fun c ↦ ?_) (fun c d ↦ hS.ρ c d) hS.ratio (fun c d ↦ ?_) (fun _ _ ↦ mem_chart_iff.mpr) x v
    · exact hPframe (e c)
    · exact hcoef (e c) (e d)
  · intro hv
    have h := evaluates_of_frames (S := P.system) (T := S) e.symm (fun c ↦ R.U c) hPframe
      (fun c ↦ isFrameOn_chart _) (fun c d ↦ R.r c d) hcoef (fun c d ↦ hS.ratio _ _)
      (fun (c : Fin (m + 1)) x hx ↦ by
        rw [← hPU c]
        exact (P.coord_domain c x).mpr hx) x (v ∘ e.symm) hv
    exact h

end EmbeddingCharts

private theorem evaluates_cross {A : LineBundle X.left} {S : System (X := X) A} {x : X.left}
    {v v' : Fin S.size → k} (hv : Evaluates S x v) (hv' : Evaluates S x v') (i j : Fin S.size) :
    v i * v' j = v j * v' i := by
  obtain ⟨d, hd, -⟩ := hv.1
  obtain ⟨U, hx, hU⟩ := (not_mem_zeroSet_iff _ x).mp hd
  choose a ha using fun l ↦ exists_coeff hU (resM le_top (S.s l))
  have h1 (l : Fin S.size) := hv.ratio hU hx l (ha l)
  have h2 (l : Fin S.size) := hv'.ratio hU hx l (ha l)
  apply (scalarAt X x).injective
  rw [map_mul, map_mul, ← h1 i, ← h2 j, ← h1 j, ← h2 i]
  ring

private theorem primitive_degree_eq [Infinite k] {n a b : ℕ} {u u' : Fin n → Polynomial k}
    (hu : Primitive u a) (hu' : Primitive u' b)
    (h : ∀ t i j, (u i).eval t * (u' j).eval t = (u j).eval t * (u' i).eval t) : a = b := by
  have key : ∀ {a b : ℕ} {u u' : Fin n → Polynomial k}, Primitive u a → Primitive u' b →
      (∀ t i j, (u i).eval t * (u' j).eval t = (u j).eval t * (u' i).eval t) → ¬ b < a := by
    intro a b u u' hu hu' h hlt
    have hv : ∀ i, u' i ∈ Polynomial.degreeLT k a := fun i ↦ Polynomial.mem_degreeLT.mpr
      ((Polynomial.degree_le_natDegree).trans_lt (by
        exact_mod_cast (hu'.bound i).trans_lt hlt))
    have h0 := hu.minimal (fun i ↦ ⟨u' i, hv i⟩) fun i j t ↦ h t i j
    obtain ⟨i, hi, -⟩ := hu'.top
    exact hi (congrArg Subtype.val (congrFun h0 i))
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd hab (key hu' hu fun t i j ↦ by linear_combination (h t j i))
  · rfl
  · exact absurd hab (key hu hu' h)

/- Over an algebraically closed field, two line bundles with basepoint-free systems giving every
point the same projective coordinates, up to a reindexing `e` of the sections, have the same degree
along every curve of genus zero. -/
theorem curveDegrees_eq_of_evaluates [IsAlgClosed k] {A A' : LineBundle X.left}
    {S : System (X := X) A} {S' : System (X := X) A'} (e : Fin S.size ≃ Fin S'.size)
    (h : ∀ x v, Evaluates S x v ↔ Evaluates S' x (v ∘ e.symm)) (C : Curve X)
    (hC : genus C.source.hom = 0) : curveDegrees C A = curveDegrees C A' := by
  obtain ⟨q, hq⟩ := rational_coordinates C hC
  obtain ⟨a, u, ha, hu, hev⟩ := hq A S
  obtain ⟨b, u', hb, hu', hev'⟩ := hq A' S'
  rw [ha, hb]
  congr 1
  refine primitive_degree_eq hu (primitive_comp hu' e.symm) fun t i j ↦ ?_
  have h1 : Evaluates S (C.map.left (q t)) (fun l ↦ (u' (e l)).eval t) :=
    (h _ _).mpr (by convert hev' t using 2; simp)
  exact evaluates_cross (hev t) h1 i j

end

/-! ### Embedding charts of a tensor product -/

section

open CategoryTheory.MonoidalCategory

section Local

variable {Y : Scheme.{u}}

/-- A tensor product of sections of line bundles vanishes exactly where one of them vanishes. -/
private theorem notMem_zeroSet_tensor {L M : Y.Modules} (hL : IsLineBundle L) (hM : IsLineBundle M)
    (s : Γ(L, ⊤)) (t : Γ(M, ⊤)) (x : Y) :
    x ∉ zeroSet (tensorSections s t) ↔ x ∉ zeroSet s ∧ x ∉ zeroSet t := by
  obtain ⟨U, hxU, e, he⟩ := TestSection.exists_frame hL x
  obtain ⟨V, hxV, e', he'⟩ := TestSection.exists_frame hM x
  have hx : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  have h₁ : IsFrameOn (resM (inf_le_left : U ⊓ V ≤ U) e) (U ⊓ V) :=
    (he.mono inf_le_left).map (homOfLE inf_le_left)
  have h₂ : IsFrameOn (resM (inf_le_right : U ⊓ V ≤ V) e') (U ⊓ V) :=
    (he'.mono inf_le_right).map (homOfLE inf_le_right)
  obtain ⟨a, ha⟩ := exists_coeff h₁ (resM le_top s)
  obtain ⟨b, hb⟩ := exists_coeff h₂ (resM le_top t)
  have h : resM (le_top : U ⊓ V ≤ ⊤) (tensorSections s t) =
      (a * b) • tensorSections (resM inf_le_left e) (resM inf_le_right e') := by
    have h₃ : resM (le_top : U ⊓ V ≤ ⊤) (tensorSections s t) =
        tensorSections (resM le_top s) (resM le_top t) := map_homOfLE_tensorSections _ s t
    rw [h₃, ha, hb, tensorSections_smul_left, tensorSections_smul_right, smul_smul]
  rw [frame_iff (h₁.tensorSections h₂) h x hx, frame_iff h₁ ha x hx, frame_iff h₂ hb x hx,
    Scheme.basicOpen_mul]
  rfl

private theorem exists_pow_mul_eq {V : Y.Opens} (hV : IsAffineOpen V) (f a b : Γ(Y, V))
    (h : resR (Y.basicOpen_le f) a = resR (Y.basicOpen_le f) b) :
    ∃ n : ℕ, f ^ n * a = f ^ n * b := by
  have := hV.isLocalization_basicOpen f
  exact IsLocalization.Away.exists_of_eq (S := Γ(Y, Y.basicOpen f)) f h

variable {G : Y.Modules} {U W : Y.Opens} (hU : IsAffineOpen U) (hWU : W ≤ U) {m : ℕ}
  {t : Fin m → Γ(G, ⊤)} {j : Fin m} (hW : ∀ x, x ∈ W ↔ x ∈ U ∧ x ∉ zeroSet (t j))

/-- The functions on `U` on whose nonvanishing locus the module `G` has a frame. -/
private def trivializing (G : Y.Modules) (U : Y.Opens) : Set Γ(Y, U) :=
  {h | ∃ e : Γ(G, Y.basicOpen h), IsFrameOn e (Y.basicOpen h)}

include hU in
private theorem span_trivializing (hG : IsLineBundle G) : Ideal.span (trivializing G U) = ⊤ := by
  rw [← hU.self_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨V, hxV, e, he⟩ := TestSection.exists_frame hG x
  obtain ⟨h, hV, hxh⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨h, resM hV e, (he.mono hV).map (homOfLE hV)⟩, hxh⟩

include hU hWU hW in
/-- The open subset of an affine open subset where a section of a line bundle does not vanish is
affine. -/
private theorem isAffineOpen_nonvanishing (hG : IsLineBundle G) : IsAffineOpen W := by
  let r : Γ(Y, U) →+* Γ(Y, W) := (Y.presheaf.map (homOfLE hWU).op).hom
  refine isAffineOpen_of_isAffineOpen_basicOpen W (r '' trivializing G U) ?_ ?_
  · rw [← Ideal.map_span, span_trivializing hU hG, Ideal.map_top]
  · rintro _ ⟨h, ⟨e, he⟩, rfl⟩
    obtain ⟨β, hβ⟩ := exists_coeff he (resM le_top (t j))
    have h1 : Y.basicOpen (r h) = Y.basicOpen β := by
      have h2 : Y.basicOpen (r h) = W ⊓ Y.basicOpen h := Y.basicOpen_res h (homOfLE hWU).op
      ext x
      rw [h2]
      constructor
      · rintro ⟨hxW, hxh⟩
        exact (frame_iff he hβ x hxh).mp ((hW x).mp hxW).2
      · intro hx
        have hxh := Y.basicOpen_le β hx
        exact ⟨(hW x).mpr ⟨Y.basicOpen_le h hxh, (frame_iff he hβ x hxh).mpr hx⟩, hxh⟩
    rw [h1]
    exact (hU.basicOpen h).basicOpen β

include hU hW in
/-- On an affine open subset `U` let the sections `t` of a line bundle have no common zeros. On the
locus where `t j` does not vanish, every function is a polynomial in the ratios of the sections to
`t j` with coefficients in the functions on `U`. -/
private theorem adjoin_ratios_eq_top (hG : IsLineBundle G) (ht : ∀ x ∈ U, ∃ l, x ∉ zeroSet (t l))
    {τ : Fin m → Γ(Y, W)}
    (hτ : ∀ l, resM (le_top : W ≤ ⊤) (t l) = τ l • resM (le_top : W ≤ ⊤) (t j)) :
    letI : Algebra Γ(Y, U) Γ(Y, W) := (Y.presheaf.map (homOfLE hWU).op).hom.toAlgebra
    Algebra.adjoin Γ(Y, U) (Set.range τ) = ⊤ := by
  let : Algebra Γ(Y, U) Γ(Y, W) := (Y.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have halg (a : Γ(Y, U)) : algebraMap Γ(Y, U) Γ(Y, W) a = resR hWU a := rfl
  let S := Algebra.adjoin Γ(Y, U) (Set.range τ)
  have hWa := isAffineOpen_nonvanishing hU hWU hW hG
  refine eq_top_iff.mpr fun b _ ↦ ?_
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (Subalgebra.toSubmodule S) _
    (span_trivializing hU hG) b ?_
  rintro ⟨h, e, he⟩
  -- coordinates of the sections in the frame `e`
  choose β hβ using fun l ↦ exists_coeff he (resM (le_top : Y.basicOpen h ≤ ⊤) (t l))
  have hVU := Y.basicOpen_le h
  have hDV := Y.basicOpen_le (β j)
  have hDW : Y.basicOpen (β j) ≤ W := fun x hx ↦
    (hW x).mpr ⟨hVU (hDV hx), (frame_iff he (hβ j) x (hDV hx)).mpr hx⟩
  have hβτ (l) : resR hDV (β l) = resR hDW (τ l) * resR hDV (β j) := by
    apply smul_frame_injective he hDV
    have h1 (l) : resM (le_top : Y.basicOpen (β j) ≤ ⊤) (t l) = resR hDV (β l) • resM hDV e := by
      have := congrArg (resM hDV) (hβ l)
      rwa [resM_resM, resM_smul] at this
    have h2 := congrArg (resM hDW) (hτ l)
    rw [resM_resM, resM_smul, resM_resM] at h2
    rw [← h1, h2, h1 j, smul_smul]
  have hone : (1 : Γ(Y, Y.basicOpen h)) ∈ Ideal.span (Set.range β) := by
    rw [(hU.basicOpen h).self_le_iSup_basicOpen_iff.mp fun x hx ↦ ?_]
    · trivial
    · obtain ⟨l, hl⟩ := ht x (hVU hx)
      exact TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨β l, l, rfl⟩, (frame_iff he (hβ l) x hx).mp hl⟩
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hone
  let r₁ : Γ(Y, Y.basicOpen h) →+* Γ(Y, Y.basicOpen (β j)) :=
    (Y.presheaf.map (homOfLE hDV).op).hom
  let r₂ : Γ(Y, W) →+* Γ(Y, Y.basicOpen (β j)) := (Y.presheaf.map (homOfLE hDW).op).hom
  let w := ∑ l, r₁ (c l) * r₂ (τ l)
  have hw : w * r₁ (β j) = 1 := by
    rw [← map_one r₁, ← hc, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, show r₁ (β l) = r₂ (τ l) * r₁ (β j) from hβτ l, mul_assoc]
  -- functions that extend to elements of `S` up to a power of `h`
  let P : Subsemiring Γ(Y, Y.basicOpen (β j)) :=
    { carrier := {y | ∃ n : ℕ, ∃ s ∈ S, r₂ s = r₂ (resR hWU h) ^ n * y}
      mul_mem' := by
        rintro y y' ⟨n, s, hs, h1⟩ ⟨n', s', hs', h2⟩
        exact ⟨n + n', s * s', S.mul_mem hs hs', by rw [map_mul, h1, h2]; ring⟩
      one_mem' := ⟨0, 1, S.one_mem, by simp⟩
      add_mem' := by
        rintro y y' ⟨n, s, hs, h1⟩ ⟨n', s', hs', h2⟩
        refine ⟨n + n', resR hWU h ^ n' * s + resR hWU h ^ n * s',
          S.add_mem (S.mul_mem (S.pow_mem (S.algebraMap_mem h) _) hs)
            (S.mul_mem (S.pow_mem (S.algebraMap_mem h) _) hs'), ?_⟩
        rw [map_add, map_mul, map_mul, map_pow, map_pow, h1, h2]
        ring
      zero_mem' := ⟨0, 0, S.zero_mem, by simp⟩ }
  have hP₁ (v : Γ(Y, Y.basicOpen h)) : r₁ v ∈ P := by
    obtain ⟨n, a, ha⟩ := exists_eq_pow_mul_of_isAffineOpen _ U hU h v
    refine ⟨n, resR hWU a, S.algebraMap_mem a, ?_⟩
    have h1 : r₁ (resR hVU a) = r₁ (resR hVU h ^ n * v) := congrArg r₁ ha
    rw [map_mul, map_pow] at h1
    have h2 (a : Γ(Y, U)) : r₂ (resR hWU a) = r₁ (resR hVU a) :=
      (resR_resR hDW hWU a).trans (resR_resR hDV hVU a).symm
    rw [h2, h2, h1]
  have hP₂ (l) : r₂ (τ l) ∈ P :=
    ⟨0, τ l, Algebra.subset_adjoin ⟨l, rfl⟩, by rw [pow_zero, one_mul]⟩
  have hPw : w ∈ P := P.sum_mem fun l _ ↦ P.mul_mem (hP₁ _) (hP₂ l)
  obtain ⟨n, v, hv⟩ :=
    exists_eq_pow_mul_of_isAffineOpen _ _ (hU.basicOpen h) (β j) (r₂ b)
  have hb : r₂ b = w ^ n * r₁ v := by
    have h1 : r₁ v = r₁ (β j) ^ n * r₂ b := hv
    rw [h1, ← mul_assoc, ← mul_pow, hw, one_pow, one_mul]
  obtain ⟨n', s, hs, h3⟩ : r₂ b ∈ P := hb ▸ P.mul_mem (P.pow_mem hPw n) (hP₁ v)
  -- the nonvanishing locus of `h` in `W`
  have hE : Y.basicOpen (resR hWU h) = W ⊓ Y.basicOpen h := Y.basicOpen_res h (homOfLE hWU).op
  have hED : Y.basicOpen (resR hWU h) ≤ Y.basicOpen (β j) := fun x hx ↦ by
    rw [hE] at hx
    exact (frame_iff he (hβ j) x hx.2).mp ((hW x).mp hx.1).2
  obtain ⟨n'', h4⟩ := exists_pow_mul_eq hWa (resR hWU h) s (resR hWU h ^ n' * b) (by
    have h5 : r₂ s = r₂ (resR hWU h ^ n' * b) := by rw [h3, map_mul, map_pow]
    have h6 := congrArg (resR hED) h5
    exact (resR_resR hED hDW s).symm.trans (h6.trans (resR_resR hED hDW _)))
  refine ⟨n'' + n', ?_⟩
  have h7 : h ^ (n'' + n') • b = resR hWU h ^ n'' * s := by
    rw [h4, ← mul_assoc, ← pow_add, Algebra.smul_def, map_pow, halg]
  rw [h7]
  exact S.mul_mem (S.pow_mem (S.algebraMap_mem h) _) hs

end Local

section Tensor

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

section System

variable {a : ℕ} (f : X.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) k))
  {G : LineBundle X.left} (T : System (X := X) G)

/-- The products of the coordinates with the sections of a second system. -/
private def tensorSection (c : Fin (a + 1) × Fin T.size) :
    Γ((tensorLine ((Standard.ratios k a).pull f).line G).val, ⊤) :=
  (moduleTensorIso _ _).inv.app ⊤
    (tensorSections (((Standard.ratios k a).pull f).coordSection c.1) (T.s c.2))

private theorem notMem_zeroSet_tensorSection (c : Fin (a + 1) × Fin T.size) (x : X.left) :
    x ∉ zeroSet (tensorSection f T c) ↔
      x ∈ ((Standard.ratios k a).pull f).U c.1 ∧ x ∉ zeroSet (T.s c.2) := by
  let A := (Standard.ratios k a).pull f
  let φ := moduleTensorIso A.line.val G.val
  let s : Γ(A.line.val ⊗ G.val, ⊤) := tensorSections (A.coordSection c.1) (T.s c.2)
  have hline := (tensorLine A.line G).2
  have h1 : zeroSet s ⊆ zeroSet (φ.inv.app ⊤ s) :=
    zeroSet_subset_zeroSet_app (A.line.2.tensor G.2) φ.inv s
  have h2 : zeroSet (φ.inv.app ⊤ s) ⊆ zeroSet (φ.hom.app ⊤ (φ.inv.app ⊤ s)) :=
    zeroSet_subset_zeroSet_app hline φ.hom _
  have h3 : φ.hom.app ⊤ (φ.inv.app ⊤ s) = s := congrArg (fun κ ↦ Hom.app κ ⊤ s) φ.inv_hom_id
  rw [h3] at h2
  have h4 : zeroSet (tensorSection f T c) = zeroSet s := le_antisymm h2 h1
  rw [h4]
  exact (notMem_zeroSet_tensor A.line.2 G.2 _ _ x).trans
    (and_congr_left' (A.coord_domain c.1 x).symm)

/-- The products of the coordinates of a projective embedding with the sections of a
basepoint-free system of a second line bundle, as a system of the tensor product. -/
private def tensorSystem : System (X := X) (tensorLine ((Standard.ratios k a).pull f).line G) where
  size := (a + 1) * T.size
  s c := tensorSection f T (finProdFinEquiv.symm c)
  free x := by
    obtain ⟨i, hi⟩ := ((Standard.ratios k a).pull f).cover x
    obtain ⟨j, hj⟩ := T.free x
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact (notMem_zeroSet_tensorSection f T (i, j) x).mpr ⟨hi, hj⟩

end System

/- For a closed immersion of `X` into projective space over `k` and a basepoint-free system of a
line bundle `G`, the tensor product with `G` of the line bundle of the coordinates pulled back to
`X` has a system with embedding charts. -/
theorem exists_charts_tensor {a : ℕ}
    (f : X.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (a + 1)) k)) [IsClosedImmersion f]
    (hf : X.hom = f ≫ π k a) {G : LineBundle X.left} (T : System (X := X) G) :
    ∃ S : System (X := X) (tensorLine ((Standard.ratios k a).pull f).line G),
      Nonempty (EmbeddingCharts S) := by
  let A := (Standard.ratios k a).pull f
  have haffA (i : Fin (a + 1)) : IsAffineOpen (A.U i) :=
    (Proj.isAffineOpen_basicOpen _ _ (X_mem_one k a i) one_pos).preimage f
  let W (c : Fin (a + 1) × Fin T.size) : X.left.Opens := chart (tensorSection f T c)
  have hW (c) (x : X.left) : x ∈ W c ↔ x ∈ A.U c.1 ∧ x ∉ zeroSet (T.s c.2) :=
    mem_chart_iff.trans (notMem_zeroSet_tensorSection f T c x)
  have hWA (c) : W c ≤ A.U c.1 := fun x hx ↦ ((hW c x).mp hx).1
  have hWT (c) : W c ≤ chart (T.s c.2) := fun x hx ↦ mem_chart_iff.mpr ((hW c x).mp hx).2
  choose τ hτ using fun (c : Fin (a + 1) × Fin T.size) (l : Fin T.size) ↦
    exists_coeff_res (isFrameOn_chart (T.s c.2)) (hWT c) (resM (le_top : W c ≤ ⊤) (T.s l))
  have hτ' (c l) : resM (le_top : W c ≤ ⊤) (T.s l) =
      τ c l • resM (le_top : W c ≤ ⊤) (T.s c.2) := by
    rw [hτ, resM_resM]
  have hτ₁ (c) : τ c c.2 = 1 := by
    apply smul_frame_injective (isFrameOn_chart (T.s c.2)) (hWT c)
    rw [← hτ, one_smul, resM_resM]
  let ρ (c d : Fin (a + 1) × Fin T.size) : Γ(X.left, W c) := resR (hWA c) (A.r c.1 d.1) * τ c d.2
  have hratio (c d) : resM (le_top : W c ≤ ⊤) (tensorSection f T d) =
      ρ c d • resM (le_top : W c ≤ ⊤) (tensorSection f T c) := by
    let φ := moduleTensorIso A.line.val G.val
    have h1 (d : Fin (a + 1) × Fin T.size) : resM (le_top : W c ≤ ⊤) (tensorSection f T d) =
        φ.inv.app (W c)
          (tensorSections (resM le_top (A.coordSection d.1)) (resM le_top (T.s d.2))) :=
      (app_res φ.inv _ _).symm.trans (congrArg (φ.inv.app (W c))
        (map_homOfLE_tensorSections _ _ _))
    have h2 : resM (le_top : W c ≤ ⊤) (A.coordSection d.1) =
        resR (hWA c) (A.r c.1 d.1) • resM (le_top : W c ≤ ⊤) (A.coordSection c.1) := by
      have := congrArg (resM (hWA c)) (A.coordSection_eq_smul c.1 d.1)
      rwa [resM_resM, resM_smul, resM_resM] at this
    rw [h1, h1, h2, hτ', tensorSections_smul_left, tensorSections_smul_right, smul_smul,
      Hom.app_smul]
  let q : Fin ((a + 1) * T.size) ≃ Fin (a + 1) × Fin T.size := finProdFinEquiv.symm
  have hgen (c' : Fin (a + 1) × Fin T.size) : letI := X.hom.sectionsAlgebra (W c')
      Function.Surjective (MvPolynomial.aeval (R := k) fun d ↦ ρ c' (q d)) := by
    let _ := X.hom.sectionsAlgebra (W c')
    let P := (MvPolynomial.aeval (R := k) fun d ↦ ρ c' (q d)).range
    have hmem (d) : ρ c' d ∈ P := ⟨MvPolynomial.X (q.symm d), by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Equiv.apply_symm_apply]⟩
    have hP₁ : ∀ y : Γ(X.left, A.U c'.1), resR (hWA c') y ∈ P :=
      res_mem_of_ratios f hf c'.1 (hWA c') P fun l ↦ by
        have h1 := hmem (l, c'.2)
        have h2 : ρ c' (l, c'.2) = resR (hWA c') (A.r c'.1 l) := by
          rw [show ρ c' (l, c'.2) = resR (hWA c') (A.r c'.1 l) * τ c' c'.2 from rfl, hτ₁, mul_one]
        rwa [h2] at h1
    have hP₂ (l) : τ c' l ∈ P := by
      have h1 := hmem (c'.1, l)
      have h2 : ρ c' (c'.1, l) = τ c' l := by
        rw [show ρ c' (c'.1, l) = resR (hWA c') (A.r c'.1 c'.1) * τ c' l from rfl, A.self,
          show resR (hWA c') (1 : Γ(X.left, A.U c'.1)) = 1 from map_one _, one_mul]
      rwa [h2] at h1
    intro b
    have hb := adjoin_ratios_eq_top (haffA c'.1) (hWA c') (hW c') G.2 (fun x _ ↦ T.free x) (hτ' c')
    let : Algebra Γ(X.left, A.U c'.1) Γ(X.left, W c') :=
      (X.left.presheaf.map (homOfLE (hWA c')).op).hom.toAlgebra
    have hb' : b ∈ Algebra.adjoin Γ(X.left, A.U c'.1) (Set.range (τ c')) := by
      rw [hb]; trivial
    suffices h : b ∈ P from h
    induction hb' using Algebra.adjoin_induction with
    | mem r hr =>
      obtain ⟨l, rfl⟩ := hr
      exact hP₂ l
    | algebraMap y => exact hP₁ y
    | add x y _ _ hx hy => exact P.add_mem hx hy
    | mul x y _ _ hx hy => exact P.mul_mem hx hy
  exact ⟨tensorSystem f T, ⟨⟨fun c d ↦ ρ (q c) (q d), fun c d ↦ hratio (q c) (q d),
    fun c ↦ isAffineOpen_nonvanishing (haffA _) (hWA (q c)) (hW (q c)) G.2, fun c ↦ hgen (q c)⟩⟩⟩

end Tensor

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.Equations
