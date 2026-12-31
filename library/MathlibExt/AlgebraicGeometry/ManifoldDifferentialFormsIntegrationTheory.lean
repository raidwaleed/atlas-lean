/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Integration of top forms on a complex manifold

On a manifold smooth over both `ℝ` and `ℂ`, assume the chart exterior derivative satisfies
`ExteriorTheory`. For a standard real coordinate map and a finite smooth partition of unity
compactly supported in its charts, the chart densities are integrable and their integral is linear
and vanishes on exact forms.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*
  (2nd ed., Ch. 16, Thm. 16.11)][lee2012] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted

open MathlibExt.AlgebraicGeometry
open ManifoldDifferentialForms KahlerClassGeometry CoordinateFormIntegrals
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
local notation "E" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, E)
local notation "χ" => chartAt E (M := M)
local notation "ω" => chartForm ℝ E M

local notation "τ(" a "," b ")" =>
  OpenPartialHomeomorph.trans (OpenPartialHomeomorph.symm (χ a)) (χ b)

private lemma domain_eq (a : M) : chartDomain ℝ E M ⊤ a = (χ a).target := by
  simp [chartDomain, mfld_simps]

private lemma in_chart {p : ℕ} (α : Forms n M p) {a : M} {z : E} (hz : z ∈ (χ a).target) :
    ω α.val a z = (α.val ⟨(χ a).symm z, trivial⟩).compContinuousLinearMap
      (mfderiv 𝕀 𝕀 (χ a).symm z) := by
  have h : z ∈ chartDomain ℝ E M ⊤ a := (domain_eq (n := n) a).symm ▸ hz
  simp only [chartForm, dite_eq_left h]
  rfl

private lemma out_chart {p : ℕ} (α : Forms n M p) {a : M} {z : E} (hz : z ∉ (χ a).target) :
    ω α.val a z = 0 := by
  simp [chartForm, domain_eq, hz]

private lemma smooth_chart {p : ℕ} (α : Forms n M p) (a : M) :
    ContDiffOn ℝ ∞ (ω α.val a) (χ a).target := domain_eq (n := n) a ▸ α.property a

-- Vanishing off a set is enough; no separation assumption on the manifold is needed.
private def Supported {p : ℕ} (α : Forms n M p) (K : Set M) : Prop :=
  ∀ x ∉ K, α.val ⟨x, trivial⟩ = 0

/-- If `α` vanishes off `K` and `z` is not a point of the chart target at `a` lying over `K`, then
the chart form of `α` at `a` vanishes at `z`. -/
private lemma chart_off {p : ℕ} {α : Forms n M p} {K : Set M} (h : Supported α K)
    {a : M} {z : E} (hz : z ∈ (χ a).target → (χ a).symm z ∉ K) : ω α.val a z = 0 := by
  by_cases ht : z ∈ (χ a).target
  · rw [in_chart _ ht, h _ (hz ht)]
    rfl
  · exact out_chart α ht

/-- If `α` is smooth and vanishes off a compact set `K` contained in the source of the chart at `a`,
then its chart form at `a` is smooth on the whole model space and has compact support, contained in
the chart target. -/
private lemma chart_compact {p : ℕ} {α : Forms n M p} {K : Set M} (h : Supported α K)
    (hc : IsCompact K) {a : M} (ha : K ⊆ (χ a).source) : ContDiff ℝ ∞ (ω α.val a) ∧
      HasCompactSupport (ω α.val a) ∧ tsupport (ω α.val a) ⊆ (χ a).target := by
  have hK := hc.image_of_continuousOn ((χ a).continuousOn.mono ha)
  have hs : tsupport (ω α.val a) ⊆ (χ a) '' K := closure_minimal (fun z hz ↦ by_contra fun hn ↦
    hz (chart_off h fun ht hk ↦ hn ⟨_, hk, (χ a).right_inv ht⟩)) hK.isClosed
  have ht := hs.trans ((image_mono ha).trans (χ a).image_source_eq_target.subset)
  exact ⟨(contMDiff_of_tsupport fun z hz ↦ ((smooth_chart α a).contDiffAt
    ((χ a).open_target.mem_nhds (ht hz))).contMDiffAt).contDiff,
    hK.of_isClosed_subset isClosed_closure hs, ht⟩

/-- The exterior derivative at `z` of a form `u` that vanishes on a neighbourhood of `z` is zero. -/
private lemma extDeriv_zero {p : ℕ} {u : E → E [⋀^Fin p]→L[ℝ] ℝ} {z : E} (h : u =ᶠ[𝓝 z] 0) :
    extDeriv u z = 0 := by
  rw [h.extDeriv_eq]
  simp [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

private lemma cast_supported {p q : ℕ} (h : p = q) {α : Forms n M p} {K : Set M}
    (hk : Supported α K) : Supported (castForm n M h α) K := by subst q; exact hk

private lemma chart_cast {p q : ℕ} (h : p = q) (α : Forms n M p) (a : M) (z : E) (v : Fin q → E) :
    ω (castForm n M h α).val a z v = ω α.val a z (v ∘ Fin.cast h) := by subst q; rfl

private lemma cast_linear_apply {p q : ℕ} (h : p = q) (α : Forms n M p) :
    castFormLinear n M h α = castForm n M h α := by subst q; rfl

-- Integration by parts against the constant function has no boundary term.
private lemma compact_extDeriv_integral (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {p : ℕ} {u : E → E [⋀^Fin p]→L[ℝ] ℝ} (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (v : Fin (p + 1) → E) : (∫ z, extDeriv u z v ∂μ) = 0 := by
  let f (i : Fin (p + 1)) (z : E) := u z (i.removeNth v)
  have hf i : ContDiff ℝ ∞ (f i) :=
    (ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)).contDiff.comp hs
  have hk i : HasCompactSupport (f i) :=
    hc.comp_left (g := ContinuousAlternatingMap.apply ℝ E ℝ (i.removeNth v)) (map_zero _)
  have hd i : Integrable (fun z ↦ fderiv ℝ (f i) z (v i)) μ :=
    (((hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
      |>.integrable_of_hasCompactSupport ((hk i).fderiv_apply ℝ (v i))
  have hzero i : (∫ z, fderiv ℝ (f i) z (v i) ∂μ) = 0 := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v i)
      (f := fun _ ↦ (1 : ℝ)) (g := f i) (by simp) (by simpa using hd i)
      (by simpa using (hf i).continuous.integrable_of_hasCompactSupport (hk i))
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ (hf i).differentiable (by simp) _)
  have he (z : E) : extDeriv u z v = ∑ i, (-1 : ℝ) ^ i.val * fderiv ℝ (f i) z (v i) := by
    simp only [extDeriv_apply (hs.differentiable (by simp) z), zsmul_eq_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, f]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ (hd i).const_mul _)]
  simp [integral_const_mul, hzero]

private abbrev coordMeasure (C : RealCoordinateMap n) : Measure E := Measure.map C.map volume

private def coeff (α : Forms n M (n * 2)) (a : M) (z : E) := ω α.val a z (standardRealFrame n)

private lemma coeff_integrable (C : RealCoordinateMap n) {α : Forms n M (n * 2)} {K : Set M}
    (h : Supported α K) (hc : IsCompact K) {a : M} (ha : K ⊆ (χ a).source) :
    Integrable (coeff α a) (coordMeasure C) := by
  obtain ⟨hs, hk, -⟩ := chart_compact h hc ha
  let L := ContinuousAlternatingMap.apply ℝ E ℝ (standardRealFrame n)
  exact (L.continuous.comp hs.continuous).integrable_of_hasCompactSupport (hk.comp_left L.map_zero)

private lemma coeff_off_overlap {α : Forms n M (n * 2)} {a b : M}
    (hb : Supported α (χ b).source) {z : E} (hz : z ∉ τ(a,b).source) : coeff α a z = 0 := by
  rw [coeff, chart_off hb fun ht hs ↦ hz ⟨ht, hs⟩]
  rfl

private lemma frame_change (C : RealCoordinateMap n) (t : E [⋀^Fin (n * 2)]→L[ℝ] ℝ)
    (L : E →L[ℝ] E) :
    t (L ∘ standardRealFrame n) = L.det * t (standardRealFrame n) := by
  let b := (EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis.map C.map.toLinearEquiv
  have hb : ⇑b = standardRealFrame n := funext fun j ↦ by
    simpa [b, EuclideanSpace.basisFun_apply] using C.basis j
  rw [← hb]
  change t.toAlternatingMap (L.toLinearMap ∘ b) = _
  conv_lhs => rw [t.toAlternatingMap.eq_smul_basis_det b]
  simp only [smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one,
    smul_eq_mul]
  exact mul_comm _ _

private lemma smooth_change (k : Type) [NontriviallyNormedField k] [NormedSpace k E]
    [IsManifold 𝓘(k, E) ∞ M] {a b : M} {z : E} (hz : z ∈ τ(a,b).source) :
    ContDiffAt k ∞ τ(a,b) z :=
  (contDiffWithinAt_ext_coord_change (I := 𝓘(k, E)) b a (by simpa using hz)).contDiffAt (by simp)

private lemma det_nonneg [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] {a b : M} {z : E}
    (hz : z ∈ τ(a,b).source) :
    0 ≤ (fderiv ℝ τ(a,b) z).det := by
  have h := ((smooth_change ℂ hz).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
  rw [h.fderiv]
  change 0 ≤ ((fderiv ℂ τ(a,b) z).toLinearMap.restrictScalars ℝ).det
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- Multiplying a form, smooth or not, by a function `w` on the manifold multiplies its chart form
at `a` by `w` read in that chart. -/
private lemma chart_smul {p : ℕ} (w : M → ℝ) (α : RoughForm ℝ E M ⊤ p) (a : M) (z : E) :
    ω (fun x ↦ w x.val • α x) a z = w ((χ a).symm z) • ω α a z := by
  by_cases h : z ∈ chartDomain ℝ E M ⊤ a
  · simp only [chartForm, dite_eq_left h]
    rfl
  · simp [chartForm, h]

/-- The support of each weight of the partition of unity `A` lies in the source of the chart at its
centre. -/
private lemma weight_support (A : IntegrationAtlas n M) (i : Fin A.count) :
    tsupport (A.weight i) ⊆ (χ (A.centre i)).source := by
  simpa only [tsupport, extChartAt_source] using A.support i

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

private def cut {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count) (α : Forms n M p) :
    Forms n M p :=
  ⟨fun x ↦ A.weight i x.val • α.val x, fun a ↦ by
    rw [domain_eq]
    exact (((A.smooth i).comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝕀))).contDiffOn.smul
      (smooth_chart α a)).congr fun z _ ↦ chart_smul _ _ a z⟩

private lemma sum_cut {p : ℕ} (A : IntegrationAtlas n M) (α : Forms n M p) :
    ∑ i, cut A i α = α := by
  ext1
  funext x
  simp [cut, ← Finset.sum_smul, A.sum_one]

private lemma cut_supported {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count)
    (α : Forms n M p) : Supported (cut A i α) (tsupport (A.weight i)) := fun x hx ↦ by
  simp [cut, image_eq_zero_of_notMem_tsupport hx]

private lemma cut_supported_of {p : ℕ} (A : IntegrationAtlas n M) (i : Fin A.count)
    {α : Forms n M p} {K : Set M} (h : Supported α K) : Supported (cut A i α) K := fun x hx ↦ by
  simp [cut, h x hx]

private lemma density_eq (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (α : Forms n M (n * 2)) (i : Fin A.count) (z : RealCoordinates n) :
    chartDensity n M C A α i z = coeff (cut A i α) (A.centre i) (C.map z) := by
  rw [coeff, cut, chart_smul]
  rfl

private lemma density_integrable (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (α : Forms n M (n * 2)) (i : Fin A.count) : Integrable (chartDensity n M C A α i) := by
  have h := coeff_integrable C (cut_supported A i α) (A.compact i) (weight_support A i)
  rw [funext (density_eq C A α i)]
  exact C.map.toHomeomorph.measurableEmbedding.integrable_map_iff.mp h

private def chartIntegralMap (C : RealCoordinateMap n) (A : IntegrationAtlas n M) :
    Forms n M (n * 2) →ₗ[ℝ] ℝ where
  toFun := integral n M C A
  map_add' α β := by
    simp only [CoordinateFormIntegrals.integral, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_add (density_integrable C A α i) (density_integrable C A β i)]
    simp [chartDensity, chartForm_add, mul_add]
  map_smul' c α := by
    simp [CoordinateFormIntegrals.integral, Finset.mul_sum, ← integral_const_mul, chartDensity,
      chartForm_smul, mul_left_comm]

private lemma chart_change {p : ℕ} (α : Forms n M p) {a b : M} {z : E}
    (hz : z ∈ τ(a,b).source) : ω α.val a z = (ω α.val b (τ(a,b) z)).compContinuousLinearMap
      (fderiv ℝ τ(a,b) z) := by
  have hb : τ(a,b) z ∈ (χ b).target := (χ b).map_source hz.2
  have h : (χ a).symm =ᶠ[𝓝 z] (χ b).symm ∘ τ(a,b) := by
    filter_upwards [τ(a,b).open_source.mem_nhds hz] with y hy using ((χ b).left_inv hy.2).symm
  have hd := h.mfderiv_eq (I := 𝕀) (I' := 𝕀) |>.trans <| mfderiv_comp z
    (mdifferentiableAt_atlas_symm (chart_mem_atlas E b) hb)
    ((smooth_change ℝ hz).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  rw [in_chart α hz.1, in_chart α hb, hd]
  ext v
  change α.val ⟨(χ a).symm z, trivial⟩ _ = α.val ⟨(χ b).symm (χ b ((χ a).symm z)), trivial⟩ _
  rw [(χ b).left_inv (x := (χ a).symm z) hz.2]
  rfl

/-- On a manifold modelled on `Coordinates n` that is smooth over `ℝ`, in the chart at `x`, the
chart form of a form `α` at the image of `x` is the value of `α` at `x`. -/
private lemma own_chart {p : ℕ} (α : Forms n M p) (x : M) :
    ω α.val x (χ x x) = α.val ⟨x, trivial⟩ := by
  have hi := mfderivWithin_range_extChartAt_symm (I := 𝕀) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  change mfderiv 𝕀 𝕀 (χ x).symm (χ x x) = ContinuousLinearMap.id ℝ E at hi
  rw [in_chart _ (mem_chart_target E x), hi, (χ x).left_inv (mem_chart_source E x)]
  rfl

section

variable [ExteriorTheory ℝ (Coordinates n) M]

private lemma deriv_in_own_chart {p : ℕ} (α : Forms n M p) (x : M) :
    ω (d ℝ E M p α).val x (χ x x) = extDeriv (ω α.val x) (χ x x) := by
  rw [own_chart]
  change exteriorDerivative ℝ E M α.val ⟨x, trivial⟩ = _
  simp only [exteriorDerivative, mfderiv_extChartAt_self, domain_eq]
  exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin_of_mem_nhds (𝕜 := ℝ) (f := ω α.val x) (chart_target_mem_nhds E x))

-- The transition to the chart at the point identifies the two exterior derivatives.
private lemma chart_d {p : ℕ} (α : Forms n M p) {a : M} {z : E} (ha : z ∈ (χ a).target) :
    ω (d ℝ E M p α).val a z = extDeriv (ω α.val a) z := by
  let x := (χ a).symm z
  have h : z ∈ τ(a,x).source := ⟨ha, mem_chart_source E x⟩
  have he : ω α.val a =ᶠ[𝓝 z] fun t ↦ (ω α.val x (τ(a,x) t)).compContinuousLinearMap
      (fderiv ℝ τ(a,x) t) := by
    filter_upwards [τ(a,x).open_source.mem_nhds h] with t ht using chart_change α ht
  rw [he.extDeriv_eq, extDeriv_pullback (r := ∞)]
  · exact (chart_change (d ℝ E M p α) h).trans
      (congrArg (·.compContinuousLinearMap (fderiv ℝ τ(a,x) z)) (deriv_in_own_chart α x))
  · exact ((smooth_chart α x).contDiffAt (chart_target_mem_nhds E x)).differentiableAt (by simp)
  · exact smooth_change ℝ h
  · simp

private lemma d_supported {p : ℕ} {α : Forms n M p} {K : Set M} (h : Supported α K)
    (hc : IsClosed K) : Supported (d ℝ E M p α) K := by
  intro x hx
  have ht := mem_chart_target E x
  rw [← own_chart, chart_d α ht]
  apply extDeriv_zero
  have hn := ((χ x).continuousAt_symm ht).preimage_mem_nhds
    (hc.isOpen_compl.mem_nhds (by rwa [(χ x).left_inv (mem_chart_source E x)]))
  filter_upwards [hn] with y hy using chart_off h fun _ ↦ hy

end

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

private lemma integral_overlap (C : RealCoordinateMap n) (α : Forms n M (n * 2)) {a b : M}
    (ha : Supported α (χ a).source) (hb : Supported α (χ b).source) :
    ∫ z, coeff α a z ∂(coordMeasure C) = ∫ z, coeff α b z ∂(coordMeasure C) := by
  let μ := coordMeasure C
  calc
    _ = ∫ z in τ(a,b).source, coeff α a z ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz ↦ coeff_off_overlap hb hz).symm
    _ = ∫ z in τ(a,b).source, |(fderiv ℝ τ(a,b) z).det| • coeff α b (τ(a,b) z) ∂μ := by
      apply setIntegral_congr_fun τ(a,b).open_source.measurableSet
      intro z hz
      change coeff α a z = |(fderiv ℝ τ(a,b) z).det| * coeff α b (τ(a,b) z)
      rw [abs_of_nonneg (det_nonneg hz)]
      unfold coeff
      rw [chart_change α hz, ContinuousAlternatingMap.compContinuousLinearMap_apply, frame_change C]
    _ = ∫ z in τ(a,b).target, coeff α b z ∂μ :=
      (integral_target_eq_integral_abs_det_fderiv_smul μ (fun _ hz ↦
        ((smooth_change ℝ hz).differentiableAt (by simp)).hasFDerivAt) _).symm
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz ↦ coeff_off_overlap ha hz

private lemma integral_one_chart (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    {α : Forms n M (n * 2)} {K : Set M} (h : Supported α K) (hc : IsCompact K)
    {a : M} (ha : K ⊆ (χ a).source) : integral n M C A α = ∫ z, coeff α a z ∂(coordMeasure C) := by
  let μ := coordMeasure C
  calc
    _ = ∑ i, ∫ z, coeff (cut A i α) (A.centre i) z ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [density_eq C A α i]
      exact (C.map.toHomeomorph.measurableEmbedding.integral_map _).symm
    _ = ∑ i, ∫ z, coeff (cut A i α) a z ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_overlap C _ (fun x hx ↦ cut_supported A i α x (mt (weight_support A i ·) hx))
        (fun x hx ↦ cut_supported_of A i h x (mt (ha ·) hx))
    _ = ∫ z, ∑ i, coeff (cut A i α) a z ∂μ :=
      (integral_finsetSum _ (fun i _ ↦ coeff_integrable C (cut_supported_of A i h) hc ha)).symm
    _ = _ := by
      congr 1
      funext z
      simp only [coeff, cut, chart_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ← Finset.sum_mul, A.sum_one, one_mul]

variable [ExteriorTheory ℝ (Coordinates n) M]

private lemma compact_stokes (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    {p : ℕ} (hp : p + 1 = n * 2) (α : Forms n M p) {K : Set M} (hk : Supported α K)
    (hc : IsCompact K) (hs : IsClosed K) {a : M} (ha : K ⊆ (χ a).source) :
    integral n M C A (castForm n M hp (d ℝ E M p α)) = 0 := by
  rw [integral_one_chart C A (cast_supported hp (d_supported hk hs)) hc ha]
  obtain ⟨hu, hcu, ht⟩ := chart_compact hk hc ha
  let v := standardRealFrame n ∘ Fin.cast hp
  convert compact_extDeriv_integral (coordMeasure C) hu hcu v using 1
  congr 1
  funext z
  rw [coeff, chart_cast]
  by_cases hz : z ∈ (χ a).target
  · rw [chart_d _ hz]
  · rw [out_chart _ hz, extDeriv_zero (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (ht h))]

private lemma stokes_partition (C : RealCoordinateMap n) (A : IntegrationAtlas n M)
    (p : ℕ) (h : p + 1 = n * 2) (α : Forms n M p) :
    integral n M C A (castForm n M h (d ℝ E M p α)) = 0 := by
  let L := (chartIntegralMap C A).comp ((castFormLinear n M h).comp (d ℝ E M p))
  have hL (β : Forms n M p) : L β = integral n M C A (castForm n M h (d ℝ E M p β)) :=
    congrArg (integral n M C A) (cast_linear_apply h _)
  rw [← hL, ← sum_cut A α, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [hL]
  exact compact_stokes C A h _ (cut_supported A i α) (A.compact i) isClosed_closure
    (weight_support A i)

end

/-- **Linearity and Stokes' theorem for the chart integral of top forms.** Let $M$ be a manifold
modelled on $\mathbb{C}^n$ that is smooth both as a real and as a complex manifold, assuming the
basic laws of the chart exterior derivative (`ExteriorTheory`); let $C$ identify $\mathbb{R}^{2n}$
with $\mathbb{C}^n$ along the standard real frame, and $A$ be a finite smooth partition of unity
whose weights are nonnegative, with compact supports inside the charts at their centres. Then for
the integral of a smooth $2n$-form, the sum over $A$ of the Lebesgue integrals of its weighted
chart densities, every chart density is integrable, the integral is $\mathbb{R}$-linear, and it
vanishes on $d\beta$ for every smooth $(2n-1)$-form $\beta$ (`IntegrationTheory n M C A`). -/
public theorem integrationTheory (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]
    (C : RealCoordinateMap n) (A : IntegrationAtlas n M) :
    IntegrationTheory n M C A where
  integrable := density_integrable C A
  add := (chartIntegralMap C A).map_add
  smul := (chartIntegralMap C A).map_smul
  stokes := stokes_partition C A

end WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
