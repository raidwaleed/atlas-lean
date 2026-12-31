/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
public import MathlibExt.Analysis.LocalPolarCauchyOperator
import MathlibExt.AlgebraicGeometry.ConnectionChartCurvature
import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeChernWeilClassIndependence
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The unitary connection in fixed coordinates

The native curvature uses a chart centered at the evaluation point. In a fixed chart, the
second derivative terms from changing coordinates cancel in the exterior derivative.
-/

noncomputable section

namespace LocalBar

open MathlibExt.AlgebraicGeometry KahlerClassGeometry SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open ManifoldDifferentialForms Filter Topology Set Complex
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  (i : Fin B.count)

local notation "E" => Coordinates n
local notation "R" => Matrices r
local notation "φ" => extChartAt 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)

/-- By `ContinuousLinearEquiv.comp_contDiffAt_iff` for the identity, smoothness at a point
for a matrix-valued map on complex Euclidean space is equivalent for the elementwise and
the row-sum operator norms. -/
public theorem matrix_smooth_iff {g : E → R} {x : E} :
    @ContDiffAt ℝ _ E _ _ R Matrix.normedAddCommGroup Matrix.normedSpace ∞ g x ↔
      ContDiffAt ℝ ∞ g x := by
  exact @ContinuousLinearEquiv.comp_contDiffAt_iff ℝ E R R _ _ _
    Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
    Matrix.normedAddCommGroup Matrix.normedSpace g x ∞ (.refl ℝ R)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Openness of the frame domain in a chart by `ContinuousOn.isOpen_inter_preimage`. -/
private theorem domain_open (a : M) : IsOpen (chartDomain ℝ E M (frameOpen B i) a) :=
  (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E)) a).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target a) (B.core.isOpen_baseSet i)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Specialize `contMDiffOn_extChartAt_symm` to a point of the open chart target. -/
private theorem inv_smooth (a : M) {z : E} (hz : z ∈ (φ a).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ a).symm z :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The boundaryless case of `mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'`
evaluated on a tangent vector. -/
private theorem chart_cancel (a : M) {y : M} (hy : y ∈ (φ a).source) (v : E) :
    Dₘ (φ a).symm (φ a y) (Dₘ (φ a) y v) = v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

private theorem complex_linear {X Y : Type} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace E Y] {f : X → Y} {x : X}
    (hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x)
    (hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x) (u : E) :
    Dₘ f x (I • u) = I • (show E from Dₘ f x u) := by
  have hd := hc.differentiableWithinAt_writtenInExtChartAt
  rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hd
  rw [hr.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have he := DFunLike.congr_fun (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  exact (he _).trans ((map_smul (fderiv ℂ _ _) I u).trans (congrArg (I • ·) (he u).symm))

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ M] in
open scoped Matrix.Norms.Elementwise in
/-- If complex matrix fields `T` and `H` on `M` have real derivatives `V` and `D` at `x`, and
`K` equals `Tᴴ * H * T` near `x`, the product rule gives the real derivative of `K` at `x`. -/
private theorem congruence_deriv {T H K : M → R} {x : M} {V D : E →L[ℝ] R}
    (ht : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, R) T x V) (hh : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, R) H x D)
    (hk : K =ᶠ[𝓝 x] fun y => (T y)ᴴ * H y * T y) (u : E) :
    (show R from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, R) K x u) =
      (T x)ᴴ * H x * V u + ((T x)ᴴ * D u + (V u)ᴴ * H x) * T x := by
  let J : R →L[ℝ] R := (starL' ℝ).toContinuousLinearMap
  have hm {f g : M → R} {f' g' : E →L[ℝ] R} (hf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, R) f x f')
      (hg : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, R) g x g') :=
    ((mulBilin r).isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasMFDerivAt.comp x
      (show HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, R × R) (fun y => (f y, g y)) x (f'.prod g') from
        ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩)
  exact DFunLike.congr_fun ((hm (hm (J.hasFDerivAt.hasMFDerivAt.comp x ht) hh)
    ht).congr_of_eventuallyEq hk).mfderiv u

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ M] in
open scoped Matrix.Norms.Elementwise in
/-- At a point of the frames `i` and `j` of a smooth complex bundle, the unitary part of a
smooth connection for a Hermitian metric changes frame by the connection transition law. -/
private theorem unitary_transition {j : Fin B.count} {x : M}
    (hx : x ∈ B.core.baseSet i ∩ B.core.baseSet j) (u : E) :
    unitaryPart B h A j x u = (transitionMatrix B i j x)⁻¹ * unitaryPart B h A i x u *
      transitionMatrix B i j x + (transitionMatrix B i j x)⁻¹ * (show R from
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, R) (transitionMatrix B i j)
          (B.core.baseSet i ∩ B.core.baseSet j) x u) := by
  have hij := (B.core.isOpen_baseSet i).inter (B.core.isOpen_baseSet j)
  let V : R := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, R) (transitionMatrix B i j)
    (B.core.baseSet i ∩ B.core.baseSet j) x u
  have hd : matrixDifferential B j (h.matrix j) x u =
      (transitionMatrix B i j x)ᴴ * h.matrix i x * V +
        ((transitionMatrix B i j x)ᴴ * matrixDifferential B i (h.matrix i) x u +
          Vᴴ * h.matrix i x) * transitionMatrix B i j x := by
    unfold V matrixDifferential
    rw [mfderivWithin_of_isOpen hij hx, mfderivWithin_of_isOpen (B.core.isOpen_baseSet j) hx.2,
      mfderivWithin_of_isOpen (B.core.isOpen_baseSet i) hx.1]
    exact congruence_deriv
      ((contMDiffAt_transitionMatrix B hx.1 hx.2).mdifferentiableAt (by simp)).hasMFDerivAt
      (((h.smooth i).contMDiffAt ((B.core.isOpen_baseSet i).mem_nhds
        hx.1)).mdifferentiableAt (by simp)).hasMFDerivAt
      (Filter.eventuallyEq_of_mem (hij.mem_nhds hx) (h.transition i j)) u
  have hT (X : R) : (transitionMatrix B i j x)⁻¹ᴴ * ((transitionMatrix B i j x)ᴴ * X) = X := by
    rw [← mul_assoc, ← Matrix.conjTranspose_mul, (inv_transitionMatrix B hx.1 hx.2).1,
      Matrix.conjTranspose_one, one_mul]
  have hH (X : R) : (h.matrix i x)⁻¹ * (h.matrix i x * X) = X :=
    Matrix.nonsing_inv_mul_cancel_left _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (h.positive i x hx.1).isUnit)
  change _ = _ + _ * V
  rw [unitaryPart, unitaryPart, adjointConnection, adjointConnection, hd, h.transition i j x hx,
    show A.matrix j x u = _ + _ * V from A.transition i j x hx u]
  simp only [Matrix.mul_inv_rev, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    ← Matrix.conjTranspose_nonsing_inv, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hT, hH,
    Matrix.mul_smul, Matrix.smul_mul]
  module

/-- If a complex matrix field on complex Euclidean space is real smooth at `z` and its value
there is invertible, then its `Ring.inverse` is real smooth at `z`. -/
private theorem inverse_smooth {H : E → R} {z : E} (hH : ContDiffAt ℝ ∞ H z)
    (hu : IsUnit (H z)) : ContDiffAt ℝ ∞ (fun w => Ring.inverse (H w)) z :=
  (contDiffAt_ringInverse ℝ hu.unit).comp z hH

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
open scoped Matrix.Norms.Elementwise in
/-- For a Hermitian metric and a smooth connection on a smooth complex bundle over a real
smooth manifold, the chart form of the unitary part evaluated on a fixed vector is smooth
at every point of the chart domain of the frame. -/
private theorem unitary_smooth (a : M) (v : E) {z : E}
    (hz : z ∈ chartDomain ℝ E M (frameOpen B i) a) :
    ContDiffAt ℝ ∞ (fun w => chartOneFormValue B (unitaryPart B h A) i a w v) z := by
  let H := h.matrix i ∘ (φ a).symm
  let J : R →L[ℝ] R := (starL' ℝ).toContinuousLinearMap
  have hn := (domain_open B i a).mem_nhds hz
  have hh {w : E} (hw : w ∈ chartDomain ℝ E M (frameOpen B i) a) :=
    (h.smooth i).contMDiffAt ((B.core.isOpen_baseSet i).mem_nhds hw.2)
  have hH : ContDiffAt ℝ ∞ H z := ((hh hz).comp z (inv_smooth a hz.1)).contDiffAt
  have hP := ((A.smooth i a).contDiffAt hn).clm_apply (contDiffAt_const (c := v))
  have hI := matrix_smooth_iff.mpr
    (inverse_smooth (matrix_smooth_iff.mp hH) (h.positive i _ hz.2).isUnit)
  have hd := (hH.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
  refine ((hP.add ((contDiffAt_mul hI hd).sub (contDiffAt_mul (contDiffAt_mul hI
    (J.contDiff.contDiffAt.comp z hP)) hH))).const_smul (1 / 2 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [hn] with w hw
  have he := mfderiv_comp w ((hh hw).mdifferentiableAt (by simp))
    ((inv_smooth a hw.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  rw [chartOneFormValue, dite_eq_left hw, unitaryPart, adjointConnection, matrixDifferential,
    mfderivWithin_of_isOpen (B.core.isOpen_baseSet i) hw.2, Matrix.nonsing_inv_eq_ringInverse]
  simp only [chartConnectionMatrix, Function.comp_apply, dite_eq_left hw]
  rw [show fderiv ℝ H w v = _ from DFunLike.congr_fun he v]
  rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
open scoped Matrix.Norms.Elementwise in
/-- The unitary part of a smooth connection for a Hermitian metric on a smooth complex bundle
over a real smooth manifold, as a smooth connection. -/
private def unitaryConnection : SmoothConnection B where
  matrix i x := LinearMap.toContinuousLinearMap
    { toFun := unitaryPart B h A i x
      map_add' u v := by
        simp only [unitaryPart, adjointConnection, matrixDifferential, map_add, mul_add, add_mul,
          Matrix.conjTranspose_add]
        module
      map_smul' c u := by
        simp only [unitaryPart, adjointConnection, matrixDifferential, map_smul,
          Matrix.conjTranspose_smul]
        simp
        module }
  smooth i a := contDiffOn_clm_apply.2 fun v z hz => by
    refine (unitary_smooth B h A i a v hz).contDiffWithinAt.congr_of_mem (fun w hw => ?_) hz
    rw [chartConnectionMatrix, chartOneFormValue, dite_eq_left hw, dite_eq_left hw]
    rfl
  transition i j _ hx := unitary_transition B h A i hx

private def projected (U : E → E →L[ℝ] R) (v z : E) : R :=
  (1 / 2 : ℂ) • (U z v + I • U z (I • v))

private theorem projected_deriv {U : E → E →L[ℝ] R} {z : E} (hu : ContDiffAt ℝ ∞ U z)
    (u v : E) : bar (projected U v) u z =
      (1 / 4 : ℂ) • (fderiv ℝ U z u v + I • fderiv ℝ U z (I • u) v +
        I • fderiv ℝ U z u (I • v) - fderiv ℝ U z (I • u) (I • v)) := by
  have hd (w : E) := (hu.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) w z)
  have h := ((hd v).add ((hd (I • v)).const_smul I)).const_smul (1 / 2 : ℂ)
  have he (t : E) : fderiv ℝ (projected U v) z t = (1 / 2 : ℂ) •
      (fderiv ℝ U z t v + I • fderiv ℝ U z t (I • v)) := by
    unfold projected
    erw [h.fderiv]
    simp
  rw [bar, he, he, smul_comm I (1 / 2 : ℂ), smul_add I, smul_smul I I, I_mul_I,
    neg_one_smul]
  module

/-- On a manifold smooth over both ℝ and ℂ, for a Hermitian metric and a pluriharmonic
connection, the chart matrix of the unitary part is real smooth at each point `z` of the chart
domain of a frame, and its bar part satisfies the flatness equation at `z`. -/
private theorem projected_flat (hh : IsPluriharmonic B h A) (a : M) {z : E}
    (hz : z ∈ chartDomain ℝ E M (frameOpen B i) a) (u v : E) :
    let U := chartConnectionMatrix B (unitaryConnection B h A).matrix i a
    ContDiffAt ℝ ∞ U z ∧ bar (projected U v) u z - bar (projected U u) v z +
      projected U u z * projected U v z - projected U v z * projected U u z = 0 := by
  intro U
  let L : E →L[ℝ] E := Dₘ (φ a).symm z
  have hU : ContDiffAt ℝ ∞ U z := by
    refine contDiffWithinAt_clm_apply.2 fun v => ?_
    convert! (matrix_smooth_iff.mp (unitary_smooth B h A i a v hz)).contDiffWithinAt using 2 with w
    unfold U chartConnectionMatrix chartOneFormValue
    split_ifs <;> rfl
  have he (s t : E) : curvatureValue B (unitaryPart B h A) i ((φ a).symm z) (L s) (L t) =
      fderiv ℝ U z s t - fderiv ℝ U z t s + U z s * U z t - U z t * U z s :=
    curvatureValue_chart (unitaryConnection B h A) (by simpa using hz.1) hz.2 s t
  have hf := (hh i ((φ a).symm z) hz.2 (L u) (L v)).1
  have hc := ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hI (w : E) : I • L w = L (I • w) :=
    (complex_linear ((inv_smooth a hz.1).mdifferentiableAt (by simp)) hc w).symm
  rw [typeZeroTwo, hI, hI, he, he, he, he] at hf
  refine ⟨hU, ?_⟩
  rw [projected_deriv hU, projected_deriv hU, ← hf]
  simp only [projected, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  match_scalars <;> ring_nf <;> norm_num [I_sq]

/-- In a smooth bundle frame containing `a`, for a Hermitian metric and pluriharmonic
connection on a manifold smooth over both ℝ and ℂ, the extracted bar connection is given
near `a` by the bar part of a real-linear form in the chart at `a`. The chart derivative
commutes with `I`, and the bar coefficients are real smooth and satisfy the flatness equation
near the chart image of `a`. -/
public theorem chart_system (hh : IsPluriharmonic B h A) (a : M) (ha : a ∈ B.core.baseSet i) :
    ∃ (U : E → E →L[ℝ] R) (C : E → E → R),
      (∀ v z, C v z = (1 / 2 : ℂ) • (U z v + I • U z (I • v))) ∧
      (∀ᶠ z in 𝓝 (φ a a), (∀ v, ContDiffAt ℝ ∞ (C v) z) ∧ ∀ v w,
        bar (C w) v z - bar (C v) w z + C v z * C w z - C w z * C v z = 0) ∧
      ∀ᶠ y in 𝓝 a, ∀ u : E,
        let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ a) y
        C (L u) (φ a y) = extractedBarConnection B h A i y u ∧
          L (I • u) = I • (show E from L u) := by
  let U := chartConnectionMatrix B (unitaryConnection B h A).matrix i a
  have ha' : φ a a ∈ chartDomain ℝ E M (frameOpen B i) a := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change (φ a).symm (φ a a) ∈ B.core.baseSet i
    rwa [extChartAt_to_inv]
  have hdom := (domain_open B i a).eventually_mem ha'
  refine ⟨U, projected U, fun _ _ => rfl, ?_, ?_⟩
  · filter_upwards [hdom] with z hz
    refine ⟨fun v => ?_, fun v w => (projected_flat B h A i hh a hz v w).2⟩
    have hd (w : E) := (projected_flat B h A i hh a hz v v).1.clm_apply (contDiffAt_const (c := w))
    exact ((hd v).add ((hd _).const_smul I)).const_smul (1 / 2 : ℂ)
  · filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds (mem_extChartAt_source a),
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞)).continuousAt.eventually hdom] with y hy hz u
    have hy' : y ∈ (chartAt E a).source := by simpa using hy
    have hI := complex_linear
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hy').mdifferentiableAt (by simp))
      ((contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) (n := ∞) hy').mdifferentiableAt (by simp)) u
    refine ⟨?_, hI⟩
    have he (w : E) : U (φ a y) (Dₘ (φ a) y w) = unitaryPart B h A i y w := by
      unfold U
      rw [chartConnectionMatrix, dite_eq_left hz]
      change unitaryPart B h A i _ (Dₘ (φ a).symm (φ a y) _) = _
      rw [chart_cancel a hy, (φ a).left_inv hy]
    unfold projected
    erw [← hI, he, he]
    rfl

end LocalBar
