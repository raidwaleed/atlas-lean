/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.SphereRestrictionExponentUpperBoundInfinityHolds

/-!
# Smooth tests determine continuous densities on a sphere

`SurfaceTests.density_zero_on_sphere` uses the two-dimensional Hausdorff measure normalized
to agree with Lebesgue measure on a Euclidean plane.
-/

@[expose] public section

namespace SurfaceTests

open MeasureTheory Metric Set
open scoped ContDiff Pointwise Topology InnerProductSpace ENNReal
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

local notation "E" => EuclideanSpace ℝ (Fin 3)

-- Project a neighborhood of x onto the plane perpendicular to x. The local inverse z
-- shows that the image contains a neighborhood of zero in that plane.
private theorem sphere_open_pos {h : ℝ} (hh : 0 < h) :
    (μHE[2] : Measure (sphere (0 : E) h)).IsOpenPosMeasure := by
  constructor
  rintro A hA ⟨x, hx⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hA
  have hnorm : ‖(x : E)‖ = h := mem_sphere_zero_iff_norm.mp x.property
  let W := (ℝ ∙ (x : E))ᗮ
  have hdim : Module.finrank ℝ W = 2 := by
    let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := 2)
      (ne_of_mem_sphere x.property hh.ne')
  let z : W → E := fun y => (y : E) + (Real.sqrt (h ^ 2 - ‖y‖ ^ 2) / h) • (x : E)
  have hz : Continuous z := by unfold z; fun_prop
  have hz0 : z 0 = x := by simp [z, Real.sqrt_sq hh.le, hh.ne']
  have him : W.orthogonalProjectionOnto '' (V ∩ sphere (0 : E) h) ∈ 𝓝 (0 : W) := by
    have hV0 : z ⁻¹' V ∈ 𝓝 (0 : W) := (hV.preimage hz).mem_nhds (by
      rw [mem_preimage, hz0]
      exact hx)
    apply Filter.mem_of_superset (Filter.inter_mem (ball_mem_nhds _ hh) hV0)
    rintro y ⟨hy, hyV⟩
    refine ⟨z y, ⟨hyV, mem_sphere_zero_iff_norm.mpr ?_⟩, ?_⟩
    · have hlt : ‖y‖ < h := by simpa using hy
      have hperp : ⟪(y : E), (x : E)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
      have hs : 0 ≤ h ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      apply (sq_eq_sq₀ (norm_nonneg _) hh.le).mp
      unfold z
      rw [norm_add_sq_real, real_inner_smul_right, hperp, mul_zero, mul_zero, add_zero,
        norm_smul_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hh.le), hnorm,
        div_mul_cancel₀ _ hh.ne', Real.sq_sqrt hs, Submodule.norm_coe, add_sub_cancel]
    · have hpx : W.orthogonalProjectionOnto x = 0 :=
        Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
      simp only [z, map_add, map_smul, hpx, smul_zero, add_zero,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hp := Measure.measure_pos_of_mem_nhds (μHE[Module.finrank ℝ W]) him
  rw [hdim] at hp
  rw [← isometry_subtype_coe.euclideanHausdorffMeasure_image, image_preimage_eq_inter_range,
    Subtype.range_val]
  apply ne_of_gt (hp.trans_le ?_)
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact mul_le_mul_right (hausdorffMeasure_orthogonalProjectionOnto_le W _ _ (by simp)) _

open MathlibExt.Analysis.SphereRestrictionExponentWanted
  (surfaceMeasure unitSphere surfaceMeasure_finite) in
private theorem sphere_finite {h : ℝ} (hh : 0 < h) :
    IsFiniteMeasure (μHE[2] : Measure (sphere (0 : E) h)) := by
  have hunit := surfaceMeasure_finite.measure_univ_lt_top
  rw [surfaceMeasure, Measure.restrict_apply_univ, unitSphere] at hunit
  have hs : h • sphere (0 : E) 1 = sphere (0 : E) h := by
    rw [smul_sphere' hh.ne', smul_zero, Real.norm_of_nonneg hh.le, mul_one]
  constructor
  rw [← isometry_subtype_coe.euclideanHausdorffMeasure_image, image_univ, Subtype.range_val,
    ← hs, Measure.euclideanHausdorffMeasure_smul₀ 2 hh.ne', ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hunit

/-- **Smooth tests determine a continuous surface density.** Let `U` be an open subset of
real three-dimensional Euclidean space containing the sphere of radius `h > 0` centered at
zero. If a continuous real function on the sphere integrates to zero against every smooth
test function compactly supported in `U`, it vanishes at every point of the sphere. The
surface measure is normalized two-dimensional Hausdorff measure. -/
theorem density_zero_on_sphere (U : Set E) (hU : IsOpen U) (h : ℝ) (hh : 0 < h)
    (hS : sphere (0 : E) h ⊆ U) (f : sphere (0 : E) h → ℝ) (hf : Continuous f)
    (ht : ∀ φ : E → ℝ, IsTestFunctionOn U φ → ∫ x, f x * φ x ∂μHE[2] = 0) :
    ∀ x, f x = 0 := by
  let _ := sphere_finite hh
  let _ := sphere_open_pos hh
  intro x
  by_contra hx
  have ho : IsOpen {y | 0 < f x * f y} := isOpen_lt continuous_const (continuous_const.mul hf)
  obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp ho
  have hxV : (x : E) ∈ V := by
    change x ∈ Subtype.val ⁻¹' V
    rw [hpre]
    exact mul_self_pos.mpr hx
  obtain ⟨φ, hs, hc, hd, hr, hxφ⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((hU.inter hV).mem_nhds ⟨hS x.property, hxV⟩)
  let g := fun y : sphere (0 : E) h => f x * (f y * φ y)
  have hg : Continuous g :=
    continuous_const.mul (hf.mul (hd.continuous.comp continuous_subtype_val))
  have hnonneg : 0 ≤ g := by
    intro y
    change 0 ≤ f x * (f y * φ y)
    by_cases hy : φ y = 0
    · simp [hy]
    have hyV : y ∈ Subtype.val ⁻¹' V := (hs (subset_tsupport φ hy)).2
    rw [hpre] at hyV
    rw [← mul_assoc]
    exact mul_nonneg (le_of_lt hyV) (hr (mem_range_self (y : E))).1
  have hne : g x ≠ 0 := by simp [g, hxφ, hx]
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (μ := μHE[2]) hg
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) hnonneg hne
  unfold g at hpos
  rw [integral_const_mul, ht φ ⟨hd, hc, hs.trans inter_subset_left⟩, mul_zero] at hpos
  exact lt_irrefl _ hpos

end SurfaceTests
