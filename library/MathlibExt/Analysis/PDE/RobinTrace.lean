/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Volume representation of a boundary pairing

First extend a weak integration by parts identity to compactly supported `C¹` fields.
The resulting volume pairing against smooth tests extends to limits in the graph norm,
without evaluating the limiting tests on a set of zero volume.
-/

namespace MathlibExt.Analysis.PDE.RobinTrace

open Set MeasureTheory Filter Topology
open ContinuousLinearMap (lsmul)
open scoped Convolution ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

variable {d : ℕ} {μ ν : Measure (E d)}

private theorem tendsto_weighted {v f : E d → ℝ} (hv : Integrable v μ)
    (hf : Continuous f) (hc : HasCompactSupport f) {B : ℕ → ContDiffBump (0 : E d)}
    (hr : Tendsto (fun k => (B k).rOut) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, v x * ((B k).normed volume ⋆[lsmul ℝ ℝ] f) x ∂μ)
      atTop (𝓝 (∫ x, v x * f x ∂μ)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  refine tendsto_integral_of_dominated_convergence (fun x => ‖v x‖ * (C + (C + C)))
    (fun k => hv.aestronglyMeasurable.mul
      ((B k).hasCompactSupport_normed.continuous_convolution_left _ (B k).continuous_normed
        hf.locallyIntegrable).aestronglyMeasurable)
    (hv.norm.mul_const _) (fun k => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => tendsto_const_nhds.mul
      (ContDiffBump.convolution_tendsto_right_of_continuous hr hf x))
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub (f x) _).trans
    (add_le_add (hC x) ?_)) (norm_nonneg _)
  rw [← dist_eq_norm, dist_comm]
  apply ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable
  intro y _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hC y) (hC x))

/-- A coordinate integration by parts identity for integrable volume densities `u, g`
and integrable boundary density `w`, tested on all compact smooth functions, holds also
for compactly supported `C¹` functions. -/
public theorem test_contDiff_one {u g w : E d → ℝ} (i : Fin d)
    (hu : Integrable u μ) (hg : Integrable g μ) (hw : Integrable w ν)
    (ht : ∀ φ, IsTestFunctionOn univ φ →
      (∫ x, u x * partialDeriv i φ x ∂μ) + (∫ x, g x * φ x ∂μ) = ∫ x, w x * φ x ∂ν)
    {f : E d → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ x, u x * partialDeriv i f x ∂μ) + (∫ x, g x * f x ∂μ) = ∫ x, w x * f x ∂ν := by
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hr (k) : 0 < r k := by unfold r; positivity
  let B (k : ℕ) : ContDiffBump (0 : E d) := ⟨r k / 2, r k, half_pos (hr k), half_lt_self (hr k)⟩
  have hlim : Tendsto (fun k => (B k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd := hf.continuous_fderiv one_ne_zero
  let e : E d := EuclideanSpace.single i 1
  have hp : Continuous (partialDeriv i f) := hd.clm_apply (continuous_const (y := e))
  have h₁ := tendsto_weighted hu hp (hc.fderiv_apply ℝ e) hlim
  have h₂ := tendsto_weighted hg hf.continuous hc hlim
  have h₃ := tendsto_weighted hw hf.continuous hc hlim
  refine tendsto_nhds_unique (h₁.add h₂) (h₃.congr' (Eventually.of_forall fun k => ?_))
  let K := (B k).normed volume
  have hK := (B k).continuous_normed (μ := volume)
  have he : partialDeriv i (K ⋆[lsmul ℝ ℝ] f) = K ⋆[lsmul ℝ ℝ] partialDeriv i f := by
    funext x
    rw [partialDeriv, (hc.hasFDerivAt_convolution_right _ hK.locallyIntegrable hf x).fderiv,
      convolution_precompR_apply _ hK.locallyIntegrable (hc.fderiv ℝ) hd]
    rfl
  rw [← ht _ ⟨(B k).hasCompactSupport_normed.contDiff_convolution_left _ (B k).contDiff_normed
    hf.continuous.locallyIntegrable, (B k).hasCompactSupport_normed.convolution _ hc,
    subset_univ _⟩, he]

/-- For integrable densities `u, gᵢ` with integrable boundary fluxes `wᵢ`, testing each coordinate
with `bᵢ η` expresses the boundary integral of `w η` by volume integrals, provided
`∑ wᵢ bᵢ = w` almost everywhere on the boundary. Here `bᵢ` are `C¹`, `η` is compact smooth,
and the flux identities are assumed only for compact smooth tests. -/
public theorem boundary_eq_volume {u w : E d → ℝ} {g W b : Fin d → E d → ℝ}
    (hu : Integrable u μ) (hg : ∀ i, Integrable (g i) μ) (hW : ∀ i, Integrable (W i) ν)
    (hb : ∀ i, ContDiff ℝ 1 (b i)) (hw : ∀ᵐ x ∂ν, ∑ i, W i x * b i x = w x)
    (ht : ∀ i φ, IsTestFunctionOn univ φ →
      (∫ x, u x * partialDeriv i φ x ∂μ) + (∫ x, g i x * φ x ∂μ) = ∫ x, W i x * φ x ∂ν)
    {η : E d → ℝ} (hη : IsTestFunctionOn univ η) :
    (∫ x, w x * η x ∂ν) = ∑ i, ((∫ x, u x * (b i x * partialDeriv i η x +
      η x * partialDeriv i (b i) x) ∂μ) + ∫ x, g i x * (b i x * η x) ∂μ) := by
  have hint (i) : Integrable (fun x => W i x * (b i x * η x)) ν := by
    have hbη := (hb i).continuous.mul hη.1.continuous
    obtain ⟨c, hc⟩ := hη.2.1.mul_left.exists_bound_of_continuous hbη
    exact (hW i).mul_bdd hbη.aestronglyMeasurable (Eventually.of_forall hc)
  have he (i) := test_contDiff_one i hu (hg i) (hW i) (ht i)
    ((hb i).mul (hη.1.of_le (by simp))) hη.2.1.mul_left
  calc
    _ = ∫ x, ∑ i, W i x * (b i x * η x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      simp only [← hx, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hint i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← he i]
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      change u x * fderiv ℝ (b i * η) x (EuclideanSpace.single i 1) = _
      rw [fderiv_mul ((hb i).differentiable one_ne_zero x) (hη.1.differentiable (by simp) x)]
      rfl

/-- A homogeneous identity pairing square-integrable coefficients with every compact smooth
test and its first partials holds for any simultaneous `L²` limits of tests and partials.
The measure must be finite on compact sets. -/
public theorem test_limit [IsFiniteMeasureOnCompacts μ] {u v : E d → ℝ}
    {g D : Fin d → E d → ℝ} (hu : MemLp u 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ht : ∀ φ, IsTestFunctionOn univ φ →
      (∫ x, u x * φ x ∂μ) + (∑ i, ∫ x, g i x * partialDeriv i φ x ∂μ) = 0)
    (hv : MemLp v 2 μ) (hD : ∀ i, MemLp (D i) 2 μ) {φ : ℕ → E d → ℝ}
    (hφ : ∀ k, IsTestFunctionOn univ (φ k))
    (ha : Tendsto (fun k => eLpNorm (φ k - v) 2 μ) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (φ k) - D i) 2 μ) atTop (𝓝 0)) :
    (∫ x, u x * v x ∂μ) + (∑ i, ∫ x, g i x * D i x ∂μ) = 0 := by
  have hval := ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm
    (fun _ => hu) (fun k => (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2.1)
    hu hv (by simp) ha
  have hgrad (i) : Tendsto (fun k => ∫ x, g i x * partialDeriv i (φ k) x ∂μ) atTop
      (𝓝 (∫ x, g i x * D i x ∂μ)) := by
    refine ProbabilityTheory.tendsto_integral_mul_of_tendsto_eLpNorm (fun _ => hg i)
      (fun k => ?_) (hg i) (hD i) (by simp) (hd i)
    exact (((hφ k).1.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport ((hφ k).2.1.fderiv_apply ℝ _)
  exact tendsto_nhds_unique (hval.add (tendsto_finsetSum _ (fun i _ => hgrad i)))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (ht _ (hφ k)).symm))

end MathlibExt.Analysis.PDE.RobinTrace
