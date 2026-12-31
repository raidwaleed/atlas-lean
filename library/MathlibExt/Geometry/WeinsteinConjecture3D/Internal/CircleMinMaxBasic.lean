/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMax
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleDeformation
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The circle action and the critical points at a level

Notation for the action of the circle on the second factor of a product, compactness and invariance
of the critical points at a level, and compactness of the parameter space of admissible families.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [InnerProductSpace ℝ U] in
/- Multiplying the second coordinate by a complex scalar of norm one preserves the product
norm. -/
theorem norm_phaseMul {z : ℂ} (hz : ‖z‖ = 1) (y : U × W) : ‖phaseMul z y‖ = ‖y‖ := by
  simp [phaseMul, Prod.norm_def, norm_smul, hz]

omit [InnerProductSpace ℝ U] in
/- Complex multiplication on the second coordinate commutes with subtraction. -/
theorem phaseMul_sub (z : ℂ) (y y' : U × W) :
    phaseMul z y - phaseMul z y' = phaseMul z (y - y') := by
  simp [phaseMul, smul_sub]

/- The critical points of `f` at the level `c`. -/
def critSet (f : U × W → ℝ) (c : ℝ) : Set (U × W) := {x | fderiv ℝ f x = 0 ∧ f x = c}

/- Under Cerami compactness, the critical points at the given level form a compact set. -/
theorem IsCeramiAt.isCompact_critSet {f : U × W → ℝ} {c : ℝ} (hf : Differentiable ℝ f)
    (hf' : Continuous (fderiv ℝ f)) (hC : IsCeramiAt f c) : IsCompact (critSet f c) := by
  refine IsSeqCompact.isCompact fun x hx ↦ ?_
  obtain ⟨y, φ, hφ, hy⟩ := hC x (by simp [(hx _).2])
    (by simp [(hx _).1, ContinuousLinearMap.opNorm_zero])
  have h1 : Tendsto (fun n ↦ fderiv ℝ f (x (φ n))) atTop (𝓝 (fderiv ℝ f y)) :=
    (hf'.tendsto y).comp hy
  have h2 : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f y)) := (hf.continuous.tendsto y).comp hy
  simp only [(hx _).1] at h1
  simp only [(hx _).2] at h2
  exact ⟨y, ⟨(tendsto_nhds_unique h1 tendsto_const_nhds), (tendsto_nhds_unique h2
    tendsto_const_nhds)⟩, φ, hφ, hy⟩

/- The critical points at a level of an invariant function are invariant. -/
theorem phaseMul_mem_critSet {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) {c : ℝ} {z : ℂ} (hz : ‖z‖ = 1)
    {x : U × W} (hx : x ∈ critSet f c) : phaseMul z x ∈ critSet f c := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  let L : U × W →L[ℝ] U × W :=
    (ContinuousLinearMap.id ℝ U).prodMap (z⁻¹ • ContinuousLinearMap.id ℝ W)
  have hL : ∀ y, L y = phaseMul z⁻¹ y := fun y ↦ rfl
  have h1 : f = f ∘ L := by
    funext y
    exact (hinv y.1 y.2 z⁻¹ (by rw [norm_inv, hz, inv_one])).symm
  have h2 : L (phaseMul z x) = x := by
    rw [hL]
    simp [phaseMul, smul_smul, inv_mul_cancel₀ hz0]
  refine ⟨?_, (hinv x.1 x.2 z hz).trans hx.2⟩
  have h3 : fderiv ℝ (f ∘ L) (phaseMul z x) = (fderiv ℝ f (L (phaseMul z x))).comp L := by
    rw [fderiv_comp _ (hf _) L.differentiableAt, L.fderiv]
  rw [← h1, h2, hx.1, ContinuousLinearMap.zero_comp] at h3
  exact h3

variable [FiniteDimensional ℝ U] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
/- The parameter space is compact. -/
theorem isCompact_paramSet (k : ℕ) : IsCompact (paramSet U k) :=
  (isCompact_closedBall 0 1).prod (isCompact_sphere 0 1)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
