/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Legendre transforms and hyperregular Lagrangians -/

open Bundle Set
open scoped Manifold ContDiff

namespace WantedExt.Physics

/-- A differential form expressed in an extended chart of a manifold without boundary. -/
public noncomputable def legendreFormInChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) (y : E) : ContinuousAlternatingMap ℝ E ℝ (Fin k) :=
  (α ((extChartAt I x).symm y)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)

/-- Smoothness of a differential form in the charts of a manifold without boundary. -/
public def legendreSmoothForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (legendreFormInChart I α x) (extChartAt I x).target

/-- Exterior differentiation on a manifold without boundary, transported from a chart back to
its tangent space. The boundaryless model gives open chart targets for ambient differentiation. -/
public noncomputable def legendreExteriorDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x : M) : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
  (extDeriv (legendreFormInChart I α x) (extChartAt I x x)).compContinuousLinearMap
    ((NormedSpace.fromTangentSpace (extChartAt I x x)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x))

/-- A smooth, closed, nondegenerate two-form on a manifold without boundary. -/
public def legendreSymplecticForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (form : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin 2)) : Prop :=
  legendreSmoothForm I form ∧ (∀ x, legendreExteriorDerivative I form x = 0) ∧
    ∀ (x : M) (u : TangentSpace I x), (∀ v, form x ![u, v] = 0) → u = 0

section FormHelpers

private lemma compCLM_comp {E₁ E₂ E₃ F : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [AddCommGroup E₃] [Module ℝ E₃] [TopologicalSpace E₃]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {ι : Type*}
    (α : ContinuousAlternatingMap ℝ E₃ F ι) (L₂ : E₂ →L[ℝ] E₃) (L₁ : E₁ →L[ℝ] E₂) :
    (α.compContinuousLinearMap L₂).compContinuousLinearMap L₁ =
      α.compContinuousLinearMap (L₂.comp L₁) := by
  ext v; rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (J : ModelWithCorners ℝ F H') [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Chart-change formula for `legendreFormInChart`: pulling back a form expressed in chart `x₁`
along the transition map `φ = extChartAt I x₁ ∘ (extChartAt I x₀).symm` recovers its expression
in chart `x₀`. -/
private lemma legendreFormInChart_comp {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (x₀ x₁ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hz : (extChartAt I x₀).symm y ∈ (extChartAt I x₁).source) :
    let φ : E → E := extChartAt I x₁ ∘ (extChartAt I x₀).symm
    legendreFormInChart I α x₀ y =
      (legendreFormInChart I α x₁ (φ y)).compContinuousLinearMap (fderiv ℝ φ y) := by
  intro φ
  set z : M := (extChartAt I x₀).symm y
  have hφ_y : (extChartAt I x₁).symm (φ y) = z := (extChartAt I x₁).left_inv hz
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x₀) |>.mdifferentiableOn
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
  have h2 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₁) z :=
    (contMDiffAt_extChartAt' (I := I) (n := ∞) (x := x₁)
      (by rwa [← extChartAt_source I])).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₁).symm (φ y) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x₁) |>.mdifferentiableOn
      (by simp)).mdifferentiableAt
      ((isOpen_extChartAt_target x₁).mem_nhds ((extChartAt I x₁).map_source hz))
  have hcomp_id : (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (extChartAt I x₁ z)).comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) z) = ContinuousLinearMap.id ℝ (TangentSpace I z) := by
    have h3' : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₁).symm (extChartAt I x₁ z) := h3
    have hc := mfderiv_comp z h3' h2
    have hev : (extChartAt I x₁).symm ∘ extChartAt I x₁ =ᶠ[nhds z] id := by
      filter_upwards [(isOpen_extChartAt_source x₁).mem_nhds hz] with w hw
      exact (extChartAt I x₁).left_inv hw
    have hid : mfderiv I I ((extChartAt I x₁).symm ∘ extChartAt I x₁) z =
        ContinuousLinearMap.id ℝ (TangentSpace I z) := by
      rw [hev.mfderiv_eq, mfderiv_id]
      ext v; rfl
    ext v
    have h1v := congrArg (fun L => L v) hc
    have h2v := congrArg (fun L => L v) hid
    exact h1v.symm.trans h2v
  have hmf_φ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y =
      (NormedSpace.fromTangentSpace (φ y)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ φ y).comp (NormedSpace.fromTangentSpace y).toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv]
  have hmf_comp : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) z).comp
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y :=
    (mfderiv_comp y h2 h1).symm
  dsimp only [legendreFormInChart]
  rw [compCLM_comp]
  have hlin : ∀ u : E,
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) ((NormedSpace.fromTangentSpace y).symm u) =
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (φ y))
          ((NormedSpace.fromTangentSpace (φ y)).symm (fderiv ℝ φ y u)) := by
    intro u
    set w := (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) ((NormedSpace.fromTangentSpace y).symm u)
    have hw1 : (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (extChartAt I x₁ z))
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) z) w) = w :=
      congrArg (fun L => L w) hcomp_id
    have hw2 : (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) z) w =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y) ((NormedSpace.fromTangentSpace y).symm u) :=
      congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm u)) hmf_comp
    have hw3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y) ((NormedSpace.fromTangentSpace y).symm u) =
        (NormedSpace.fromTangentSpace (φ y)).symm (fderiv ℝ φ y u) := by
      rw [hmf_φ]
      change (NormedSpace.fromTangentSpace (φ y)).symm
        (fderiv ℝ φ y ((NormedSpace.fromTangentSpace y)
          ((NormedSpace.fromTangentSpace y).symm u))) = _
      simp
    rw [← hw1, hw2, hw3]
    rfl
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hfn : (fun i => (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
      ((NormedSpace.fromTangentSpace y).symm (v i))) =
      (fun i => (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (φ y))
        ((NormedSpace.fromTangentSpace (φ y)).symm (fderiv ℝ φ y (v i)))) :=
    funext fun i => hlin (v i)
  change α z (fun i => (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
      ((NormedSpace.fromTangentSpace y).symm (v i))) =
    α ((extChartAt I x₁).symm (φ y)) (fun i => (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (φ y))
      ((NormedSpace.fromTangentSpace (φ y)).symm (fderiv ℝ φ y (v i))))
  rw [hfn, hφ_y]

/-- Pullback of a differential form expressed in charts. -/
private lemma legendreFormInChart_pullback {k : ℕ}
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : (y : N) → ContinuousAlternatingMap ℝ (TangentSpace J y) ℝ (Fin k))
    (x₀ : M) (y₀ : N) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (hfy : f ((extChartAt I x₀).symm y) ∈ (extChartAt J y₀).source) :
    let f_loc : E → F := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm
    legendreFormInChart I
      (fun v => (α (f v)).compContinuousLinearMap (mfderiv I J f v)) x₀ y =
      (legendreFormInChart J α y₀ (f_loc y)).compContinuousLinearMap (fderiv ℝ f_loc y) := by
  intro f_loc
  set z : M := (extChartAt I x₀).symm y
  have hf_inv : (extChartAt J y₀).symm (f_loc y) = f z := (extChartAt J y₀).left_inv hfy
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x₀) |>.mdifferentiableOn
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
  have h2 : MDifferentiableAt I J f z := (hf.mdifferentiable (by simp)) z
  have h3 : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J y₀) (f z) :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) (x := y₀)
      (by rwa [← extChartAt_source J])).mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, F) J (extChartAt J y₀).symm (f_loc y) :=
    (contMDiffOn_extChartAt_symm (I := J) (n := ∞) (x := y₀) |>.mdifferentiableOn
      (by simp)).mdifferentiableAt
      ((isOpen_extChartAt_target y₀).mem_nhds ((extChartAt J y₀).map_source hfy))
  have hcomp_id : (mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (extChartAt J y₀ (f z))).comp
      (mfderiv J 𝓘(ℝ, F) (extChartAt J y₀) (f z)) =
      ContinuousLinearMap.id ℝ (TangentSpace J (f z)) := by
    have h4' : MDifferentiableAt 𝓘(ℝ, F) J (extChartAt J y₀).symm (extChartAt J y₀ (f z)) := h4
    have hc := mfderiv_comp (f z) h4' h3
    have hev : (extChartAt J y₀).symm ∘ extChartAt J y₀ =ᶠ[nhds (f z)] id := by
      filter_upwards [(isOpen_extChartAt_source y₀).mem_nhds hfy] with w hw
      exact (extChartAt J y₀).left_inv hw
    have hid : mfderiv J J ((extChartAt J y₀).symm ∘ extChartAt J y₀) (f z) =
        ContinuousLinearMap.id ℝ (TangentSpace J (f z)) := by
      rw [hev.mfderiv_eq, mfderiv_id]
      ext v; rfl
    ext v
    have h1v := congrArg (fun L => L v) hc
    have h2v := congrArg (fun L => L v) hid
    exact h1v.symm.trans h2v
  have hmf_floc : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y =
      (NormedSpace.fromTangentSpace (f_loc y)).symm.toContinuousLinearMap.comp
        ((fderiv ℝ f_loc y).comp (NormedSpace.fromTangentSpace y).toContinuousLinearMap) := by
    rw [mfderiv_eq_fderiv]
  have hmf_comp : (mfderiv J 𝓘(ℝ, F) (extChartAt J y₀) (f z)).comp
      ((mfderiv I J f z).comp (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y := by
    have hc1 := mfderiv_comp y h2 h1
    have hc2 := mfderiv_comp y h3 (h2.comp y h1)
    rw [hc1] at hc2
    exact hc2.symm
  dsimp only [legendreFormInChart]
  rw [compCLM_comp, compCLM_comp]
  have hlin : ∀ u : E,
      (mfderiv I J f z) ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
        ((NormedSpace.fromTangentSpace y).symm u)) =
      (mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (f_loc y))
        ((NormedSpace.fromTangentSpace (f_loc y)).symm (fderiv ℝ f_loc y u)) := by
    intro u
    set w := (mfderiv I J f z) ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
      ((NormedSpace.fromTangentSpace y).symm u))
    have hw1 : (mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (extChartAt J y₀ (f z)))
        ((mfderiv J 𝓘(ℝ, F) (extChartAt J y₀) (f z)) w) = w :=
      congrArg (fun L => L w) hcomp_id
    have hw2 : (mfderiv J 𝓘(ℝ, F) (extChartAt J y₀) (f z)) w =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y) ((NormedSpace.fromTangentSpace y).symm u) :=
      congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm u)) hmf_comp
    have hw3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y) ((NormedSpace.fromTangentSpace y).symm u) =
        (NormedSpace.fromTangentSpace (f_loc y)).symm (fderiv ℝ f_loc y u) := by
      rw [hmf_floc]
      change (NormedSpace.fromTangentSpace (f_loc y)).symm
        (fderiv ℝ f_loc y ((NormedSpace.fromTangentSpace y)
          ((NormedSpace.fromTangentSpace y).symm u))) = _
      simp
    rw [← hw1, hw2, hw3]
    rfl
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hfn : (fun i => (mfderiv I J f z) ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
      ((NormedSpace.fromTangentSpace y).symm (v i)))) =
      (fun i => (mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (f_loc y))
        ((NormedSpace.fromTangentSpace (f_loc y)).symm (fderiv ℝ f_loc y (v i)))) :=
    funext fun i => hlin (v i)
  change α (f z) (fun i => (mfderiv I J f z) ((mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
      ((NormedSpace.fromTangentSpace y).symm (v i)))) =
    α ((extChartAt J y₀).symm (f_loc y))
      (fun i => (mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (f_loc y))
        ((NormedSpace.fromTangentSpace (f_loc y)).symm (fderiv ℝ f_loc y (v i))))
  rw [hfn, hf_inv]

/-- Smoothness of a pulled-back 1-form. -/
private lemma legendreSmoothForm_pullback_one
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : (y : N) → ContinuousAlternatingMap ℝ (TangentSpace J y) ℝ (Fin 1))
    (hα : legendreSmoothForm J α) :
    legendreSmoothForm I (fun v => (α (f v)).compContinuousLinearMap (mfderiv I J f v)) := by
  intro x₀ y hy
  set z : M := (extChartAt I x₀).symm y
  set y₀ : N := f z
  let f_loc : E → F := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm
  have hU_open : IsOpen ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source)) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀)
      ((isOpen_extChartAt_source y₀).preimage hf.continuous)
  have hy_U : y ∈ (extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source) :=
    ⟨hy, mem_extChartAt_source y₀⟩
  have hfloc_cd : ContDiffAt ℝ ∞ f_loc y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm y :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
    have h2 : ContMDiffAt I J ∞ f z := hf z
    have h3 : ContMDiffAt J 𝓘(ℝ, F) ∞ (extChartAt J y₀) y₀ :=
      contMDiffAt_extChartAt (I := J) (x := y₀)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  have hα_cd : ContDiffAt ℝ ∞ (legendreFormInChart J α y₀) (f_loc y) :=
    (hα y₀).contDiffAt ((isOpen_extChartAt_target y₀).mem_nhds
      ((extChartAt J y₀).map_source (mem_extChartAt_source y₀)))
  have hpull1_bilin : IsBoundedBilinearMap ℝ
      (fun p : (F [⋀^Fin 1]→L[ℝ] ℝ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) :=
    { add_left := fun β₁ β₂ L => by ext v; rfl
      smul_left := fun c β L => by ext v; rfl
      add_right := fun β L₁ L₂ => by
        ext v
        change β (fun i => (L₁ + L₂) (v i)) = β (fun i => L₁ (v i)) + β (fun i => L₂ (v i))
        have hvec : (fun i : Fin 1 => (L₁ + L₂) (v i)) =
            Function.update (fun i : Fin 1 => L₁ (v i)) 0 (L₁ (v 0) + L₂ (v 0)) := by
          funext i; fin_cases i; simp
        rw [hvec, β.map_update_add]
        congr 1
        · exact congrArg β (funext fun i => by fin_cases i; simp)
        · exact congrArg β (funext fun i => by fin_cases i; simp)
      smul_right := fun c β L => by
        ext v
        change β (fun i => (c • L) (v i)) = c • β (fun i => L (v i))
        have hvec : (fun i : Fin 1 => (c • L) (v i)) =
            Function.update (fun i : Fin 1 => L (v i)) 0 (c • L (v 0)) := by
          funext i; fin_cases i; simp
        rw [hvec, β.map_update_smul]
        exact congrArg (c • ·) (congrArg β (funext fun i => by fin_cases i; simp))
      bound := ⟨1, zero_lt_one, fun β L => by
        refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
        simp only [Fin.prod_univ_one, one_mul]
        calc ‖(β.compContinuousLinearMap L) v‖
            ≤ ‖β‖ * ∏ i : Fin 1, ‖L (v i)‖ := β.le_opNorm _
          _ = ‖β‖ * ‖L (v 0)‖ := by simp
          _ ≤ ‖β‖ * (‖L‖ * ‖v 0‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
          _ = ‖β‖ * ‖L‖ * ‖v 0‖ := by ring⟩ }
  have hcomp_cd : ContDiffAt ℝ ∞
      (fun w => (legendreFormInChart J α y₀ (f_loc w)).compContinuousLinearMap
        (fderiv ℝ f_loc w)) y :=
    hpull1_bilin.contDiff.contDiffAt.comp y
      ((hα_cd.comp y hfloc_cd).prodMk (hfloc_cd.fderiv_right (by simp)))
  exact (hcomp_cd.congr_of_eventuallyEq (by
    filter_upwards [hU_open.mem_nhds hy_U] with w hw
    exact legendreFormInChart_pullback I J f hf α x₀ y₀ hw.1 hw.2)).contDiffWithinAt

/-- Smoothness of a pulled-back 2-form. -/
private lemma legendreSmoothForm_pullback_two
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : (y : N) → ContinuousAlternatingMap ℝ (TangentSpace J y) ℝ (Fin 2))
    (hα : legendreSmoothForm J α) :
    legendreSmoothForm I (fun v => (α (f v)).compContinuousLinearMap (mfderiv I J f v)) := by
  intro x₀ y hy
  set z : M := (extChartAt I x₀).symm y
  set y₀ : N := f z
  let f_loc : E → F := extChartAt J y₀ ∘ f ∘ (extChartAt I x₀).symm
  have hU_open : IsOpen ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source)) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀)
      ((isOpen_extChartAt_source y₀).preimage hf.continuous)
  have hy_U : y ∈ (extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source) :=
    ⟨hy, mem_extChartAt_source y₀⟩
  have hfloc_cd : ContDiffAt ℝ ∞ f_loc y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm y :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hy)
    have h2 : ContMDiffAt I J ∞ f z := hf z
    have h3 : ContMDiffAt J 𝓘(ℝ, F) ∞ (extChartAt J y₀) y₀ :=
      contMDiffAt_extChartAt (I := J) (x := y₀)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  have hα_cd : ContDiffAt ℝ ∞ (legendreFormInChart J α y₀) (f_loc y) :=
    (hα y₀).contDiffAt ((isOpen_extChartAt_target y₀).mem_nhds
      ((extChartAt J y₀).map_source (mem_extChartAt_source y₀)))
  -- Express `β.compContinuousLinearMap L` via `ContinuousLinearMap.compL` on `E →L[ℝ] (E →L[ℝ] ℝ)`.
  let toBilin_row (β : F [⋀^Fin 2]→L[ℝ] ℝ) (x : F) : F →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun y => β ![x, y]
        map_add' := fun y₁ y₂ => by
          have h : ![x, y₁ + y₂] = Function.update ![x, y₁] 1 (y₁ + y₂) := by
            funext i; fin_cases i <;> simp
          rw [h, β.map_update_add]
          congr 1
          · exact congrArg β (funext fun i => by fin_cases i <;> simp)
          · exact congrArg β (funext fun i => by fin_cases i <;> simp)
        map_smul' := fun c y => by
          have h : ![x, c • y] = Function.update ![x, y] 1 (c • y) := by
            funext i; fin_cases i <;> simp
          rw [h, β.map_update_smul]
          exact congrArg (c • ·) (congrArg β (funext fun i => by fin_cases i <;> simp)) }
      (‖β‖ * ‖x‖) fun y => by
        calc ‖β ![x, y]‖
            ≤ ‖β‖ * ∏ i : Fin 2, ‖![x, y] i‖ := β.le_opNorm _
          _ = ‖β‖ * ‖x‖ * ‖y‖ := by simp [Fin.prod_univ_two, mul_assoc]
  let toBilin_fun (β : F [⋀^Fin 2]→L[ℝ] ℝ) : F →L[ℝ] (F →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := toBilin_row β
        map_add' := fun x₁ x₂ => by
          ext y
          have h : ![x₁ + x₂, y] = Function.update ![x₁, y] 0 (x₁ + x₂) := by
            funext i; fin_cases i <;> simp
          change β ![x₁ + x₂, y] = β ![x₁, y] + β ![x₂, y]
          rw [h, β.map_update_add]
          congr 1
          · exact congrArg β (funext fun i => by fin_cases i <;> simp)
          · exact congrArg β (funext fun i => by fin_cases i <;> simp)
        map_smul' := fun c x => by
          ext y
          have h : ![c • x, y] = Function.update ![x, y] 0 (c • x) := by
            funext i; fin_cases i <;> simp
          change β ![c • x, y] = c • β ![x, y]
          rw [h, β.map_update_smul]
          exact congrArg (c • ·) (congrArg β (funext fun i => by fin_cases i <;> simp)) }
      ‖β‖ fun x => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        calc ‖β ![x, y]‖
            ≤ ‖β‖ * ∏ i : Fin 2, ‖![x, y] i‖ := β.le_opNorm _
          _ = ‖β‖ * ‖x‖ * ‖y‖ := by simp [Fin.prod_univ_two, mul_assoc]
  have htoBilin_cd : ContDiff ℝ ∞ toBilin_fun :=
    IsBoundedLinearMap.contDiff
      { map_add := fun β₁ β₂ => by ext x y; rfl
        map_smul := fun c β => by ext x y; rfl
        bound := ⟨1, zero_lt_one, fun β => by
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg β))
            fun x => ?_
          refine ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg β)) (norm_nonneg x)) fun y => ?_
          change ‖β ![x, y]‖ ≤ 1 * ‖β‖ * ‖x‖ * ‖y‖
          calc ‖β ![x, y]‖
              ≤ ‖β‖ * ∏ i : Fin 2, ‖![x, y] i‖ := β.le_opNorm _
            _ = 1 * ‖β‖ * ‖x‖ * ‖y‖ := by simp [Fin.prod_univ_two]; ring⟩ }
  have hL : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f_loc w) y := hfloc_cd.fderiv_right (by simp)
  have hβ : ContDiffAt ℝ ∞ (fun w => toBilin_fun (legendreFormInChart J α y₀ (f_loc w))) y :=
    htoBilin_cd.contDiffAt.comp y (hα_cd.comp y hfloc_cd)
  -- `w ↦ (x ↦ (y ↦ β_w ![L_w x, L_w y]))` = `compL (postComp L_w) (compL β_w L_w)`.
  have hstep1 : ContDiffAt ℝ ∞
      (fun w => (toBilin_fun (legendreFormInChart J α y₀ (f_loc w))).comp (fderiv ℝ f_loc w)) y :=
    hβ.clm_comp hL
  have hpost_cd : ContDiff ℝ ∞ (fun L : E →L[ℝ] F => (ContinuousLinearMap.compL ℝ E F ℝ).flip L) :=
    IsBoundedLinearMap.contDiff
      { map_add := fun L₁ L₂ => by ext φ v; simp
        map_smul := fun c L => by ext φ v; simp
        bound := ⟨1, zero_lt_one, fun L => by
          refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg L))
            fun φ => ?_
          refine ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (mul_nonneg zero_le_one (norm_nonneg L)) (norm_nonneg φ)) fun v => ?_
          calc ‖φ (L v)‖
              ≤ ‖φ‖ * ‖L v‖ := φ.le_opNorm _
            _ ≤ ‖φ‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
            _ = 1 * ‖L‖ * ‖φ‖ * ‖v‖ := by ring⟩ }
  have hpost : ContDiffAt ℝ ∞
      (fun w => (ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ f_loc w)) y :=
    hpost_cd.contDiffAt.comp y hL
  have hbilin : ContDiffAt ℝ ∞
      (fun w => ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ f_loc w)).comp
        ((toBilin_fun (legendreFormInChart J α y₀ (f_loc w))).comp (fderiv ℝ f_loc w))) y :=
    hpost.clm_comp hstep1
  let alt2 (B : E →L[ℝ] (E →L[ℝ] ℝ)) : E [⋀^Fin 2]→L[ℝ] ℝ :=
    AlternatingMap.mkContinuous
      { toFun := fun v => (B (v 0) (v 1) - B (v 1) (v 0)) / 2
        map_update_add' := fun v i x₁ x₂ => by
          fin_cases i
          · change (B (Function.update v 0 (x₁ + x₂) 0) (Function.update v 0 (x₁ + x₂) 1) -
              B (Function.update v 0 (x₁ + x₂) 1) (Function.update v 0 (x₁ + x₂) 0)) / 2 =
              (B (Function.update v 0 x₁ 0) (Function.update v 0 x₁ 1) -
                B (Function.update v 0 x₁ 1) (Function.update v 0 x₁ 0)) / 2 +
              (B (Function.update v 0 x₂ 0) (Function.update v 0 x₂ 1) -
                B (Function.update v 0 x₂ 1) (Function.update v 0 x₂ 0)) / 2
            simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
              map_add, add_apply]
            ring
          · change (B (Function.update v 1 (x₁ + x₂) 0) (Function.update v 1 (x₁ + x₂) 1) -
              B (Function.update v 1 (x₁ + x₂) 1) (Function.update v 1 (x₁ + x₂) 0)) / 2 =
              (B (Function.update v 1 x₁ 0) (Function.update v 1 x₁ 1) -
                B (Function.update v 1 x₁ 1) (Function.update v 1 x₁ 0)) / 2 +
              (B (Function.update v 1 x₂ 0) (Function.update v 1 x₂ 1) -
                B (Function.update v 1 x₂ 1) (Function.update v 1 x₂ 0)) / 2
            simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one,
              map_add, add_apply]
            ring
        map_update_smul' := fun v i c x => by
          fin_cases i
          · change (B (Function.update v 0 (c • x) 0) (Function.update v 0 (c • x) 1) -
              B (Function.update v 0 (c • x) 1) (Function.update v 0 (c • x) 0)) / 2 =
              c * ((B (Function.update v 0 x 0) (Function.update v 0 x 1) -
                B (Function.update v 0 x 1) (Function.update v 0 x 0)) / 2)
            simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm,
              map_smul, smul_apply, smul_eq_mul]
            ring
          · change (B (Function.update v 1 (c • x) 0) (Function.update v 1 (c • x) 1) -
              B (Function.update v 1 (c • x) 1) (Function.update v 1 (c • x) 0)) / 2 =
              c * ((B (Function.update v 1 x 0) (Function.update v 1 x 1) -
                B (Function.update v 1 x 1) (Function.update v 1 x 0)) / 2)
            simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one,
              map_smul, smul_apply, smul_eq_mul]
            ring
        map_eq_zero_of_eq' := fun v i j hv hij => by
          fin_cases i <;> fin_cases j <;> simp_all }
      ‖B‖ fun v => by
        have h01 : ‖B (v 0) (v 1)‖ ≤ ‖B‖ * ‖v 0‖ * ‖v 1‖ :=
          ((B (v 0)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
        have h10 : ‖B (v 1) (v 0)‖ ≤ ‖B‖ * ‖v 1‖ * ‖v 0‖ :=
          ((B (v 1)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
        change ‖(B (v 0) (v 1) - B (v 1) (v 0)) / 2‖ ≤ ‖B‖ * ∏ i, ‖v i‖
        rw [Real.norm_eq_abs, abs_div, abs_two, div_le_iff₀ two_pos]
        calc |B (v 0) (v 1) - B (v 1) (v 0)|
            ≤ |B (v 0) (v 1)| + |B (v 1) (v 0)| := abs_sub _ _
          _ ≤ ‖B‖ * ‖v 0‖ * ‖v 1‖ + ‖B‖ * ‖v 1‖ * ‖v 0‖ := add_le_add h01 h10
          _ = ‖B‖ * (∏ i : Fin 2, ‖v i‖) * 2 := by simp [Fin.prod_univ_two]; ring
  have halt2_cd : ContDiff ℝ ∞ alt2 :=
    IsBoundedLinearMap.contDiff
      { map_add := fun B₁ B₂ => by
          ext v
          change ((B₁ + B₂) (v 0) (v 1) - (B₁ + B₂) (v 1) (v 0)) / 2 =
            (B₁ (v 0) (v 1) - B₁ (v 1) (v 0)) / 2 + (B₂ (v 0) (v 1) - B₂ (v 1) (v 0)) / 2
          simp only [add_apply]; ring
        map_smul := fun c B => by
          ext v
          change ((c • B) (v 0) (v 1) - (c • B) (v 1) (v 0)) / 2 =
            c * ((B (v 0) (v 1) - B (v 1) (v 0)) / 2)
          simp only [smul_apply, smul_eq_mul]; ring
        bound := ⟨1, zero_lt_one, fun B => by
          refine ContinuousAlternatingMap.opNorm_le_bound _
            (mul_nonneg zero_le_one (norm_nonneg B)) fun v => ?_
          have h01 : ‖B (v 0) (v 1)‖ ≤ ‖B‖ * ‖v 0‖ * ‖v 1‖ :=
            ((B (v 0)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
          have h10 : ‖B (v 1) (v 0)‖ ≤ ‖B‖ * ‖v 1‖ * ‖v 0‖ :=
            ((B (v 1)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
          change ‖(B (v 0) (v 1) - B (v 1) (v 0)) / 2‖ ≤ 1 * ‖B‖ * ∏ i : Fin 2, ‖v i‖
          rw [Real.norm_eq_abs, abs_div, abs_two, div_le_iff₀ two_pos]
          calc |B (v 0) (v 1) - B (v 1) (v 0)|
              ≤ |B (v 0) (v 1)| + |B (v 1) (v 0)| := abs_sub _ _
            _ ≤ ‖B‖ * ‖v 0‖ * ‖v 1‖ + ‖B‖ * ‖v 1‖ * ‖v 0‖ := add_le_add h01 h10
            _ = 1 * ‖B‖ * (∏ i : Fin 2, ‖v i‖) * 2 := by simp [Fin.prod_univ_two]; ring⟩ }
  have halt : ContDiffAt ℝ ∞
      (fun w => alt2 (((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ f_loc w)).comp
        ((toBilin_fun (legendreFormInChart J α y₀ (f_loc w))).comp (fderiv ℝ f_loc w)))) y :=
    halt2_cd.contDiffAt.comp y hbilin
  have hcomp_cd : ContDiffAt ℝ ∞
      (fun w => (legendreFormInChart J α y₀ (f_loc w)).compContinuousLinearMap
        (fderiv ℝ f_loc w)) y := by
    refine halt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    ext v
    change legendreFormInChart J α y₀ (f_loc w) (fun i => fderiv ℝ f_loc w (v i)) =
      (legendreFormInChart J α y₀ (f_loc w) ![fderiv ℝ f_loc w (v 0), fderiv ℝ f_loc w (v 1)] -
        legendreFormInChart J α y₀ (f_loc w) ![fderiv ℝ f_loc w (v 1), fderiv ℝ f_loc w (v 0)]) / 2
    have hv_eq : (fun i : Fin 2 => fderiv ℝ f_loc w (v i)) =
        ![fderiv ℝ f_loc w (v 0), fderiv ℝ f_loc w (v 1)] := by
      funext i; fin_cases i <;> rfl
    have hswap : legendreFormInChart J α y₀ (f_loc w)
        ![fderiv ℝ f_loc w (v 1), fderiv ℝ f_loc w (v 0)] =
        -legendreFormInChart J α y₀ (f_loc w)
          ![fderiv ℝ f_loc w (v 0), fderiv ℝ f_loc w (v 1)] := by
      have hvec : ![fderiv ℝ f_loc w (v 1), fderiv ℝ f_loc w (v 0)] =
          ![fderiv ℝ f_loc w (v 0), fderiv ℝ f_loc w (v 1)] ∘ Equiv.swap (0 : Fin 2) 1 := by
        funext i; fin_cases i <;> simp
      rw [hvec]
      exact (legendreFormInChart J α y₀ (f_loc w)).map_swap
        ![fderiv ℝ f_loc w (v 0), fderiv ℝ f_loc w (v 1)] (show (0 : Fin 2) ≠ 1 by decide)
    rw [hv_eq, hswap]; ring
  exact (hcomp_cd.congr_of_eventuallyEq (by
    filter_upwards [hU_open.mem_nhds hy_U] with w hw
    exact legendreFormInChart_pullback I J f hf α x₀ y₀ hw.1 hw.2)).contDiffWithinAt

/-- Exterior differentiation commutes with pullback of smooth forms. -/
private lemma legendreExteriorDerivative_pullback {k : ℕ}
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : (y : N) → ContinuousAlternatingMap ℝ (TangentSpace J y) ℝ (Fin k))
    (hα : legendreSmoothForm J α) (x : M) :
    legendreExteriorDerivative I
      (fun v => (α (f v)).compContinuousLinearMap (mfderiv I J f v)) x =
      (legendreExteriorDerivative J α (f x)).compContinuousLinearMap (mfderiv I J f x) := by
  let f_loc : E → F := extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm
  set y : E := extChartAt I x x
  have hy : y ∈ (extChartAt I x).target := (extChartAt I x).map_source (mem_extChartAt_source x)
  have hfloc_y : f_loc y = extChartAt J (f x) (f x) := by
    simp [f_loc, y]
  have hU_open : IsOpen ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      ((isOpen_extChartAt_source (f x)).preimage hf.continuous)
  have hy_U : y ∈ (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt J (f x)).source) := by
    refine ⟨hy, ?_⟩
    simp [y]
  have hev : legendreFormInChart I
      (fun v => (α (f v)).compContinuousLinearMap (mfderiv I J f v)) x =ᶠ[nhds y]
      fun w => (legendreFormInChart J α (f x) (f_loc w)).compContinuousLinearMap
        (fderiv ℝ f_loc w) := by
    filter_upwards [hU_open.mem_nhds hy_U] with w hw
    exact legendreFormInChart_pullback I J f hf α x (f x) hw.1 hw.2
  have hfloc_cd : ContDiffAt ℝ ∞ f_loc y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)
    have h2 : ContMDiffAt I J ∞ f ((extChartAt I x).symm y) := hf _
    have h3 : ContMDiffAt J 𝓘(ℝ, F) ∞ (extChartAt J (f x)) (f ((extChartAt I x).symm y)) := by
      have hx_eq : (extChartAt I x).symm y = x :=
        (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
      rw [hx_eq]
      exact contMDiffAt_extChartAt (I := J) (x := f x)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  have hα_diff : DifferentiableAt ℝ (legendreFormInChart J α (f x)) (f_loc y) := by
    have hmem : f_loc y ∈ (extChartAt J (f x)).target := by
      rw [hfloc_y]
      exact (extChartAt J (f x)).map_source (mem_extChartAt_source (I := J) (f x))
    exact ((hα (f x)).contDiffAt
      ((isOpen_extChartAt_target (I := J) (f x)).mem_nhds hmem)).differentiableAt (by simp)
  have hext : extDeriv (legendreFormInChart I
      (fun v => (α (f v)).compContinuousLinearMap (mfderiv I J f v)) x) y =
      (extDeriv (legendreFormInChart J α (f x)) (f_loc y)).compContinuousLinearMap
        (fderiv ℝ f_loc y) := by
    rw [hev.extDeriv_eq, extDeriv_pullback hα_diff hfloc_cd (by simp)]
  -- Match linear maps at `x`.
  have hmf_floc : (fderiv ℝ f_loc y).comp
      ((NormedSpace.fromTangentSpace y).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x)) =
      ((NormedSpace.fromTangentSpace (f_loc y)).toContinuousLinearMap.comp
        (mfderiv J 𝓘(ℝ, F) (extChartAt J (f x)) (f x))).comp (mfderiv I J f x) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm y :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x) |>.mdifferentiableOn
        (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x).mem_nhds hy)
    have h2 : MDifferentiableAt I J f x := (hf.mdifferentiable (by simp)) x
    have h3 : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J (f x)) (f x) :=
      (contMDiffAt_extChartAt (I := J) (n := ∞) (x := f x)).mdifferentiableAt (by simp)
    have h4 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) x :=
      (contMDiffAt_extChartAt (I := I) (n := ∞) (x := x)).mdifferentiableAt (by simp)
    have hcomp_floc : ∀ u, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y) u =
        (mfderiv J 𝓘(ℝ, F) (extChartAt J (f x)) (f x))
          ((mfderiv I J f x) ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y) u)) := by
      intro u
      have hx_eq : (extChartAt I x).symm y = x :=
        (extChartAt I x).left_inv (mem_extChartAt_source (I := I) x)
      have h2' : MDifferentiableAt I J f ((extChartAt I x).symm y) := by rwa [hx_eq]
      have h3' : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J (f x))
          (f ((extChartAt I x).symm y)) := by
        rwa [hx_eq]
      have hc := mfderiv_comp y h3' (h2'.comp y h1)
      have hc2 := mfderiv_comp y h2' h1
      rw [hc2] at hc
      have hcu := congrArg (fun L => L u) hc
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y) u =
        (mfderiv J 𝓘(ℝ, F) (extChartAt J (f x)) (f ((extChartAt I x).symm y)))
          ((mfderiv I J f ((extChartAt I x).symm y))
            ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y) u)) at hcu
      rw [hx_eq] at hcu
      exact hcu
    have hcomp_id : ∀ v, (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y)
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) v) = v := by
      intro v
      have h1' : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) := h1
      have hc := mfderiv_comp x h1' h4
      have hev_id : (extChartAt I x).symm ∘ extChartAt I x =ᶠ[nhds x] id := by
        filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds
          (mem_extChartAt_source (I := I) x)] with w hw
        exact (extChartAt I x).left_inv hw
      have hid : mfderiv I I ((extChartAt I x).symm ∘ extChartAt I x) x =
          ContinuousLinearMap.id ℝ (TangentSpace I x) := by
        rw [hev_id.mfderiv_eq, mfderiv_id]
        ext w; rfl
      have h1v := congrArg (fun L => L v) hc
      have h2v := congrArg (fun L => L v) hid
      exact h1v.symm.trans h2v
    ext v
    have hmf_eq : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f_loc y) ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) v) =
        (mfderiv J 𝓘(ℝ, F) (extChartAt J (f x)) (f x)) ((mfderiv I J f x) v) := by
      rw [hcomp_floc, hcomp_id]
    rw [mfderiv_eq_fderiv] at hmf_eq
    have hres := congrArg (NormedSpace.fromTangentSpace (f_loc y)) hmf_eq
    change (NormedSpace.fromTangentSpace (f_loc y))
      ((NormedSpace.fromTangentSpace (f_loc y)).symm
        (fderiv ℝ f_loc y ((NormedSpace.fromTangentSpace y)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) v)))) =
      (NormedSpace.fromTangentSpace (f_loc y))
        ((mfderiv J 𝓘(ℝ, F) (extChartAt J (f x)) (f x)) ((mfderiv I J f x) v)) at hres
    change (fderiv ℝ f_loc y) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y)
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x) v)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f_loc y))
        ((mfderiv J 𝓘(ℝ, F) (extChartAt J (f x)) (f x)) ((mfderiv I J f x) v))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hres
    exact hres
  dsimp only [legendreExteriorDerivative]
  rw [hext, hfloc_y, compCLM_comp, compCLM_comp]
  rw [hfloc_y] at hmf_floc
  rw [hmf_floc]

/-- In any chart, `legendreExteriorDerivative` agrees with `extDeriv` of the chart expression. -/
private lemma legendreExteriorDerivative_inChart {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (hα : legendreSmoothForm I α) (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) :
    legendreFormInChart I (legendreExteriorDerivative I α) x y =
      extDeriv (legendreFormInChart I α x) y := by
  set z : M := (extChartAt I x).symm y
  let φ : E → E := extChartAt I z ∘ (extChartAt I x).symm
  have hU_open : IsOpen ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (extChartAt I z).source) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (isOpen_extChartAt_source z)
  have hy_U : y ∈ (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (extChartAt I z).source :=
    ⟨hy, mem_extChartAt_source z⟩
  have hev : legendreFormInChart I α x =ᶠ[nhds y]
      fun w => (legendreFormInChart I α z (φ w)).compContinuousLinearMap (fderiv ℝ φ w) := by
    filter_upwards [hU_open.mem_nhds hy_U] with w hw
    exact legendreFormInChart_comp I α x z hw.1 hw.2
  have hφ_cd : ContDiffAt ℝ ∞ φ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm y :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I z) z :=
      contMDiffAt_extChartAt (I := I) (x := z)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
  have hα_diff : DifferentiableAt ℝ (legendreFormInChart I α z) (φ y) :=
    ((hα z).contDiffAt ((isOpen_extChartAt_target z).mem_nhds
      ((extChartAt I z).map_source (mem_extChartAt_source z)))).differentiableAt (by simp)
  rw [hev.extDeriv_eq, extDeriv_pullback hα_diff hφ_cd (by simp)]
  dsimp only [legendreFormInChart, legendreExteriorDerivative]
  rw [compCLM_comp]
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := x) |>.mdifferentiableOn
      (by simp)).mdifferentiableAt ((isOpen_extChartAt_target x).mem_nhds hy)
  have h2 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I z) z :=
    (contMDiffAt_extChartAt (I := I) (n := ∞) (x := z)).mdifferentiableAt (by simp)
  have hlin : ((NormedSpace.fromTangentSpace (extChartAt I z z)).toContinuousLinearMap.comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I z) z)).comp
      ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) = fderiv ℝ φ y := by
    have hc : (mfderiv I 𝓘(ℝ, E) (extChartAt I z) z).comp
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y :=
      (mfderiv_comp y h2 h1).symm
    ext v
    have hcomp := congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm v)) hc
    rw [mfderiv_eq_fderiv] at hcomp
    have hres := congrArg (NormedSpace.fromTangentSpace (φ y)) hcomp
    change (NormedSpace.fromTangentSpace (φ y))
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I z) z)
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y) ((NormedSpace.fromTangentSpace y).symm v))) =
      (NormedSpace.fromTangentSpace (φ y))
        ((NormedSpace.fromTangentSpace (φ y)).symm
          (fderiv ℝ φ y ((NormedSpace.fromTangentSpace y)
            ((NormedSpace.fromTangentSpace y).symm v)))) at hres
    change (NormedSpace.fromTangentSpace (φ y))
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I z) z)
          ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y) ((NormedSpace.fromTangentSpace y).symm v))) =
      (fderiv ℝ φ y) v
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at hres
    exact hres
  change (extDeriv (legendreFormInChart I α z) (extChartAt I z z)).compContinuousLinearMap
      (((NormedSpace.fromTangentSpace (extChartAt I z z)).toContinuousLinearMap.comp
          (mfderiv I 𝓘(ℝ, E) (extChartAt I z) z)).comp
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).comp
          (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)) =
    (extDeriv (legendreFormInChart I α z) (φ y)).compContinuousLinearMap (fderiv ℝ φ y)
  rw [hlin]
  rfl

/-- Exterior derivative of a smooth form is smooth. -/
private lemma legendreSmoothForm_exteriorDerivative {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (hα : legendreSmoothForm I α) :
    legendreSmoothForm I (legendreExteriorDerivative I α) := by
  intro x
  have hcd : ContDiffOn ℝ ∞ (extDeriv (legendreFormInChart I α x)) (extChartAt I x).target := by
    intro y hy
    have hf : ContDiffAt ℝ ∞ (fderiv ℝ (legendreFormInChart I α x)) y :=
      ((hα x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hy)).fderiv_right (by simp)
    exact ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
      (n := k)).contDiff.contDiffAt.comp y hf).contDiffWithinAt
  exact hcd.congr fun y hy => legendreExteriorDerivative_inChart I α hα x hy

/-- `d(dα) = 0` for any smooth differential form `α`. -/
private lemma legendreExteriorDerivative_sq {k : ℕ}
    (α : (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k))
    (hα : legendreSmoothForm I α) (x : M) :
    legendreExteriorDerivative I (legendreExteriorDerivative I α) x = 0 := by
  set y : E := extChartAt I x x
  have hy : y ∈ (extChartAt I x).target := (extChartAt I x).map_source (mem_extChartAt_source x)
  have hev : legendreFormInChart I (legendreExteriorDerivative I α) x =ᶠ[nhds y]
      extDeriv (legendreFormInChart I α x) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy] with w hw
    exact legendreExteriorDerivative_inChart I α hα x hw
  have h0 : extDeriv (legendreFormInChart I (legendreExteriorDerivative I α) x) y = 0 := by
    rw [hev.extDeriv_eq]
    exact extDeriv_extDeriv_apply ((hα x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds hy))
      (by simp)
  dsimp only [legendreExteriorDerivative]
  rw [h0]
  ext v; simp

/-- Pullback of a symplectic form by a smooth local diffeomorphism is symplectic. -/
private lemma legendreSymplecticForm_pullback_of_isLocalDiffeomorph
    (f : M → N) (hf_loc : IsLocalDiffeomorph I J ∞ f)
    (form : (y : N) → ContinuousAlternatingMap ℝ (TangentSpace J y) ℝ (Fin 2))
    (hform : legendreSymplecticForm J form) :
    legendreSymplecticForm I
      (fun v => (form (f v)).compContinuousLinearMap (mfderiv I J f v)) := by
  have hf : ContMDiff I J ∞ f := fun x => (hf_loc x).contMDiffAt
  refine ⟨legendreSmoothForm_pullback_two I J f hf form hform.1, fun x => ?_, fun x u hu => ?_⟩
  · rw [legendreExteriorDerivative_pullback I J f hf form hform.1 x, hform.2.1 (f x)]
    ext v; simp
  · set e : TangentSpace I x ≃L[ℝ] TangentSpace J (f x) :=
      (hf_loc x).mfderivToContinuousLinearEquiv (by simp)
    have hfu : mfderiv I J f x u = 0 := by
      apply hform.2.2 (f x)
      intro w
      have h := hu (e.symm w)
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
      have hew : (mfderiv I J f x) (e.symm w) = w := by
        change e (e.symm w) = w
        exact e.apply_symm_apply w
      have hvec : (⇑(mfderiv I J f x) ∘ ![u, e.symm w]) = ![mfderiv I J f x u, w] := by
        ext i; fin_cases i <;> simp [hew]
      rwa [hvec] at h
    have h0 : e u = 0 := hfu
    exact e.injective (by simpa using h0)

end FormHelpers

section LegendreHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
private lemma extChartAt_TQ_symm_eq_symmL (v : TangentBundle 𝓘(ℝ, E) Q) {y : E × E}
    (hy : y ∈ (extChartAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) v).target) :
    let q := (extChartAt 𝓘(ℝ, E) v.proj).symm y.1
    (extChartAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) v).symm y =
      ⟨q, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) v.proj).symmL ℝ q y.2⟩ := by
  intro q
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) v.proj
  have hq : q ∈ T.baseSet := by
    rw [FiberBundle.extChartAt_target] at hy
    exact hy.1.2
  have hmem : (q, y.2) ∈ T.target := by
    rw [Trivialization.target_eq]
    exact ⟨hq, mem_univ _⟩
  rw [FiberBundle.extChartAt]
  change T.toPartialEquiv.symm (q, y.2) = ⟨q, T.symmL ℝ q y.2⟩
  have hproj : (T.toPartialEquiv.symm (q, y.2)).proj = q := T.proj_symm_apply hmem
  have hx : T.toPartialEquiv.symm (q, y.2) ∈ T.source := T.map_target hmem
  have hright : T (T.toPartialEquiv.symm (q, y.2)) = (q, y.2) := T.right_inv hmem
  have hval : T.symm (T.toPartialEquiv.symm (q, y.2)).proj
      (T (T.toPartialEquiv.symm (q, y.2))).2 = (T.toPartialEquiv.symm (q, y.2)).2 :=
    T.symm_apply_apply_mk hx _
  rw [hright] at hval
  rcases hx_def : T.toPartialEquiv.symm (q, y.2) with ⟨b, v'⟩
  rw [hx_def] at hproj hval
  dsimp only at hproj hval
  subst hproj
  refine TotalSpace.ext rfl ?_
  rw [Trivialization.symmL_apply _ hq]
  exact heq_of_eq hval.symm

omit [FiniteDimensional ℝ E] in
private lemma extChartAt_CQ_apply
    (p₀ z : TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Trivial Q ℝ q)) :
    extChartAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀ z =
      (extChartAt 𝓘(ℝ, E) p₀.proj z.proj,
        z.2.comp ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p₀.proj).symmL ℝ z.proj)) := by
  rw [FiberBundle.extChartAt]
  refine Prod.ext rfl ?_
  change ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) ℝ (Trivial Q ℝ)
      p₀.proj z.proj p₀.proj z.proj z.2 = _
  ext v
  simp [ContinuousLinearMap.inCoordinates, Trivialization.continuousLinearMapAt]

omit [FiniteDimensional ℝ E] in
private lemma extChartAt_CQ_symm_proj
    (p₀ : TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Trivial Q ℝ q))
    {y : E × (E →L[ℝ] ℝ)}
    (hy : y ∈ (extChartAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).target) :
    ((extChartAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, E →L[ℝ] ℝ)) p₀).symm y).proj =
      (extChartAt 𝓘(ℝ, E) p₀.proj).symm y.1 := by
  rw [FiberBundle.extChartAt_target] at hy
  have hq : (extChartAt 𝓘(ℝ, E) p₀.proj).symm y.1 ∈
      (trivializationAt (E →L[ℝ] ℝ)
        (fun q : Q => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Trivial Q ℝ q) p₀.proj).baseSet := hy.1.2
  rw [FiberBundle.extChartAt]
  have hmem : ((extChartAt 𝓘(ℝ, E) p₀.proj).symm y.1, y.2) ∈
      (trivializationAt (E →L[ℝ] ℝ)
        (fun q : Q => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Trivial Q ℝ q) p₀.proj).target := by
    rw [Trivialization.target_eq]
    exact ⟨hq, mem_univ _⟩
  exact (trivializationAt (E →L[ℝ] ℝ)
    (fun q : Q => TangentSpace 𝓘(ℝ, E) q →L[ℝ] Trivial Q ℝ q) p₀.proj).proj_symm_apply hmem

/-- A smooth map `f : M → N` between boundaryless manifolds whose chart expression at `x` has a
continuous linear equivalence as its Fréchet derivative is a local diffeomorphism at `x`. -/
private lemma isLocalDiffeomorphAt_of_fderiv_equiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f) (x : M₁)
    (e : E₁ ≃L[ℝ] E₂)
    (he : HasFDerivAt (extChartAt I₂ (f x) ∘ f ∘ (extChartAt I₁ x).symm)
      (e : E₁ →L[ℝ] E₂) (extChartAt I₁ x x)) :
    IsLocalDiffeomorphAt I₁ I₂ ∞ f x := by
  set y₀ : E₁ := extChartAt I₁ x x
  set f_loc : E₁ → E₂ := extChartAt I₂ (f x) ∘ f ∘ (extChartAt I₁ x).symm
  have hy₀ : y₀ ∈ (extChartAt I₁ x).target :=
    (extChartAt I₁ x).map_source (mem_extChartAt_source (I := I₁) x)
  have hfloc_y₀ : f_loc y₀ = extChartAt I₂ (f x) (f x) := by simp [f_loc, y₀]
  have hfloc_cd : ContDiffAt ℝ ∞ f_loc y₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, E₁) I₁ ∞ (extChartAt I₁ x).symm y₀ :=
      (contMDiffOn_extChartAt_symm (I := I₁) x).contMDiffAt
        ((isOpen_extChartAt_target (I := I₁) x).mem_nhds hy₀)
    have h2 : ContMDiffAt I₁ I₂ ∞ f ((extChartAt I₁ x).symm y₀) := hf _
    have h3 : ContMDiffAt I₂ 𝓘(ℝ, E₂) ∞ (extChartAt I₂ (f x)) (f ((extChartAt I₁ x).symm y₀)) := by
      have hx : (extChartAt I₁ x).symm y₀ = x :=
        (extChartAt I₁ x).left_inv (mem_extChartAt_source (I := I₁) x)
      rw [hx]
      exact contMDiffAt_extChartAt (I := I₂) (x := f x)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y₀ (h2.comp y₀ h1))
  set Φ₀ : OpenPartialHomeomorph E₁ E₂ := hfloc_cd.toOpenPartialHomeomorph f_loc he (by simp)
  have hy₀_Φ₀ : y₀ ∈ Φ₀.source := hfloc_cd.mem_toOpenPartialHomeomorph_source he (by simp)
  have hfy₀_Φ₀ : f_loc y₀ ∈ Φ₀.target :=
    hfloc_cd.image_mem_toOpenPartialHomeomorph_target he (by simp)
  have hinv_cd : ContDiffAt ℝ ∞ Φ₀.symm (f_loc y₀) := hfloc_cd.to_localInverse he (by simp)
  -- `f_loc` is `ContDiffOn ℝ ∞` on the open set `W_dom`.
  let W_dom : Set E₁ := (extChartAt I₁ x).target ∩
    (extChartAt I₁ x).symm ⁻¹' (f ⁻¹' (extChartAt I₂ (f x)).source)
  have hW_dom_open : IsOpen W_dom :=
    (continuousOn_extChartAt_symm (I := I₁) x).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I₁) x)
      ((isOpen_extChartAt_source (I := I₂) (f x)).preimage hf.continuous)
  have hy₀_W : y₀ ∈ W_dom := ⟨hy₀, by simp [y₀]⟩
  have hW_cd : ContDiffOn ℝ ∞ f_loc W_dom := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℝ, E₁) I₁ ∞ (extChartAt I₁ x).symm w :=
      (contMDiffOn_extChartAt_symm (I := I₁) x).contMDiffAt
        ((isOpen_extChartAt_target (I := I₁) x).mem_nhds hw.1)
    have h2 : ContMDiffAt I₁ I₂ ∞ f ((extChartAt I₁ x).symm w) := hf _
    have h3 : ContMDiffAt I₂ 𝓘(ℝ, E₂) ∞ (extChartAt I₂ (f x)) (f ((extChartAt I₁ x).symm w)) :=
      contMDiffAt_extChartAt' (I := I₂) (x := f x) (by
        have hfw : f ((extChartAt I₁ x).symm w) ∈ (extChartAt I₂ (f x)).source := hw.2
        rwa [extChartAt_source I₂] at hfw)
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp w (h2.comp w h1))).contDiffWithinAt
  -- Open neighborhood `U_inv ⊆ W_dom` where `(fderiv ℝ f_loc w).comp e.symm` is a unit.
  let Ψ_unit : E₁ → (E₂ →L[ℝ] E₂) := fun w => (fderiv ℝ f_loc w).comp (e.symm : E₂ →L[ℝ] E₁)
  have hΨ_cont : ContinuousOn Ψ_unit W_dom := by
    intro w hw
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f_loc) w :=
      (hW_cd.contDiffAt (hW_dom_open.mem_nhds hw)).fderiv_right (by simp)
    let postComp : (E₁ →L[ℝ] E₂) →L[ℝ] (E₂ →L[ℝ] E₂) :=
      (ContinuousLinearMap.compL ℝ E₂ E₁ E₂).flip (e.symm : E₂ →L[ℝ] E₁)
    exact (postComp.continuous.continuousAt.comp hfd.continuousAt).continuousWithinAt
  let U_inv : Set E₁ := W_dom ∩ Ψ_unit ⁻¹' {L | IsUnit L}
  have hU_inv_open : IsOpen U_inv :=
    hΨ_cont.isOpen_inter_preimage hW_dom_open Units.isOpen
  have hy₀_U_inv : y₀ ∈ U_inv := by
    refine ⟨hy₀_W, ?_⟩
    have h1 : Ψ_unit y₀ = 1 := by
      dsimp only [Ψ_unit]
      rw [he.fderiv]
      ext v; simp
    change IsUnit (Ψ_unit y₀)
    rw [h1]
    exact isUnit_one
  let Φ₁ : OpenPartialHomeomorph E₁ E₂ := Φ₀.restrOpen U_inv hU_inv_open
  let Φ₂ : OpenPartialHomeomorph E₁ E₂ :=
    (Φ₁.symm.restrOpen (extChartAt I₂ (f x)).target (isOpen_extChartAt_target (I := I₂) (f x))).symm
  have hy₀_Φ₂ : y₀ ∈ Φ₂.source := by
    refine ⟨⟨hy₀_Φ₀, hy₀_U_inv⟩, ?_⟩
    change f_loc y₀ ∈ (extChartAt I₂ (f x)).target
    rw [hfloc_y₀]
    exact (extChartAt I₂ (f x)).map_source (mem_extChartAt_source (I := I₂) (f x))
  have hΦ₂_src_sub_W : Φ₂.source ⊆ W_dom := fun w hw => hw.1.2.1
  have hΦ₂_tgt_sub_tgt : Φ₂.target ⊆ (extChartAt I₂ (f x)).target := fun w hw => hw.2
  -- `Φ₂.symm` is `ContDiffOn ℝ ∞` on `Φ₂.target` since `fderiv f_loc` is invertible on `U_inv`.
  have hΦ₂_symm_cd : ContDiffOn ℝ ∞ Φ₂.symm Φ₂.target := by
    intro z hz
    set w : E₁ := Φ₂.symm z
    have hw_src : w ∈ Φ₂.source := Φ₂.map_target hz
    have hw_U : w ∈ U_inv := hw_src.1.2
    have hunit : IsUnit (Ψ_unit w) := hw_U.2
    obtain ⟨u, hu⟩ := hunit
    let ew : E₁ ≃L[ℝ] E₂ :=
      { toFun := fderiv ℝ f_loc w
        map_add' := map_add (fderiv ℝ f_loc w)
        map_smul' := map_smul (fderiv ℝ f_loc w)
        invFun := fun v => e.symm (u.inv v)
        left_inv := fun v => by
          have hcomp : (u.inv : E₂ →L[ℝ] E₂).comp (Ψ_unit w) = 1 := by
            rw [← hu]; exact u.inv_mul
          have h1 := congrArg (fun L : E₂ →L[ℝ] E₂ => L (e v)) hcomp
          have h2 : u.inv ((fderiv ℝ f_loc w) v) = e v := by
            simpa [Ψ_unit, ContinuousLinearMap.comp_apply] using h1
          dsimp only
          rw [h2, e.symm_apply_apply]
        right_inv := fun v => by
          have hcomp : (Ψ_unit w).comp (u.inv : E₂ →L[ℝ] E₂) = 1 := by
            rw [← hu]; exact u.mul_inv
          have h1 := congrArg (fun L : E₂ →L[ℝ] E₂ => L v) hcomp
          simpa [Ψ_unit, ContinuousLinearMap.comp_apply] using h1
        continuous_toFun := (fderiv ℝ f_loc w).continuous
        continuous_invFun := e.symm.continuous.comp u.inv.continuous }
    have hw_cd : ContDiffAt ℝ ∞ f_loc w := hW_cd.contDiffAt (hW_dom_open.mem_nhds hw_U.1)
    have hw_fd : HasFDerivAt (Φ₂ : E₁ → E₂) (ew : E₁ →L[ℝ] E₂) w := by
      change HasFDerivAt f_loc (fderiv ℝ f_loc w) w
      exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
    exact (Φ₂.contDiffAt_symm hz hw_fd hw_cd).contDiffWithinAt
  -- Build the `PartialDiffeomorph` on the model spaces, then conjugate by charts.
  let P_loc : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) E₁ E₂ ∞ :=
    { toPartialEquiv := Φ₂.toPartialEquiv
      open_source := Φ₂.open_source
      open_target := Φ₂.open_target
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr (hW_cd.mono hΦ₂_src_sub_W)
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hΦ₂_symm_cd }
  let P_chart₁ : PartialDiffeomorph I₁ 𝓘(ℝ, E₁) M₁ E₁ ∞ :=
    { toPartialEquiv := extChartAt I₁ x
      open_source := isOpen_extChartAt_source (I := I₁) x
      open_target := isOpen_extChartAt_target (I := I₁) x
      contMDiffOn_toFun := by rw [extChartAt_source]; exact contMDiffOn_extChartAt (I := I₁)
      contMDiffOn_invFun := contMDiffOn_extChartAt_symm (I := I₁) x }
  let P_chart₂_fwd : PartialDiffeomorph I₂ 𝓘(ℝ, E₂) M₂ E₂ ∞ :=
    { toPartialEquiv := extChartAt I₂ (f x)
      open_source := isOpen_extChartAt_source (I := I₂) (f x)
      open_target := isOpen_extChartAt_target (I := I₂) (f x)
      contMDiffOn_toFun := by rw [extChartAt_source]; exact contMDiffOn_extChartAt (I := I₂)
      contMDiffOn_invFun := contMDiffOn_extChartAt_symm (I := I₂) (f x) }
  let P_chart₂ : PartialDiffeomorph 𝓘(ℝ, E₂) I₂ E₂ M₂ ∞ := P_chart₂_fwd.symm
  let P : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞ := (P_chart₁.trans P_loc).trans P_chart₂
  have hx_P : x ∈ P.source := by
    refine ⟨⟨mem_extChartAt_source (I := I₁) x, hy₀_Φ₂⟩, ?_⟩
    exact hΦ₂_tgt_sub_tgt (Φ₂.map_source hy₀_Φ₂)
  have hf_eq : Set.EqOn f P P.source := by
    intro z hz
    have hz_src : z ∈ (extChartAt I₁ x).source := hz.1.1
    have hcz_src : extChartAt I₁ x z ∈ Φ₂.source := hz.1.2
    have hfz_src : f z ∈ (extChartAt I₂ (f x)).source := by
      have hW : (extChartAt I₁ x).symm (extChartAt I₁ x z) ∈
          f ⁻¹' (extChartAt I₂ (f x)).source := (hΦ₂_src_sub_W hcz_src).2
      have hleft : (extChartAt I₁ x).symm (extChartAt I₁ x z) = z :=
        (extChartAt I₁ x).left_inv hz_src
      rw [hleft] at hW
      exact hW
    change f z = (extChartAt I₂ (f x)).symm (f_loc (extChartAt I₁ x z))
    have hleft : (extChartAt I₁ x).symm (extChartAt I₁ x z) = z :=
      (extChartAt I₁ x).left_inv hz_src
    simp only [f_loc, Function.comp_apply, hleft]
    exact ((extChartAt I₂ (f x)).left_inv hfz_src).symm
  let P_f : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞ :=
    { toFun := f
      invFun := P.invFun
      source := P.source
      target := P.target
      map_source' := fun z hz => by rw [hf_eq hz]; exact P.map_source hz
      map_target' := P.map_target'
      left_inv' := fun z hz => by rw [hf_eq hz]; exact P.left_inv hz
      right_inv' := fun z hz => by
        have hp : P.invFun z ∈ P.source := P.map_target hz
        rw [hf_eq hp]
        exact P.right_inv hz
      open_source := P.open_source
      open_target := P.open_target
      contMDiffOn_toFun := P.contMDiffOn_toFun.congr hf_eq
      contMDiffOn_invFun := P.contMDiffOn_invFun }
  exact PartialDiffeomorph.isLocalDiffeomorphAt I₁ I₂ ∞ P_f hx_P

end LegendreHelpers

section ModularBlocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
private lemma fderiv_TS_comp {q : Q} {f : TangentSpace 𝓘(ℝ, E) q → ℝ}
    {S : E →L[ℝ] TangentSpace 𝓘(ℝ, E) q} {v : E}
    (hf : DifferentiableAt ℝ (fun w : E => f w) (S v)) :
    fderiv ℝ (f ∘ S) v = (fderiv ℝ f (S v)).comp S := by
  let S' : E →L[ℝ] E :=
    { toLinearMap := { toFun := fun x => S x, map_add' := map_add S, map_smul' := map_smul S }
      cont := S.continuous }
  have h := (hf.hasFDerivAt.comp v S'.hasFDerivAt).fderiv
  exact h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
private lemma hasDerivAt_TS_comp {q : Q} {f : TangentSpace 𝓘(ℝ, E) q → ℝ}
    {u : ℝ → TangentSpace 𝓘(ℝ, E) q} {u' : TangentSpace 𝓘(ℝ, E) q}
    (hf : DifferentiableAt ℝ (fun w : E => f w) (u 0))
    (hu : HasDerivAt (fun s : ℝ => (u s : E)) (u' : E) 0) :
    HasDerivAt (fun s : ℝ => f (u s)) (fderiv ℝ f (u 0) u') 0 :=
  hf.hasFDerivAt.comp_hasDerivAt 0 hu

omit [FiniteDimensional ℝ E] in
private lemma legendre_fiber_contDiff
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    (∀ v : TangentBundle IQ Q,
      ContDiffOn ℝ ∞ (fun y : E × E => L ((extChartAt IT v).symm y))
        (extChartAt IT v).target) ∧
    (∀ q : Q, ContDiff ℝ ∞ (fun w : E => L ⟨q, w⟩)) := by
  intro IQ IT
  have hL_loc : ∀ v : TangentBundle IQ Q,
      ContDiffOn ℝ ∞ (fun y : E × E => L ((extChartAt IT v).symm y))
        (extChartAt IT v).target := fun v y hy => by
    have h1 : ContMDiffAt 𝓘(ℝ, E × E) IT ∞ (extChartAt IT v).symm y :=
      (contMDiffOn_extChartAt_symm (I := IT) v).contMDiffAt
        ((isOpen_extChartAt_target (I := IT) v).mem_nhds hy)
    exact (contMDiffAt_iff_contDiffAt.mp ((hL _).comp y h1)).contDiffWithinAt
  have hL_E : ∀ q : Q, ContDiff ℝ ∞ (fun w : E => L ⟨q, w⟩) := by
    intro q
    let v₀ : TangentBundle IQ Q := ⟨q, 0⟩
    have hq_base : q ∈ (trivializationAt E (TangentSpace IQ) q).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace IQ) q
    have hq_src : q ∈ (extChartAt IQ q).source := mem_extChartAt_source (I := IQ) q
    have hq_tgt : extChartAt IQ q q ∈ (extChartAt IQ q).target :=
      (extChartAt IQ q).map_source hq_src
    let e : E →L[ℝ] E :=
      ((trivializationAt E (TangentSpace IQ) q).continuousLinearMapAt ℝ q).comp
        (tangentSpaceCastModel IQ q).symm.toContinuousLinearMap
    have heq : (fun w : E => L ⟨q, w⟩) =
        (fun y : E × E => L ((extChartAt IT v₀).symm y)) ∘
          (fun w : E => (extChartAt IQ q q, e w)) := by
      ext w
      have hy : (extChartAt IQ q q, e w) ∈ (extChartAt IT v₀).target := by
        rw [FiberBundle.extChartAt_target]
        exact ⟨⟨hq_tgt, by simp [v₀]⟩, mem_univ _⟩
      rw [Function.comp_apply, extChartAt_TQ_symm_eq_symmL v₀ hy]
      have hleft : (extChartAt IQ q).symm (extChartAt IQ q q) = q :=
        (extChartAt IQ q).left_inv hq_src
      have hse : (trivializationAt E (TangentSpace IQ) q).symmL ℝ q (e w) =
          (tangentSpaceCastModel IQ q).symm w :=
        (trivializationAt E (TangentSpace IQ) q).symmL_continuousLinearMapAt hq_base _
      congr 1
      refine TotalSpace.ext hleft.symm ?_
      change (w : TangentSpace IQ q) ≍
        (trivializationAt E (TangentSpace IQ) q).symmL ℝ
          ((extChartAt IQ q).symm (extChartAt IQ q q)) (e w)
      rw [hleft, hse]
      rfl
    rw [heq]
    refine contDiff_iff_contDiffAt.mpr fun w => ?_
    have hy : (extChartAt IQ q q, e w) ∈ (extChartAt IT v₀).target := by
      rw [FiberBundle.extChartAt_target]
      exact ⟨⟨hq_tgt, by simp [v₀]⟩, mem_univ _⟩
    have hcd1 : ContDiffAt ℝ ∞ (fun y : E × E => L ((extChartAt IT v₀).symm y))
        (extChartAt IQ q q, e w) :=
      (hL_loc v₀).contDiffAt ((isOpen_extChartAt_target (I := IT) v₀).mem_nhds hy)
    have hcd2 : ContDiffAt ℝ ∞ (fun u : E => (extChartAt IQ q q, e u)) w :=
      contDiffAt_const.prodMk e.contDiff.contDiffAt
    exact hcd1.comp w hcd2
  exact ⟨hL_loc, hL_E⟩

omit [FiniteDimensional ℝ E] in
private lemma legendre_FL_and_energy
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let TQ := TangentBundle IQ Q
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let FL : TQ → CQ := fun v =>
      ⟨v.proj, fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) v.2⟩
    let energy : TQ → ℝ := fun v => (FL v).2 v.2 - L v
    ContMDiff IT IC ∞ FL ∧
    (∀ (q : Q) (v w : TangentSpace IQ q),
      HasDerivAt (fun s : ℝ => L ⟨q, v + s • w⟩) ((FL ⟨q, v⟩).2 w) 0) ∧
    (∀ (v : TQ) (y : E × E), y ∈ (extChartAt IT v).target →
      extChartAt IC (FL v) (FL ((extChartAt IT v).symm y)) =
        (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2)) ∧
    (∀ v : TQ, ContDiffOn ℝ ∞ (fun y : E × E =>
      fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2)
      (extChartAt IT v).target) ∧
    ContMDiff IT 𝓘(ℝ, ℝ) ∞ energy := by
  intro IQ IT IC TQ CQ FL energy
  obtain ⟨hL_loc, hL_E⟩ := legendre_fiber_contDiff L hL
  have hFL_chart : ∀ (v : TQ) (y : E × E), y ∈ (extChartAt IT v).target →
      extChartAt IC (FL v) (FL ((extChartAt IT v).symm y)) =
        (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2) := by
    intro v y hy
    have hy' := hy
    rw [FiberBundle.extChartAt_target] at hy'
    set q : Q := (extChartAt IQ v.proj).symm y.1
    have hq_right : extChartAt IQ v.proj q = y.1 := (extChartAt IQ v.proj).right_inv hy'.1.1
    have hsymm_eq : ∀ w : E, (extChartAt IT v).symm (y.1, w) =
        ⟨q, (trivializationAt E (TangentSpace IQ) v.proj).symmL ℝ q w⟩ := by
      intro w
      have hyw : (y.1, w) ∈ (extChartAt IT v).target := by
        rw [FiberBundle.extChartAt_target]
        exact ⟨hy'.1, mem_univ _⟩
      exact extChartAt_TQ_symm_eq_symmL v hyw
    rw [extChartAt_CQ_apply]
    have hproj_eq : (FL ((extChartAt IT v).symm y)).proj = q := by
      change ((extChartAt IT v).symm y).proj = q
      rw [hsymm_eq y.2]
    refine Prod.ext (by rw [hproj_eq, hq_right]) ?_
    have hfun_eq : (fun w : E => L ((extChartAt IT v).symm (y.1, w))) =
        (fun u : TangentSpace IQ q => L ⟨q, u⟩) ∘
          ((trivializationAt E (TangentSpace IQ) v.proj).symmL ℝ q) := by
      ext w
      exact congrArg L (hsymm_eq w)
    rw [hfun_eq]
    set S := (trivializationAt E (TangentSpace IQ) v.proj).symmL ℝ q
    have hcomp : fderiv ℝ ((fun u : TangentSpace IQ q => L ⟨q, u⟩) ∘ S) y.2 =
        (fderiv ℝ (fun u : TangentSpace IQ q => L ⟨q, u⟩) (S y.2)).comp S :=
      fderiv_TS_comp ((hL_E q).contDiffAt.differentiableAt (by simp))
    have hFL_val : (FL ((extChartAt IT v).symm y)).2.comp
        ((trivializationAt E (TangentSpace IQ) v.proj).symmL ℝ
          (FL ((extChartAt IT v).symm y)).proj) =
        (fderiv ℝ (fun u : TangentSpace IQ q => L ⟨q, u⟩) (S y.2)).comp S := by
      rw [hsymm_eq y.2]
    rw [show (FL v).proj = v.proj from rfl, hFL_val, hcomp]
  have hFL_snd_cd : ∀ v : TQ,
      ContDiffOn ℝ ∞ (fun y : E × E =>
        fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2)
        (extChartAt IT v).target := by
    intro v y hy
    have hcd : ContDiffAt ℝ ∞ (fun z : E × E => L ((extChartAt IT v).symm z)) y :=
      (hL_loc v).contDiffAt ((isOpen_extChartAt_target (I := IT) v).mem_nhds hy)
    have hfderiv_eq : ∀ z ∈ (extChartAt IT v).target,
        fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (z.1, w))) z.2 =
          (fderiv ℝ (fun p : E × E => L ((extChartAt IT v).symm p)) z).comp
            (ContinuousLinearMap.inr ℝ E E) := by
      intro z hz
      have hz_diff : DifferentiableAt ℝ (fun p : E × E => L ((extChartAt IT v).symm p)) z :=
        ((hL_loc v).contDiffAt
          ((isOpen_extChartAt_target (I := IT) v).mem_nhds hz)).differentiableAt (by simp)
      have hpair : HasFDerivAt (fun w : E => (z.1, w)) (ContinuousLinearMap.inr ℝ E E) z.2 :=
        (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
      exact (hz_diff.hasFDerivAt.comp z.2 hpair).fderiv
    have hcd_rhs : ContDiffAt ℝ ∞
        (fun z : E × E => (fderiv ℝ (fun p : E × E => L ((extChartAt IT v).symm p)) z).comp
          (ContinuousLinearMap.inr ℝ E E)) y := by
      let compR : ((E × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ E (E × E) ℝ |>.flip (ContinuousLinearMap.inr ℝ E E)
      exact compR.contDiff.contDiffAt.comp y (hcd.fderiv_right (by simp))
    refine (hcd_rhs.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(isOpen_extChartAt_target (I := IT) v).mem_nhds hy] with z hz
    exact hfderiv_eq z hz
  have hFL_smooth : ContMDiff IT IC ∞ FL := by
    intro v
    rw [contMDiffAt_iff]
    have hy₀ : extChartAt IT v v ∈ (extChartAt IT v).target :=
      (extChartAt IT v).map_source (mem_extChartAt_source (I := IT) v)
    have hcd_loc : ContDiffAt ℝ ∞ (extChartAt IC (FL v) ∘ FL ∘ (extChartAt IT v).symm)
        (extChartAt IT v v) := by
      have hcd_rhs : ContDiffAt ℝ ∞
          (fun y : E × E => (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2))
          (extChartAt IT v v) :=
        contDiffAt_fst.prodMk
          ((hFL_snd_cd v).contDiffAt ((isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀))
      refine hcd_rhs.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀] with y hy
      exact hFL_chart v y hy
    refine ⟨?_, hcd_loc.contDiffWithinAt⟩
    have hcont_chart : ContinuousAt (extChartAt IT v) v := continuousAt_extChartAt (I := IT) v
    have hcont_symm : ContinuousAt (extChartAt IC (FL v)).symm
        (extChartAt IC (FL v) (FL v)) :=
      (continuousOn_extChartAt_symm (I := IC) (FL v)).continuousAt
        ((isOpen_extChartAt_target (I := IC) (FL v)).mem_nhds
          ((extChartAt IC (FL v)).map_source (mem_extChartAt_source (I := IC) (FL v))))
    have hstep1 : ContinuousAt
        ((extChartAt IC (FL v) ∘ FL ∘ (extChartAt IT v).symm) ∘ extChartAt IT v) v :=
      hcd_loc.continuousAt.comp hcont_chart
    have hval0 : ((extChartAt IC (FL v) ∘ FL ∘ (extChartAt IT v).symm) ∘ extChartAt IT v) v =
        extChartAt IC (FL v) (FL v) := by simp
    rw [← hval0] at hcont_symm
    refine (hcont_symm.comp hstep1).congr ?_
    filter_upwards [(isOpen_extChartAt_source (I := IT) v).mem_nhds
      (mem_extChartAt_source (I := IT) v)] with z hz
    have hleft : (extChartAt IT v).symm (extChartAt IT v z) = z := (extChartAt IT v).left_inv hz
    have hfz_src : FL z ∈ (extChartAt IC (FL v)).source := by
      rw [FiberBundle.extChartAt, PartialEquiv.trans_source, PartialEquiv.prod_source]
      have hz' := hz
      rw [FiberBundle.extChartAt, PartialEquiv.trans_source, PartialEquiv.prod_source] at hz'
      refine ⟨?_, hz'.2.1, mem_univ _⟩
      rw [hom_trivializationAt_source]
      exact ⟨hz'.1, mem_univ _⟩
    simp only [Function.comp_apply, hleft]
    exact (extChartAt IC (FL v)).left_inv hfz_src
  have hFL_deriv : ∀ (q : Q) (v w : TangentSpace IQ q),
      HasDerivAt (fun s : ℝ => L ⟨q, v + s • w⟩) ((FL ⟨q, v⟩).2 w) 0 := by
    intro q v w
    let vE : E := v
    let wE : E := w
    have hline : HasDerivAt (fun s : ℝ => vE + s • wE) wE 0 := by
      have h := (hasDerivAt_const (0 : ℝ) vE).add ((hasDerivAt_id (0 : ℝ)).smul_const wE)
      rw [zero_add, one_smul] at h
      exact h
    have hfd : HasFDerivAt (fun u : E => L ⟨q, u⟩)
        (fderiv ℝ (fun u : E => L ⟨q, u⟩) (vE + (0 : ℝ) • wE)) (vE + (0 : ℝ) • wE) :=
      ((hL_E q).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h := hfd.comp_hasDerivAt 0 hline
    rw [zero_smul, add_zero] at h
    exact h
  have h_energy_smooth : ContMDiff IT 𝓘(ℝ, ℝ) ∞ energy := by
    intro v
    have hy₀ : extChartAt IT v v ∈ (extChartAt IT v).target :=
      (extChartAt IT v).map_source (mem_extChartAt_source (I := IT) v)
    have h_en_loc : ∀ y ∈ (extChartAt IT v).target,
        energy ((extChartAt IT v).symm y) =
          (fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2) y.2 -
            L ((extChartAt IT v).symm y) := by
      intro y hy
      have hch := hFL_chart v y hy
      have hsnd := congrArg Prod.snd hch
      rw [extChartAt_CQ_apply] at hsnd
      dsimp only at hsnd
      have hsymm := extChartAt_TQ_symm_eq_symmL v hy
      dsimp only [energy]
      have hval : (FL ((extChartAt IT v).symm y)).2 ((extChartAt IT v).symm y).2 =
          ((FL ((extChartAt IT v).symm y)).2.comp
            ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (FL v).proj).symmL ℝ
              (FL ((extChartAt IT v).symm y)).proj)) y.2 := by
        rw [hsymm]; rfl
      rw [hval, hsnd]
    have hcd_loc : ContDiffAt ℝ ∞ (fun y : E × E => energy ((extChartAt IT v).symm y))
        (extChartAt IT v v) := by
      have h1 : ContDiffAt ℝ ∞
          (fun y : E × E => (fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2) y.2 -
            L ((extChartAt IT v).symm y)) (extChartAt IT v v) :=
        (((hFL_snd_cd v).contDiffAt ((isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀)).clm_apply
          contDiffAt_snd).sub
          ((hL_loc v).contDiffAt ((isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀] with y hy
      exact h_en_loc y hy
    have hcomp : ContMDiffAt IT 𝓘(ℝ, ℝ) ∞
        ((fun y : E × E => energy ((extChartAt IT v).symm y)) ∘ extChartAt IT v) v :=
      (contMDiffAt_iff_contDiffAt.mpr hcd_loc).comp v (contMDiffAt_extChartAt (I := IT) (x := v))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := IT) v).mem_nhds
      (mem_extChartAt_source (I := IT) v)] with z hz
    simp only [Function.comp_apply, (extChartAt IT v).left_inv hz]
  exact ⟨hFL_smooth, hFL_deriv, hFL_chart, hFL_snd_cd, h_energy_smooth⟩

omit [FiniteDimensional ℝ E] in
private lemma legendre_tautological_and_symplectic :
    let IQ := 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let θ₀ : (p : CQ) → ContinuousAlternatingMap ℝ (TangentSpace IC p) ℝ (Fin 1) :=
      fun p => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
        (p.2.comp (mfderiv IC IQ (fun z : CQ => z.proj) p))
    let ω₀ := fun p : CQ => -legendreExteriorDerivative IC θ₀ p
    legendreSmoothForm IC θ₀ ∧ legendreSymplecticForm IC ω₀ ∧
    (∀ (p : CQ) (y : E × (E →L[ℝ] ℝ)), y ∈ (extChartAt IC p).target →
      (∀ u : E × (E →L[ℝ] ℝ), legendreFormInChart IC θ₀ p y ![u] = y.2 u.1) ∧
      ∀ u v : E × (E →L[ℝ] ℝ),
        legendreFormInChart IC ω₀ p y ![u, v] = v.2 u.1 - u.2 v.1) := by
  intro IQ IC CQ θ₀ ω₀
  let T_θ₀_fun : (E × (E →L[ℝ] ℝ)) →
      ContinuousAlternatingMap ℝ (E × (E →L[ℝ] ℝ)) ℝ (Fin 1) :=
    fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (E × (E →L[ℝ] ℝ)) ℝ (0 : Fin 1)
      (y.2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)))
  let T_θ₀ : (E × (E →L[ℝ] ℝ)) →L[ℝ]
      ContinuousAlternatingMap ℝ (E × (E →L[ℝ] ℝ)) ℝ (Fin 1) :=
    { toLinearMap :=
        { toFun := T_θ₀_fun
          map_add' := fun y₁ y₂ => by ext v; simp [T_θ₀_fun]
          map_smul' := fun c y => by ext v; simp [T_θ₀_fun] }
      cont := by
        have hlip : LipschitzWith 1 T_θ₀_fun := by
          intro y₁ y₂
          rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg (y₁ - y₂)) fun v => ?_
          change ‖y₁.2 (v 0).1 - y₂.2 (v 0).1‖ ≤ ‖y₁ - y₂‖ * ∏ i : Fin 1, ‖v i‖
          simp only [Fin.prod_univ_one]
          have hsub : y₁.2 (v 0).1 - y₂.2 (v 0).1 = (y₁ - y₂).2 (v 0).1 := rfl
          rw [hsub]
          calc ‖(y₁ - y₂).2 (v 0).1‖
              ≤ ‖(y₁ - y₂).2‖ * ‖(v 0).1‖ := (y₁ - y₂).2.le_opNorm _
            _ ≤ ‖y₁ - y₂‖ * ‖v 0‖ :=
                mul_le_mul (norm_snd_le (y₁ - y₂)) (norm_fst_le (v 0))
                  (norm_nonneg _) (norm_nonneg _)
        exact hlip.continuous }
  have hT_θ₀_apply : ∀ (y u : E × (E →L[ℝ] ℝ)), T_θ₀ y ![u] = y.2 u.1 := fun _ _ => rfl
  have hθ₀_chart : ∀ (p : CQ) (y : E × (E →L[ℝ] ℝ)), y ∈ (extChartAt IC p).target →
      legendreFormInChart IC θ₀ p y = T_θ₀ y := by
    intro p y hy
    ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv, hT_θ₀_apply]
    set z : CQ := (extChartAt IC p).symm y
    set q : Q := (extChartAt IQ p.proj).symm y.1
    have hy' := hy
    rw [FiberBundle.extChartAt_target] at hy'
    have hq_chart : q ∈ (chartAt E p.proj).source := by
      have h := hy'.1.2
      rw [hom_trivializationAt_baseSet] at h
      exact h.1
    have hz_proj : z.proj = q := extChartAt_CQ_symm_proj p hy
    have h1 : MDifferentiableAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC p).symm y :=
      (contMDiffOn_extChartAt_symm (I := IC) (n := ∞) p |>.mdifferentiableOn
        (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := IC) p).mem_nhds hy)
    have h2 : MDifferentiableAt IC IQ (fun w : CQ => w.proj) z :=
      (contMDiff_proj (n := ∞) (F := E →L[ℝ] ℝ)
        (E := fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q) |>.mdifferentiable
        (by simp)) z
    have hcomp_proj : ((fun w : CQ => w.proj) ∘ (extChartAt IC p).symm) =ᶠ[nhds y]
        ((extChartAt IQ p.proj).symm ∘ Prod.fst) := by
      filter_upwards [(isOpen_extChartAt_target (I := IC) p).mem_nhds hy] with w hw
      exact extChartAt_CQ_symm_proj p hw
    have hmf_proj : (mfderiv IC IQ (fun w : CQ => w.proj) z)
        ((mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC p).symm y)
          ((NormedSpace.fromTangentSpace y).symm (v 0))) =
        (mfderiv 𝓘(ℝ, E) IQ (extChartAt IQ p.proj).symm y.1)
          ((NormedSpace.fromTangentSpace y.1).symm (v 0).1) := by
      have hc1 := mfderiv_comp y h2 h1
      have h3 : MDifferentiableAt 𝓘(ℝ, E) IQ (extChartAt IQ p.proj).symm y.1 :=
        (contMDiffOn_extChartAt_symm (I := IQ) (n := ∞) p.proj |>.mdifferentiableOn
          (by simp)).mdifferentiableAt
            ((isOpen_extChartAt_target (I := IQ) p.proj).mem_nhds hy'.1.1)
      have h4 : MDifferentiableAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) 𝓘(ℝ, E) Prod.fst y :=
        ((contDiff_fst (n := ∞)).contMDiff.mdifferentiable (by simp)) y
      have hc2 := mfderiv_comp y h3 h4
      have hev_mf := hcomp_proj.mfderiv_eq (I := 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I' := IQ)
      have hpt := congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm (v 0))) hc1
      have hpt2 := congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm (v 0))) hev_mf
      have hpt3 := congrArg (fun L => L ((NormedSpace.fromTangentSpace y).symm (v 0))) hc2
      have hfst : (mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) 𝓘(ℝ, E) Prod.fst y)
          ((NormedSpace.fromTangentSpace y).symm (v 0)) =
          (NormedSpace.fromTangentSpace y.1).symm (v 0).1 := by
        rw [mfderiv_eq_fderiv, fderiv_fst]; rfl
      change (mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IQ ((extChartAt IQ p.proj).symm ∘ Prod.fst) y)
          ((NormedSpace.fromTangentSpace y).symm (v 0)) =
        (mfderiv 𝓘(ℝ, E) IQ (extChartAt IQ p.proj).symm y.1)
          ((mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) 𝓘(ℝ, E) Prod.fst y)
            ((NormedSpace.fromTangentSpace y).symm (v 0))) at hpt3
      rw [hfst] at hpt3
      have hstep : (mfderiv IC IQ (fun w : CQ => w.proj) z)
          ((mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC p).symm y)
            ((NormedSpace.fromTangentSpace y).symm (v 0))) =
          (mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IQ ((fun w : CQ => w.proj) ∘ (extChartAt IC p).symm) y)
            ((NormedSpace.fromTangentSpace y).symm (v 0)) := hpt.symm
      rw [hstep, hpt2]
      change (mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IQ ((extChartAt IQ p.proj).symm ∘ Prod.fst) y)
          ((NormedSpace.fromTangentSpace y).symm (v 0)) = _
      exact hpt3
    have hsymmL_eq : (mfderiv 𝓘(ℝ, E) IQ (extChartAt IQ p.proj).symm y.1)
        ((NormedSpace.fromTangentSpace y.1).symm (v 0).1) =
        (trivializationAt E (TangentSpace IQ) p.proj).symmL ℝ q (v 0).1 := by
      have hst := TangentBundle.symmL_trivializationAt (I := IQ) (x₀ := p.proj) (x := q) hq_chart
      have hright : extChartAt IQ p.proj q = y.1 := (extChartAt IQ p.proj).right_inv hy'.1.1
      rw [hright] at hst
      have hrange : range IQ = univ := ModelWithCorners.range_eq_univ IQ
      rw [hrange, mfderivWithin_univ] at hst
      exact (congrArg (fun L => L (v 0).1) hst).symm
    have hy2_eq : y.2 =
        z.2.comp ((trivializationAt E (TangentSpace IQ) p.proj).symmL ℝ z.proj) := by
      have hrinv : extChartAt IC p z = y := (extChartAt IC p).right_inv hy
      have hsnd := congrArg Prod.snd hrinv
      rw [extChartAt_CQ_apply] at hsnd
      exact hsnd.symm
    change z.2 ((mfderiv IC IQ (fun w : CQ => w.proj) z)
        ((mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC p).symm y)
          ((NormedSpace.fromTangentSpace y).symm (v 0)))) = y.2 (v 0).1
    rw [hmf_proj, hsymmL_eq, hy2_eq]
    simp only [ContinuousLinearMap.comp_apply]
    cases hz_proj
    rfl
  have hθ₀_smooth : legendreSmoothForm IC θ₀ := fun p =>
    T_θ₀.contDiff.contDiffOn.congr fun y hy => hθ₀_chart p y hy
  have hω₀_chart : ∀ (p : CQ) (y : E × (E →L[ℝ] ℝ)), y ∈ (extChartAt IC p).target →
      ∀ u v : E × (E →L[ℝ] ℝ),
        legendreFormInChart IC ω₀ p y ![u, v] = v.2 u.1 - u.2 v.1 := by
    intro p y hy u v
    have hneg : legendreFormInChart IC ω₀ p y =
        -legendreFormInChart IC (legendreExteriorDerivative IC θ₀) p y := by ext w; rfl
    rw [hneg, legendreExteriorDerivative_inChart IC θ₀ hθ₀_smooth p hy]
    have hev : legendreFormInChart IC θ₀ p =ᶠ[nhds y] T_θ₀ := by
      filter_upwards [(isOpen_extChartAt_target (I := IC) p).mem_nhds hy] with w hw
      exact hθ₀_chart p w hw
    rw [ContinuousAlternatingMap.neg_apply, hev.extDeriv_eq, extDeriv_apply T_θ₀.differentiableAt]
    have hfd_eval : ∀ (w : Fin 1 → E × (E →L[ℝ] ℝ)) (δ : E × (E →L[ℝ] ℝ)),
        fderiv ℝ (fun x : E × (E →L[ℝ] ℝ) => T_θ₀ x w) y δ = δ.2 (w 0).1 := by
      intro w δ
      let L_eval : (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (w 0).1).comp (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
      have hfn : (fun x : E × (E →L[ℝ] ℝ) => T_θ₀ x w) = L_eval := by ext x; rfl
      rw [hfn, L_eval.fderiv]; rfl
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, hfd_eval]
    have h0 : Fin.removeNth 0 ![u, v] 0 = v := rfl
    have h1 : Fin.removeNth 1 ![u, v] 0 = u := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    ring
  have hω₀_smooth : legendreSmoothForm IC ω₀ := fun p =>
    (legendreSmoothForm_exteriorDerivative IC θ₀ hθ₀_smooth p).neg.congr fun _ _ => by ext w; rfl
  have hω₀_closed : ∀ p : CQ, legendreExteriorDerivative IC ω₀ p = 0 := by
    intro p
    have hneg_d : legendreExteriorDerivative IC ω₀ p =
        -legendreExteriorDerivative IC (legendreExteriorDerivative IC θ₀) p := by
      have hfn : legendreFormInChart IC ω₀ p =
          -legendreFormInChart IC (legendreExteriorDerivative IC θ₀) p := by
        ext y w; rfl
      have hdiff_d : DifferentiableAt ℝ
          (legendreFormInChart IC (legendreExteriorDerivative IC θ₀) p) (extChartAt IC p p) :=
        ((legendreSmoothForm_exteriorDerivative IC θ₀ hθ₀_smooth p).contDiffAt
          ((isOpen_extChartAt_target (I := IC) p).mem_nhds
            ((extChartAt IC p).map_source (mem_extChartAt_source (I := IC) p)))).differentiableAt
          (by simp)
      have hneg_diff : DifferentiableAt ℝ
          (-legendreFormInChart IC (legendreExteriorDerivative IC θ₀) p) (extChartAt IC p p) :=
        ((legendreSmoothForm_exteriorDerivative IC θ₀ hθ₀_smooth p).neg.contDiffAt
          ((isOpen_extChartAt_target (I := IC) p).mem_nhds
            ((extChartAt IC p).map_source (mem_extChartAt_source (I := IC) p)))).differentiableAt
          (by simp)
      have hext_neg : extDeriv (-legendreFormInChart IC (legendreExteriorDerivative IC θ₀) p)
          (extChartAt IC p p) =
          -extDeriv (legendreFormInChart IC (legendreExteriorDerivative IC θ₀) p)
            (extChartAt IC p p) := by
        ext w
        rw [extDeriv_apply hneg_diff, ContinuousAlternatingMap.neg_apply, extDeriv_apply hdiff_d]
        simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, fderiv_fun_neg,
          neg_apply, smul_neg, Finset.sum_neg_distrib]
      ext v
      dsimp only [legendreExteriorDerivative]
      rw [hfn, hext_neg]
      rfl
    rw [hneg_d, legendreExteriorDerivative_sq IC θ₀ hθ₀_smooth p, neg_zero]
  have hω₀_nondeg : ∀ (p : CQ) (u : TangentSpace IC p), (∀ v, ω₀ p ![u, v] = 0) → u = 0 := by
    intro p u hu
    set y : E × (E →L[ℝ] ℝ) := extChartAt IC p p
    have hy : y ∈ (extChartAt IC p).target :=
      (extChartAt IC p).map_source (mem_extChartAt_source (I := IC) p)
    set φ := mfderiv IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC p) p
    set ψ := mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC p).symm y
    have hψφ : ∀ w : TangentSpace IC p, ψ (φ w) = w := by
      intro w
      have h1 : MDifferentiableAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC p).symm y :=
        (contMDiffOn_extChartAt_symm (I := IC) (n := ∞) p |>.mdifferentiableOn
          (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := IC) p).mem_nhds hy)
      have h2 : MDifferentiableAt IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC p) p :=
        (contMDiffAt_extChartAt (I := IC) (n := ∞) (x := p)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp p h1 h2
      have hev : (extChartAt IC p).symm ∘ extChartAt IC p =ᶠ[nhds p] id := by
        filter_upwards [(isOpen_extChartAt_source (I := IC) p).mem_nhds
          (mem_extChartAt_source (I := IC) p)] with z hz
        exact (extChartAt IC p).left_inv hz
      have hid : mfderiv IC IC ((extChartAt IC p).symm ∘ extChartAt IC p) p =
          ContinuousLinearMap.id ℝ (TangentSpace IC p) := by
        rw [hev.mfderiv_eq, mfderiv_id]; ext z; rfl
      exact (congrArg (fun L => L w) hc).symm.trans (congrArg (fun L => L w) hid)
    set u' : E × (E →L[ℝ] ℝ) := NormedSpace.fromTangentSpace y (φ u)
    have hpair : ∀ v' : E × (E →L[ℝ] ℝ), v'.2 u'.1 - u'.2 v'.1 = 0 := by
      intro v'
      rw [← hω₀_chart p y hy u' v']
      dsimp only [legendreFormInChart]
      have hp_eq : (extChartAt IC p).symm y = p :=
        (extChartAt IC p).left_inv (mem_extChartAt_source (I := IC) p)
      have hu_eq : ψ ((NormedSpace.fromTangentSpace y).symm u') = u := by
        dsimp only [u']
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact hψφ u
      set v : TangentSpace IC p := ψ ((NormedSpace.fromTangentSpace y).symm v')
      have hvec : (fun i : Fin 2 => ψ ((NormedSpace.fromTangentSpace y).symm (![u', v'] i))) =
          ![u, v] := by
        ext i; fin_cases i
        · exact hu_eq
        · rfl
      change ω₀ ((extChartAt IC p).symm y)
        (fun i : Fin 2 => ψ ((NormedSpace.fromTangentSpace y).symm (![u', v'] i))) = 0
      rw [hvec, hp_eq]
      exact hu v
    have hu2 : u'.2 = 0 := by
      ext x
      have h := hpair (x, 0)
      simpa using h
    have hu1 : u'.1 = 0 := by
      by_contra hne
      obtain ⟨α, _, hα⟩ := exists_dual_vector ℝ u'.1 (norm_ne_zero_iff.mpr hne)
      have h := hpair (0, α)
      simp only [map_zero, sub_zero] at h
      rw [h] at hα
      exact hne (norm_eq_zero.mp hα.symm)
    have hu'0 : u' = 0 := Prod.ext hu1 hu2
    have hφu : φ u = 0 := (NormedSpace.fromTangentSpace y).injective (by simpa [u'] using hu'0)
    exact (hψφ u).symm.trans (by rw [hφu, map_zero]; rfl)
  refine ⟨hθ₀_smooth, ⟨hω₀_smooth, hω₀_closed, hω₀_nondeg⟩, fun p y hy => ?_⟩
  exact ⟨fun u => by rw [hθ₀_chart p y hy, hT_θ₀_apply], fun u v => hω₀_chart p y hy u v⟩

private lemma legendre_regular_iff_hessian
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let TQ := TangentBundle IQ Q
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let FL : TQ → CQ := fun v =>
      ⟨v.proj, fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) v.2⟩
    IsLocalDiffeomorph IT IC ∞ FL ↔ ∀ (q : Q) (v : TangentSpace IQ q),
      Function.Bijective (fderiv ℝ
        (fun u : TangentSpace IQ q => fderiv ℝ (fun w : TangentSpace IQ q => L ⟨q, w⟩) u) v) := by
  intro IQ IT IC TQ CQ FL
  obtain ⟨_, hL_E⟩ := legendre_fiber_contDiff L hL
  obtain ⟨hFL_smooth, _, hFL_chart, hFL_snd_cd, _⟩ := legendre_FL_and_energy L hL
  have hloc_hess : ∀ (v : TQ),
      let y₀ := extChartAt IT v v
      let FL_loc : E × E → E × (E →L[ℝ] ℝ) := extChartAt IC (FL v) ∘ FL ∘ (extChartAt IT v).symm
      let H_fib := fderiv ℝ
        (fun u : TangentSpace IQ v.proj =>
          fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) u) v.2
      Function.Bijective (fderiv ℝ FL_loc y₀) ↔ Function.Bijective H_fib := by
    intro v y₀ FL_loc H_fib
    let q := v.proj
    have hy₀ : y₀ ∈ (extChartAt IT v).target :=
      (extChartAt IT v).map_source (mem_extChartAt_source (I := IT) v)
    have hq_base : q ∈ (trivializationAt E (TangentSpace IQ) q).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace IQ) q
    have hq_left : (extChartAt IQ q).symm y₀.1 = q := by
      have hl : (extChartAt IT v).symm y₀ = v :=
        (extChartAt IT v).left_inv (mem_extChartAt_source (I := IT) v)
      have h : ((extChartAt IT v).symm y₀).proj = q := by rw [hl]
      rw [extChartAt_TQ_symm_eq_symmL v hy₀] at h
      exact h
    set g : E × E → (E →L[ℝ] ℝ) :=
      fun y => fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2
    have hFL_ev : FL_loc =ᶠ[nhds y₀] fun y => (y.1, g y) := by
      filter_upwards [(isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀] with y hy
      exact hFL_chart v y hy
    have hg_diff : DifferentiableAt ℝ g y₀ :=
      ((hFL_snd_cd v).contDiffAt
        ((isOpen_extChartAt_target (I := IT) v).mem_nhds hy₀)).differentiableAt (by simp)
    have hfderiv_FL : fderiv ℝ FL_loc y₀ =
        (ContinuousLinearMap.fst ℝ E E).prod (fderiv ℝ g y₀) := by
      rw [hFL_ev.fderiv_eq]
      exact ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.prodMk hg_diff.hasFDerivAt).fderiv
    set A : E →L[ℝ] (E →L[ℝ] ℝ) := (fderiv ℝ g y₀).comp (ContinuousLinearMap.inl ℝ E E)
    set B : E →L[ℝ] (E →L[ℝ] ℝ) := (fderiv ℝ g y₀).comp (ContinuousLinearMap.inr ℝ E E)
    have hFL_apply : ∀ δ : E × E, fderiv ℝ FL_loc y₀ δ = (δ.1, A δ.1 + B δ.2) := by
      intro δ
      rw [hfderiv_FL]
      refine Prod.ext rfl ?_
      have hsplit : δ = ContinuousLinearMap.inl ℝ E E δ.1 + ContinuousLinearMap.inr ℝ E E δ.2 := by
        ext <;> simp
      calc fderiv ℝ g y₀ δ
          = fderiv ℝ g y₀ (ContinuousLinearMap.inl ℝ E E δ.1 +
              ContinuousLinearMap.inr ℝ E E δ.2) := congrArg _ hsplit
        _ = A δ.1 + B δ.2 := map_add _ _ _
    have htri : Function.Bijective (fderiv ℝ FL_loc y₀) ↔ Function.Bijective B := by
      constructor
      · rintro ⟨hinj, hsurj⟩
        refine ⟨fun w₁ w₂ hw => ?_, fun α => ?_⟩
        · have h0 : fderiv ℝ FL_loc y₀ (0, w₁) = fderiv ℝ FL_loc y₀ (0, w₂) := by
            rw [hFL_apply, hFL_apply, hw]
          exact congrArg Prod.snd (hinj h0)
        · obtain ⟨⟨δq, δw⟩, hδ⟩ := hsurj (0, α)
          rw [hFL_apply] at hδ
          have hδq : δq = 0 := congrArg Prod.fst hδ
          have hδw : A δq + B δw = α := congrArg Prod.snd hδ
          rw [hδq, map_zero, zero_add] at hδw
          exact ⟨δw, hδw⟩
      · rintro ⟨hinj, hsurj⟩
        refine ⟨fun ⟨q₁, w₁⟩ ⟨q₂, w₂⟩ h => ?_, fun ⟨δq, δp⟩ => ?_⟩
        · rw [hFL_apply, hFL_apply] at h
          have hq_eq : q₁ = q₂ := congrArg Prod.fst h
          have hw_eq : A q₁ + B w₁ = A q₂ + B w₂ := congrArg Prod.snd h
          rw [hq_eq] at hw_eq
          exact Prod.ext hq_eq (hinj (add_left_cancel hw_eq))
        · obtain ⟨δw, hδw⟩ := hsurj (δp - A δq)
          refine ⟨(δq, δw), ?_⟩
          rw [hFL_apply, hδw, add_sub_cancel]
    -- Identify `B` with `H_fib` conjugated by the fiber isomorphism `e`.
    let e : E ≃L[ℝ] TangentSpace IQ q :=
      ((trivializationAt E (TangentSpace IQ) q).continuousLinearEquivAt ℝ q hq_base).symm
    have he_eq : (e : E →L[ℝ] TangentSpace IQ q) =
        (trivializationAt E (TangentSpace IQ) q).symmL ℝ q := by
      ext w
      change (trivializationAt E (TangentSpace IQ) q).symm q w =
        (trivializationAt E (TangentSpace IQ) q).symmL ℝ q w
      rw [Trivialization.symmL_apply _ hq_base]
    have he_y₀ : e y₀.2 = v.2 := by
      have hl : (extChartAt IT v).symm y₀ = v :=
        (extChartAt IT v).left_inv (mem_extChartAt_source (I := IT) v)
      rw [extChartAt_TQ_symm_eq_symmL v hy₀] at hl
      have hl' : (⟨q, e y₀.2⟩ : TQ) = v := by
        rw [← hl]
        refine TotalSpace.ext hq_left.symm ?_
        change e y₀.2 ≍ (trivializationAt E (TangentSpace IQ) q).symmL ℝ
          ((extChartAt IQ q).symm y₀.1) y₀.2
        rw [hq_left, ← he_eq]
        rfl
      exact eq_of_heq (TotalSpace.ext_iff.mp hl').2
    have hB_eq : ∀ w : E, B w = (H_fib (e w)).comp (e : E →L[ℝ] TangentSpace IQ q) := by
      intro w
      have hpair : HasFDerivAt (fun t : E => (y₀.1, t)) (ContinuousLinearMap.inr ℝ E E) y₀.2 :=
        (hasFDerivAt_const y₀.1 y₀.2).prodMk (hasFDerivAt_id y₀.2)
      have hB_fderiv : B = fderiv ℝ (fun t : E => g (y₀.1, t)) y₀.2 :=
        (hg_diff.hasFDerivAt.comp y₀.2 hpair).fderiv.symm
      have hg_slice : (fun t : E => g (y₀.1, t)) =
          fun t : E =>
            (fderiv ℝ (fun u : TangentSpace IQ q => L ⟨q, u⟩) (e t)).comp
              (e : E →L[ℝ] TangentSpace IQ q) := by
        ext t x
        have hsymm : ∀ s : E, (extChartAt IT v).symm (y₀.1, s) = ⟨q, e s⟩ := by
          intro s
          have hys : (y₀.1, s) ∈ (extChartAt IT v).target := by
            rw [FiberBundle.extChartAt_target] at hy₀ ⊢
            exact ⟨hy₀.1, mem_univ _⟩
          rw [extChartAt_TQ_symm_eq_symmL v hys]
          refine TotalSpace.ext hq_left ?_
          change (trivializationAt E (TangentSpace IQ) q).symmL ℝ
            ((extChartAt IQ q).symm y₀.1) s ≍ e s
          rw [hq_left, ← he_eq]
          rfl
        have hfn : (fun s : E => L ((extChartAt IT v).symm (y₀.1, s))) =
            (fun u : TangentSpace IQ q => L ⟨q, u⟩) ∘ e := by
          ext s; exact congrArg L (hsymm s)
        dsimp only [g]
        rw [hfn]
        have hc : fderiv ℝ ((fun u : TangentSpace IQ q => L ⟨q, u⟩) ∘
            (e : E →L[ℝ] TangentSpace IQ q)) t =
            (fderiv ℝ (fun u : TangentSpace IQ q => L ⟨q, u⟩) (e t)).comp
              (e : E →L[ℝ] TangentSpace IQ q) :=
          fderiv_TS_comp ((hL_E q).contDiffAt.differentiableAt (by simp))
        exact congrArg (fun L => L x) hc
      rw [hB_fderiv, hg_slice]
      -- Work directly on `E` (definitionally `TangentSpace IQ q`) for `HasFDerivAt.comp`.
      let e_E : E →L[ℝ] E :=
        { toLinearMap := { toFun := fun x => e x, map_add' := map_add e, map_smul' := map_smul e }
          cont := e.continuous }
      let postComp_E : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ E E ℝ).flip e_E
      have hdiff_df_E : DifferentiableAt ℝ
          (fun u : E => fderiv ℝ (fun u' : E => L ⟨q, u'⟩) u) (e_E y₀.2) :=
        (((hL_E q).contDiffAt (x := e_E y₀.2)).fderiv_right (m := ∞) (by simp)).differentiableAt
          (by simp)
      have hcomp_all : HasFDerivAt
          (fun t : E => postComp_E (fderiv ℝ (fun u' : E => L ⟨q, u'⟩) (e_E t)))
          ((postComp_E.comp (fderiv ℝ (fun u : E => fderiv ℝ (fun u' : E => L ⟨q, u'⟩) u)
            (e_E y₀.2))).comp e_E) y₀.2 :=
        postComp_E.hasFDerivAt.comp y₀.2 (hdiff_df_E.hasFDerivAt.comp y₀.2 e_E.hasFDerivAt)
      have hfd := hcomp_all.fderiv
      change (fderiv ℝ (fun t : E => postComp_E (fderiv ℝ (fun u' : E => L ⟨q, u'⟩) (e_E t)))
        y₀.2) w = _
      rw [hfd]
      change ((fderiv ℝ (fun u : E => fderiv ℝ (fun u' : E => L ⟨q, u'⟩) u) (e y₀.2))
        (e w)).comp e_E = (H_fib (e w)).comp (e : E →L[ℝ] TangentSpace IQ q)
      rw [he_y₀]
      ext x; rfl
    have hB_bij : Function.Bijective B ↔ Function.Bijective H_fib := by
      let postEquiv : (TangentSpace IQ q →L[ℝ] ℝ) ≃ (E →L[ℝ] ℝ) :=
        { toFun := fun α => α.comp (e : E →L[ℝ] TangentSpace IQ q)
          invFun := fun β => β.comp (e.symm : TangentSpace IQ q →L[ℝ] E)
          left_inv := fun α => by ext u; simp
          right_inv := fun β => by ext w; simp }
      have hB_eq_comp : (B : E → (E →L[ℝ] ℝ)) = postEquiv ∘ H_fib ∘ e := by
        ext w x
        exact congrArg (fun L => L x) (hB_eq w)
      rw [hB_eq_comp]
      constructor
      · intro h
        have h1 : Function.Bijective (H_fib ∘ e) :=
          (postEquiv.bijective.of_comp_iff' (H_fib ∘ e)).mp h
        exact (Function.Bijective.of_comp_iff H_fib e.bijective).mp h1
      · intro h
        exact postEquiv.bijective.comp (h.comp e.bijective)
    exact htri.trans hB_bij
  constructor
  · intro hreg q v
    have hloc : IsLocalDiffeomorphAt IT IC ∞ FL ⟨q, v⟩ := hreg ⟨q, v⟩
    set x : TQ := ⟨q, v⟩
    set y₀ := extChartAt IT x x
    set FL_loc : E × E → E × (E →L[ℝ] ℝ) := extChartAt IC (FL x) ∘ FL ∘ (extChartAt IT x).symm
    have hbij_mf : Function.Bijective (mfderiv IT IC FL x) := by
      let e := hloc.mfderivToContinuousLinearEquiv (by simp)
      have hcoe : (e : TangentSpace IT x →L[ℝ] TangentSpace IC (FL x)) = mfderiv IT IC FL x :=
        IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hloc (by simp)
      rw [← hcoe]
      exact e.bijective
    have hy₀ : y₀ ∈ (extChartAt IT x).target :=
      (extChartAt IT x).map_source (mem_extChartAt_source (I := IT) x)
    have h1 : MDifferentiableAt 𝓘(ℝ, E × E) IT (extChartAt IT x).symm y₀ :=
      (contMDiffOn_extChartAt_symm (I := IT) (n := ∞) x |>.mdifferentiableOn
        (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := IT) x).mem_nhds hy₀)
    have h2 : MDifferentiableAt IT IC FL ((extChartAt IT x).symm y₀) :=
      (hFL_smooth.mdifferentiable (by simp)) _
    have h3 : MDifferentiableAt IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x))
        (FL ((extChartAt IT x).symm y₀)) := by
      have hx : (extChartAt IT x).symm y₀ = x :=
        (extChartAt IT x).left_inv (mem_extChartAt_source (I := IT) x)
      rw [hx]
      exact (contMDiffAt_extChartAt (I := IC) (n := ∞) (x := FL x)).mdifferentiableAt (by simp)
    have hbij1 : Function.Bijective (mfderiv 𝓘(ℝ, E × E) IT (extChartAt IT x).symm y₀) := by
      have h4 : MDifferentiableAt IT 𝓘(ℝ, E × E) (extChartAt IT x) x :=
        (contMDiffAt_extChartAt (I := IT) (n := ∞) (x := x)).mdifferentiableAt (by simp)
      have hleft : ∀ u, (mfderiv 𝓘(ℝ, E × E) IT (extChartAt IT x).symm y₀)
          ((mfderiv IT 𝓘(ℝ, E × E) (extChartAt IT x) x) u) = u := by
        intro u
        have hc := mfderiv_comp x h1 h4
        have hev : (extChartAt IT x).symm ∘ extChartAt IT x =ᶠ[nhds x] id := by
          filter_upwards [(isOpen_extChartAt_source (I := IT) x).mem_nhds
            (mem_extChartAt_source (I := IT) x)] with z hz
          exact (extChartAt IT x).left_inv hz
        have hid : mfderiv IT IT ((extChartAt IT x).symm ∘ extChartAt IT x) x =
            ContinuousLinearMap.id ℝ (TangentSpace IT x) := by
          rw [hev.mfderiv_eq, mfderiv_id]; ext z; rfl
        exact (congrArg (fun L => L u) hc).symm.trans (congrArg (fun L => L u) hid)
      have hright : ∀ u, (mfderiv IT 𝓘(ℝ, E × E) (extChartAt IT x) x)
          ((mfderiv 𝓘(ℝ, E × E) IT (extChartAt IT x).symm y₀) u) = u := by
        intro u
        have hx : (extChartAt IT x).symm y₀ = x :=
          (extChartAt IT x).left_inv (mem_extChartAt_source (I := IT) x)
        have h4' : MDifferentiableAt IT 𝓘(ℝ, E × E) (extChartAt IT x)
            ((extChartAt IT x).symm y₀) := by rwa [hx]
        have hc := mfderiv_comp y₀ h4' h1
        have hev : extChartAt IT x ∘ (extChartAt IT x).symm =ᶠ[nhds y₀] id := by
          filter_upwards [(isOpen_extChartAt_target (I := IT) x).mem_nhds hy₀] with z hz
          exact (extChartAt IT x).right_inv hz
        have hid : mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) (extChartAt IT x ∘ (extChartAt IT x).symm) y₀ =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E × E) y₀) := by
          rw [hev.mfderiv_eq, mfderiv_id]; ext z; rfl
        have hres := (congrArg (fun L => L u) hc).symm.trans (congrArg (fun L => L u) hid)
        change (mfderiv IT 𝓘(ℝ, E × E) (extChartAt IT x) ((extChartAt IT x).symm y₀))
          ((mfderiv 𝓘(ℝ, E × E) IT (extChartAt IT x).symm y₀) u) = u at hres
        rw [hx] at hres
        exact hres
      exact Function.bijective_iff_has_inverse.mpr
        ⟨mfderiv IT 𝓘(ℝ, E × E) (extChartAt IT x) x, hright, hleft⟩
    have hbij3 : Function.Bijective
        (mfderiv IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x)) (FL x)) := by
      set z₀ := extChartAt IC (FL x) (FL x)
      have hz₀ : z₀ ∈ (extChartAt IC (FL x)).target :=
        (extChartAt IC (FL x)).map_source (mem_extChartAt_source (I := IC) (FL x))
      have h3a : MDifferentiableAt IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x)) (FL x) :=
        (contMDiffAt_extChartAt (I := IC) (n := ∞) (x := FL x)).mdifferentiableAt (by simp)
      have h3b : MDifferentiableAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC (FL x)).symm z₀ :=
        (contMDiffOn_extChartAt_symm (I := IC) (n := ∞) (FL x) |>.mdifferentiableOn
          (by simp)).mdifferentiableAt ((isOpen_extChartAt_target (I := IC) (FL x)).mem_nhds hz₀)
      have hleft : ∀ u, (mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC (FL x)).symm z₀)
          ((mfderiv IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x)) (FL x)) u) = u := by
        intro u
        have hc := mfderiv_comp (FL x) h3b h3a
        have hev : (extChartAt IC (FL x)).symm ∘ extChartAt IC (FL x) =ᶠ[nhds (FL x)] id := by
          filter_upwards [(isOpen_extChartAt_source (I := IC) (FL x)).mem_nhds
            (mem_extChartAt_source (I := IC) (FL x))] with z hz
          exact (extChartAt IC (FL x)).left_inv hz
        have hid : mfderiv IC IC ((extChartAt IC (FL x)).symm ∘ extChartAt IC (FL x)) (FL x) =
            ContinuousLinearMap.id ℝ (TangentSpace IC (FL x)) := by
          rw [hev.mfderiv_eq, mfderiv_id]; ext z; rfl
        exact (congrArg (fun L => L u) hc).symm.trans (congrArg (fun L => L u) hid)
      have hright : ∀ u, (mfderiv IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x)) (FL x))
          ((mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC (FL x)).symm z₀) u) = u := by
        intro u
        have hfx : (extChartAt IC (FL x)).symm z₀ = FL x :=
          (extChartAt IC (FL x)).left_inv (mem_extChartAt_source (I := IC) (FL x))
        have h3a' : MDifferentiableAt IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x))
            ((extChartAt IC (FL x)).symm z₀) := by rwa [hfx]
        have hc := mfderiv_comp z₀ h3a' h3b
        have hev : extChartAt IC (FL x) ∘ (extChartAt IC (FL x)).symm =ᶠ[nhds z₀] id := by
          filter_upwards [(isOpen_extChartAt_target (I := IC) (FL x)).mem_nhds hz₀] with z hz
          exact (extChartAt IC (FL x)).right_inv hz
        have hid : mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ))
            (extChartAt IC (FL x) ∘ (extChartAt IC (FL x)).symm) z₀ =
            ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E × (E →L[ℝ] ℝ)) z₀) := by
          rw [hev.mfderiv_eq, mfderiv_id]; ext z; rfl
        have hres := (congrArg (fun L => L u) hc).symm.trans (congrArg (fun L => L u) hid)
        change (mfderiv IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x))
          ((extChartAt IC (FL x)).symm z₀))
          ((mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC (FL x)).symm z₀) u) = u at hres
        rw [hfx] at hres
        exact hres
      exact Function.bijective_iff_has_inverse.mpr
        ⟨mfderiv 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC (extChartAt IC (FL x)).symm z₀, hleft, hright⟩
    have hbij_floc : Function.Bijective (fderiv ℝ FL_loc y₀) := by
      have hc1 := mfderiv_comp y₀ h2 h1
      have hc2 := mfderiv_comp y₀ h3 (h2.comp y₀ h1)
      rw [hc1] at hc2
      have hx : (extChartAt IT x).symm y₀ = x :=
        (extChartAt IT x).left_inv (mem_extChartAt_source (I := IT) x)
      have hcomp_bij : Function.Bijective
          (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) FL_loc y₀) := by
        change Function.Bijective
          (mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × (E →L[ℝ] ℝ))
            (extChartAt IC (FL x) ∘ FL ∘ (extChartAt IT x).symm) y₀)
        rw [hc2]
        have hbij3' : Function.Bijective
            (mfderiv IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) (extChartAt IC (FL x))
              (FL ((extChartAt IT x).symm y₀))) := by rwa [hx]
        have hbij2' : Function.Bijective (mfderiv IT IC FL ((extChartAt IT x).symm y₀)) := by
          rwa [hx]
        exact hbij3'.comp (hbij2'.comp hbij1)
      rw [mfderiv_eq_fderiv] at hcomp_bij
      have h1e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (FL_loc y₀)).symm.bijective
      have h2e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀).bijective
      have hmid : Function.Bijective
          (fderiv ℝ FL_loc y₀ ∘ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y₀)) :=
        (Function.Bijective.of_comp_iff' h1e _).mp hcomp_bij
      exact (Function.Bijective.of_comp_iff (fderiv ℝ FL_loc y₀) h2e).mp hmid
    exact (hloc_hess x).mp hbij_floc
  · intro hhess x
    have hbij : Function.Bijective
        (fderiv ℝ (extChartAt IC (FL x) ∘ FL ∘ (extChartAt IT x).symm) (extChartAt IT x x)) :=
      (hloc_hess x).mpr (hhess x.proj x.2)
    let e_lin : (E × E) ≃ₗ[ℝ] (E × (E →L[ℝ] ℝ)) :=
      LinearEquiv.ofBijective
        (fderiv ℝ (extChartAt IC (FL x) ∘ FL ∘ (extChartAt IT x).symm)
          (extChartAt IT x x)).toLinearMap hbij
    let e : (E × E) ≃L[ℝ] (E × (E →L[ℝ] ℝ)) := e_lin.toContinuousLinearEquiv
    have hfloc_diff : DifferentiableAt ℝ
        (extChartAt IC (FL x) ∘ FL ∘ (extChartAt IT x).symm) (extChartAt IT x x) := by
      have hy₀ : extChartAt IT x x ∈ (extChartAt IT x).target :=
        (extChartAt IT x).map_source (mem_extChartAt_source (I := IT) x)
      have h1 : ContMDiffAt 𝓘(ℝ, E × E) IT ∞ (extChartAt IT x).symm (extChartAt IT x x) :=
        (contMDiffOn_extChartAt_symm (I := IT) x).contMDiffAt
          ((isOpen_extChartAt_target (I := IT) x).mem_nhds hy₀)
      have h2 : ContMDiffAt IT IC ∞ FL ((extChartAt IT x).symm (extChartAt IT x x)) :=
        hFL_smooth _
      have h3 : ContMDiffAt IC 𝓘(ℝ, E × (E →L[ℝ] ℝ)) ∞ (extChartAt IC (FL x))
          (FL ((extChartAt IT x).symm (extChartAt IT x x))) := by
        rw [(extChartAt IT x).left_inv (mem_extChartAt_source (I := IT) x)]
        exact contMDiffAt_extChartAt (I := IC) (x := FL x)
      have hcomp := h3.comp (extChartAt IT x x) (h2.comp (extChartAt IT x x) h1)
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).differentiableAt (by simp)
    have he_eq : (e : (E × E) →L[ℝ] (E × (E →L[ℝ] ℝ))) =
        fderiv ℝ (extChartAt IC (FL x) ∘ FL ∘ (extChartAt IT x).symm) (extChartAt IT x x) :=
      ContinuousLinearMap.ext fun _ => rfl
    refine isLocalDiffeomorphAt_of_fderiv_equiv IT IC FL hFL_smooth x e ?_
    rw [he_eq]
    exact hfloc_diff.hasFDerivAt

omit [FiniteDimensional ℝ E] in
private lemma legendre_hyperregular_hamiltonian
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let TQ := TangentBundle IQ Q
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let FL : TQ → CQ := fun v =>
      ⟨v.proj, fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) v.2⟩
    let energy : TQ → ℝ := fun v => (FL v).2 v.2 - L v
    ∀ (d : Diffeomorph IT IC TQ CQ ∞), (d : TQ → CQ) = FL →
      let H : CQ → ℝ := energy ∘ d.symm
      ContMDiff IC 𝓘(ℝ, ℝ) ∞ H ∧
      (∃ FH : CQ → TQ,
        ContMDiff IC IT ∞ FH ∧
        (∀ p : CQ, (FH p).proj = p.proj) ∧
        (∀ (q : Q) (p δp : TangentSpace IQ q →L[ℝ] ℝ),
          HasDerivAt (fun s : ℝ => H ⟨q, p + s • δp⟩) (δp (FH ⟨q, p⟩).2) 0) ∧
        FH = (d.symm : CQ → TQ)) ∧
      ∀ v : TQ, L v = (FL v).2 v.2 - H (FL v) := by
  intro IQ IT IC TQ CQ FL energy d hd H
  obtain ⟨_, hL_E⟩ := legendre_fiber_contDiff L hL
  obtain ⟨_, _, _, _, h_energy_smooth⟩ := legendre_FL_and_energy L hL
  have hFL_symm : ∀ p : CQ, FL (d.symm p) = p := fun p => by
    rw [← hd]; exact d.apply_symm_apply p
  have hsymm_FL : ∀ v : TQ, d.symm (FL v) = v := fun v => by
    rw [← hd]; exact d.symm_apply_apply v
  have hproj_symm : ∀ p : CQ, (d.symm p).proj = p.proj := fun p =>
    congrArg TotalSpace.proj (hFL_symm p)
  refine ⟨h_energy_smooth.comp d.symm.contMDiff,
    ⟨(d.symm : CQ → TQ), d.symm.contMDiff, hproj_symm, ?_, rfl⟩, ?_⟩
  · intro q p δp
    let γ : ℝ → CQ := fun s => ⟨q, p + s • δp⟩
    let c : ℝ → TQ := fun s => d.symm (γ s)
    have hq_base : q ∈ (trivializationAt E (TangentSpace IQ) q).baseSet :=
      mem_baseSet_trivializationAt E (TangentSpace IQ) q
    have hq_src : q ∈ (extChartAt IQ q).source := mem_extChartAt_source (I := IQ) q
    have hq_tgt : extChartAt IQ q q ∈ (extChartAt IQ q).target :=
      (extChartAt IQ q).map_source hq_src
    have hγ_smooth : ContMDiffAt 𝓘(ℝ, ℝ) IC ∞ γ 0 := by
      let p₀ : CQ := ⟨q, p⟩
      let S := (trivializationAt E (TangentSpace IQ) q).symmL ℝ q
      let p_E : E →L[ℝ] ℝ := p.comp S
      let δp_E : E →L[ℝ] ℝ := δp.comp S
      have hγ_eq : ∀ s : ℝ, γ s = (extChartAt IC p₀).symm (extChartAt IQ q q, p_E + s • δp_E) := by
        intro s
        have hmem : γ s ∈ (extChartAt IC p₀).source := by
          rw [FiberBundle.extChartAt, PartialEquiv.trans_source, PartialEquiv.prod_source]
          refine ⟨?_, hq_src, mem_univ _⟩
          rw [hom_trivializationAt_source]
          exact ⟨hq_base, mem_univ _⟩
        have happ : extChartAt IC p₀ (γ s) = (extChartAt IQ q q, p_E + s • δp_E) := by
          rw [extChartAt_CQ_apply]
          refine Prod.ext rfl ?_
          ext w
          change (p + s • δp) (S w) = (p_E + s • δp_E) w
          simp [p_E, δp_E]
        rw [← happ, (extChartAt IC p₀).left_inv hmem]
      have hmem0 : (extChartAt IQ q q, p_E + (0 : ℝ) • δp_E) ∈ (extChartAt IC p₀).target := by
        rw [FiberBundle.extChartAt_target]
        refine ⟨⟨hq_tgt, ?_⟩, mem_univ _⟩
        rw [hom_trivializationAt_baseSet]
        exact ⟨by simp [p₀], mem_univ _⟩
      have h1 : ContMDiffAt 𝓘(ℝ, E × (E →L[ℝ] ℝ)) IC ∞ (extChartAt IC p₀).symm
          (extChartAt IQ q q, p_E + (0 : ℝ) • δp_E) :=
        (contMDiffOn_extChartAt_symm (I := IC) p₀).contMDiffAt
          ((isOpen_extChartAt_target (I := IC) p₀).mem_nhds hmem0)
      have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => (extChartAt IQ q q, p_E + s • δp_E)) 0 :=
        contDiffAt_const.prodMk
          (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
      exact (h1.comp 0 (contMDiffAt_iff_contDiffAt.mpr h2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hγ_eq)
    have hc_smooth : ContMDiffAt 𝓘(ℝ, ℝ) IT ∞ c 0 :=
      (d.symm.contMDiff (γ 0)).comp 0 hγ_smooth
    let eT : E ≃L[ℝ] TangentSpace IQ q :=
      ((trivializationAt E (TangentSpace IQ) q).continuousLinearEquivAt ℝ q hq_base).symm
    let w : ℝ → E := fun s => (extChartAt IT (c 0) (c s)).2
    let u : ℝ → TangentSpace IQ q := fun s => eT (w s)
    have hc0_proj : (c 0).proj = q := hproj_symm (γ 0)
    have hc_eq : ∀ s : ℝ, c s = ⟨q, u s⟩ := by
      intro s
      have hcs_proj : (c s).proj = q := hproj_symm (γ s)
      have hws : w s = ((trivializationAt E (TangentSpace IQ) q) (c s)).2 := by
        dsimp only [w]
        rw [FiberBundle.extChartAt]
        change ((trivializationAt E (TangentSpace IQ) (c 0).proj) (c s)).2 = _
        rw [hc0_proj]
      have hu_s : u s = (trivializationAt E (TangentSpace IQ) q).symm q
          ((trivializationAt E (TangentSpace IQ) q) (c s)).2 := by
        dsimp only [u]
        rw [hws]
        rfl
      have hsrc : c s ∈ (trivializationAt E (TangentSpace IQ) q).source := by
        rw [Trivialization.mem_source, hcs_proj]; exact hq_base
      have hval := (trivializationAt E (TangentSpace IQ) q).symm_apply_apply_mk hsrc (c s).2
      refine TotalSpace.ext hcs_proj ?_
      change (c s).2 ≍ u s
      rw [hu_s, ← hval]
      congr 1
    have hw_cd : ContDiffAt ℝ ∞ w 0 := by
      have hch : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × E) ∞ (extChartAt IT (c 0) ∘ c) 0 :=
        (contMDiffAt_extChartAt (I := IT) (x := c 0)).comp 0 hc_smooth
      exact contDiffAt_snd.comp 0 (contMDiffAt_iff_contDiffAt.mp hch)
    have hw_deriv : HasDerivAt w (deriv w 0) 0 := (hw_cd.differentiableAt (by simp)).hasDerivAt
    let eT_E : E →L[ℝ] E :=
      { toLinearMap := { toFun := fun x => eT x, map_add' := map_add eT, map_smul' := map_smul eT }
        cont := eT.continuous }
    set u' : TangentSpace IQ q := eT (deriv w 0)
    have hu_deriv_E : HasDerivAt (fun s : ℝ => (u s : E)) (u' : E) 0 :=
      eT_E.hasFDerivAt.comp_hasDerivAt 0 hw_deriv
    have hH_eq : ∀ s : ℝ, H (γ s) = p (u s) + s * δp (u s) - L ⟨q, u s⟩ := by
      intro s
      dsimp only [H, Function.comp_apply, energy]
      change (FL (c s)).2 (c s).2 - L (c s) = _
      have hFL_cs : FL (c s) = γ s := hFL_symm (γ s)
      have hcs : c s = ⟨q, u s⟩ := hc_eq s
      rw [hFL_cs, hcs]
      change (p + s • δp) (u s) - L ⟨q, u s⟩ = _
      simp [smul_eq_mul]
    let p_clm : E →L[ℝ] ℝ :=
      { toLinearMap := { toFun := fun x => p x, map_add' := map_add p, map_smul' := map_smul p }
        cont := p.continuous }
    let δp_clm : E →L[ℝ] ℝ :=
      { toLinearMap := { toFun := fun x => δp x, map_add' := map_add δp, map_smul' := map_smul δp }
        cont := δp.continuous }
    have h1 : HasDerivAt (fun s : ℝ => p (u s)) (p u') 0 :=
      p_clm.hasFDerivAt.comp_hasDerivAt 0 hu_deriv_E
    have h2 : HasDerivAt (fun s : ℝ => s * δp (u s)) (δp (u 0)) 0 := by
      have hδp : HasDerivAt (fun s : ℝ => δp (u s)) (δp u') 0 :=
        δp_clm.hasFDerivAt.comp_hasDerivAt 0 hu_deriv_E
      have hmul := (hasDerivAt_id (0 : ℝ)).mul hδp
      have hval : 1 * δp (u 0) + id (0 : ℝ) * δp u' = δp (u 0) := by simp
      rw [hval] at hmul
      exact hmul
    have h3 : HasDerivAt (fun s : ℝ => L ⟨q, u s⟩) (p u') 0 := by
      have hFL_u0 : (FL ⟨q, u 0⟩).2 = p := by
        have h0 : FL (c 0) = γ 0 := hFL_symm (γ 0)
        rw [hc_eq 0] at h0
        have h0' : (⟨q, (FL ⟨q, u 0⟩).2⟩ : CQ) = ⟨q, p⟩ := by
          have hγ0 : γ 0 = ⟨q, p⟩ := by simp [γ]
          rw [hγ0] at h0
          exact h0
        exact eq_of_heq (TotalSpace.ext_iff.mp h0').2
      have hcomp := hasDerivAt_TS_comp (q := q) (f := fun w : TangentSpace IQ q => L ⟨q, w⟩)
        (u := u) (u' := u') ((hL_E q).contDiffAt.differentiableAt (by simp)) hu_deriv_E
      have hfl : fderiv ℝ (fun w : TangentSpace IQ q => L ⟨q, w⟩) (u 0) = p := hFL_u0
      rw [hfl] at hcomp
      exact hcomp
    have htot := ((h1.add h2).sub h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hH_eq s)
    have hu0_eq : u 0 = (d.symm ⟨q, p⟩).2 := by
      have h0 : d.symm (γ 0) = ⟨q, u 0⟩ := hc_eq 0
      have hγ0 : γ 0 = ⟨q, p⟩ := by simp [γ]
      rw [hγ0] at h0
      exact (eq_of_heq (TotalSpace.ext_iff.mp h0).2).symm
    simpa [hu0_eq] using htot
  · intro v
    dsimp only [H, Function.comp_apply, energy]
    rw [hsymm_FL v]
    ring

end ModularBlocks

set_option linter.unusedVariables false in
/-- For a smooth, time-independent Lagrangian on the tangent bundle of a finite-dimensional
smooth configuration manifold without boundary, the fiber derivative is a smooth bundle map
to the cotangent bundle, characterized by differentiation along each velocity fiber. Its local
expression is `(q, v) ↦ (q, ∂ᵥL(q, v))`, and its energy is smooth.

The tautological form is `θ₀(p)(u) = p(dπ(u))`. In induced bundle coordinates it is `pᵢ dqⁱ`,
and `ω₀ = -dθ₀ = dqⁱ ∧ dpᵢ`. Pullback defines `θL` and `ωL`, with `ωL = -dθL`.
Regularity means that the fiber derivative is a local diffeomorphism; equivalently, the fiber
Hessian is nonsingular everywhere, in which case `ωL` is symplectic. Here nonsingularity is
expressed as bijectivity of the Hessian map from a tangent fiber to its continuous dual.

Hyperregularity means that the fiber derivative is a global smooth diffeomorphism. For every
diffeomorphism `d` witnessing this definition, the Hamiltonian `H = energy ∘ d.symm` is smooth,
its fiber derivative is `d.symm` (characterized by evaluation against all momentum variations),
and the inverse Legendre formula recovers `L`. The model space has dimension `n ≥ 1`; `Q` is
Hausdorff and second countable, as in the standard definition of a smooth manifold. Differential
forms and exterior differentiation are represented exactly in charts, using Mathlib's
normed-space API.

Sources: R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., 1978,
Chapter 3, §§3.5–3.6, Definitions 3.5.1 and 3.6.1, https://doi.org/10.1090/chel/364;
V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Springer, 1989,
Chapter 3, §§14–15, https://doi.org/10.1007/978-1-4757-2063-1. -/
public theorem legendreTransform_hyperregular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : 1 ≤ n) (hdim : Module.finrank ℝ E = n)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [SecondCountableTopology Q]
    (L : TangentBundle 𝓘(ℝ, E) Q → ℝ)
    (hL : ContMDiff ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ L) :
    let IQ := 𝓘(ℝ, E)
    let IT := IQ.prod 𝓘(ℝ, E)
    let IC := IQ.prod 𝓘(ℝ, E →L[ℝ] ℝ)
    let TQ := TangentBundle IQ Q
    let CQ := TotalSpace (E →L[ℝ] ℝ)
      (fun q : Q => TangentSpace IQ q →L[ℝ] Trivial Q ℝ q)
    let FL : TQ → CQ := fun v =>
      ⟨v.proj, fderiv ℝ (fun w : TangentSpace IQ v.proj => L ⟨v.proj, w⟩) v.2⟩
    let energy : TQ → ℝ := fun v => (FL v).2 v.2 - L v
    let θ₀ : (p : CQ) → ContinuousAlternatingMap ℝ (TangentSpace IC p) ℝ (Fin 1) :=
      fun p => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
        (p.2.comp (mfderiv IC IQ (fun z : CQ => z.proj) p))
    let ω₀ := fun p : CQ => -legendreExteriorDerivative IC θ₀ p
    let θL := fun v : TQ => (θ₀ (FL v)).compContinuousLinearMap (mfderiv IT IC FL v)
    let ωL := fun v : TQ => (ω₀ (FL v)).compContinuousLinearMap (mfderiv IT IC FL v)
    let regular := IsLocalDiffeomorph IT IC ∞ FL
    let hyperregular := ∃ d : Diffeomorph IT IC TQ CQ ∞, (d : TQ → CQ) = FL
    ContMDiff IT IC ∞ FL ∧
    (∀ v : TQ, (FL v).proj = v.proj) ∧
    (∀ (q : Q) (v w : TangentSpace IQ q),
      HasDerivAt (fun s : ℝ => L ⟨q, v + s • w⟩) ((FL ⟨q, v⟩).2 w) 0) ∧
    (∀ (v : TQ) (y : E × E), y ∈ (extChartAt IT v).target →
      extChartAt IC (FL v) (FL ((extChartAt IT v).symm y)) =
        (y.1, fderiv ℝ (fun w : E => L ((extChartAt IT v).symm (y.1, w))) y.2)) ∧
    ContMDiff IT 𝓘(ℝ, ℝ) ∞ energy ∧
    legendreSmoothForm IC θ₀ ∧ legendreSymplecticForm IC ω₀ ∧
    (∀ (p : CQ) (y : E × (E →L[ℝ] ℝ)), y ∈ (extChartAt IC p).target →
      (∀ u : E × (E →L[ℝ] ℝ), legendreFormInChart IC θ₀ p y ![u] = y.2 u.1) ∧
      ∀ u v : E × (E →L[ℝ] ℝ),
        legendreFormInChart IC ω₀ p y ![u, v] = v.2 u.1 - u.2 v.1) ∧
    legendreSmoothForm IT θL ∧ legendreSmoothForm IT ωL ∧
    (∀ v : TQ, ωL v = -legendreExteriorDerivative IT θL v) ∧
    (regular ↔ ∀ (q : Q) (v : TangentSpace IQ q),
      Function.Bijective (fderiv ℝ
        (fun u : TangentSpace IQ q => fderiv ℝ (fun w : TangentSpace IQ q => L ⟨q, w⟩) u) v)) ∧
    (regular → legendreSymplecticForm IT ωL) ∧
    ∀ (d : Diffeomorph IT IC TQ CQ ∞), (d : TQ → CQ) = FL →
      let H : CQ → ℝ := energy ∘ d.symm
      ContMDiff IC 𝓘(ℝ, ℝ) ∞ H ∧
      (∃ FH : CQ → TQ,
        ContMDiff IC IT ∞ FH ∧
        (∀ p : CQ, (FH p).proj = p.proj) ∧
        (∀ (q : Q) (p δp : TangentSpace IQ q →L[ℝ] ℝ),
          HasDerivAt (fun s : ℝ => H ⟨q, p + s • δp⟩) (δp (FH ⟨q, p⟩).2) 0) ∧
        FH = (d.symm : CQ → TQ)) ∧
      ∀ v : TQ, L v = (FL v).2 v.2 - H (FL v) := by
  have _ := hn
  have _ := hdim
  intro IQ IT IC TQ CQ FL energy θ₀ ω₀ θL ωL regular _hyperregular
  obtain ⟨hFL_smooth, hFL_deriv, hFL_chart, _, h_energy_smooth⟩ := legendre_FL_and_energy L hL
  obtain ⟨hθ₀_smooth, hω₀_symp, hforms_chart⟩ :=
    legendre_tautological_and_symplectic (E := E) (Q := Q)
  have hθL_smooth : legendreSmoothForm IT θL :=
    legendreSmoothForm_pullback_one IT IC FL hFL_smooth θ₀ hθ₀_smooth
  have hωL_smooth : legendreSmoothForm IT ωL :=
    legendreSmoothForm_pullback_two IT IC FL hFL_smooth ω₀ hω₀_symp.1
  have hωL_eq : ∀ v : TQ, ωL v = -legendreExteriorDerivative IT θL v := by
    intro v
    rw [legendreExteriorDerivative_pullback IT IC FL hFL_smooth θ₀ hθ₀_smooth v]
    ext w; rfl
  have hreg_iff := legendre_regular_iff_hessian L hL
  have hreg_symp : regular → legendreSymplecticForm IT ωL :=
    fun hreg => legendreSymplecticForm_pullback_of_isLocalDiffeomorph IT IC FL hreg ω₀ hω₀_symp
  have hhyper := legendre_hyperregular_hamiltonian L hL
  exact ⟨hFL_smooth, fun _ => rfl, hFL_deriv, hFL_chart, h_energy_smooth,
    hθ₀_smooth, hω₀_symp, hforms_chart, hθL_smooth, hωL_smooth, hωL_eq, hreg_iff, hreg_symp, hhyper⟩

end WantedExt.Physics
