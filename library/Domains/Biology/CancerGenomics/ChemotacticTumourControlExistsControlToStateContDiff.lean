/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticTumourControl

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.InnerProductSpace.HilbertBasisDiagonal
import MathlibExt.Analysis.PDE.SobolevEmbeddingContinuous
import MathlibExt.Analysis.PDE.WeakMollification

/-!
# Differentiability of the control-to-state map of the chemotactic tumour model

Colli, Signori and Sprekels' theorem that the control-to-state map of the viscous
Cahn–Hilliard–reaction–diffusion tumour system with chemotaxis is twice continuously Fréchet
differentiable, with first and second derivatives given by the linearized and bilinearized
systems. The model is that of `Domains.Biology.CancerGenomics.ChemotacticTumourControl`, on a
smooth bounded domain `Ω ⊂ ℝ³`.

The control-to-state map is stated with values in `L^∞(Q)³`. The source proves differentiability
into the smaller space `𝒴` of (4.2), which embeds continuously into `L^∞(Q)³`; the statement here
is the image of that result under the embedding.

## Main results

* `WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted.exists_controlToState_contDiff`:
  there is a twice continuously Fréchet differentiable map `S : L^∞(Q)² → L^∞(Q)³` whose values
  are strong solutions, and whose first and second derivatives are represented by all solutions of
  the linearized and bilinearized systems, which exist.

## Proof

The proof is not that of the source. With `w = σ - χ φ` the system becomes three heat equations
coupled through bounded reactions and through one time derivative, `φₜ`.

1. Difference quotients along shears of boundary charts bound the second derivatives of weak
   solutions of the Neumann problem in `L²(Ω)`. Hence the Neumann resolvent maps `L²(Ω)` into the
   continuous functions on the closure of `Ω`, with a gain at small scales, and the Neumann
   Laplacian has an orthonormal eigenbasis.
2. Expansion in this basis uniquely solves the linear system in `L²(Q)`; under an exponential
   bound on the forcing's spatial slice norms, the solution satisfies an almost-everywhere bound
   on `Q` with weight `exp (γ t)` whose constant tends to zero as `γ → ∞`, yielding a bounded
   solution operator `𝒦` on `L^∞(Q)³`.
3. The states are the solutions of `Y = 𝒦 (N (Y, u)) + b`, where `N` is the superposition operator
   of the reactions and `b` carries the initial values. The solution for truncated reactions is a
   fixed point of a contraction for a weighted norm. The maximum principle bounds it independently
   of the truncation and keeps its phase inside a compact subset of the interval `(r₋, r₊)`.
4. Superposition operators with smooth coefficients are smooth on `L^∞(Q)`, and the linearized
   fixed point equation is uniquely solvable. The inverse function theorem gives the
   differentiability of `u ↦ Y`, and differentiation of the fixed point equation gives the
   linearized and bilinearized systems.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Theorems 2.3, 3.1, 4.4, 4.5, 4.7, 4.8, 4.9, 5.1, 5.2 and 5.4. Published
  version: ESAIM Control Optim. Calc. Var. 27 (2021), paper No. 73,
  <https://doi.org/10.1051/cocv/2021072>.
-/

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted

/-! ### Boundary charts

Smooth bounded domains are, near each boundary point, the preimage of a special domain
`{x | γ x < ⟪x, ν⟫}` with `γ` smooth, compactly supported modulo `ν`, and bounded derivatives. -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ}

/-- Projection along a unit vector. -/
private noncomputable def projAlong (ν : E n) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) - (innerSL ℝ ν).smulRight ν

private theorem projAlong_apply (ν y : E n) : projAlong ν y = y - ⟪ν, y⟫ • ν := by
  simp [projAlong]

private theorem projAlong_self {ν : E n} (hν : ‖ν‖ = 1) (y : E n) (c : ℝ) :
    projAlong ν (y + c • ν) = projAlong ν y := by
  have h1 : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  rw [projAlong_apply, projAlong_apply, inner_add_right, inner_smul_right, h1]
  module

private theorem norm_projAlong_le {ν : E n} (hν : ‖ν‖ = 1) (y : E n) : ‖projAlong ν y‖ ≤ ‖y‖ := by
  have h1 : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  rw [projAlong_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
    inner_smul_right, hν, real_inner_comm, Real.norm_eq_abs, mul_one, sq_abs]
  nlinarith [sq_nonneg ⟪ν, y⟫]

/-- A function decreasing along `ν` on a ball changes sign along `ν` exactly at its zero. -/
private theorem sign_along {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {x₀ ν : E n} {δ : ℝ}
    (hneg : ∀ y ∈ Metric.ball x₀ δ, fderiv ℝ ρ y ν < 0) {p : E n} (hp : p ∈ Metric.ball x₀ δ)
    (hρp : ρ p = 0) {t : ℝ} (ht : p + t • ν ∈ Metric.ball x₀ δ) :
    ρ (p + t • ν) < 0 ↔ 0 < t := by
  set D : Set ℝ := {c | p + c • ν ∈ Metric.ball x₀ δ} with hD
  have hDconv : Convex ℝ D := by
    have : D = (AffineMap.lineMap p (p + ν) : ℝ →ᵃ[ℝ] E n) ⁻¹' Metric.ball x₀ δ := by
      ext c; simp [hD, AffineMap.lineMap_apply, add_comm]
    rw [this]; exact (convex_ball _ _).affine_preimage _
  have hDopen : IsOpen D := Metric.isOpen_ball.preimage (by fun_prop)
  have hderiv : ∀ c, HasDerivAt (fun c : ℝ => ρ (p + c • ν)) (fderiv ℝ ρ (p + c • ν) ν) c := by
    intro c
    have h1 : HasDerivAt (fun c : ℝ => p + c • ν) ν c := by
      simpa using ((hasDerivAt_id c).smul_const ν).const_add p
    exact ((hρ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt c h1
  have hanti : StrictAntiOn (fun c : ℝ => ρ (p + c • ν)) D := by
    apply strictAntiOn_of_deriv_neg hDconv
    · exact fun c _ => (hderiv c).continuousAt.continuousWithinAt
    · intro c hc
      rw [hDopen.interior_eq] at hc
      rw [(hderiv c).deriv]
      exact hneg _ hc
  have h0D : (0 : ℝ) ∈ D := by
    change p + (0 : ℝ) • ν ∈ Metric.ball x₀ δ
    rwa [zero_smul, add_zero]
  have h := hanti.lt_iff_gt ht h0D
  simpa [hρp] using h

private theorem exists_smooth_chart {Ω : Set (E n)} (hΩ : IsSmoothBoundedDomain Ω) {x₀ : E n}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ r > 0, ∃ ν : E n, ‖ν‖ = 1 ∧ ∃ γ : E n → ℝ, ContDiff ℝ ∞ γ ∧
      (∀ (y : E n) (c : ℝ), γ (y + c • ν) = γ y) ∧
      (∀ k : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ k γ y‖ ≤ C) ∧
      Ω ∩ Metric.ball x₀ r = {y | y ∈ Metric.ball x₀ r ∧ γ y < ⟪y, ν⟫} := by
  obtain ⟨ρ, hρ, hΩρ, hreg⟩ := hΩ.exists_definingFunction
  have hopen : IsOpen Ω := by rw [hΩρ]; exact isOpen_lt hρ.continuous continuous_const
  have h0 : ρ x₀ = 0 := by
    apply le_antisymm
    · have : closure Ω ⊆ {x | ρ x ≤ 0} :=
        closure_minimal (by rw [hΩρ]; exact fun x (hx : ρ x < 0) => (le_of_lt hx : ρ x ≤ 0))
          (isClosed_le hρ.continuous continuous_const)
      exact this hx₀.1
    · have : x₀ ∉ Ω := by
        have := hx₀.2; rwa [hopen.interior_eq] at this
      rw [hΩρ] at this
      exact not_lt.1 this
  have hd := hreg x₀ h0
  set L := fderiv ℝ ρ x₀ with hL
  set g : E n := (InnerProductSpace.toDual ℝ (E n)).symm L with hg
  have hgL : ∀ v, L v = ⟪g, v⟫ := fun v => by
    rw [hg, InnerProductSpace.toDual_symm_apply]
  have hg0 : g ≠ 0 := fun h => hd (by ext v; rw [hgL, h]; simp)
  set a := ‖g‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hg0
  set ν : E n := -(a⁻¹ • g) with hν
  have hν1 : ‖ν‖ = 1 := by
    rw [hν, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg ha0.le, inv_mul_cancel₀ ha0.ne']
  have hLν : ∀ v, L v = -a * ⟪ν, v⟫ := fun v => by
    rw [hgL, hν, inner_neg_left, real_inner_smul_left]; field_simp
  set P := projAlong ν with hP
  have hνν : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν1]; norm_num
  have hPP : ∀ y c, P (y + c • ν) = P y := projAlong_self hν1
  have hPν : P ν = 0 := by simpa using hPP 0 1
  have hPid : ∀ y, P (P y) = P y := fun y => by
    conv_lhs => rw [hP, projAlong_apply ν y, sub_eq_add_neg, ← neg_smul]
    exact hPP _ _
  set F : E n → E n := fun y => P y - (a⁻¹ * ρ y) • ν with hF
  have hFs : ContDiff ℝ ∞ F := P.contDiff.sub ((contDiff_const.mul hρ).smul contDiff_const)
  have hPF : ∀ y, P (F y) = P y := fun y => by
    simp only [hF, map_sub, map_smul, hPν, smul_zero, sub_zero, hPid]
  have hFd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ (E n) : E n ≃L[ℝ] E n) :
      E n →L[ℝ] E n) x₀ := by
    have h1 : HasFDerivAt ρ L x₀ := (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 := P.hasFDerivAt (x := x₀) |>.sub ((h1.const_mul a⁻¹).smul_const ν)
    refine h2.congr_fderiv ?_
    ext1 v
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hLν, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.id_apply, hP, projAlong_apply]
    rw [show a⁻¹ * (-a * ⟪ν, v⟫) = -⟪ν, v⟫ by field_simp]
    module
  have hF0 : F x₀ = P x₀ := by simp [hF, h0]
  set e := (hFs.contDiffAt (x := x₀)).toOpenPartialHomeomorph F hFd (by simp) with he
  have hecoe : ⇑e = F := rfl
  have hx₀e : x₀ ∈ e.source := (hFs.contDiffAt (x := x₀)).mem_toOpenPartialHomeomorph_source hFd _
  -- invertibility near `x₀`
  have hinv : ∀ᶠ y in 𝓝 x₀, ∃ A : E n ≃L[ℝ] E n, HasFDerivAt F (A : E n →L[ℝ] E n) y := by
    have hc : ContinuousAt (fun y => fderiv ℝ F y) x₀ :=
      (hFs.continuous_fderiv (by simp)).continuousAt
    have hn := ContinuousLinearEquiv.nhds (ContinuousLinearEquiv.refl ℝ (E n))
    rw [← hFd.fderiv] at hn
    filter_upwards [hc hn] with y hy
    obtain ⟨A, hA⟩ := hy
    exact ⟨A, by rw [hA]; exact (hFs.differentiable (by simp)).differentiableAt.hasFDerivAt⟩
  -- decreasing along `ν` near `x₀`
  have hneg : ∀ᶠ y in 𝓝 x₀, fderiv ℝ ρ y ν < 0 := by
    have hc : ContinuousAt (fun y => fderiv ℝ ρ y ν) x₀ :=
      ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
    apply hc.eventually_lt continuousAt_const
    change L ν < 0
    rw [hLν, hνν]; linarith
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1
    (hinv.and hneg)
  have hesymm : e.symm (P x₀) = x₀ := by
    rw [← hF0, ← hecoe]; exact e.left_inv hx₀e
  have hPt : P x₀ ∈ e.target := by rw [← hF0, ← hecoe]; exact e.map_source hx₀e
  have hW : ∀ᶠ z in 𝓝 (P x₀), z ∈ e.target ∧ e.symm z ∈ Metric.ball x₀ δ := by
    refine (e.open_target.eventually_mem hPt).and ?_
    have := e.continuousAt_symm hPt
    rw [ContinuousAt, hesymm] at this
    exact this (Metric.ball_mem_nhds _ hδ)
  obtain ⟨s, hs, hsb⟩ := Metric.eventually_nhds_iff_ball.1 hW
  have hFi : ∀ z ∈ Metric.ball (P x₀) s, ContDiffAt ℝ ∞ e.symm z := by
    intro z hz
    obtain ⟨A, hA⟩ := (hδb _ (hsb z hz).2).1
    exact e.contDiffAt_symm (hsb z hz).1 hA hFs.contDiffAt
  let η : ContDiffBump (P x₀) := ⟨s / 4, s / 2, by positivity, by linarith⟩
  set G : E n → ℝ := fun z => η z * ⟪e.symm z, ν⟫ with hG
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (P x₀) s
    · exact η.contDiff.contDiffAt.mul ((hFi z hz).inner ℝ contDiffAt_const)
    · have : G =ᶠ[𝓝 z] fun _ => 0 := by
        have hz' : z ∈ (Metric.closedBall (P x₀) (s / 2))ᶜ := by
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le]
          have := not_lt.1 (fun h => hz (Metric.mem_ball.2 h)); linarith
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
        have : η w = 0 := η.zero_of_le_dist (by
          have := not_le.1 (fun h => hw (Metric.mem_closedBall.2 h)); exact this.le)
        simp [hG, this]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hGc : HasCompactSupport G := η.hasCompactSupport.mul_right
  set r := min (s / 4) δ with hr
  have hr0 : 0 < r := lt_min (by positivity) hδ
  refine ⟨r, hr0, ν, hν1, fun y => G (P y), hGs.comp P.contDiff,
    fun y c => congrArg G (hPP y c), ?_, ?_⟩
  · intro k
    obtain ⟨C, hC⟩ := (hGs.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support (hGc.iteratedFDeriv k)
    refine ⟨C * ∏ _i : Fin k, ‖P‖, fun y => ?_⟩
    have := P.iteratedFDeriv_comp_right (n := ∞) hGs y (i := k) (by exact_mod_cast le_top)
    change ‖iteratedFDeriv ℝ k (G ∘ P) y‖ ≤ _
    rw [this]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hC _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  · ext y
    have key : y ∈ Metric.ball x₀ r → (y ∈ Ω ↔ G (P y) < ⟪y, ν⟫) := by
      intro hy
      have hPy : dist (P y) (P x₀) < r := by
        rw [dist_eq_norm, ← map_sub]
        exact (norm_projAlong_le hν1 _).trans_lt (by rwa [← dist_eq_norm])
      have hPs : P y ∈ Metric.ball (P x₀) s :=
        hPy.trans_le ((min_le_left _ _).trans (by linarith))
      have hη : η (P y) = 1 := η.one_of_mem_closedBall
        (Metric.mem_closedBall.2 (hPy.le.trans (min_le_left _ _)))
      set p := e.symm (P y) with hp
      have hGp : G (P y) = ⟪p, ν⟫ := by simp only [hG, hη, one_mul, ← hp]
      have hpb : p ∈ Metric.ball x₀ δ := (hsb _ hPs).2
      have hFp : F p = P y := by rw [← hecoe]; exact e.right_inv (hsb _ hPs).1
      have hPp : P p = P y := by rw [← hPF p, hFp, hPid]
      have hρp : ρ p = 0 := by
        have h1 : (a⁻¹ * ρ p) • ν = 0 := by
          have : P p - (a⁻¹ * ρ p) • ν = P y := hFp
          rw [hPp] at this
          simpa using this
        have hν0 : ν ≠ 0 := fun h => by rw [h, norm_zero] at hν1; exact zero_ne_one hν1
        have := (smul_eq_zero.1 h1).resolve_right hν0
        exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero ha0.ne')
      set t := ⟪y, ν⟫ - ⟪p, ν⟫ with ht
      have hyp : y = p + t • ν := by
        have h1 := hPp
        rw [hP, projAlong_apply, projAlong_apply, real_inner_comm, real_inner_comm y] at h1
        rw [ht, sub_smul]
        have h2 : p = y - ⟪y, ν⟫ • ν + ⟪p, ν⟫ • ν := by rw [← h1]; abel
        nth_rewrite 1 [h2]; abel
      have hyb : y ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_right _ _) hy
      have h3 := sign_along hρ (fun z hz => (hδb z hz).2) hpb hρp (t := t) (by rwa [← hyp])
      rw [← hyp] at h3
      rw [hΩρ, mem_ofPred_eq, hGp, h3, ht, sub_pos]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (key h2).1 h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨(key h2).2 h1, h2⟩

private theorem isOpen_smoothDomain {Ω : Set (E n)} (hΩ : IsSmoothBoundedDomain Ω) : IsOpen Ω := by
  obtain ⟨ρ, hρ, hΩρ, -⟩ := hΩ.exists_definingFunction
  rw [hΩρ]; exact isOpen_lt hρ.continuous continuous_const

private theorem isBoundedLipschitzDomain {Ω : Set (E n)} (hΩ : IsSmoothBoundedDomain Ω) :
    IsBoundedLipschitzDomain Ω := by
  refine ⟨isOpen_smoothDomain hΩ, hΩ.isBounded, fun x₀ hx₀ => ?_⟩
  obtain ⟨r, hr, ν, hν, γ, hγ, hinv, hbd, hch⟩ := exists_smooth_chart hΩ hx₀
  obtain ⟨C, hC⟩ := hbd 1
  refine ⟨r, hr, ν, hν, C.toNNReal, γ, ?_, hinv, hch⟩
  apply lipschitzWith_of_nnNorm_fderiv_le (hγ.differentiable (by simp))
  intro x
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
  exact (hC x).trans (Real.le_coe_toNNReal C)

end

/-! ### Density of smooth functions up to the boundary -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Convolution Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.WeakMollification
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ}

/-- Smooth compactly supported functions on the whole space. -/
private def IsTest (v : E n → ℝ) : Prop := ContDiff ℝ ∞ v ∧ HasCompactSupport v

private theorem grad_apply (v : E n → ℝ) (x : E n) (i : Fin n) : ∇ v x i = partialDeriv i v x := by
  have : ∇ v x i = ⟪∇ v x, EuclideanSpace.single i 1⟫ := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [this, inner_gradient_left]; rfl

private theorem inner_grad (v : E n → ℝ) (x h : E n) : ⟪∇ v x, h⟫ = fderiv ℝ v x h :=
  inner_gradient_left

private theorem IsTest.continuous_grad {v : E n → ℝ} (hv : IsTest v) : Continuous (∇ v) := by
  have := hv.1.continuous_fderiv (by simp)
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp this

private theorem IsTest.grad_support {v : E n → ℝ} (hv : IsTest v) : HasCompactSupport (∇ v) := by
  have := hv.2.fderiv (𝕜 := ℝ)
  exact this.comp_left (g := (InnerProductSpace.toDual ℝ (E n)).symm) (map_zero _)

private theorem IsTest.memLp {v : E n → ℝ} (hv : IsTest v) (p : ℝ≥0∞) (μ : Measure (E n))
    [IsFiniteMeasureOnCompacts μ] : MemLp v p μ :=
  hv.1.continuous.memLp_of_hasCompactSupport hv.2

private theorem IsTest.grad_memLp {v : E n → ℝ} (hv : IsTest v) (p : ℝ≥0∞) (μ : Measure (E n))
    [IsFiniteMeasureOnCompacts μ] : MemLp (∇ v) p μ :=
  hv.continuous_grad.memLp_of_hasCompactSupport hv.grad_support

private theorem mixedDeriv_one (i : Fin n) (φ : E n → ℝ) :
    mixedDeriv (Pi.single i 1) φ = partialDeriv i φ := by
  have key : ∀ l : List (Fin n), l.Nodup →
      l.foldr (fun j ψ => (partialDeriv j)^[(Pi.single i 1 : Fin n → ℕ) j] ψ) φ =
        if i ∈ l then partialDeriv i φ else φ := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
      rw [List.foldr_cons, ih h2]
      rcases eq_or_ne j i with rfl | hji
      · simp [h1]
      · simp [hji.symm]
  simpa [mixedDeriv] using key _ (List.nodup_finRange n)

/-- A finite smooth partition of unity on a compact set, subordinate to finitely many balls. -/
private theorem exists_partition {ι : Type*} [Fintype ι] {K : Set (E n)} (hK : IsClosed K)
    (c : ι → E n) (ρ : ι → ℝ) (hcov : K ⊆ ⋃ i, Metric.ball (c i) (ρ i)) :
    ∃ ζ : ι → E n → ℝ, (∀ i, IsTest (ζ i)) ∧ (∀ i, tsupport (ζ i) ⊆ Metric.ball (c i) (ρ i)) ∧
      (∀ i x, 0 ≤ ζ i x) ∧ ∀ x ∈ K, ∑ i, ζ i x = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E n) hK
    (fun i => Metric.ball (c i) (ρ i)) (fun _ => Metric.isOpen_ball) hcov
  refine ⟨fun i => f i, fun i => ⟨(f i).contMDiff.contDiff, ?_⟩, hf, fun i x => f.nonneg i x,
    fun x hx => ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c i) (ρ i))
      ((subset_tsupport _).trans ((hf i).trans Metric.ball_subset_closedBall))
  · have := f.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at this

private theorem eLpNorm_mul_le_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : α → ℝ} {f : α → F} {C : ℝ}
    (hcm : AEStronglyMeasurable c μ) (hf : AEStronglyMeasurable f μ)
    (hc : ∀ x, |c x| ≤ C) (p : ℝ≥0∞) :
    eLpNorm (fun x => c x • f x) p μ ≤ ENNReal.ofReal C * eLpNorm f p μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hcm.smul hf) (ae_of_all _ fun x => by
    change ‖c x • f x‖ ≤ _
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)) p

private theorem IsTest.bound {v : E n → ℝ} (hv : IsTest v) : ∃ C, ∀ x, |v x| ≤ C :=
  hv.1.continuous.bounded_above_of_compact_support hv.2

private theorem IsTest.grad_bound {v : E n → ℝ} (hv : IsTest v) : ∃ C, ∀ x, ‖∇ v x‖ ≤ C :=
  hv.continuous_grad.bounded_above_of_compact_support hv.grad_support

private theorem IsTest.partial_bound {v : E n → ℝ} (hv : IsTest v) (i : Fin n) :
    ∃ C, ∀ x, |partialDeriv i v x| ≤ C := by
  obtain ⟨C, hC⟩ := hv.grad_bound
  exact ⟨C, fun x => by rw [← grad_apply]; exact (PiLp.norm_apply_le _ i).trans (hC x)⟩

private theorem partialDeriv_mul {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) (x : E n) :
    partialDeriv i (fun y => f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  have h1 := (hf.differentiable (by simp)).differentiableAt (x := x)
  have h2 := (hg.differentiable (by simp)).differentiableAt (x := x)
  simp only [partialDeriv]
  rw [fderiv_fun_mul h1 h2]
  simp [smul_eq_mul]; ring

private theorem partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ ∞ (f j)) (i : Fin n) (x : E n) :
    partialDeriv i (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, partialDeriv i (f j) x := by
  simp only [partialDeriv]
  rw [fderiv_fun_sum fun j hj => ((hf j hj).differentiable (by simp)).differentiableAt]
  simp

/-- **Density up to the boundary.** On a bounded Lipschitz domain, an `H¹` function is the `H¹`
limit of restrictions of smooth compactly supported functions of the whole space. -/
private theorem exists_test_tendsto {D : Set (E n)} (hD : IsBoundedLipschitzDomain D) {u : E n → ℝ}
    {Du : Fin n → E n → ℝ} (hu : MemLp u 2 (volume.restrict D))
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict D)) (hw : ∀ i, IsWeakPartialDerivOn D i u (Du i)) :
    ∃ v : ℕ → E n → ℝ, (∀ k, IsTest (v k)) ∧
      Tendsto (fun k => eLpNorm (v k - u) 2 (volume.restrict D)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (v k) - Du i) 2 (volume.restrict D))
        atTop (𝓝 0) := by
  classical
  have hDo : IsOpen D := hD.1
  obtain ⟨I, ρ, a, δ, hcov, hI⟩ := finite_cone_cover hD
  obtain ⟨ζ, hζt, hζs, hζ0, hζ1⟩ := exists_partition (K := closure D) isClosed_closure
    (fun b : I => ((b : closure D) : E n)) (fun b : I => ρ b) (by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩)
  choose ψ hψs hψc hψn hψm hψt using fun b : I => unit_mass_in_ball (a b) (hI b b.2).2.1
  set t : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹ with ht
  have ht01 : ∀ k, t k ∈ Ioc (0 : ℝ) 1 := fun k =>
    ⟨(scale_sequence.1 k).1, (scale_sequence.1 k).2.trans (by norm_num)⟩
  set S : I → ℕ → (E n → ℝ) → E n → ℝ := fun b k f =>
    D.indicator f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] inward_kernel (ψ b) (t k) with hS
  have hKp := fun (b : I) (k : ℕ) =>
    inward_kernel_properties (hψs b) (hψc b) (hψn b) (hψm b) (ht01 k).1
  have hind : ∀ {f : E n → ℝ}, MemLp f 2 (volume.restrict D) → MemLp (D.indicator f) 2 volume :=
    fun hf => (memLp_indicator_iff_restrict hDo.measurableSet.nullMeasurableSet).2 hf
  have hSs : ∀ b k {f : E n → ℝ}, MemLp f 2 (volume.restrict D) → ContDiff ℝ ∞ (S b k f) :=
    fun b k f hf => (hKp b k).2.1.contDiff_convolution_right _
      ((hind hf).locallyIntegrable (by norm_num)) (hKp b k).1
  have hSt : ∀ b {f : E n → ℝ}, MemLp f 2 (volume.restrict D) →
      Tendsto (fun k => eLpNorm (S b k f - f) 2 (volume.restrict D)) atTop (𝓝 0) := by
    intro b f hf
    have h1 := (smooth_tendsto (p := 2) (by norm_num) (by norm_num) (hind hf) (hψs b) (hψc b)
      (hψn b) (hψm b) (hψt b)).comp scale_sequence.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun k => ?_
    calc eLpNorm (S b k f - f) 2 (volume.restrict D)
        = eLpNorm (S b k f - D.indicator f) 2 (volume.restrict D) := by
          apply eLpNorm_congr_ae
          filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
          simp [hx]
      _ ≤ _ := eLpNorm_mono_measure _ Measure.restrict_le_self
  -- derivative of the mollification on the patch
  have hSd : ∀ (b : I) k i, ∀ x ∈ D, x ∈ Metric.ball ((b : closure D) : E n) (ρ b) →
      partialDeriv i (S b k u) x = S b k (Du i) x := by
    intro b k i x hx hxb
    have hwd : IsWeakDerivOn D (Pi.single i 1) u (Du i) := by
      refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
          (hu.locallyIntegrable (by norm_num)), locallyIntegrableOn_of_locallyIntegrable_restrict
          ((hDu i).locallyIntegrable (by norm_num)), ?_⟩
      · intro φ hφ
        rw [mixedDeriv_one, hw i φ hφ]
        simp [Finset.sum_pi_single']
    have h := smooth_weak_mollification hDo (p := 2) (by norm_num) hu hwd
      (hKp b k).1 (hKp b k).2.1 x
      (inward_kernel_supported (ht01 k).1 (fun w hw' =>
        (hI b b.2).2.2 x ⟨subset_closure hx, hxb⟩ w hw' (t k) (ht01 k)) (hψt b))
    rwa [mixedDeriv_one] at h
  set v : ℕ → E n → ℝ := fun k x => ∑ b, ζ b x * S b k u x with hv
  have hvd : ∀ k i, ∀ x ∈ D, partialDeriv i (v k) x - Du i x =
      ∑ b, (partialDeriv i (ζ b) x * (S b k u x - u x) + ζ b x * (S b k (Du i) x - Du i x)) := by
    intro k i x hx
    have h1 : partialDeriv i (v k) x =
        ∑ b, (partialDeriv i (ζ b) x * S b k u x + ζ b x * S b k (Du i) x) := by
      rw [hv, partialDeriv_sum _ fun b _ => (hζt b).1.mul (hSs b k hu)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [partialDeriv_mul (hζt b).1 (hSs b k hu)]
      by_cases hxb : x ∈ Metric.ball ((b : closure D) : E n) (ρ b)
      · rw [hSd b k i x hx hxb]
      · have h0 : ζ b x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxb (hζs b h)
        rw [h0, zero_mul, zero_mul]
    have h2 : ∑ b, partialDeriv i (ζ b) x = 0 := by
      rw [← partialDeriv_sum _ fun b _ => (hζt b).1]
      have : (fun y => ∑ b, ζ b y) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hDo.mem_nhds hx] with y hy using hζ1 y (subset_closure hy)
      simp only [partialDeriv, this.fderiv_eq]
      simp
    have h3 : ∑ b, ζ b x = 1 := hζ1 x (subset_closure hx)
    calc partialDeriv i (v k) x - Du i x
        = ∑ b, (partialDeriv i (ζ b) x * S b k u x + ζ b x * S b k (Du i) x)
            - (∑ b, partialDeriv i (ζ b) x) * u x - (∑ b, ζ b x) * Du i x := by
          rw [h1, h2, h3]; ring
      _ = _ := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ => by ring
  have hterm : ∀ (c : E n → ℝ) (C : ℝ), Continuous c → (∀ x, |c x| ≤ C) → ∀ b {f : E n → ℝ},
      MemLp f 2 (volume.restrict D) →
      Tendsto (fun k => eLpNorm (fun x => c x * (S b k f x - f x)) 2 (volume.restrict D))
        atTop (𝓝 0) := by
    intro c C hcc hc b f hf
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (hSt b hf)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
      fun k => eLpNorm_mul_le_of_bound (f := S b k f - f) hcc.aestronglyMeasurable
        ((hSs b k hf).continuous.aestronglyMeasurable.sub hf.aestronglyMeasurable) hc 2
  refine ⟨v, fun k => ⟨?_, ?_⟩, ?_, fun i => ?_⟩
  · exact ContDiff.sum fun b _ => (hζt b).1.mul (hSs b k hu)
  · have : v k = ∑ b, fun x => ζ b x * S b k u x := by ext x; simp [hv]
    rw [this]
    exact HasCompactSupport.finset_sum fun b _ => (hζt b).2.mul_right
  · have h0 : Tendsto (fun k => ∑ b : I, eLpNorm (fun x => ζ b x * (S b k u x - u x)) 2
        (volume.restrict D)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset I) fun b _ => by
        obtain ⟨C, hC⟩ := (hζt b).bound
        exact hterm _ C (hζt b).1.continuous hC b hu
      simpa only [Finset.sum_const_zero] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun k => ?_
    refine le_trans (le_of_eq ?_) (eLpNorm_sum_le (by norm_num))
    · apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
      have h3 : ∑ b, ζ b x = 1 := hζ1 x (subset_closure hx)
      simp only [Pi.sub_apply, Finset.sum_apply, hv, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, h3, one_mul]
  · have hm : ∀ (b : I), Continuous (partialDeriv i (ζ b)) := fun b => by
      have := (hζt b).1.continuous_fderiv (by simp)
      exact this.clm_apply continuous_const
    have h0 : Tendsto (fun k => ∑ b : I, (eLpNorm (fun x => partialDeriv i (ζ b) x *
        (S b k u x - u x)) 2 (volume.restrict D) + eLpNorm (fun x => ζ b x *
        (S b k (Du i) x - Du i x)) 2 (volume.restrict D))) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset I) fun b _ => by
        obtain ⟨C, hC⟩ := (hζt b).bound
        obtain ⟨C', hC'⟩ := (hζt b).partial_bound i
        exact (hterm _ C' (hm b) hC' b hu).add (hterm _ C (hζt b).1.continuous hC b (hDu i))
      simpa only [add_zero, Finset.sum_const_zero] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun k => ?_
    calc eLpNorm (partialDeriv i (v k) - Du i) 2 (volume.restrict D)
        = eLpNorm (∑ b, ((fun x => partialDeriv i (ζ b) x * (S b k u x - u x)) +
            fun x => ζ b x * (S b k (Du i) x - Du i x))) 2 (volume.restrict D) := by
          apply eLpNorm_congr_ae
          filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
          rw [Pi.sub_apply, hvd k i x hx, Finset.sum_apply]
          rfl
      _ ≤ ∑ b, eLpNorm ((fun x => partialDeriv i (ζ b) x * (S b k u x - u x)) +
            fun x => ζ b x * (S b k (Du i) x - Du i x)) 2 (volume.restrict D) :=
          eLpNorm_sum_le (by norm_num)
      _ ≤ _ := Finset.sum_le_sum fun b _ => eLpNorm_add_le (by norm_num)

end

/-! ### Shears of special domains

The maps `y ↦ y + d + (γ (y + d) - γ y) • ν` with `d ⊥ ν` preserve a special domain and its
volume, and move functions along the boundary. -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

section seminorm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*} [NormedAddCommGroup F]

/-- The `L²` seminorm as a real number. -/
private noncomputable def nr (μ : Measure α) (f : α → F) : ℝ := √(∫ x, ‖f x‖ ^ 2 ∂μ)

private theorem nr_nonneg (f : α → F) : 0 ≤ nr μ f := Real.sqrt_nonneg _

private theorem nr_sq (f : α → F) : nr μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => by positivity)

private theorem nr_eq_toReal {f : α → F} (hf : MemLp f 2 μ) : nr μ f = (eLpNorm f 2 μ).toReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), nr, Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

private theorem ofReal_nr {f : α → F} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (nr μ f) = eLpNorm f 2 μ := by
  rw [nr_eq_toReal hf, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

private theorem nr_toLp {f : α → F} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = nr μ f := by
  rw [nr_eq_toReal hf, Lp.norm_toLp]

private theorem nr_coe (f : Lp F 2 μ) : nr μ f = ‖f‖ := by
  rw [nr_eq_toReal (Lp.memLp f), Lp.norm_def]

private theorem nr_add_le {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    nr μ (fun x => f x + g x) ≤ nr μ f + nr μ g := by
  have h := nr_toLp (hf.add hg)
  rw [MemLp.toLp_add hf hg] at h
  calc nr μ (fun x => f x + g x) = ‖hf.toLp f + hg.toLp g‖ := h.symm
    _ ≤ _ := norm_add_le _ _
    _ = _ := by rw [nr_toLp, nr_toLp]

private theorem nr_sub_le {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    nr μ (fun x => f x - g x) ≤ nr μ f + nr μ g := by
  have h := nr_toLp (hf.sub hg)
  rw [MemLp.toLp_sub hf hg] at h
  calc nr μ (fun x => f x - g x) = ‖hf.toLp f - hg.toLp g‖ := h.symm
    _ ≤ _ := norm_sub_le _ _
    _ = _ := by rw [nr_toLp, nr_toLp]

private theorem nr_mono {F' : Type*} [NormedAddCommGroup F'] {f : α → F} {g : α → F'}
    (hg : MemLp g 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) : nr μ f ≤ C * nr μ g := by
  rw [nr, nr, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C),
    ← integral_const_mul]
  apply Real.sqrt_le_sqrt
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
    (hg.integrable_norm_pow (by norm_num) |>.const_mul _)
  filter_upwards [h] with x hx
  calc ‖f x‖ ^ 2 ≤ (C * ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    _ = _ := by ring

private theorem nr_congr {f g : α → F} (h : f =ᵐ[μ] g) : nr μ f = nr μ g := by
  rw [nr, nr]; congr 1; apply integral_congr_ae
  filter_upwards [h] with x hx; rw [hx]

/-- Cauchy–Schwarz for real functions. -/
private theorem abs_integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ nr μ f * nr μ g := by
  have h := abs_real_inner_le_norm (hg.toLp g) (hf.toLp f)
  rw [L2.inner_def, nr_toLp, nr_toLp] at h
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp

private theorem abs_integral_inner_le [InnerProductSpace ℝ F] {f g : α → F} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : |∫ x, ⟪f x, g x⟫ ∂μ| ≤ nr μ f * nr μ g := by
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def, nr_toLp, nr_toLp] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

private theorem integrable_inner_of_memLp [InnerProductSpace ℝ F] {f g : α → F} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => ⟪f x, g x⟫) μ := by
  have h := L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine h.congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

/-- If the seminorm of `f k - f` tends to zero, then the pairings converge. -/
private theorem tendsto_integral_inner [InnerProductSpace ℝ F] {f : ℕ → α → F} {f₀ g : α → F}
    (hf : ∀ k, MemLp (f k) 2 μ) (hf₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => nr μ (fun x => f k x - f₀ x)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, ⟪f k x, g x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪f₀ x, g x⟫ ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k => nr μ (fun x => f k x - f₀ x) * nr μ g) atTop (𝓝 0) := by
    simpa using h.mul_const (nr μ g)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h2
  rw [← integral_sub (integrable_inner_of_memLp (hf k) hg) (integrable_inner_of_memLp hf₀ hg)]
  simp_rw [← inner_sub_left]
  exact abs_integral_inner_le ((hf k).sub hf₀) hg

end seminorm

section shear
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The shear along the graph of `γ` in the direction `d`, vertical direction `ν`. -/
private noncomputable def sh (γ : E n → ℝ) (ν d y : E n) : E n := y + d + (γ (y + d) - γ y) • ν

/-- Data of a smooth special domain: `γ` smooth with bounded derivatives, constant along `ν`, and
an open set `G` preserved by the shears orthogonal to `ν`. -/
private structure SD (γ : E n → ℝ) (ν : E n) (G : Set (E n)) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  unit : ‖ν‖ = 1
  inv : ∀ (y : E n) (c : ℝ), γ (y + c • ν) = γ y
  isOpen : IsOpen G
  mem : ∀ y d, ⟪d, ν⟫ = 0 → (sh γ ν d y ∈ G ↔ y ∈ G)
  C_nonneg : 0 ≤ C
  b1 : ∀ y, ‖∇ γ y‖ ≤ C
  b2 : ∀ y d, ‖∇ γ (y + d) - ∇ γ y‖ ≤ C * ‖d‖
  b3 : ∀ y d, ‖∇ γ (y + d) + ∇ γ (y - d) - (2 : ℝ) • ∇ γ y‖ ≤ C * ‖d‖ ^ 2

variable {γ : E n → ℝ} {ν : E n} {G : Set (E n)} {C : ℝ}

private theorem SD.sh_sh (h : SD γ ν G C) (d d' y : E n) :
    sh γ ν d (sh γ ν d' y) = sh γ ν (d + d') y := by
  have h1 : γ (sh γ ν d' y + d) = γ (y + (d + d')) := by
    rw [sh, show y + d' + (γ (y + d') - γ y) • ν + d = y + (d + d') + (γ (y + d') - γ y) • ν by
      abel, h.inv]
  have h2 : γ (sh γ ν d' y) = γ (y + d') := by rw [sh, h.inv]
  rw [sh, h1, h2]
  simp only [sh]
  module

private theorem sh_zero (y : E n) : sh γ ν 0 y = y := by simp [sh]

private theorem SD.sh_neg_sh (h : SD γ ν G C) (d y : E n) : sh γ ν (-d) (sh γ ν d y) = y := by
  rw [h.sh_sh, neg_add_cancel, sh_zero]

private theorem SD.sh_sh_neg (h : SD γ ν G C) (d y : E n) : sh γ ν d (sh γ ν (-d) y) = y := by
  rw [h.sh_sh, add_neg_cancel, sh_zero]

private theorem SD.contDiff_sh (h : SD γ ν G C) (d : E n) : ContDiff ℝ ∞ (sh γ ν d) := by
  unfold sh
  exact (contDiff_id.add contDiff_const).add
    (((h.smooth.comp (contDiff_id.add contDiff_const)).sub h.smooth).smul contDiff_const)

private theorem SD.grad_inv (h : SD γ ν G C) (y : E n) (c : ℝ) : ∇ γ (y + c • ν) = ∇ γ y := by
  have : (fun z => γ (z + c • ν)) = γ := funext fun z => h.inv z c
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := γ) (x := y) (c • ν)
  rw [this] at h2
  rw [gradient, gradient, ← h2]

private theorem SD.grad_nu (h : SD γ ν G C) (y : E n) : ⟪∇ γ y, ν⟫ = 0 := by
  rw [inner_grad]
  have h1 : HasDerivAt (fun c : ℝ => γ (y + c • ν)) (fderiv ℝ γ y ν) 0 := by
    have h2 : HasDerivAt (fun c : ℝ => y + c • ν) ν 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y
    have h3 : HasFDerivAt γ (fderiv ℝ γ y) (y + (0 : ℝ) • ν) := by
      rw [zero_smul, add_zero]
      exact (h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  have h4 : (fun c : ℝ => γ (y + c • ν)) = fun _ => γ y := funext fun c => h.inv y c
  rw [h4] at h1
  exact h1.unique (hasDerivAt_const 0 _)

private theorem SD.hasFDerivAt_sh (h : SD γ ν G C) (d y : E n) :
    HasFDerivAt (sh γ ν d) (ContinuousLinearMap.id ℝ (E n) +
      (innerSL ℝ (∇ γ (y + d) - ∇ γ y)).smulRight ν) y := by
  have h0 : ∀ z, HasFDerivAt γ (innerSL ℝ (∇ γ z)) z := fun z => by
    have := (h.smooth.differentiable (by simp)).differentiableAt (x := z) |>.hasFDerivAt
    convert this using 1
    ext v; simp
  have h1 : HasFDerivAt (fun z => γ (z + d)) (innerSL ℝ (∇ γ (y + d))) y := by
    have := (h0 (y + d)).comp y ((hasFDerivAt_id y).add_const d)
    exact this.congr_fderiv (by ext v; simp)
  have h2 := ((hasFDerivAt_id y).add_const d).add ((h1.sub (h0 y)).smul_const ν)
  refine h2.congr_fderiv ?_
  rw [map_sub]

private theorem SD.det_eq_one (h : SD γ ν G C) (d y : E n) :
    (ContinuousLinearMap.id ℝ (E n) + (innerSL ℝ (∇ γ (y + d) - ∇ γ y)).smulRight ν).det = 1 := by
  have h1 : ((ContinuousLinearMap.id ℝ (E n) +
      (innerSL ℝ (∇ γ (y + d) - ∇ γ y)).smulRight ν : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
      LinearMap.transvection
        ((innerSL ℝ (∇ γ (y + d) - ∇ γ y) : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ) ν := by
    ext v; simp [LinearMap.transvection]
  rw [ContinuousLinearMap.det, h1, LinearMap.transvection.det]
  simp [h.grad_nu]

private theorem SD.image_sh (h : SD γ ν G C) {d : E n} (hd : ⟪d, ν⟫ = 0) : sh γ ν d '' G = G := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (h.mem x d hd).2 hx
  · intro hy
    exact ⟨sh γ ν (-d) y, (h.mem y (-d) (by rw [inner_neg_left, hd, neg_zero])).2 hy,
      h.sh_sh_neg d y⟩

/-- Change of variables along a shear. -/
private theorem SD.integral_sh (h : SD γ ν G C) {d : E n} (hd : ⟪d, ν⟫ = 0) (g : E n → F) :
    ∫ y in G, g (sh γ ν d y) = ∫ y in G, g y := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume h.isOpen.measurableSet
    (fun x _ => (h.hasFDerivAt_sh d x).hasFDerivWithinAt)
    (fun x _ y _ hxy => by
      have := congrArg (sh γ ν (-d)) hxy
      rwa [h.sh_neg_sh, h.sh_neg_sh] at this) g
  rw [h.image_sh hd] at h1
  rw [h1]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [h.det_eq_one, abs_one, one_smul])

omit [NormedSpace ℝ F] in
private theorem SD.nr_sh (h : SD γ ν G C) {d : E n} (hd : ⟪d, ν⟫ = 0) (g : E n → F) :
    nr (volume.restrict G) (fun y => g (sh γ ν d y)) = nr (volume.restrict G) g := by
  rw [nr, nr, h.integral_sh hd (fun y => ‖g y‖ ^ 2)]

private theorem SD.isTest_sh (h : SD γ ν G C) {v : E n → ℝ} (hv : IsTest v) (d : E n) :
    IsTest (fun y => v (sh γ ν d y)) := by
  refine ⟨hv.1.comp (h.contDiff_sh d), ?_⟩
  let e : E n ≃ₜ E n :=
    { toFun := sh γ ν d, invFun := sh γ ν (-d), left_inv := h.sh_neg_sh d
      right_inv := h.sh_sh_neg d
      continuous_toFun := (h.contDiff_sh d).continuous
      continuous_invFun := (h.contDiff_sh (-d)).continuous }
  exact hv.2.comp_homeomorph e

private theorem SD.grad_sh (h : SD γ ν G C) {v : E n → ℝ} (hv : ContDiff ℝ ∞ v) (d y : E n) :
    ∇ (fun y => v (sh γ ν d y)) y = ∇ v (sh γ ν d y) +
      ⟪∇ v (sh γ ν d y), ν⟫ • (∇ γ (y + d) - ∇ γ y) := by
  apply ext_inner_right ℝ
  intro w
  have h1 := ((hv.differentiable (by simp)).differentiableAt (x := sh γ ν d y)).hasFDerivAt.comp y
    (h.hasFDerivAt_sh d y)
  rw [inner_grad]
  change fderiv ℝ (v ∘ sh γ ν d) y w = _
  rw [h1.fderiv, inner_add_left, real_inner_smul_left, inner_grad, inner_grad]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, map_add,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, smul_eq_mul]
  ring

private theorem SD.hasDerivAt_sh (h : SD γ ν G C) (d y : E n) (s : ℝ) :
    HasDerivAt (fun s : ℝ => sh γ ν (s • d) y) (d + ⟪∇ γ (y + s • d), d⟫ • ν) s := by
  have h1 : HasDerivAt (fun s : ℝ => y + s • d) d s := by
    simpa using ((hasDerivAt_id s).smul_const d).const_add y
  have h2 : HasDerivAt (fun s : ℝ => γ (y + s • d)) ⟪∇ γ (y + s • d), d⟫ s := by
    rw [inner_grad]
    exact ((h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s h1
  exact h1.add ((h2.sub_const (γ y)).smul_const ν)

private theorem SD.norm_dir_le (h : SD γ ν G C) (d z : E n) :
    ‖d + ⟪∇ γ z, d⟫ • ν‖ ≤ (1 + C) * ‖d‖ := by
  calc ‖d + ⟪∇ γ z, d⟫ • ν‖ ≤ ‖d‖ + ‖⟪∇ γ z, d⟫ • ν‖ := norm_add_le _ _
    _ ≤ ‖d‖ + C * ‖d‖ := by
        rw [norm_smul, h.unit, mul_one]
        gcongr
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.b1 z) (norm_nonneg _))
    _ = _ := by ring

/-- Translation along a shear costs at most the gradient, in `L²`. -/
private theorem SD.nr_sub_sh_le [CompleteSpace F] (h : SD γ ν G C) {δ : E n → F}
    (hδ : ContDiff ℝ ∞ δ)
    (hc : HasCompactSupport δ) {d : E n} (hd : ⟪d, ν⟫ = 0) :
    nr (volume.restrict G) (fun y => δ (sh γ ν d y) - δ y) ≤
      (1 + C) * ‖d‖ * nr (volume.restrict G) (fderiv ℝ δ) := by
  set K : ℝ := (1 + C) * ‖d‖ with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith [h.C_nonneg]) (norm_nonneg _)
  have hcont : Continuous (fderiv ℝ δ) := hδ.continuous_fderiv (by simp)
  have hshc : Continuous (fun p : ℝ × E n => sh γ ν (p.1 • d) p.2) := by
    have := h.smooth.continuous
    unfold sh; fun_prop
  -- pointwise bound
  have hpt : ∀ y, ‖δ (sh γ ν d y) - δ y‖ ^ 2 ≤
      K ^ 2 * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖ ^ 2 := by
    intro y
    have hcs : Continuous (fun s : ℝ => fderiv ℝ δ (sh γ ν (s • d) y)) :=
      hcont.comp (hshc.comp (by fun_prop : Continuous fun s : ℝ => (s, y)))
    have hdir : Continuous (fun s : ℝ => d + ⟪∇ γ (y + s • d), d⟫ • ν) := by
      have hg : Continuous (∇ γ) :=
        (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
          (h.smooth.continuous_fderiv (by simp))
      fun_prop
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => δ (sh γ ν (s • d) y))
        (fderiv ℝ δ (sh γ ν (s • d) y) (d + ⟪∇ γ (y + s • d), d⟫ • ν)) s := fun s =>
      ((hδ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
        (h.hasDerivAt_sh d y s)
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun s _ => hder s) ((hcs.clm_apply hdir).intervalIntegrable _ _)
    simp only [one_smul, zero_smul, sh_zero] at hft
    rw [← hft, intervalIntegral.integral_of_le zero_le_one]
    have hle : ‖∫ s in Ioc (0 : ℝ) 1, fderiv ℝ δ (sh γ ν (s • d) y)
        (d + ⟪∇ γ (y + s • d), d⟫ • ν)‖ ≤
        K * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖ := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hcs.norm.const_mul K).integrableOn_Ioc) ?_
      refine ae_of_all _ fun s => (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (h.norm_dir_le d _) (norm_nonneg _)
    have hcsq : (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖) ^ 2 ≤
        ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖ ^ 2 := by
      have hm : MemLp (fun s : ℝ => ‖fderiv ℝ δ (sh γ ν (s • d) y)‖) 2
          (volume.restrict (Ioc (0 : ℝ) 1)) := by
        rw [memLp_two_iff_integrable_sq hcs.norm.aestronglyMeasurable]
        exact (hcs.norm.pow 2).integrableOn_Ioc
      have h1 := abs_integral_mul_le hm (memLp_const (μ := volume.restrict (Ioc (0 : ℝ) 1)) (1 : ℝ))
      have h2 : nr (volume.restrict (Ioc (0 : ℝ) 1)) (fun _ => (1 : ℝ)) = 1 := by simp [nr]
      simp only [mul_one, h2] at h1
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, nr_sq] at h3
      simpa using h3
    calc _ ≤ (K * ∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = K ^ 2 * (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcsq (sq_nonneg _)
  -- integrate and swap
  have hDm : MemLp (fderiv ℝ δ) 2 (volume.restrict G) :=
    hcont.memLp_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  have hfin : Integrable (fun y => ‖fderiv ℝ δ y‖ ^ 2) (volume.restrict G) :=
    hDm.integrable_norm_pow (by norm_num)
  have hswap : ∫⁻ y in G, ENNReal.ofReal (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖ ^ 2)
      = ENNReal.ofReal (∫ y in G, ‖fderiv ℝ δ y‖ ^ 2) := by
    have h1 : ∀ y, ENNReal.ofReal (∫ s in Ioc (0 : ℝ) 1, ‖fderiv ℝ δ (sh γ ν (s • d) y)‖ ^ 2) =
        ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fderiv ℝ δ (sh γ ν (s • d) y)‖ ^ 2) := fun y =>
      ofReal_integral_eq_lintegral_ofReal
        (((hcont.comp (hshc.comp (by fun_prop : Continuous fun s : ℝ => (s, y)))).norm.pow 2
          ).integrableOn_Ioc) (ae_of_all _ fun _ => by positivity)
    simp_rw [h1]
    rw [lintegral_lintegral_swap]
    · have h2 : ∀ s : ℝ, ∫⁻ y in G, ENNReal.ofReal (‖fderiv ℝ δ (sh γ ν (s • d) y)‖ ^ 2) =
          ENNReal.ofReal (∫ y in G, ‖fderiv ℝ δ y‖ ^ 2) := by
        intro s
        have hsd : ⟪s • d, ν⟫ = 0 := by rw [real_inner_smul_left, hd, mul_zero]
        rw [← h.integral_sh hsd (fun y => ‖fderiv ℝ δ y‖ ^ 2)]
        rw [ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => by positivity)]
        have hcc : HasCompactSupport (fun y => fderiv ℝ δ (sh γ ν (s • d) y)) := by
          let e : E n ≃ₜ E n :=
            { toFun := sh γ ν (s • d), invFun := sh γ ν (-(s • d)), left_inv := h.sh_neg_sh _
              right_inv := h.sh_sh_neg _
              continuous_toFun := (h.contDiff_sh _).continuous
              continuous_invFun := (h.contDiff_sh _).continuous }
          exact (hc.fderiv (𝕜 := ℝ)).comp_homeomorph e
        exact ((hcont.comp (h.contDiff_sh _).continuous).memLp_of_hasCompactSupport (p := 2)
          hcc).integrable_norm_pow (by norm_num)
      simp_rw [h2]
      simp
    · apply Measurable.aemeasurable
      apply Continuous.measurable
      apply ENNReal.continuous_ofReal.comp
      exact ((hcont.comp (hshc.comp (continuous_snd.prodMk continuous_fst))).norm.pow 2)
  have hfinal : ∫ y in G, ‖δ (sh γ ν d y) - δ y‖ ^ 2 ≤ K ^ 2 * ∫ y in G, ‖fderiv ℝ δ y‖ ^ 2 := by
    have hnn : 0 ≤ K ^ 2 * ∫ y in G, ‖fderiv ℝ δ y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => by positivity)
    rw [← ENNReal.ofReal_le_ofReal_iff hnn]
    have hcs : HasCompactSupport (fun y => δ (sh γ ν d y) - δ y) := by
      let e : E n ≃ₜ E n :=
        { toFun := sh γ ν d, invFun := sh γ ν (-d), left_inv := h.sh_neg_sh d
          right_inv := h.sh_sh_neg d
          continuous_toFun := (h.contDiff_sh d).continuous
          continuous_invFun := (h.contDiff_sh (-d)).continuous }
      exact (hc.comp_homeomorph e).sub hc
    have hm : MemLp (fun y => δ (sh γ ν d y) - δ y) 2 (volume.restrict G) :=
      ((hδ.continuous.comp (h.contDiff_sh d).continuous).sub
        hδ.continuous).memLp_of_hasCompactSupport hcs
    rw [ofReal_integral_eq_lintegral_ofReal (hm.integrable_norm_pow (by norm_num))
      (ae_of_all _ fun _ => by positivity), ENNReal.ofReal_mul (sq_nonneg K), ← hswap,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg K)]
    exact ENNReal.ofReal_le_ofReal (hpt y)
  rw [nr, nr, ← Real.sqrt_sq hK0, ← Real.sqrt_mul (sq_nonneg K)]
  exact Real.sqrt_le_sqrt hfinal

end shear

end

/-! ### Tangential difference quotients -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ}

private theorem grad_sub {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : E n) :
    ∇ (fun y => f y - g y) y = ∇ f y - ∇ g y := by
  have h1 := (hf.differentiable (by simp)).differentiableAt (x := y)
  have h2 := (hg.differentiable (by simp)).differentiableAt (x := y)
  rw [gradient, gradient, gradient, fderiv_fun_sub h1 h2, map_sub]

private theorem grad_mul {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : E n) :
    ∇ (fun y => f y * g y) y = f y • ∇ g y + g y • ∇ f y := by
  have h1 := (hf.differentiable (by simp)).differentiableAt (x := y)
  have h2 := (hg.differentiable (by simp)).differentiableAt (x := y)
  rw [gradient, gradient, gradient, fderiv_fun_mul h1 h2, map_add, map_smul, map_smul]

private theorem grad_smul (c : ℝ) {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (y : E n) :
    ∇ (fun y => c * f y) y = c • ∇ f y := by
  have h1 := (hf.differentiable (by simp)).differentiableAt (x := y)
  rw [gradient, gradient, fderiv_const_mul h1, map_smul]

private theorem IsTest.sub {f g : E n → ℝ} (hf : IsTest f) (hg : IsTest g) :
    IsTest (fun y => f y - g y) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

private theorem IsTest.add {f g : E n → ℝ} (hf : IsTest f) (hg : IsTest g) :
    IsTest (fun y => f y + g y) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

private theorem IsTest.mul {f g : E n → ℝ} (hf : IsTest f) (hg : ContDiff ℝ ∞ g) :
    IsTest (fun y => f y * g y) := ⟨hf.1.mul hg, hf.2.mul_right⟩

private theorem IsTest.mul' {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hg : IsTest g) :
    IsTest (fun y => f y * g y) := ⟨hf.mul hg.1, hg.2.mul_left⟩

private theorem norm_grad (v : E n → ℝ) (y : E n) : ‖∇ v y‖ = ‖fderiv ℝ v y‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private theorem nr_grad {μ : Measure (E n)} (v : E n → ℝ) : nr μ (∇ v) = nr μ (fderiv ℝ v) := by
  simp only [nr, norm_grad]

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

private theorem nr_sub_sq {f g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    nr μ (fun x => f x - g x) ^ 2 = nr μ f ^ 2 - 2 * (∫ x, ⟪f x, g x⟫ ∂μ) + nr μ g ^ 2 := by
  rw [nr_sq, nr_sq, nr_sq, ← integral_const_mul]
  have h1 := hf.integrable_norm_pow (p := 2) (by norm_num)
  have h2 := hg.integrable_norm_pow (p := 2) (by norm_num)
  have h3 := (integrable_inner_of_memLp hf hg).const_mul 2
  have h4 : Integrable (fun x => ‖f x‖ ^ 2 - 2 * ⟪f x, g x⟫) μ := h1.sub h3
  rw [← integral_sub h1 h3, ← integral_add h4 h2]
  exact integral_congr_ae (ae_of_all _ fun x => norm_sub_sq_real _ _)

private theorem integral_inner_sub_right {f g h : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) : ∫ x, ⟪f x, g x - h x⟫ ∂μ = (∫ x, ⟪f x, g x⟫ ∂μ) - ∫ x, ⟪f x, h x⟫ ∂μ := by
  rw [← integral_sub (integrable_inner_of_memLp hf hg) (integrable_inner_of_memLp hf hh)]
  simp_rw [inner_sub_right]

end

variable {γ : E n → ℝ} {ν : E n} {G : Set (E n)} {C : ℝ}

private theorem SD.continuous_grad (h : SD γ ν G C) : Continuous (∇ γ) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (h.smooth.continuous_fderiv (by simp))

private theorem SD.sh_grad (h : SD γ ν G C) (d y : E n) : ∇ γ (sh γ ν d y) = ∇ γ (y + d) := by
  rw [sh, h.grad_inv]

private theorem SD.sh_sub_grad (h : SD γ ν G C) (d y : E n) : ∇ γ (sh γ ν d y - d) = ∇ γ y := by
  rw [sh, show y + d + (γ (y + d) - γ y) • ν - d = y + (γ (y + d) - γ y) • ν by abel, h.grad_inv]

/-- Second-order expansion of the Dirichlet energy along a shear and its inverse. -/
private theorem SD.energy_expansion (h : SD γ ν G C) {w : E n → ℝ} (hw : IsTest w) {d : E n}
    (hd : ⟪d, ν⟫ = 0) :
    nr (volume.restrict G) (∇ fun y => w (sh γ ν d y)) ^ 2 +
      nr (volume.restrict G) (∇ fun y => w (sh γ ν (-d) y)) ^ 2 ≤
      2 * nr (volume.restrict G) (∇ w) ^ 2 +
        (2 * C + 2 * C ^ 2) * ‖d‖ ^ 2 * nr (volume.restrict G) (∇ w) ^ 2 := by
  have hd' : ⟪-d, ν⟫ = 0 := by rw [inner_neg_left, hd, neg_zero]
  have key : ∀ d : E n, ⟪d, ν⟫ = 0 → nr (volume.restrict G) (∇ fun y => w (sh γ ν d y)) ^ 2 =
      ∫ z in G, ‖∇ w z + ⟪∇ w z, ν⟫ • (∇ γ z - ∇ γ (z - d))‖ ^ 2 := by
    intro d hd
    rw [nr_sq, ← h.integral_sh hd fun z => ‖∇ w z + ⟪∇ w z, ν⟫ • (∇ γ z - ∇ γ (z - d))‖ ^ 2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ‖∇ (fun y => w (sh γ ν d y)) y‖ ^ 2 = ‖∇ w (sh γ ν d y) + ⟪∇ w (sh γ ν d y), ν⟫ •
      (∇ γ (sh γ ν d y) - ∇ γ (sh γ ν d y - d))‖ ^ 2
    rw [h.grad_sh hw.1, h.sh_grad, h.sh_sub_grad]
  have hw2 := hw.grad_memLp 2 (volume.restrict G)
  have hint : ∀ d : E n, Integrable
      (fun z => ‖∇ w z + ⟪∇ w z, ν⟫ • (∇ γ z - ∇ γ (z - d))‖ ^ 2) (volume.restrict G) := by
    intro d
    have hc1 := hw.continuous_grad
    have hc2 := h.continuous_grad
    have hcs : HasCompactSupport (fun z => ∇ w z + ⟪∇ w z, ν⟫ • (∇ γ z - ∇ γ (z - d))) :=
      hw.grad_support.mono fun z hz h0 => hz (by
        change ∇ w z + ⟪∇ w z, ν⟫ • (∇ γ z - ∇ γ (z - d)) = 0
        rw [h0, inner_zero_left, zero_smul, add_zero])
    have : Continuous (fun z => ∇ w z + ⟪∇ w z, ν⟫ • (∇ γ z - ∇ γ (z - d))) := by fun_prop
    exact (this.memLp_of_hasCompactSupport (p := 2) hcs).integrable_norm_pow (by norm_num)
  rw [key d hd, key (-d) hd', ← integral_add (hint d) (hint (-d)), nr_sq, ← add_mul,
    ← integral_const_mul]
  refine integral_mono ((hint d).add (hint (-d)))
    ((hw2.integrable_norm_pow (by norm_num)).const_mul _) fun z => ?_
  simp only [sub_neg_eq_add]
  set g := ∇ w z
  set b₁ := ∇ γ z - ∇ γ (z - d) with hb₁
  set b₂ := ∇ γ z - ∇ γ (z + d) with hb₂
  have hgν : |⟪g, ν⟫| ≤ ‖g‖ := (abs_real_inner_le_norm _ _).trans (by rw [h.unit, mul_one])
  have e1 : ‖b₁‖ ≤ C * ‖d‖ := by
    have := h.b2 (z - d) d
    rwa [sub_add_cancel] at this
  have e2 : ‖b₂‖ ≤ C * ‖d‖ := by rw [hb₂, norm_sub_rev]; exact h.b2 z d
  have e3 : ‖b₁ + b₂‖ ≤ C * ‖d‖ ^ 2 := by
    have := h.b3 z d
    rw [← norm_neg] at this
    convert this using 2
    rw [hb₁, hb₂, two_smul]; abel
  have e4 : ⟪g, ν⟫ * ⟪g, b₁ + b₂⟫ ≤ ‖g‖ * (‖g‖ * (C * ‖d‖ ^ 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hgν ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left e3 (norm_nonneg _))) (abs_nonneg _) (norm_nonneg _)
  have e5 : ⟪g, ν⟫ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgν 2
  have e6 : ‖b₁‖ ^ 2 ≤ (C * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  have e7 : ‖b₂‖ ^ 2 ≤ (C * ‖d‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  have e8 : ⟪g, ν⟫ ^ 2 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2) ≤ ‖g‖ ^ 2 * (2 * (C * ‖d‖) ^ 2) :=
    mul_le_mul e5 (by linarith) (by positivity) (by positivity)
  have e9 : ‖g + ⟪g, ν⟫ • b₁‖ ^ 2 + ‖g + ⟪g, ν⟫ • b₂‖ ^ 2 =
      2 * ‖g‖ ^ 2 + 2 * (⟪g, ν⟫ * ⟪g, b₁ + b₂⟫) + ⟪g, ν⟫ ^ 2 * (‖b₁‖ ^ 2 + ‖b₂‖ ^ 2) := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right,
      norm_smul, norm_smul,
      inner_add_right, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [e9]
  nlinarith

private theorem tang_arith {C D A ε N a b c p q v J₁ J₂ : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (id1 : N ^ 2 + a = p + q - 2 * v + 2 * J₁)
    (id2 : b + c = J₂)
    (hexp : p + q ≤ 2 * v + (2 * C + 2 * C ^ 2) * D ^ 2 * A ^ 2)
    (hz : 2 * J₁ + J₂ ≤ 2 * (A * ((1 + C) * D * N) + A * ((1 + 2 * C) * D * N) +
      ε * ((8 + 4 * C) * A))) :
    N ^ 2 ≤ (2 * ((2 * C + 2 * C ^ 2) + 2 * (2 + 3 * C) ^ 2) + 4 * (8 + 4 * C)) *
      (D ^ 2 * A ^ 2 + ε * A) := by
  have main : N ^ 2 ≤ (2 * C + 2 * C ^ 2) * D ^ 2 * A ^ 2 + 2 * ((2 + 3 * C) * (D * A) * N) +
      2 * (ε * ((8 + 4 * C) * A)) := by
    have : A * ((1 + C) * D * N) + A * ((1 + 2 * C) * D * N) = (2 + 3 * C) * (D * A) * N := by
      ring
    linarith
  have young : 2 * ((2 + 3 * C) * (D * A) * N) ≤ N ^ 2 / 2 + 2 * ((2 + 3 * C) * (D * A)) ^ 2 := by
    nlinarith [sq_nonneg (N - 2 * ((2 + 3 * C) * (D * A)))]
  have hp1 : 0 ≤ ε * A := mul_nonneg hε hA
  have hp2 : 0 ≤ D ^ 2 * A ^ 2 := by positivity
  have e1 : N ^ 2 ≤ 2 * ((2 * C + 2 * C ^ 2) + 2 * (2 + 3 * C) ^ 2) * (D ^ 2 * A ^ 2) +
      4 * (8 + 4 * C) * (ε * A) := by linarith
  have e2 : 0 ≤ 2 * ((2 * C + 2 * C ^ 2) + 2 * (2 + 3 * C) ^ 2) * (ε * A) := by positivity
  have e3 : 0 ≤ 4 * (8 + 4 * C) * (D ^ 2 * A ^ 2) := by positivity
  linarith

/-- **Tangential energy estimate.** A smooth approximate Neumann solution on a special domain has
`L²`-bounded difference quotients of its gradient along shears. -/
private theorem SD.tangential (h : SD γ ν G C) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (w : E n → ℝ) (F₀ : E n → ℝ) (F₁ : E n → E n) (ε A : ℝ), IsTest w →
      MemLp F₀ 2 (volume.restrict G) → ContDiff ℝ ∞ F₁ → HasCompactSupport F₁ → 0 ≤ ε →
      nr (volume.restrict G) F₀ ≤ A → nr (volume.restrict G) F₁ ≤ A →
      nr (volume.restrict G) (fderiv ℝ F₁) ≤ A → nr (volume.restrict G) (∇ w) ≤ A →
      nr (volume.restrict G) w ≤ A →
      (∀ ψ, IsTest ψ → |(∫ y in G, ⟪∇ w y, ∇ ψ y⟫) + (∫ y in G, w y * ψ y) -
        (∫ y in G, F₀ y * ψ y) - ∫ y in G, ⟪F₁ y, ∇ ψ y⟫| ≤
          ε * (nr (volume.restrict G) (∇ ψ) + nr (volume.restrict G) ψ)) →
      ∀ d : E n, ⟪d, ν⟫ = 0 → ‖d‖ ≤ 1 →
        nr (volume.restrict G) (fun y => ∇ (fun y => w (sh γ ν d y)) y - ∇ w y) ^ 2 ≤
          K * (‖d‖ ^ 2 * A ^ 2 + ε * A) := by
  have hC := h.C_nonneg
  refine ⟨2 * ((2 * C + 2 * C ^ 2) + 2 * (2 + 3 * C) ^ 2) + 4 * (8 + 4 * C), by positivity, ?_⟩
  intro w F₀ F₁ ε A hw hF₀ hF₁ hF₁c hε hA0 hA1 hA2 hA3 hA4 heq d hd hd1
  set μ := volume.restrict G with hμ
  have hA : 0 ≤ A := (nr_nonneg _).trans hA0
  have hd' : ⟪-d, ν⟫ = 0 := by rw [inner_neg_left, hd, neg_zero]
  set W := fun y => w (sh γ ν d y) with hW
  set V := fun y => w (sh γ ν (-d) y) with hV
  have hWt : IsTest W := h.isTest_sh hw d
  have hVt : IsTest V := h.isTest_sh hw (-d)
  set δ := fun y => w y - W y with hδ
  have hδt : IsTest δ := hw.sub hWt
  set δ' := fun y => δ (sh γ ν (-d) y) with hδ'
  have hδ't : IsTest δ' := h.isTest_sh hδt (-d)
  set z := fun y => δ y - δ' y with hz
  have hzt : IsTest z := hδt.sub hδ't
  have hzeq : ∀ y, z y = 2 * w y - W y - V y := by
    intro y
    simp only [hz, hδ', hδ, hW, hV, h.sh_sh_neg]; ring
  have hzfun : z = fun y => (w y - W y) - (V y - w y) := by
    ext y; rw [hzeq]; ring
  have m1 := hw.grad_memLp 2 μ
  have m2 := hWt.grad_memLp 2 μ
  have m3 := hVt.grad_memLp 2 μ
  have m4 := hδt.grad_memLp 2 μ
  have m5 := hδ't.grad_memLp 2 μ
  have k1 := hw.memLp 2 μ
  have k2 := hWt.memLp 2 μ
  have k3 := hVt.memLp 2 μ
  have k4 := hδt.memLp 2 μ
  have k5 := hδ't.memLp 2 μ
  have mF₁ : MemLp F₁ 2 μ := hF₁.continuous.memLp_of_hasCompactSupport hF₁c
  -- the energy identity
  set N2 := nr μ (fun y => ∇ W y - ∇ w y) ^ 2 + nr μ (fun y => W y - w y) ^ 2 with hN2
  have gz : ∀ y, ∇ z y = ∇ w y - ∇ W y - (∇ V y - ∇ w y) := by
    intro y
    rw [hzfun, grad_sub (hw.1.sub hWt.1) (hVt.1.sub hw.1), grad_sub hw.1 hWt.1, grad_sub hVt.1 hw.1]
  have id1 : nr μ (fun y => ∇ W y - ∇ w y) ^ 2 + nr μ (fun y => ∇ V y - ∇ w y) ^ 2 =
      nr μ (∇ W) ^ 2 + nr μ (∇ V) ^ 2 - 2 * nr μ (∇ w) ^ 2 + 2 * ∫ y, ⟪∇ w y, ∇ z y⟫ ∂μ := by
    rw [nr_sub_sq m2 m1, nr_sub_sq m3 m1]
    have : ∫ y, ⟪∇ w y, ∇ z y⟫ ∂μ = nr μ (∇ w) ^ 2 - (∫ y, ⟪∇ W y, ∇ w y⟫ ∂μ) -
        ((∫ y, ⟪∇ V y, ∇ w y⟫ ∂μ) - nr μ (∇ w) ^ 2) := by
      simp_rw [gz]
      have a1 : MemLp (fun y => ∇ w y - ∇ W y) 2 μ := m1.sub m2
      have a2 : MemLp (fun y => ∇ V y - ∇ w y) 2 μ := m3.sub m1
      rw [integral_inner_sub_right m1 a1 a2, integral_inner_sub_right m1 m1 m2,
        integral_inner_sub_right m1 m3 m1, nr_sq]
      simp_rw [real_inner_self_eq_norm_sq, real_inner_comm (∇ w _)]
    rw [this]; ring
  have id2 : nr μ (fun y => W y - w y) ^ 2 + nr μ (fun y => V y - w y) ^ 2 =
      nr μ W ^ 2 + nr μ V ^ 2 - 2 * nr μ w ^ 2 + 2 * ∫ y, w y * z y ∂μ := by
    rw [nr_sub_sq k2 k1, nr_sub_sq k3 k1]
    have : ∫ y, w y * z y ∂μ = nr μ w ^ 2 - (∫ y, ⟪W y, w y⟫ ∂μ) -
        ((∫ y, ⟪V y, w y⟫ ∂μ) - nr μ w ^ 2) := by
      have e : ∀ y, w y * z y = ⟪w y, w y - W y - (V y - w y)⟫ := fun y => by
        rw [hzfun]; simp; ring
      simp_rw [e]
      have a1 : MemLp (fun y => w y - W y) 2 μ := k1.sub k2
      have a2 : MemLp (fun y => V y - w y) 2 μ := k3.sub k1
      rw [integral_inner_sub_right k1 a1 a2, integral_inner_sub_right k1 k1 k2,
        integral_inner_sub_right k1 k3 k1, nr_sq]
      simp_rw [real_inner_self_eq_norm_sq, real_inner_comm (w _)]
    rw [this]; ring
  have hWn : nr μ W = nr μ w := h.nr_sh hd w
  have hVn : nr μ V = nr μ w := h.nr_sh hd' w
  have hexp := h.energy_expansion hw hd
  -- bounds of the right-hand side against `z`
  have hδn : nr μ (∇ δ) = nr μ (fun y => ∇ W y - ∇ w y) := by
    rw [nr, nr]; congr 1; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hδ, grad_sub hw.1 hWt.1]; rw [norm_sub_rev]
  set N := nr μ (fun y => ∇ W y - ∇ w y) with hN
  have hN0 : 0 ≤ N := nr_nonneg _
  have t1 : |∫ y, F₀ y * z y ∂μ| ≤ A * ((1 + C) * ‖d‖ * N) := by
    refine (abs_integral_mul_le hF₀ (hzt.memLp 2 μ)).trans ?_
    refine mul_le_mul hA0 ?_ (nr_nonneg _) hA
    have := h.nr_sub_sh_le hδt.1 hδt.2 hd'
    rw [norm_neg, ← nr_grad, hδn] at this
    refine le_trans (le_of_eq ?_) this
    rw [nr, nr]; congr 1; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hz, hδ']; rw [norm_sub_rev]
  have t2 : |∫ y, ⟪F₁ y, ∇ z y⟫ ∂μ| ≤ A * ((1 + 2 * C) * ‖d‖ * N) := by
    set Fs := fun y => F₁ (sh γ ν d y) with hFs
    have mFs : MemLp Fs 2 μ := by
      refine (hF₁.continuous.comp (h.contDiff_sh d).continuous).memLp_of_hasCompactSupport ?_
      let e : E n ≃ₜ E n :=
        { toFun := sh γ ν d, invFun := sh γ ν (-d), left_inv := h.sh_neg_sh d
          right_inv := h.sh_sh_neg d
          continuous_toFun := (h.contDiff_sh d).continuous
          continuous_invFun := (h.contDiff_sh (-d)).continuous }
      exact hF₁c.comp_homeomorph e
    set B := fun y => ⟪∇ δ y, ν⟫ • (∇ γ y - ∇ γ (y + d)) with hB
    have hBc : Continuous B := by
      have := hδt.continuous_grad; have := h.continuous_grad; fun_prop
    have mB : MemLp B 2 μ := hBc.memLp_of_hasCompactSupport
      (hδt.grad_support.mono fun y hy h0 => hy (by
        simp only [hB]; rw [h0, inner_zero_left, zero_smul]))
    have hBn : nr μ B ≤ C * ‖d‖ * N := by
      rw [← hδn]
      refine nr_mono m4 (by positivity) (ae_of_all _ fun y => ?_)
      rw [hB]; simp only [norm_smul, Real.norm_eq_abs]
      have e1 : |⟪∇ δ y, ν⟫| ≤ ‖∇ δ y‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [h.unit, mul_one])
      have e2 : ‖∇ γ y - ∇ γ (y + d)‖ ≤ C * ‖d‖ := by rw [norm_sub_rev]; exact h.b2 y d
      calc _ ≤ ‖∇ δ y‖ * (C * ‖d‖) := mul_le_mul e1 e2 (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have e1 : ∫ y, ⟪F₁ y, ∇ δ' y⟫ ∂μ = (∫ y, ⟪Fs y, ∇ δ y⟫ ∂μ) + ∫ y, ⟪Fs y, B y⟫ ∂μ := by
      rw [← integral_add (integrable_inner_of_memLp mFs m4) (integrable_inner_of_memLp mFs mB),
        hμ, ← h.integral_sh hd]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [hδ', h.grad_sh hδt.1, h.sh_neg_sh, ← sub_eq_add_neg, h.sh_sub_grad, h.sh_grad, hFs,
        hB, inner_add_right]
    have e2 : ∫ y, ⟪F₁ y, ∇ z y⟫ ∂μ = (∫ y, ⟪F₁ y - Fs y, ∇ δ y⟫ ∂μ) - ∫ y, ⟪Fs y, B y⟫ ∂μ := by
      have : ∀ y, ⟪F₁ y, ∇ z y⟫ = ⟪F₁ y, ∇ δ y - ∇ δ' y⟫ := fun y => by
        rw [hz, grad_sub hδt.1 hδ't.1]
      simp_rw [this]
      rw [integral_inner_sub_right mF₁ m4 m5, e1]
      have : ∫ y, ⟪F₁ y - Fs y, ∇ δ y⟫ ∂μ = (∫ y, ⟪F₁ y, ∇ δ y⟫ ∂μ) - ∫ y, ⟪Fs y, ∇ δ y⟫ ∂μ := by
        rw [← integral_sub (integrable_inner_of_memLp mF₁ m4) (integrable_inner_of_memLp mFs m4)]
        simp_rw [inner_sub_left]
      rw [this]; ring
    have e3 : nr μ (fun y => F₁ y - Fs y) ≤ (1 + C) * ‖d‖ * A := by
      have := h.nr_sub_sh_le hF₁ hF₁c hd
      have e : nr μ (fun y => F₁ y - Fs y) = nr μ (fun y => F₁ (sh γ ν d y) - F₁ y) := by
        rw [nr, nr]; congr 1; refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [hFs]; rw [norm_sub_rev]
      rw [e]
      exact this.trans (mul_le_mul_of_nonneg_left hA2 (by positivity))
    have e4 : nr μ Fs ≤ A := by rw [hFs, h.nr_sh hd F₁]; exact hA1
    rw [e2]
    refine (abs_sub _ _).trans ?_
    have e5 := (abs_integral_inner_le (mF₁.sub mFs) m4).trans
      (mul_le_mul e3 hδn.le (nr_nonneg _) (by positivity))
    have e6 := (abs_integral_inner_le mFs mB).trans
      (mul_le_mul e4 hBn (nr_nonneg _) hA)
    simp only [Pi.sub_apply] at e5
    refine (add_le_add e5 e6).trans (le_of_eq ?_)
    ring
  -- size of `z`
  have hexp1 : ∀ d : E n, ⟪d, ν⟫ = 0 → ‖d‖ ≤ 1 →
      nr μ (∇ fun y => w (sh γ ν d y)) ≤ (1 + C) * A := by
    intro d hd hd1
    have mws : MemLp (fun y => ∇ w (sh γ ν d y)) 2 μ := by
      refine (hw.continuous_grad.comp (h.contDiff_sh d).continuous).memLp_of_hasCompactSupport ?_
      let e : E n ≃ₜ E n :=
        { toFun := sh γ ν d, invFun := sh γ ν (-d), left_inv := h.sh_neg_sh d
          right_inv := h.sh_sh_neg d
          continuous_toFun := (h.contDiff_sh d).continuous
          continuous_invFun := (h.contDiff_sh (-d)).continuous }
      exact hw.grad_support.comp_homeomorph e
    have e1 := nr_mono (μ := μ) (f := ∇ fun y => w (sh γ ν d y)) mws
      (by positivity : 0 ≤ 1 + C) (ae_of_all _ fun y => by
        rw [h.grad_sh hw.1]
        set g := ∇ w (sh γ ν d y)
        have hgν : |⟪g, ν⟫| ≤ ‖g‖ := (abs_real_inner_le_norm _ _).trans (by rw [h.unit, mul_one])
        have hb : ‖∇ γ (y + d) - ∇ γ y‖ ≤ C := (h.b2 y d).trans (mul_le_of_le_one_right hC hd1)
        calc ‖g + ⟪g, ν⟫ • (∇ γ (y + d) - ∇ γ y)‖ ≤ ‖g‖ + ‖⟪g, ν⟫ • (∇ γ (y + d) - ∇ γ y)‖ :=
              norm_add_le _ _
          _ ≤ ‖g‖ + ‖g‖ * C := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add le_rfl (mul_le_mul hgν hb (norm_nonneg _) (norm_nonneg _))
          _ = (1 + C) * ‖g‖ := by ring)
    rw [h.nr_sh hd (∇ w)] at e1
    exact e1.trans (mul_le_mul_of_nonneg_left hA3 (by positivity))
  have hexpW : nr μ (∇ W) ≤ (1 + C) * A := hexp1 d hd hd1
  have hexpV : nr μ (∇ V) ≤ (1 + C) * A := hexp1 (-d) hd' (by rwa [norm_neg])
  have sz1 : nr μ (∇ z) ≤ (4 + 2 * C) * A := by
    have a1 : MemLp (fun y => ∇ w y - ∇ W y) 2 μ := m1.sub m2
    have a2 : MemLp (fun y => ∇ V y - ∇ w y) 2 μ := m3.sub m1
    have e : nr μ (∇ z) = nr μ (fun y => ∇ w y - ∇ W y - (∇ V y - ∇ w y)) :=
      nr_congr (ae_of_all _ gz)
    rw [e]
    have := nr_sub_le a1 a2
    have b1 := nr_sub_le m1 m2
    have b2 := nr_sub_le m3 m1
    linarith
  have sz2 : nr μ z ≤ 4 * A := by
    have a1 : MemLp (fun y => w y - W y) 2 μ := k1.sub k2
    have a2 : MemLp (fun y => V y - w y) 2 μ := k3.sub k1
    rw [hzfun]
    have := nr_sub_le a1 a2
    have b1 := nr_sub_le k1 k2
    have b2 := nr_sub_le k3 k1
    linarith
  have hz1 := (abs_le.1 (heq z hzt)).2
  have hz2 : ε * (nr μ (∇ z) + nr μ z) ≤ ε * ((8 + 4 * C) * A) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hε
  have hz3 := (abs_le.1 t1).2
  have hz4 := (abs_le.1 t2).2
  rw [hWn, hVn] at id2
  have hsq4 : (2 * C + 2 * C ^ 2) * ‖d‖ ^ 2 * nr μ (∇ w) ^ 2 ≤
      (2 * C + 2 * C ^ 2) * ‖d‖ ^ 2 * A ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nr_nonneg _) hA3 2) (by positivity)
  exact tang_arith hC hA hε (sq_nonneg (nr μ (fun y => ∇ V y - ∇ w y)))
    (sq_nonneg (nr μ (fun y => W y - w y))) (sq_nonneg (nr μ (fun y => V y - w y)))
    id1 id2 (hexp.trans (add_le_add le_rfl hsq4)) (by linarith)

end

/-! ### The normal second derivative -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {γ : E n → ℝ} {ν : E n} {G : Set (E n)} {C : ℝ}

/-- Continuous compactly supported functions. -/
private def CC (h : E n → ℝ) : Prop := Continuous h ∧ HasCompactSupport h

private theorem CC.memLp {h : E n → ℝ} (hh : CC h) (μ : Measure (E n))
    [IsFiniteMeasureOnCompacts μ] :
    MemLp h 2 μ := hh.1.memLp_of_hasCompactSupport hh.2

/-- Test functions supported in `G`. -/
private def TG (G : Set (E n)) (η : E n → ℝ) : Prop := IsTest η ∧ tsupport η ⊆ G

private theorem TG.mul {η θ : E n → ℝ} (hη : TG G η) (hθ : ContDiff ℝ ∞ θ) :
    TG G (fun y => θ y * η y) :=
  ⟨hη.1.mul' hθ, (tsupport_mul_subset_right (f := θ) (g := η)).trans hη.2⟩

private theorem IsTest.cc_grad {η : E n → ℝ} (hη : IsTest η) (b : E n) :
    CC (fun y => ⟪∇ η y, b⟫) := by
  refine ⟨by have := hη.continuous_grad; fun_prop, hη.grad_support.mono fun y hy h0 => hy ?_⟩
  change ⟪∇ η y, b⟫ = 0
  rw [h0, inner_zero_left]

private theorem CC.mul {η θ : E n → ℝ} (hη : CC η) (hθ : Continuous θ) : CC (fun y => θ y * η y) :=
  ⟨hθ.mul hη.1, hη.2.mul_left⟩

/-- Integration by parts for smooth functions. -/
private theorem integral_grad_mul {w η : E n → ℝ} (hw : ContDiff ℝ ∞ w) (hη : IsTest η) (a : E n) :
    ∫ y, ⟪∇ w y, a⟫ * η y = -∫ y, w y * ⟪∇ η y, a⟫ := by
  have hd1 : Differentiable ℝ w := hw.differentiable (by simp)
  have hd2 : Differentiable ℝ η := hη.1.differentiable (by simp)
  have c1 : Continuous fun y => fderiv ℝ w y a := (hw.continuous_fderiv (by simp)).clm_apply
    continuous_const
  have c2 : Continuous fun y => fderiv ℝ η y a := (hη.1.continuous_fderiv (by simp)).clm_apply
    continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := w) (g := η)
    (v := a) ((c1.mul hη.1.continuous).integrable_of_hasCompactSupport hη.2.mul_left)
    ((hw.continuous.mul c2).integrable_of_hasCompactSupport
      ((hη.2.fderiv_apply (𝕜 := ℝ) a).mul_left))
    ((hw.continuous.mul hη.1.continuous).integrable_of_hasCompactSupport hη.2.mul_left)
    (fun x _ => hd1 x) (fun x _ => hd2 x)
  simp_rw [inner_grad]
  rw [h, neg_neg]

private theorem contDiff_grad_inner {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (b : E n) :
    ContDiff ℝ ∞ (fun y => ⟪∇ η y, b⟫) := by
  simp_rw [inner_grad]
  exact (hη.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem setIntegral_eq_of_TG {η : E n → ℝ} (hη : tsupport η ⊆ G) (f : E n → ℝ) :
    ∫ y in G, f y * η y = ∫ y, f y * η y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (hη h), mul_zero]

private theorem tsupport_grad_inner {η : E n → ℝ} (b : E n) :
    tsupport (fun y => ⟪∇ η y, b⟫) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  have : fderiv ℝ η y ≠ 0 := fun h => hy (by simp [h])
  exact support_fderiv_subset ℝ this

private theorem symm_grad {w η : E n → ℝ} (hw : ContDiff ℝ ∞ w) (hη : TG G η) (a b : E n) :
    ∫ y in G, ⟪∇ w y, a⟫ * ⟪∇ η y, b⟫ = ∫ y in G, ⟪∇ w y, b⟫ * ⟪∇ η y, a⟫ := by
  have key : ∀ a b : E n, ∫ y in G, ⟪∇ w y, a⟫ * ⟪∇ η y, b⟫ =
      -∫ y, w y * iteratedFDeriv ℝ 2 η y ![a, b] := by
    intro a b
    rw [setIntegral_eq_of_TG ((tsupport_grad_inner b).trans hη.2), integral_grad_mul hw
      ⟨contDiff_grad_inner hη.1.1 b, (hη.1.cc_grad b).2⟩]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    congr 1
    rw [inner_grad, iteratedFDeriv_two_apply]
    simp_rw [inner_grad]
    have h1 : DifferentiableAt ℝ (fderiv ℝ η) y :=
      ((hη.1.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
    rw [fderiv_clm_apply h1 (differentiableAt_const b)]
    simp
  rw [key, key]
  congr 2 with y
  congr 1
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have := ContDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) (n := ∞) (f := η) (x := y)
    hη.1.1.contDiffAt (by simp)
  exact this a b

private theorem SD.contDiff_beta (h : SD γ ν G C) (e : E n) : ContDiff ℝ ∞ (fun y => ⟪∇ γ y, e⟫) :=
  contDiff_grad_inner h.smooth e

private theorem SD.beta_inv (h : SD γ ν G C) (e y : E n) (c : ℝ) :
    ⟪∇ γ (y + c • ν), e⟫ = ⟪∇ γ y, e⟫ := by rw [h.grad_inv]

/-- A smooth function constant along `ν` has no derivative along `ν`. -/
private theorem grad_nu_of_inv {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hinv : ∀ (y : E n) (c : ℝ), θ (y + c • ν) = θ y) (y : E n) : ⟪∇ θ y, ν⟫ = 0 := by
  rw [inner_grad]
  have h2 : HasDerivAt (fun c : ℝ => y + c • ν) ν 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y
  have h3 : HasFDerivAt θ (fderiv ℝ θ y) (y + (0 : ℝ) • ν) := by
    rw [zero_smul, add_zero]
    exact (hθ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 := h3.comp_hasDerivAt 0 h2
  have h4 : (θ ∘ fun c : ℝ => y + c • ν) = fun _ => θ y := funext fun c => hinv y c
  rw [h4] at h1
  exact h1.unique (hasDerivAt_const 0 _)

private theorem grad_nu_mul {θ η : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η)
    (hinv : ∀ (y : E n) (c : ℝ), θ (y + c • ν) = θ y) (y : E n) :
    ⟪∇ (fun y => θ y * η y) y, ν⟫ = θ y * ⟪∇ η y, ν⟫ := by
  rw [grad_mul hθ hη, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    grad_nu_of_inv hθ hinv, mul_zero, add_zero]

/-- The pairing of a component of a vector field with a function. -/
private noncomputable def pr (G : Set (E n)) (g : E n → E n) (a : E n) (h : E n → ℝ) : ℝ :=
  ∫ y in G, ⟪g y, a⟫ * h y

section pr
variable {g : E n → E n}

private theorem comp_memLp (hg : MemLp g 2 (volume.restrict G)) (a : E n) :
    MemLp (fun y => ⟪g y, a⟫) 2 (volume.restrict G) := hg.inner_const a

private theorem pr_integrable (hg : MemLp g 2 (volume.restrict G)) (a : E n) {h : E n → ℝ}
    (hh : CC h) :
    Integrable (fun y => ⟪g y, a⟫ * h y) (volume.restrict G) :=
  (comp_memLp hg a).integrable_mul (hh.memLp _)

private theorem pr_add (hg : MemLp g 2 (volume.restrict G)) (a : E n) {h k : E n → ℝ} (hh : CC h)
    (hk : CC k) : pr G g a (fun y => h y + k y) = pr G g a h + pr G g a k := by
  rw [pr, pr, pr, ← integral_add (pr_integrable hg a hh) (pr_integrable hg a hk)]
  simp_rw [mul_add]

private theorem pr_sub (hg : MemLp g 2 (volume.restrict G)) (a : E n) {h k : E n → ℝ} (hh : CC h)
    (hk : CC k) : pr G g a (fun y => h y - k y) = pr G g a h - pr G g a k := by
  rw [pr, pr, pr, ← integral_sub (pr_integrable hg a hh) (pr_integrable hg a hk)]
  simp_rw [mul_sub]

private theorem pr_congr (a : E n) {h k : E n → ℝ} (hhk : ∀ y, h y = k y) :
    pr G g a h = pr G g a k := by
  rw [show h = k from funext hhk]

end pr

/-- The derivative along the tangential field `e + ⟨∇γ, e⟩ ν`. -/
private noncomputable def Xd (γ : E n → ℝ) (ν e : E n) (η : E n → ℝ) (y : E n) : ℝ :=
  ⟪∇ η y, e⟫ + ⟪∇ γ y, e⟫ * ⟪∇ η y, ν⟫

private theorem SD.cc_Xd (h : SD γ ν G C) {η : E n → ℝ} (hη : IsTest η) (e : E n) :
    CC (Xd γ ν e η) := by
  have h1 := (hη.cc_grad ν).mul (h.contDiff_beta e).continuous
  exact ⟨(hη.cc_grad e).1.add h1.1, (hη.cc_grad e).2.add h1.2⟩

private theorem nr_mul_le {θ η : E n → ℝ} {B : ℝ} (hB : ∀ y, |θ y| ≤ B) (hη : IsTest η) :
    nr (volume.restrict G) (fun y => θ y * η y) ≤ B * nr (volume.restrict G) η :=
  nr_mono (hη.memLp 2 _) ((abs_nonneg _).trans (hB 0)) (ae_of_all _ fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))

/-- **Normal derivative from the equation.** Tangential bounds, the weak equation and symmetry of
second derivatives bound all second derivatives. -/
private theorem SD.all_second (h : SD γ ν G C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (g : E n → E n) (B : ℝ), 0 ≤ B →
    MemLp g 2 (volume.restrict G) →
    (∀ (a e : E n), ‖a‖ ≤ 1 → ‖e‖ ≤ 1 → ⟪e, ν⟫ = 0 → ∀ η, TG G η →
      |pr G g a (Xd γ ν e η)| ≤ B * nr (volume.restrict G) η) →
    (∀ η, TG G η → |∫ y in G, ⟪g y, ∇ η y⟫| ≤ B * nr (volume.restrict G) η) →
    (∀ (a b : E n) η, TG G η →
      pr G g a (fun y => ⟪∇ η y, b⟫) = pr G g b (fun y => ⟪∇ η y, a⟫)) →
    ∀ (a b : E n), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ η, TG G η →
      |pr G g a (fun y => ⟪∇ η y, b⟫)| ≤ K * B * nr (volume.restrict G) η := by
  have hC := h.C_nonneg
  have hνν : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h.unit]; norm_num
  set K₁ : ℝ := 1 + n * (1 + C) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨1 + (C + 1) * (1 + K₁ * (1 + C)), by positivity, ?_⟩
  intro g B hB hg hT hE hS
  have hbd : ∀ (e : E n), ‖e‖ ≤ 1 → ∀ y, |⟪∇ γ y, e⟫| ≤ C := fun e he y =>
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (h.b1 y) he (norm_nonneg _) hC).trans (mul_one C).le)
  have hν1 : ‖ν‖ ≤ 1 := h.unit.le
  have hP1 : ∀ e : E n, ‖e‖ ≤ 1 → ‖projAlong ν e‖ ≤ 1 := fun e he =>
    (norm_projAlong_le h.unit e).trans he
  have hPν : ∀ e : E n, ⟪projAlong ν e, ν⟫ = 0 := fun e => by
    rw [projAlong_apply, inner_sub_left, real_inner_smul_left, hνν, real_inner_comm]; ring
  have hβP : ∀ e y : E n, ⟪∇ γ y, projAlong ν e⟫ = ⟪∇ γ y, e⟫ := fun e y => by
    rw [projAlong_apply, inner_sub_right, inner_smul_right, h.grad_nu]; ring
  -- moving a normal derivative onto `g ⋅ ν`
  have hmove : ∀ a : E n, ‖a‖ ≤ 1 → ∀ θ : E n → ℝ, ContDiff ℝ ∞ θ →
      (∀ (y : E n) (c : ℝ), θ (y + c • ν) = θ y) → ∀ η, TG G η →
      pr G g a (fun y => θ y * ⟪∇ η y, ν⟫) =
        pr G g ν (Xd γ ν (projAlong ν a) (fun y => θ y * η y)) +
          pr G g ν (fun y => ⟪∇ (fun y => (⟪a, ν⟫ - ⟪∇ γ y, a⟫) * (θ y * η y)) y, ν⟫) := by
    intro a ha θ hθ hθi η hη
    have hθη := hη.mul hθ
    have hc : ContDiff ℝ ∞ (fun y => ⟪a, ν⟫ - ⟪∇ γ y, a⟫) :=
      contDiff_const.sub (h.contDiff_beta a)
    have hci : ∀ (y : E n) (c : ℝ), (⟪a, ν⟫ - ⟪∇ γ (y + c • ν), a⟫) = ⟪a, ν⟫ - ⟪∇ γ y, a⟫ :=
      fun y c => by rw [h.grad_inv]
    rw [← pr_add hg ν (h.cc_Xd hθη.1 _) ((hθη.mul hc).1.cc_grad ν)]
    rw [pr_congr (k := fun y => ⟪∇ (fun y => θ y * η y) y, ν⟫) a
      (fun y => (grad_nu_mul hθ hη.1.1 hθi y).symm), hS a ν _ hθη]
    refine pr_congr ν fun y => ?_
    rw [grad_nu_mul hc hθη.1.1 hci, Xd, hβP, projAlong_apply, inner_sub_right, inner_smul_right,
      real_inner_comm a ν]
    ring
  -- the pure normal derivative
  set m : E n → ℝ := fun y => 1 + ∑ i, ⟪∇ γ y, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 with hm
  have hms : ContDiff ℝ ∞ m := contDiff_const.add
    (ContDiff.sum fun i _ => (h.contDiff_beta _).pow 2)
  have hm1 : ∀ y, 1 ≤ m y := fun y =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmi : ∀ (y : E n) (c : ℝ), m (y + c • ν) = m y := fun y c => by simp only [hm, h.grad_inv]
  have hε1 : ∀ i : Fin n, ‖(EuclideanSpace.single i (1 : ℝ) : E n)‖ ≤ 1 := fun i => by simp
  have hU0 : ∀ η, TG G η → |pr G g ν (fun y => m y * ⟪∇ η y, ν⟫)| ≤
      K₁ * B * nr (volume.restrict G) η := by
    intro η hη
    set ε : Fin n → E n := fun i => EuclideanSpace.single i (1 : ℝ) with hε
    have hpt : ∀ y, ⟪g y, ∇ η y⟫ = ⟪g y, ν⟫ * (m y * ⟪∇ η y, ν⟫) +
        ∑ i, (⟪g y, projAlong ν (ε i)⟫ * Xd γ ν (projAlong ν (ε i)) η y -
          (⟪g y, projAlong ν (ε i)⟫ * (⟪∇ γ y, ε i⟫ * ⟪∇ η y, ν⟫) +
            ⟪g y, ν⟫ * (⟪∇ γ y, ε i⟫ ^ 2 * ⟪∇ η y, ν⟫))) := by
      intro y
      have e1 : ∀ u v : E n, ⟪u, v⟫ = ∑ i, ⟪u, ε i⟫ * ⟪v, ε i⟫ := fun u v => by
        have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_inner_mul_inner u v
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [EuclideanSpace.basisFun_apply, hε]; rw [real_inner_comm v]
      have e2 : ⟪g y, ∇ η y⟫ = ⟪g y, ν⟫ * ⟪∇ η y, ν⟫ +
          ∑ i, ⟪g y, projAlong ν (ε i)⟫ * ⟪∇ η y, projAlong ν (ε i)⟫ := by
        have e3 : ∀ u i, ⟪u, projAlong ν (ε i)⟫ = ⟪projAlong ν u, ε i⟫ := fun u i => by
          rw [projAlong_apply, projAlong_apply, inner_sub_right, inner_sub_left, inner_smul_right,
            real_inner_smul_left, real_inner_comm u ν]; ring
        simp_rw [e3]
        rw [← e1, projAlong_apply, projAlong_apply]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, hνν]
        rw [real_inner_comm (g y) ν, real_inner_comm (∇ η y) ν]; ring
      rw [e2, hm]
      simp only [Xd, hβP]
      rw [add_mul, mul_add, one_mul, Finset.sum_mul, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hβc : ∀ i, ContDiff ℝ ∞ (fun y => ⟪∇ γ y, ε i⟫) := fun i => h.contDiff_beta _
    have i1 : ∀ i, Integrable (fun y => ⟪g y, projAlong ν (ε i)⟫ * Xd γ ν (projAlong ν (ε i)) η y)
        (volume.restrict G) := fun i => pr_integrable hg _ (h.cc_Xd hη.1 _)
    have i2 : ∀ i, Integrable (fun y => ⟪g y, projAlong ν (ε i)⟫ * (⟪∇ γ y, ε i⟫ * ⟪∇ η y, ν⟫))
        (volume.restrict G) := fun i =>
      pr_integrable hg _ ((hη.1.cc_grad ν).mul (hβc i).continuous)
    have i3 : ∀ i, Integrable (fun y => ⟪g y, ν⟫ * (⟪∇ γ y, ε i⟫ ^ 2 * ⟪∇ η y, ν⟫))
        (volume.restrict G) := fun i =>
      pr_integrable hg _ ((hη.1.cc_grad ν).mul ((hβc i).continuous.pow 2))
    have hint : ∫ y in G, ⟪g y, ∇ η y⟫ = pr G g ν (fun y => m y * ⟪∇ η y, ν⟫) +
        ∑ i, (pr G g (projAlong ν (ε i)) (Xd γ ν (projAlong ν (ε i)) η) -
          (pr G g (projAlong ν (ε i)) (fun y => ⟪∇ γ y, ε i⟫ * ⟪∇ η y, ν⟫) +
            pr G g ν (fun y => ⟪∇ γ y, ε i⟫ ^ 2 * ⟪∇ η y, ν⟫))) := by
      have i4 : ∀ i, Integrable (fun y => ⟪g y, projAlong ν (ε i)⟫ * (⟪∇ γ y, ε i⟫ * ⟪∇ η y, ν⟫) +
          ⟪g y, ν⟫ * (⟪∇ γ y, ε i⟫ ^ 2 * ⟪∇ η y, ν⟫)) (volume.restrict G) :=
        fun i => (i2 i).add (i3 i)
      have i5 : ∀ i, Integrable (fun y => ⟪g y, projAlong ν (ε i)⟫ *
          Xd γ ν (projAlong ν (ε i)) η y - (⟪g y, projAlong ν (ε i)⟫ *
          (⟪∇ γ y, ε i⟫ * ⟪∇ η y, ν⟫) + ⟪g y, ν⟫ * (⟪∇ γ y, ε i⟫ ^ 2 * ⟪∇ η y, ν⟫)))
          (volume.restrict G) := fun i => (i1 i).sub (i4 i)
      simp_rw [hpt]
      rw [integral_add (pr_integrable hg ν ((hη.1.cc_grad ν).mul hms.continuous))
        (integrable_finsetSum _ fun i _ => i5 i), integral_finsetSum _ fun i _ => i5 i]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (i1 i) (i4 i), integral_add (i2 i) (i3 i)]
      rfl
    have hQ : ∀ i, pr G g (projAlong ν (ε i)) (fun y => ⟪∇ γ y, ε i⟫ * ⟪∇ η y, ν⟫) +
        pr G g ν (fun y => ⟪∇ γ y, ε i⟫ ^ 2 * ⟪∇ η y, ν⟫) =
        pr G g ν (Xd γ ν (projAlong ν (ε i)) (fun y => ⟪∇ γ y, ε i⟫ * η y)) := by
      intro i
      have hPP : projAlong ν (projAlong ν (ε i)) = projAlong ν (ε i) := by
        rw [projAlong_apply, real_inner_comm, hPν, zero_smul, sub_zero]
      rw [hmove _ (hP1 _ (hε1 i)) _ (hβc i) (fun y c => h.beta_inv _ y c) η hη, hPP, add_assoc,
        ← pr_add hg ν]
      · rw [add_eq_left]
        rw [pr_congr (k := fun _ => 0)]
        · simp [pr]
        · intro y
          rw [grad_nu_mul (contDiff_const.sub (h.contDiff_beta _)) (hη.mul (hβc i)).1.1
            (fun y c => by rw [h.grad_inv]), grad_nu_mul (hβc i) hη.1.1
            (fun y c => h.beta_inv _ y c), hPν, hβP]
          ring
      · exact ((hη.mul (hβc i)).mul (contDiff_const.sub (h.contDiff_beta _))).1.cc_grad ν
      · exact (hη.1.cc_grad ν).mul ((hβc i).continuous.pow 2)
    simp_rw [hQ] at hint
    have hsum : |∑ i, (pr G g (projAlong ν (ε i)) (Xd γ ν (projAlong ν (ε i)) η) -
        pr G g ν (Xd γ ν (projAlong ν (ε i)) (fun y => ⟪∇ γ y, ε i⟫ * η y)))| ≤
        ∑ _i : Fin n, (1 + C) * B * nr (volume.restrict G) η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (abs_sub _ _).trans ?_
      have a1 := hT _ _ (hP1 _ (hε1 i)) (hP1 _ (hε1 i)) (hPν _) η hη
      have a2 := hT ν _ hν1 (hP1 _ (hε1 i)) (hPν (ε i)) _ (hη.mul (hβc i))
      have a3 := mul_le_mul_of_nonneg_left (nr_mul_le (G := G) (hbd _ (hε1 i)) hη.1) hB
      calc _ ≤ B * nr (volume.restrict G) η + B * (C * nr (volume.restrict G) η) :=
            add_le_add a1 (a2.trans a3)
        _ = _ := by ring
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h4 := hE η hη
    rw [hint] at h4
    rw [abs_le] at h4 hsum ⊢
    rw [hK₁]
    constructor <;> nlinarith [h4.1, h4.2, hsum.1, hsum.2]
  have hU : ∀ η, TG G η → |pr G g ν (fun y => ⟪∇ η y, ν⟫)| ≤
      K₁ * B * nr (volume.restrict G) η := by
    intro η hη
    have hmi' : ContDiff ℝ ∞ (fun y => (m y)⁻¹) :=
      hms.inv fun y => (zero_lt_one.trans_le (hm1 y)).ne'
    have h1 := hU0 _ (hη.mul hmi')
    rw [pr_congr (k := fun y => ⟪∇ η y, ν⟫) ν (fun y => by
      rw [grad_nu_mul hmi' hη.1.1 (fun y c => by rw [hmi]), ← mul_assoc,
        mul_inv_cancel₀ (zero_lt_one.trans_le (hm1 y)).ne', one_mul])] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := nr_mul_le (G := G) (θ := fun y => (m y)⁻¹) (B := 1) (fun y => by
      rw [abs_of_pos (inv_pos.2 (zero_lt_one.trans_le (hm1 y)))]
      exact inv_le_one_of_one_le₀ (hm1 y)) hη.1
    rwa [one_mul] at this
  -- a weighted normal derivative of any component
  have hN : ∀ a : E n, ‖a‖ ≤ 1 → ∀ θ : E n → ℝ, ContDiff ℝ ∞ θ → ∀ D, (∀ y, |θ y| ≤ D) →
      (∀ (y : E n) (c : ℝ), θ (y + c • ν) = θ y) → ∀ η, TG G η →
      |pr G g a (fun y => θ y * ⟪∇ η y, ν⟫)| ≤
        D * (1 + K₁ * (1 + C)) * B * nr (volume.restrict G) η := by
    intro a ha θ hθ D hD hθi η hη
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
    rw [hmove a ha θ hθ hθi η hη]
    have hc : ContDiff ℝ ∞ (fun y => ⟪a, ν⟫ - ⟪∇ γ y, a⟫) :=
      contDiff_const.sub (h.contDiff_beta a)
    have hcb : ∀ y, |⟪a, ν⟫ - ⟪∇ γ y, a⟫| ≤ 1 + C := fun y =>
      (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
        (by rw [h.unit, mul_one]; exact ha)) (hbd a ha y))
    have hn1 := nr_mul_le (G := G) hD hη.1
    have hn2 := nr_mul_le (G := G) hcb (hη.mul hθ).1
    have a1 := hT ν _ hν1 (hP1 a ha) (hPν a) _ (hη.mul hθ)
    have a2 := hU _ ((hη.mul hθ).mul hc)
    refine (abs_add_le _ _).trans ?_
    have a3 := mul_le_mul_of_nonneg_left hn1 hB
    have a4 := mul_le_mul_of_nonneg_left (hn2.trans
      (mul_le_mul_of_nonneg_left hn1 (by positivity))) (mul_nonneg hK₁0 hB)
    nlinarith
  intro a b ha hb η hη
  have e : ∀ y, ⟪∇ η y, b⟫ = Xd γ ν (projAlong ν b) η y +
      (⟪b, ν⟫ - ⟪∇ γ y, b⟫) * ⟪∇ η y, ν⟫ := fun y => by
    rw [Xd, hβP, projAlong_apply, inner_sub_right, inner_smul_right, real_inner_comm b ν]; ring
  have hc : ContDiff ℝ ∞ (fun y => ⟪b, ν⟫ - ⟪∇ γ y, b⟫) := contDiff_const.sub (h.contDiff_beta b)
  have hcb : ∀ y, |⟪b, ν⟫ - ⟪∇ γ y, b⟫| ≤ C + 1 := fun y =>
    (abs_sub _ _).trans (by
      have h1 : |⟪b, ν⟫| ≤ 1 := (abs_real_inner_le_norm b ν).trans (by
        rw [h.unit, mul_one]; exact hb)
      have h2 := hbd b hb y
      linarith)
  rw [pr_congr a e, pr_add hg a (h.cc_Xd hη.1 _) ((hη.1.cc_grad ν).mul hc.continuous)]
  refine (abs_add_le _ _).trans ?_
  have a1 := hT a _ ha (hP1 b hb) (hPν b) η hη
  have a2 := hN a ha _ hc _ hcb (fun y c => by rw [h.grad_inv]) η hη
  nlinarith

end

/-! ### Local second derivative bounds -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

variable {n : ℕ} {γ : E n → ℝ} {ν : E n} {G : Set (E n)} {C : ℝ}

private theorem SD.norm_sh_sub_le (h : SD γ ν G C) (d y : E n) {s : ℝ} (hs : 0 ≤ s) :
    ‖sh γ ν (s • d) y - y‖ ≤ (1 + C) * ‖d‖ * s := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ)
    (f := fun s : ℝ => sh γ ν (s • d) y) (x := 0) (y := s)
    (fun x _ => (h.hasDerivAt_sh d y x).hasDerivWithinAt)
    (fun x _ => h.norm_dir_le d _) convex_univ (mem_univ _) (mem_univ _)
  simpa [sh_zero, abs_of_nonneg hs] using h1

private theorem pr_neg_right (g : E n → E n) (a : E n) (f : E n → ℝ) :
    pr G g a (fun y => -f y) = -pr G g a f := by
  rw [pr, pr, ← integral_neg]; simp_rw [mul_neg]

private theorem pr_tendsto {w : ℕ → E n → ℝ} {g : E n → E n} (hw : ∀ k, IsTest (w k))
    (hg : MemLp g 2 (volume.restrict G))
    (hlim : Tendsto (fun k => nr (volume.restrict G) (fun y => ∇ (w k) y - g y)) atTop (𝓝 0))
    (a : E n) {f : E n → ℝ} (hf : CC f) :
    Tendsto (fun k => pr G (∇ (w k)) a f) atTop (𝓝 (pr G g a f)) := by
  have h1 : MemLp (fun y => f y • a) 2 (volume.restrict G) :=
    (hf.1.smul continuous_const).memLp_of_hasCompactSupport hf.2.smul_right
  have h2 := tendsto_integral_inner (fun k => (hw k).grad_memLp 2 (volume.restrict G)) hg h1 hlim
  simp_rw [inner_smul_right] at h2
  simp only [pr]
  simpa only [mul_comm] using h2

/-- Difference quotients along shears converge weakly against an `L²` field. -/
private theorem SD.pr_quot_tendsto (h : SD γ ν G C) {g : E n → E n}
    (hg : MemLp g 2 (volume.restrict G))
    (a e : E n) {η : E n → ℝ} (hη : IsTest η) :
    Tendsto (fun m : ℕ => pr G g a (fun y => ((m : ℝ) + 1) *
      (η (sh γ ν (((m : ℝ) + 1)⁻¹ • (-e)) y) - η y))) atTop (𝓝 (-pr G g a (Xd γ ν e η))) := by
  rw [← pr_neg_right]
  obtain ⟨M, hM⟩ := hη.grad_bound
  obtain ⟨R, hR⟩ := hη.2.isCompact.isBounded.subset_closedBall 0
  have hC := h.C_nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set L : ℝ := (1 + C) * ‖e‖ with hL
  have hL0 : 0 ≤ L := by positivity
  set S := Metric.closedBall (0 : E n) (R + L) with hS
  have hSm : MemLp (S.indicator fun _ => M * L) 2 (volume.restrict G) := by
    refine memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _ (Or.inr ?_)
    exact ((Measure.le_iff'.1 Measure.restrict_le_self S).trans_lt
      (isCompact_closedBall (0 : E n) (R + L)).measure_lt_top).ne
  have hshc : ∀ d, Continuous (sh γ ν d) := fun d => (h.contDiff_sh d).continuous
  apply tendsto_integral_of_dominated_convergence
    (fun y => ‖⟪g y, a⟫‖ * S.indicator (fun _ => M * L) y)
  · intro m
    exact (comp_memLp hg a).aestronglyMeasurable.mul (((hη.1.continuous.comp (hshc _)).sub
      hη.1.continuous).const_smul ((m : ℝ) + 1)).aestronglyMeasurable
  · exact (comp_memLp hg a).norm.integrable_mul hSm
  · intro m
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmi : 0 ≤ ((m : ℝ) + 1)⁻¹ := (inv_pos.2 hm).le
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, norm_mul, Real.norm_of_nonneg hm.le]
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ)
        (f := fun s : ℝ => η (sh γ ν (s • (-e)) y)) (x := 0) (y := ((m : ℝ) + 1)⁻¹)
        (C := M * L)
        (fun x _ => (((hη.1.differentiable
          (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt x
          (h.hasDerivAt_sh (-e) y x)).hasDerivWithinAt)
        (fun x _ => (ContinuousLinearMap.le_opNorm _ _).trans (by
          have := h.norm_dir_le (-e) (y + x • (-e))
          rw [norm_neg] at this
          exact mul_le_mul (by rw [← norm_grad]; exact hM _) this (norm_nonneg _) hM0))
        convex_univ (mem_univ _) (mem_univ _)
      simp only [zero_smul, sh_zero, sub_zero, Real.norm_of_nonneg hmi] at h1
      calc _ ≤ ((m : ℝ) + 1) * (M * L * ((m : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left h1 hm.le
        _ = M * L := by field_simp
    · rw [indicator_of_notMem hy]
      have hyn : R + L < ‖y‖ := by simpa [hS] using hy
      have h0 : ∀ z, R < ‖z‖ → η z = 0 := fun z hz =>
        image_eq_zero_of_notMem_tsupport fun hz' => by
          have := hR hz'; rw [mem_closedBall_zero_iff] at this; linarith
      have hmi1 : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have h2 := h.norm_sh_sub_le (-e) y hmi
      rw [norm_neg] at h2
      have h3 : ‖y‖ - ‖sh γ ν (((m : ℝ) + 1)⁻¹ • (-e)) y‖ ≤ L := by
        refine (norm_sub_norm_le _ _).trans ?_
        rw [norm_sub_rev]
        exact h2.trans (mul_le_of_le_one_right hL0 hmi1)
      change ‖((m : ℝ) + 1) * (η (sh γ ν (((m : ℝ) + 1)⁻¹ • (-e)) y) - η y)‖ ≤ 0
      rw [h0 _ (by linarith), h0 _ (by linarith), sub_zero, mul_zero, norm_zero]
  · refine ae_of_all _ fun y => ?_
    have h1 := ((hη.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) (h.hasDerivAt_sh (-e) y 0)
    have h2 := h1.tendsto_slope_zero
    have h3 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        exact (inv_pos.2 this).ne'
    have h4 := h2.comp h3
    simp only [Function.comp_def, zero_add, zero_smul, sh_zero, inv_inv, smul_eq_mul, add_zero]
      at h4
    have h5 : (fderiv ℝ η y) (-e + ⟪∇ γ y, -e⟫ • ν) = -Xd γ ν e η y := by
      simp only [Xd, map_add, map_neg, map_smul, inner_neg_right, ← inner_grad, smul_eq_mul]
      ring
    rw [h5] at h4
    exact h4.const_mul _

/-- **Local `H²` bound.** Second derivatives of the limit of smooth approximate Neumann solutions
on a special domain are bounded in `L²` by the data. -/
private theorem SD.h2 (h : SD γ ν G C) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (w F₀ : ℕ → E n → ℝ) (F₁ : ℕ → E n → E n) (ε : ℕ → ℝ) (A : ℝ) (g : E n → E n),
      (∀ k, IsTest (w k)) → (∀ k, MemLp (F₀ k) 2 (volume.restrict G)) →
      (∀ k, ContDiff ℝ ∞ (F₁ k)) → (∀ k, HasCompactSupport (F₁ k)) → (∀ k, 0 ≤ ε k) →
      Tendsto ε atTop (𝓝 0) → (∀ k, nr (volume.restrict G) (F₀ k) ≤ A) →
      (∀ k, nr (volume.restrict G) (F₁ k) ≤ A) →
      (∀ k, nr (volume.restrict G) (fderiv ℝ (F₁ k)) ≤ A) →
      (∀ k, nr (volume.restrict G) (∇ (w k)) ≤ A) → (∀ k, nr (volume.restrict G) (w k) ≤ A) →
      (∀ k ψ, IsTest ψ → |(∫ y in G, ⟪∇ (w k) y, ∇ ψ y⟫) + (∫ y in G, w k y * ψ y) -
        (∫ y in G, F₀ k y * ψ y) - ∫ y in G, ⟪F₁ k y, ∇ ψ y⟫| ≤
          ε k * (nr (volume.restrict G) (∇ ψ) + nr (volume.restrict G) ψ)) →
      MemLp g 2 (volume.restrict G) →
      Tendsto (fun k => nr (volume.restrict G) (fun y => ∇ (w k) y - g y)) atTop (𝓝 0) →
      ∀ a b : E n, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ η, TG G η →
        |pr G g a (fun y => ⟪∇ η y, b⟫)| ≤ K * A * nr (volume.restrict G) η := by
  obtain ⟨K₀, hK₀, hT⟩ := h.tangential
  obtain ⟨K₁, hK₁, hN⟩ := h.all_second
  have hC := h.C_nonneg
  set K₂ : ℝ := √K₀ + C + (2 + n) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ * K₂, by positivity, ?_⟩
  intro w F₀ F₁ ε A g hw hF₀ hF₁ hF₁c hε hεl b0 b1 b2 b3 b4 heq hg hlim
  set μ := volume.restrict G with hμ
  have hA : 0 ≤ A := (nr_nonneg _).trans (b0 0)
  have hrw : K₁ * K₂ * A = K₁ * (K₂ * A) := by ring
  rw [hrw]
  refine hN g (K₂ * A) (by positivity) hg ?_ ?_ ?_
  · -- tangential derivatives
    intro a e ha he heν η hη
    have hηt := hη.1
    have step : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        |pr G g a (fun y => η (sh γ ν (s • (-e)) y) - η y)| ≤ (√K₀ + C) * A * s * nr μ η := by
      intro s hs0 hs1
      set d := s • e with hd
      have hdν : ⟪d, ν⟫ = 0 := by rw [hd, real_inner_smul_left, heν, mul_zero]
      have hdn : ‖d‖ ≤ s := by
        rw [hd, norm_smul, Real.norm_of_nonneg hs0]; exact mul_le_of_le_one_right hs0 he
      have hdn1 : ‖d‖ ≤ 1 := hdn.trans hs1
      have hnd : s • (-e) = -d := by rw [hd, smul_neg]
      have hηs : IsTest (fun y => η (sh γ ν (-d) y)) := h.isTest_sh hηt (-d)
      have hdiff : CC (fun y => η (sh γ ν (-d) y) - η y) :=
        ⟨(hηs.sub hηt).1.continuous, (hηs.sub hηt).2⟩
      rw [hnd]
      have hbound : ∀ k, |pr G (∇ (w k)) a (fun y => η (sh γ ν (-d) y) - η y)| ≤
          (√(K₀ * (‖d‖ ^ 2 * A ^ 2 + ε k * A)) + C * ‖d‖ * A) * nr μ η := by
        intro k
        have m1 := (hw k).grad_memLp 2 μ
        have hcs : ∀ {F : Type} [NormedAddCommGroup F] {f : E n → F}, HasCompactSupport f →
            HasCompactSupport (fun y => f (sh γ ν d y)) := by
          intro F _ f hf
          let e : E n ≃ₜ E n :=
            { toFun := sh γ ν d, invFun := sh γ ν (-d), left_inv := h.sh_neg_sh d
              right_inv := h.sh_sh_neg d
              continuous_toFun := (h.contDiff_sh d).continuous
              continuous_invFun := (h.contDiff_sh (-d)).continuous }
          exact hf.comp_homeomorph e
        have m2 : MemLp (fun y => ∇ (w k) (sh γ ν d y)) 2 μ :=
          ((hw k).continuous_grad.comp (h.contDiff_sh d).continuous).memLp_of_hasCompactSupport
            (hcs (hw k).grad_support)
        have m3 := (h.isTest_sh (hw k) d).grad_memLp 2 μ
        have m4 : MemLp (fun y => ∇ (fun y => w k (sh γ ν d y)) y - ∇ (w k) y) 2 μ := m3.sub m1
        have e1 : pr G (∇ (w k)) a (fun y => η (sh γ ν (-d) y) - η y) =
            ∫ y, ⟪∇ (w k) (sh γ ν d y) - ∇ (w k) y, a⟫ * η y ∂μ := by
          rw [pr_sub m1 a ⟨hηs.1.continuous, hηs.2⟩ ⟨hηt.1.continuous, hηt.2⟩]
          have : pr G (∇ (w k)) a (fun y => η (sh γ ν (-d) y)) =
              ∫ y, ⟪∇ (w k) (sh γ ν d y), a⟫ * η y ∂μ := by
            rw [pr, ← h.integral_sh hdν fun y => ⟪∇ (w k) y, a⟫ * η (sh γ ν (-d) y)]
            simp only [h.sh_neg_sh, hμ]
          have i1 : Integrable (fun y => ⟪∇ (w k) (sh γ ν d y), a⟫ * η y) μ :=
            (m2.inner_const a).integrable_mul (hηt.memLp 2 μ)
          have i2 : Integrable (fun y => ⟪∇ (w k) y, a⟫ * η y) μ :=
            (m1.inner_const a).integrable_mul (hηt.memLp 2 μ)
          rw [this, pr, ← integral_sub i1 i2]
          simp_rw [inner_sub_left, sub_mul]
        have e2 : nr μ (fun y => ⟪∇ (w k) (sh γ ν d y) - ∇ (w k) y, a⟫) ≤
            1 * nr μ (fun y => ∇ (w k) (sh γ ν d y) - ∇ (w k) y) :=
          nr_mono (m2.sub m1) zero_le_one (ae_of_all _ fun y => by
            refine (norm_inner_le_norm _ _).trans ?_
            rw [one_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) ha)
        have mb : MemLp (fun y => ⟪∇ (w k) (sh γ ν d y), ν⟫ • (∇ γ (y + d) - ∇ γ y)) 2 μ := by
          have := (hw k).continuous_grad
          have := h.continuous_grad
          have := (h.contDiff_sh d).continuous
          refine Continuous.memLp_of_hasCompactSupport (by fun_prop)
            ((hcs (hw k).grad_support).mono fun y hy h0 => hy ?_)
          have h0' : ∇ (w k) (sh γ ν d y) = 0 := h0
          change ⟪∇ (w k) (sh γ ν d y), ν⟫ • (∇ γ (y + d) - ∇ γ y) = 0
          rw [h0', inner_zero_left, zero_smul]
        have e3 : nr μ (fun y => ⟪∇ (w k) (sh γ ν d y), ν⟫ • (∇ γ (y + d) - ∇ γ y)) ≤
            C * ‖d‖ * A := by
          have := nr_mono (f := fun y => ⟪∇ (w k) (sh γ ν d y), ν⟫ • (∇ γ (y + d) - ∇ γ y)) m2
            (by positivity : 0 ≤ C * ‖d‖) (ae_of_all _ fun y => by
              rw [norm_smul, mul_comm]
              exact mul_le_mul (h.b2 y d) ((norm_inner_le_norm _ _).trans
                (by rw [h.unit, mul_one])) (norm_nonneg _) (by positivity))
          rw [h.nr_sh hdν (∇ (w k))] at this
          exact this.trans (mul_le_mul_of_nonneg_left (b3 k) (by positivity))
        have e4 : nr μ (fun y => ∇ (w k) (sh γ ν d y) - ∇ (w k) y) ≤
            √(K₀ * (‖d‖ ^ 2 * A ^ 2 + ε k * A)) + C * ‖d‖ * A := by
          have := nr_sub_le m4 mb
          have e5 : ∀ y, ∇ (w k) (sh γ ν d y) - ∇ (w k) y =
              ∇ (fun y => w k (sh γ ν d y)) y - ∇ (w k) y -
                ⟪∇ (w k) (sh γ ν d y), ν⟫ • (∇ γ (y + d) - ∇ γ y) := fun y => by
            rw [h.grad_sh (hw k).1]; abel
          rw [nr_congr (ae_of_all _ e5)]
          refine this.trans (add_le_add (Real.le_sqrt_of_sq_le ?_) e3)
          exact hT (w k) (F₀ k) (F₁ k) (ε k) A (hw k) (hF₀ k) (hF₁ k) (hF₁c k) (hε k) (b0 k) (b1 k)
            (b2 k) (b3 k) (b4 k) (heq k) d hdν hdn1
        rw [e1]
        refine (abs_integral_mul_le ((m2.sub m1).inner_const a) (hηt.memLp 2 μ)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (nr_nonneg _)
        rw [one_mul] at e2
        exact e2.trans e4
      have hl1 := (pr_tendsto hw hg hlim a hdiff).abs
      have hl2 : Tendsto (fun k => (√(K₀ * (‖d‖ ^ 2 * A ^ 2 + ε k * A)) + C * ‖d‖ * A) * nr μ η)
          atTop (𝓝 ((√(K₀ * (‖d‖ ^ 2 * A ^ 2 + 0 * A)) + C * ‖d‖ * A) * nr μ η)) := by
        have := ((hεl.mul_const A).const_add (‖d‖ ^ 2 * A ^ 2)).const_mul K₀
        exact ((((Real.continuous_sqrt.tendsto _).comp this)).add_const _).mul_const _
      have hl3 := le_of_tendsto_of_tendsto' hl1 hl2 hbound
      refine hl3.trans (mul_le_mul_of_nonneg_right ?_ (nr_nonneg _))
      have e6 : √(K₀ * (‖d‖ ^ 2 * A ^ 2 + 0 * A)) = √K₀ * (‖d‖ * A) := by
        rw [zero_mul, add_zero, Real.sqrt_mul hK₀, ← mul_pow, Real.sqrt_sq (by positivity)]
      rw [e6]
      have e7 : ‖d‖ * A ≤ s * A := mul_le_mul_of_nonneg_right hdn hA
      nlinarith [Real.sqrt_nonneg K₀, mul_le_mul_of_nonneg_left e7 (Real.sqrt_nonneg K₀),
        mul_le_mul_of_nonneg_left e7 hC]
    have hq := (h.pr_quot_tendsto hg a e hηt).abs
    rw [abs_neg] at hq
    refine le_of_tendsto' hq fun m => ?_
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 := step ((m : ℝ) + 1)⁻¹ (inv_pos.2 hm).le
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have h2 : pr G g a (fun y => ((m : ℝ) + 1) * (η (sh γ ν (((m : ℝ) + 1)⁻¹ • (-e)) y) - η y)) =
        ((m : ℝ) + 1) * pr G g a (fun y => η (sh γ ν (((m : ℝ) + 1)⁻¹ • (-e)) y) - η y) := by
      rw [pr, pr, ← integral_const_mul]
      congr 1 with y; ring
    rw [h2, abs_mul, abs_of_pos hm]
    calc _ ≤ ((m : ℝ) + 1) * ((√K₀ + C) * A * ((m : ℝ) + 1)⁻¹ * nr μ η) :=
          mul_le_mul_of_nonneg_left h1 hm.le
      _ = (√K₀ + C) * A * nr μ η := by field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA) (nr_nonneg _)
          rw [hK₂]; exact le_add_of_nonneg_right (by positivity)
  · -- the equation
    intro η hη
    have hηt := hη.1
    have mη := hηt.memLp 2 μ
    have mgη := hηt.grad_memLp 2 μ
    have hdiv : ∀ k, |∫ y, ⟪F₁ k y, ∇ η y⟫ ∂μ| ≤ n * (A * nr μ η) := by
      intro k
      set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
      have hcomp : ∀ i, ContDiff ℝ ∞ (fun y => ⟪F₁ k y, b i⟫) := fun i =>
        (hF₁ k).inner ℝ contDiff_const
      have mF : MemLp (F₁ k) 2 μ := (hF₁ k).continuous.memLp_of_hasCompactSupport (hF₁c k)
      have e1 : ∫ y, ⟪F₁ k y, ∇ η y⟫ ∂μ = ∑ i, ∫ y, ⟪F₁ k y, b i⟫ * ⟪∇ η y, b i⟫ ∂μ := by
        rw [← integral_finsetSum _ fun i _ =>
          (mF.inner_const (b i)).integrable_mul (mgη.inner_const (b i))]
        congr 1 with y
        rw [← b.sum_inner_mul_inner]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (∇ η y)]
      rw [e1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have e2 : ∀ i, |∫ y, ⟪F₁ k y, b i⟫ * ⟪∇ η y, b i⟫ ∂μ| ≤ A * nr μ η := by
        intro i
        have hib : ∫ y, ⟪F₁ k y, b i⟫ * ⟪∇ η y, b i⟫ ∂μ =
            -∫ y, ⟪∇ (fun y => ⟪F₁ k y, b i⟫) y, b i⟫ * η y ∂μ := by
          rw [hμ, setIntegral_eq_of_TG ((tsupport_grad_inner (b i)).trans hη.2),
            setIntegral_eq_of_TG hη.2, integral_grad_mul (hcomp i) hηt, neg_neg]
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have hptw : ∀ y, ⟪∇ (fun y => ⟪F₁ k y, b i⟫) y, b i⟫ = ⟪fderiv ℝ (F₁ k) y (b i), b i⟫ := by
          intro y
          rw [inner_grad, fderiv_inner_apply ℝ (((hF₁ k).differentiable (by simp)).differentiableAt)
            (differentiableAt_const _)]
          simp
        have hcD : Continuous (fderiv ℝ (F₁ k)) := (hF₁ k).continuous_fderiv (by simp)
        have mD : MemLp (fderiv ℝ (F₁ k)) 2 μ :=
          hcD.memLp_of_hasCompactSupport ((hF₁c k).fderiv (𝕜 := ℝ))
        have mI : MemLp (fun y => ⟪∇ (fun y => ⟪F₁ k y, b i⟫) y, b i⟫) 2 μ := by
          simp_rw [hptw]
          have hc : Continuous fun y => ⟪fderiv ℝ (F₁ k) y (b i), b i⟫ := by fun_prop
          refine hc.memLp_of_hasCompactSupport
            (((hF₁c k).fderiv (𝕜 := ℝ)).mono fun y hy h0 => hy ?_)
          change ⟪fderiv ℝ (F₁ k) y (b i), b i⟫ = 0
          rw [h0]; simp
        rw [hib, abs_neg]
        refine (abs_integral_mul_le mI mη).trans (mul_le_mul_of_nonneg_right ?_ (nr_nonneg _))
        have := nr_mono (f := fun y => ⟪∇ (fun y => ⟪F₁ k y, b i⟫) y, b i⟫) mD zero_le_one
          (ae_of_all _ fun y => by
            rw [hptw, one_mul]
            refine (norm_inner_le_norm _ _).trans ?_
            rw [hbi, mul_one]
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hbi, mul_one]))
        rw [one_mul] at this
        exact this.trans (b2 k)
      refine (Finset.sum_le_sum fun i _ => e2 i).trans ?_
      simp
    have hb : ∀ k, |∫ y, ⟪∇ (w k) y, ∇ η y⟫ ∂μ| ≤
        ε k * (nr μ (∇ η) + nr μ η) + (2 + n) * A * nr μ η := by
      intro k
      have h1 := heq k η hηt
      have h2 := (abs_integral_mul_le (hF₀ k) mη).trans
        (mul_le_mul_of_nonneg_right (b0 k) (nr_nonneg _))
      have h3 := (abs_integral_mul_le ((hw k).memLp 2 μ) mη).trans
        (mul_le_mul_of_nonneg_right (b4 k) (nr_nonneg _))
      have h4 := hdiv k
      rw [abs_le] at h1 h2 h3 h4 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    have hl1 := (tendsto_integral_inner (fun k => (hw k).grad_memLp 2 μ) hg mgη hlim).abs
    have hl2 : Tendsto (fun k => ε k * (nr μ (∇ η) + nr μ η) + (2 + n) * A * nr μ η) atTop
        (𝓝 (0 * (nr μ (∇ η) + nr μ η) + (2 + n) * A * nr μ η)) :=
      (hεl.mul_const _).add_const _
    refine (le_of_tendsto_of_tendsto' hl1 hl2 hb).trans ?_
    rw [zero_mul, zero_add]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hA) (nr_nonneg _)
    rw [hK₂]; exact le_add_of_nonneg_left (by positivity)
  · intro a b η hη
    refine tendsto_nhds_unique (pr_tendsto hw hg hlim a (hη.1.cc_grad b)) ?_
    have := pr_tendsto hw hg hlim b (hη.1.cc_grad a)
    refine this.congr fun k => (symm_grad (hw k).1 hη a b).symm

end

/-! ### Special domains around the points of a smooth domain -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ}

/-- A cutoff that is one near a closed set and supported in a ball. -/
private theorem exists_cutoff {S : Set (E n)} (hS : IsClosed S) {c : E n} {r : ℝ}
    (h : S ⊆ Metric.ball c r) : ∃ χ : E n → ℝ, IsTest χ ∧ tsupport χ ⊆ Metric.ball c r ∧
      ∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E n) (n := (⊤ : ℕ∞))
    Metric.isOpen_ball.isClosed_compl hS (disjoint_compl_left_iff_subset.2 h)
  have hsupp : tsupport f ⊆ Metric.ball c r := by
    intro x hx
    by_contra hxb
    have h2 : ∀ᶠ y in 𝓝 x, f y = 0 := eventually_nhdsSet_iff_forall.1 h0 x hxb
    exact (notMem_tsupport_iff_eventuallyEq.2 h2) hx
  refine ⟨f, ⟨f.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall c r) ((subset_tsupport _).trans
      (hsupp.trans Metric.ball_subset_closedBall))⟩, hsupp, fun x hx =>
        eventually_nhdsSet_iff_forall.1 h1 x hx⟩

section transfer
variable {Ω G B : Set (E n)} {F : Type*} [NormedAddCommGroup F]

private theorem restrict_restrict_eq (hB : MeasurableSet B) (h : Ω ∩ B = G ∩ B) :
    (volume.restrict Ω).restrict B = (volume.restrict G).restrict B := by
  rw [Measure.restrict_restrict hB, Measure.restrict_restrict hB, inter_comm B, inter_comm B, h]

private theorem memLp_transfer (hB : MeasurableSet B) (h : Ω ∩ B = G ∩ B) {f : E n → F}
    (hf : ∀ x ∉ B, f x = 0) (hm : MemLp f 2 (volume.restrict Ω)) :
    MemLp f 2 (volume.restrict G) := by
  have e : B.indicator f = f := by
    ext x; by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hf x hx]
  rw [← e, memLp_indicator_iff_restrict hB.nullMeasurableSet, ← restrict_restrict_eq hB h]
  exact hm.restrict B

private theorem integral_transfer [NormedSpace ℝ F] (hB : MeasurableSet B) (h : Ω ∩ B = G ∩ B)
    {f : E n → F}
    (hf : ∀ x ∉ B, f x = 0) : ∫ x in Ω, f x = ∫ x in G, f x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict Ω) (s := B)
      (fun x hx => hf x hx),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict G) (s := B)
      (fun x hx => hf x hx), restrict_restrict_eq hB h]

private theorem nr_transfer (hB : MeasurableSet B) (h : Ω ∩ B = G ∩ B) {f : E n → F}
    (hf : ∀ x ∉ B, f x = 0) : nr (volume.restrict Ω) f = nr (volume.restrict G) f := by
  rw [nr, nr, integral_transfer hB h (f := fun x => ‖f x‖ ^ 2) fun x hx => by simp [hf x hx]]

end transfer

/-- Bounds on the gradient differences of a function with bounded derivatives. -/
private theorem grad_diff_bounds {γ : E n → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hb : ∀ k : ℕ, ∃ C, ∀ y, ‖iteratedFDeriv ℝ k γ y‖ ≤ C) :
    ∃ C, 0 ≤ C ∧ (∀ y, ‖∇ γ y‖ ≤ C) ∧ (∀ y d, ‖∇ γ (y + d) - ∇ γ y‖ ≤ C * ‖d‖) ∧
      ∀ y d, ‖∇ γ (y + d) + ∇ γ (y - d) - (2 : ℝ) • ∇ γ y‖ ≤ C * ‖d‖ ^ 2 := by
  obtain ⟨C₁, h1⟩ := hb 1
  obtain ⟨C₂, h2⟩ := hb 2
  obtain ⟨C₃, h3⟩ := hb 3
  have hC1 : 0 ≤ C₁ := (norm_nonneg _).trans (h1 0)
  have hC2 : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0)
  have hC3 : 0 ≤ C₃ := (norm_nonneg _).trans (h3 0)
  have s1 : ContDiff ℝ ∞ (fderiv ℝ γ) := hγ.fderiv_right (by simp)
  have s2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 γ) :=
    hγ.iteratedFDeriv_right (m := ∞) (i := 2) (by simp)
  have b1 : ∀ y, ‖fderiv ℝ γ y‖ ≤ C₁ := fun y => by
    rw [← norm_iteratedFDeriv_one]; exact h1 y
  have b2 : ∀ y, ‖fderiv ℝ (fderiv ℝ γ) y‖ ≤ C₂ := fun y => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h2 y
  have b3 : ∀ y, ‖fderiv ℝ (iteratedFDeriv ℝ 2 γ) y‖ ≤ C₃ := fun y => by
    rw [norm_fderiv_iteratedFDeriv]; exact h3 y
  have hg : ∀ y, ∇ γ y = (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ γ y) := fun _ => rfl
  have l2 : ∀ y d, ‖fderiv ℝ γ (y + d) - fderiv ℝ γ y‖ ≤ C₂ * ‖d‖ := fun y d => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := fderiv ℝ γ)
      (x := y) (y := y + d) (fun x _ => (s1.differentiable (by simp)).differentiableAt)
      (fun x _ => b2 x) convex_univ (mem_univ _) (mem_univ _)
    simpa using this
  have l3 : ∀ y d, ‖iteratedFDeriv ℝ 2 γ (y + d) - iteratedFDeriv ℝ 2 γ y‖ ≤ C₃ * ‖d‖ :=
    fun y d => by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (f := iteratedFDeriv ℝ 2 γ)
      (x := y) (y := y + d) (fun x _ => (s2.differentiable (by simp)).differentiableAt)
      (fun x _ => b3 x) convex_univ (mem_univ _) (mem_univ _)
    simpa using this
  refine ⟨C₁ + C₂ + 2 * C₃, by positivity, fun y => ?_, fun y d => ?_, fun y d => ?_⟩
  · rw [norm_grad]; linarith [b1 y]
  · rw [hg, hg, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (l2 y d).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [hg, hg, hg, ← map_smul, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map]
    set f : ℝ → (E n →L[ℝ] ℝ) := fun t =>
      fderiv ℝ γ (y + t • d) + fderiv ℝ γ (y - t • d) - (2 : ℝ) • fderiv ℝ γ y with hf
    have hd : ∀ t, HasDerivAt f (fderiv ℝ (fderiv ℝ γ) (y + t • d) d -
        fderiv ℝ (fderiv ℝ γ) (y - t • d) d) t := by
      intro t
      have e1 : HasDerivAt (fun t : ℝ => y + t • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add y
      have e2 : HasDerivAt (fun t : ℝ => y - t • d) (-d) t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_sub y
      have e3 := ((s1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t e1
      have e4 := ((s1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t e2
      have e5 := (e3.add e4).sub_const ((2 : ℝ) • fderiv ℝ γ y)
      rw [map_neg, ← sub_eq_add_neg] at e5
      exact e5
    have h5 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := f) (C := 2 * C₃ * ‖d‖ ^ 2)
      (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have e6 := l3 (y - t • d) ((2 * t) • d)
        rw [show y - t • d + (2 * t) • d = y + t • d by module, norm_smul, Real.norm_of_nonneg
          (by linarith [ht.1])] at e6
        have e7 : ‖iteratedFDeriv ℝ 2 γ (y + t • d) - iteratedFDeriv ℝ 2 γ (y - t • d)‖ ≤
            2 * C₃ * ‖d‖ := e6.trans (by
          have : t * (C₃ * ‖d‖) ≤ 1 * (C₃ * ‖d‖) :=
            mul_le_mul_of_nonneg_right ht.2.le (by positivity)
          linarith)
        have e8 := (iteratedFDeriv ℝ 2 γ (y + t • d) -
          iteratedFDeriv ℝ 2 γ (y - t • d)).le_opNorm ![d, v]
        rw [Fin.prod_univ_two] at e8
        simp only [sub_apply, iteratedFDeriv_two_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] at e8
        rw [sub_apply]
        refine e8.trans ?_
        calc _ ≤ 2 * C₃ * ‖d‖ * (‖d‖ * ‖v‖) := mul_le_mul_of_nonneg_right e7 (by positivity)
          _ = _ := by ring)
    have h6 : f 0 = 0 := by simp only [hf, zero_smul, add_zero, sub_zero, two_smul, sub_self]
    have h7 : f 1 = fderiv ℝ γ (y + d) + fderiv ℝ γ (y - d) - (2 : ℝ) • fderiv ℝ γ y := by
      simp only [hf, one_smul]
    rw [h6, h7, sub_zero] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Near each point of its closure, a smooth bounded domain is a special domain. -/
private theorem exists_patch [NeZero n] {Ω : Set (E n)} (hΩ : IsSmoothBoundedDomain Ω) {b : E n}
    (hb : b ∈ closure Ω) : ∃ r > 0, ∃ (γ : E n → ℝ) (ν : E n) (G : Set (E n)) (C : ℝ),
      SD γ ν G C ∧ Ω ∩ Metric.ball b r = G ∩ Metric.ball b r := by
  have hopen := isOpen_smoothDomain hΩ
  by_cases hbΩ : b ∈ Ω
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen b hbΩ
    have hg : ∀ y, ∇ (fun _ : E n => (0 : ℝ)) y = 0 := fun y => by
      rw [gradient, fderiv_fun_const]; simp
    refine ⟨r, hr, fun _ => 0, EuclideanSpace.single 0 1, univ, 0, ?_, ?_⟩
    · exact
        { smooth := contDiff_const, unit := by simp, inv := fun _ _ => rfl, isOpen := isOpen_univ
          mem := fun _ _ _ => by simp, C_nonneg := le_rfl, b1 := fun y => by simp [hg]
          b2 := fun y d => by simp [hg], b3 := fun y d => by simp [hg] }
    · rw [univ_inter, inter_eq_right]; exact hball
  · have hf : b ∈ frontier Ω := ⟨hb, fun h => hbΩ (interior_subset h)⟩
    obtain ⟨r, hr, ν, hν, γ, hγ, hinv, hbd, hch⟩ := exists_smooth_chart hΩ hf
    obtain ⟨C, hC, h1, h2, h3⟩ := grad_diff_bounds hγ hbd
    refine ⟨r, hr, γ, ν, {y | γ y < ⟪y, ν⟫}, C, ?_, ?_⟩
    · refine { smooth := hγ, unit := hν, inv := hinv
               isOpen := isOpen_lt hγ.continuous (by fun_prop)
               mem := fun y d hd => ?_, C_nonneg := hC, b1 := h1, b2 := h2, b3 := h3 }
      have hνν : ⟪ν, ν⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
      simp only [mem_ofPred_eq, sh, hinv]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, hd, hνν]
      constructor <;> intro h <;> linarith
    · rw [hch]; ext y; exact and_comm

end

/-! ### Weak derivatives of localized functions -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ}

/-- Smooth approximants of a weak Neumann solution `u` with gradient `g` and data `f`. -/
private structure ApproxSol (Ω : Set (E n)) (f u : E n → ℝ) (g : E n → E n) (v : ℕ → E n → ℝ)
    (A : ℝ) : Prop where
  mf : MemLp f 2 (volume.restrict Ω)
  mu : MemLp u 2 (volume.restrict Ω)
  mg : MemLp g 2 (volume.restrict Ω)
  tv : ∀ k, IsTest (v k)
  lu : Tendsto (fun k => nr (volume.restrict Ω) (fun y => v k y - u y)) atTop (𝓝 0)
  lg : Tendsto (fun k => nr (volume.restrict Ω) (fun y => ∇ (v k) y - g y)) atTop (𝓝 0)
  eq : ∀ ψ, IsTest ψ → (∫ y in Ω, ⟪g y, ∇ ψ y⟫) + ∫ y in Ω, u y * ψ y = ∫ y in Ω, f y * ψ y
  bf : nr (volume.restrict Ω) f ≤ A
  bu : nr (volume.restrict Ω) u ≤ A
  bg : nr (volume.restrict Ω) g ≤ A

private theorem nr_le_sub_add {μ : Measure (E n)} {F : Type*} [NormedAddCommGroup F] {f g : E n → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    nr μ f ≤ nr μ (fun y => f y - g y) + nr μ g := by
  have h1 : MemLp (fun y => f y - g y) 2 μ := hf.sub hg
  have := nr_add_le h1 hg
  simpa only [sub_add_cancel] using this

private theorem grad_zero_of_notMem {ζ : E n → ℝ} {x : E n} (h : x ∉ tsupport ζ) : ∇ ζ x = 0 := by
  have h1 := notMem_tsupport_iff_eventuallyEq.1 h
  rw [gradient, h1.fderiv_eq]
  simp

private theorem contDiff_grad {ζ : E n → ℝ} (h : ContDiff ℝ ∞ ζ) : ContDiff ℝ ∞ (∇ ζ) := by
  rw [contDiff_euclidean]
  intro i
  simp_rw [grad_apply, partialDeriv]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem nr_smul_le {μ : Measure (E n)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : E n → ℝ} {f : E n → F} {B : ℝ} (hB : ∀ y, |θ y| ≤ B) (hf : MemLp f 2 μ) :
    nr μ (fun y => θ y • f y) ≤ B * nr μ f :=
  nr_mono hf ((abs_nonneg _).trans (hB 0)) (ae_of_all _ fun y => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))

private theorem nr_smul_le' {μ : Measure (E n)} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → ℝ} {θ : E n → F} {B : ℝ} (hB : ∀ y, ‖θ y‖ ≤ B) (hf : MemLp f 2 μ) :
    nr μ (fun y => f y • θ y) ≤ B * nr μ f :=
  nr_mono hf ((norm_nonneg _).trans (hB 0)) (ae_of_all _ fun y => by
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))

/-- A smooth cutoff supported in `B` with bounds `Z` on two derivatives. -/
private structure Cut (ζ : E n → ℝ) (B : Set (E n)) (Z : ℝ) : Prop where
  t : IsTest ζ
  s : tsupport ζ ⊆ B
  Z0 : 0 ≤ Z
  z1 : ∀ y, |ζ y| ≤ Z
  z2 : ∀ y, ‖∇ ζ y‖ ≤ Z
  z3 : ∀ y, ‖fderiv ℝ (∇ ζ) y‖ ≤ Z

private theorem exists_cut {ζ : E n → ℝ} (hζ : IsTest ζ) {B : Set (E n)} (hs : tsupport ζ ⊆ B) :
    ∃ Z, Cut ζ B Z := by
  obtain ⟨Z₁, hZ₁⟩ := hζ.bound
  obtain ⟨Z₂, hZ₂⟩ := hζ.grad_bound
  have hDc : Continuous (fderiv ℝ (∇ ζ)) := (contDiff_grad hζ.1).continuous_fderiv (by simp)
  obtain ⟨Z₃, hZ₃⟩ := hDc.bounded_above_of_compact_support (hζ.grad_support.fderiv (𝕜 := ℝ))
  refine ⟨max Z₁ (max Z₂ Z₃), hζ, hs, ?_, fun y => (hZ₁ y).trans (le_max_left _ _), fun y =>
    (hZ₂ y).trans ((le_max_left _ _).trans (le_max_right _ _)), fun y =>
    (hZ₃ y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  exact ((abs_nonneg _).trans (hZ₁ 0)).trans (le_max_left _ _)

variable {ζ : E n → ℝ} {B : Set (E n)} {Z : ℝ}

private theorem Cut.off1 (h : Cut ζ B Z) : ∀ x ∉ B, ζ x = 0 := fun _ hx =>
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.s h')

private theorem Cut.off2 (h : Cut ζ B Z) : ∀ x ∉ B, ∇ ζ x = 0 := fun _ hx =>
  grad_zero_of_notMem fun h' => hx (h.s h')

private theorem Cut.mem_smul (h : Cut ζ B Z) {μ : Measure (E n)} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E n → F} (hf : MemLp f 2 μ) : MemLp (fun y => ζ y • f y) 2 μ :=
  MemLp.of_le_mul (c := Z) hf (h.t.1.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun y => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (h.z1 y) (norm_nonneg _))

private theorem Cut.mem_smul_grad (h : Cut ζ B Z) {μ : Measure (E n)} {f : E n → ℝ}
    (hf : MemLp f 2 μ) :
    MemLp (fun y => f y • ∇ ζ y) 2 μ :=
  MemLp.of_le_mul (c := Z) hf
    (hf.aestronglyMeasurable.smul h.t.continuous_grad.aestronglyMeasurable)
    (ae_of_all _ fun y => by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (h.z2 y) (norm_nonneg _))

private theorem Cut.mem_inner (h : Cut ζ B Z) {μ : Measure (E n)} {f : E n → E n}
    (hf : MemLp f 2 μ) :
    MemLp (fun y => ⟪f y, ∇ ζ y⟫) 2 μ :=
  MemLp.of_le_mul (c := Z) hf
    (hf.aestronglyMeasurable.inner h.t.continuous_grad.aestronglyMeasurable)
    (ae_of_all _ fun y => by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h.z2 y) (norm_nonneg _))

private theorem Cut.nr_inner (h : Cut ζ B Z) {μ : Measure (E n)} {f : E n → E n}
    (hf : MemLp f 2 μ) :
    nr μ (fun y => ⟪f y, ∇ ζ y⟫) ≤ Z * nr μ f :=
  nr_mono hf h.Z0 (ae_of_all _ fun y => by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h.z2 y) (norm_nonneg _))

/-- `ζ g + u ∇ζ`, the gradient of `ζ u`. -/
private theorem Cut.mem_loc (h : Cut ζ B Z) {μ : Measure (E n)} {u : E n → ℝ} {g : E n → E n}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) : MemLp (fun y => ζ y • g y + u y • ∇ ζ y) 2 μ :=
  (h.mem_smul hg).add (h.mem_smul_grad hu)

private theorem Cut.nr_loc (h : Cut ζ B Z) {μ : Measure (E n)} {u : E n → ℝ} {g : E n → E n}
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    nr μ (fun y => ζ y • g y + u y • ∇ ζ y) ≤ Z * nr μ g + Z * nr μ u :=
  (nr_add_le (h.mem_smul hg) (h.mem_smul_grad hu)).trans
    (add_le_add (nr_smul_le h.z1 hg) (nr_smul_le' h.z2 hu))

private theorem Cut.nr_mul (h : Cut ζ B Z) {μ : Measure (E n)} {u : E n → ℝ} (hu : MemLp u 2 μ) :
    nr μ (fun y => ζ y * u y) ≤ Z * nr μ u := by
  simpa only [smul_eq_mul] using nr_smul_le (θ := ζ) h.z1 hu

private theorem Cut.mem_mul (h : Cut ζ B Z) {μ : Measure (E n)} {u : E n → ℝ} (hu : MemLp u 2 μ) :
    MemLp (fun y => ζ y * u y) 2 μ := by
  simpa only [smul_eq_mul] using h.mem_smul hu

private theorem Cut.grad (h : Cut ζ B Z) {v : E n → ℝ} (hv : IsTest v) (y : E n) :
    ∇ (fun y => ζ y * v y) y = ζ y • ∇ v y + v y • ∇ ζ y := grad_mul h.t.1 hv.1 y

/-- Size of the derivative of `v ∇ζ`. -/
private theorem Cut.nr_fderiv (h : Cut ζ B Z) {μ : Measure (E n)} [IsFiniteMeasureOnCompacts μ]
    {v : E n → ℝ} (hv : IsTest v) :
    nr μ (fderiv ℝ fun y => v y • ∇ ζ y) ≤ Z * nr μ v + Z * nr μ (∇ v) := by
  have hgs : ContDiff ℝ ∞ (∇ ζ) := contDiff_grad h.t.1
  have hd : ∀ y, fderiv ℝ (fun y => v y • ∇ ζ y) y = v y • fderiv ℝ (∇ ζ) y +
      (fderiv ℝ v y).smulRight (∇ ζ y) := fun y =>
    fderiv_fun_smul ((hv.1.differentiable (by simp)).differentiableAt)
      ((hgs.differentiable (by simp)).differentiableAt)
  have hb : ∀ y, ‖fderiv ℝ (fun y => v y • ∇ ζ y) y‖ ≤ Z * ‖‖v y‖ + ‖∇ v y‖‖ := fun y => by
    rw [hd, Real.norm_of_nonneg (by positivity : 0 ≤ ‖v y‖ + ‖∇ v y‖), mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (h.z3 y) (norm_nonneg _)
    · rw [ContinuousLinearMap.norm_smulRight_apply, mul_comm, norm_grad v]
      exact mul_le_mul_of_nonneg_right (h.z2 y) (norm_nonneg _)
  have m1 : MemLp (fun y => ‖v y‖) 2 μ := (hv.memLp 2 μ).norm
  have m2 : MemLp (fun y => ‖∇ v y‖) 2 μ := (hv.grad_memLp 2 μ).norm
  have e1 : nr μ (fun y => ‖v y‖) = nr μ v := by simp only [nr, norm_norm]
  have e2 : nr μ (fun y => ‖∇ v y‖) = nr μ (∇ v) := by simp only [nr, norm_norm]
  have m3 : MemLp (fun y => ‖v y‖ + ‖∇ v y‖) 2 μ := m1.add m2
  refine (nr_mono m3 h.Z0 (ae_of_all _ hb)).trans ?_
  rw [← mul_add, ← e1, ← e2]
  exact mul_le_mul_of_nonneg_left (nr_add_le m1 m2) h.Z0

/-- The equation satisfied by `ζ v` when `v` approximates a weak solution. -/
private theorem Cut.localized_eq (h : Cut ζ B Z) {μ : Measure (E n)} [IsFiniteMeasureOnCompacts μ]
    {f u v ψ : E n → ℝ} {g : E n → E n} (mf : MemLp f 2 μ) (mu : MemLp u 2 μ) (mg : MemLp g 2 μ)
    (hv : IsTest v) (hψ : IsTest ψ)
    (heq : (∫ y, ⟪g y, ∇ (fun y => ζ y * ψ y) y⟫ ∂μ) + ∫ y, u y * (ζ y * ψ y) ∂μ =
      ∫ y, f y * (ζ y * ψ y) ∂μ) :
    (∫ y, ⟪∇ (fun y => ζ y * v y) y, ∇ ψ y⟫ ∂μ) + (∫ y, ζ y * v y * ψ y ∂μ) -
      (∫ y, (ζ y * f y - ⟪∇ v y, ∇ ζ y⟫) * ψ y ∂μ) - ∫ y, ⟪v y • ∇ ζ y, ∇ ψ y⟫ ∂μ =
      (∫ y, ⟪∇ v y - g y, ∇ (fun y => ζ y * ψ y) y⟫ ∂μ) + ∫ y, (v y - u y) * (ζ y * ψ y) ∂μ := by
  have tθ : IsTest (fun y => ζ y * ψ y) := h.t.mul hψ.1
  have tw : IsTest (fun y => ζ y * v y) := h.t.mul hv.1
  have mθ := tθ.memLp 2 μ
  have mDθ := tθ.grad_memLp 2 μ
  have mψ := hψ.memLp 2 μ
  have mDψ := hψ.grad_memLp 2 μ
  have mv := hv.memLp 2 μ
  have mDv := hv.grad_memLp 2 μ
  have i1 := integrable_inner_of_memLp (tw.grad_memLp 2 μ) mDψ
  have i2 : Integrable (fun y => ζ y * v y * ψ y) μ := (tw.memLp 2 μ).integrable_mul mψ
  have m3 : MemLp (fun y => ζ y * f y - ⟪∇ v y, ∇ ζ y⟫) 2 μ := (h.mem_mul mf).sub (h.mem_inner mDv)
  have i3 : Integrable (fun y => (ζ y * f y - ⟪∇ v y, ∇ ζ y⟫) * ψ y) μ := m3.integrable_mul mψ
  have i4 := integrable_inner_of_memLp (h.mem_smul_grad mv) mDψ
  have j1 := integrable_inner_of_memLp mg mDθ
  have j2 : Integrable (fun y => u y * (ζ y * ψ y)) μ := mu.integrable_mul mθ
  have j3 : Integrable (fun y => f y * (ζ y * ψ y)) μ := mf.integrable_mul mθ
  have k1 := integrable_inner_of_memLp mDv mDθ
  have k2 : Integrable (fun y => v y * (ζ y * ψ y)) μ := mv.integrable_mul mθ
  have e1 : ∫ y, ⟪∇ v y - g y, ∇ (fun y => ζ y * ψ y) y⟫ ∂μ =
      (∫ y, ⟪∇ v y, ∇ (fun y => ζ y * ψ y) y⟫ ∂μ) - ∫ y, ⟪g y, ∇ (fun y => ζ y * ψ y) y⟫ ∂μ := by
    rw [← integral_sub k1 j1]; simp_rw [inner_sub_left]
  have e2 : ∫ y, (v y - u y) * (ζ y * ψ y) ∂μ =
      (∫ y, v y * (ζ y * ψ y) ∂μ) - ∫ y, u y * (ζ y * ψ y) ∂μ := by
    rw [← integral_sub k2 j2]; simp_rw [sub_mul]
  have e3 : (∫ y, ⟪∇ (fun y => ζ y * v y) y, ∇ ψ y⟫ ∂μ) + (∫ y, ζ y * v y * ψ y ∂μ) +
      (∫ y, f y * (ζ y * ψ y) ∂μ) =
      (∫ y, (ζ y * f y - ⟪∇ v y, ∇ ζ y⟫) * ψ y ∂μ) + (∫ y, ⟪v y • ∇ ζ y, ∇ ψ y⟫ ∂μ) +
        (∫ y, ⟪∇ v y, ∇ (fun y => ζ y * ψ y) y⟫ ∂μ) + ∫ y, v y * (ζ y * ψ y) ∂μ := by
    have a1 := integral_add i1 i2
    have a2 := integral_add (i1.add i2) j3
    have a3 := integral_add i3 i4
    have a4 := integral_add (i3.add i4) k1
    have a5 := integral_add ((i3.add i4).add k1) k2
    simp only [Pi.add_apply] at a2 a4 a5
    rw [← a1, ← a2, ← a3, ← a4, ← a5]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [h.grad hv, h.grad hψ, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, real_inner_comm (∇ ζ y)]
    ring
  rw [e1, e2]
  linarith

end

/-! ### The second derivative bound on a patch -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ} {Ω G B : Set (E n)} {ζ : E n → ℝ} {Z : ℝ}

/-- The hypotheses of the local `H²` bound hold for `ζ v`, with an excess `δ`. -/
private theorem local_bound {γ : E n → ℝ} {ν : E n} {C : ℝ} (hSD : SD γ ν G C) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (B : Set (E n)), MeasurableSet B → Ω ∩ B = G ∩ B → ∀ (ζ : E n → ℝ) (Z : ℝ),
      Cut ζ B Z → ∀ (f u : E n → ℝ) (g : E n → E n) (v : ℕ → E n → ℝ) (A : ℝ),
      ApproxSol Ω f u g v A → ∀ δ : ℝ, 0 < δ → ∀ a c : E n, ‖a‖ ≤ 1 → ‖c‖ ≤ 1 → ∀ η, TG G η →
      |pr G (fun y => ζ y • g y + u y • ∇ ζ y) a (fun y => ⟪∇ η y, c⟫)| ≤
        K₀ * (2 * Z * (A + δ)) * nr (volume.restrict G) η := by
  obtain ⟨K₀, hK₀, hH2⟩ := hSD.h2
  refine ⟨K₀, hK₀, fun B hBm hGΩ ζ Z hC f u g v A hs δ hδ => ?_⟩
  have hZ0 := hC.Z0
  have hA0 : 0 ≤ A := (nr_nonneg _).trans hs.bf
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hs.lu.eventually (gt_mem_nhds hδ)).and
    (hs.lg.eventually (gt_mem_nhds hδ)))
  have tV : ∀ k, IsTest (v (k + k₀)) := fun k => hs.tv _
  have e1 : ∀ k, nr (volume.restrict Ω) (fun y => v (k + k₀) y - u y) ≤ δ := fun k =>
    (hk₀ _ (Nat.le_add_left _ _)).1.le
  have e2 : ∀ k, nr (volume.restrict Ω) (fun y => ∇ (v (k + k₀)) y - g y) ≤ δ := fun k =>
    (hk₀ _ (Nat.le_add_left _ _)).2.le
  have mV : ∀ k, MemLp (v (k + k₀)) 2 (volume.restrict Ω) := fun k => (tV k).memLp 2 _
  have mDV : ∀ k, MemLp (∇ (v (k + k₀))) 2 (volume.restrict Ω) := fun k => (tV k).grad_memLp 2 _
  have nV : ∀ k, nr (volume.restrict Ω) (v (k + k₀)) ≤ A + δ := fun k => by
    have := nr_le_sub_add (mV k) hs.mu
    linarith [e1 k, hs.bu]
  have nDV : ∀ k, nr (volume.restrict Ω) (∇ (v (k + k₀))) ≤ A + δ := fun k => by
    have := nr_le_sub_add (mDV k) hs.mg
    linarith [e2 k, hs.bg]
  have hAδ : 0 ≤ A + δ := by linarith
  have hZA : 0 ≤ Z * (A + δ) := by positivity
  have nV' := fun k => mul_le_mul_of_nonneg_left (nV k) hZ0
  have nDV' := fun k => mul_le_mul_of_nonneg_left (nDV k) hZ0
  have o1 : ∀ (v : E n → ℝ), ∀ x ∉ B, ζ x * v x = 0 := fun v x hx => by rw [hC.off1 x hx, zero_mul]
  have o2 : ∀ (v : E n → ℝ), IsTest v → ∀ x ∉ B, ∇ (fun y => ζ y * v y) x = 0 :=
    fun v hv x hx => by
      rw [hC.grad hv, hC.off1 x hx, hC.off2 x hx, zero_smul, smul_zero, add_zero]
  have o3 : ∀ k, ∀ x ∉ B, ζ x * f x - ⟪∇ (v (k + k₀)) x, ∇ ζ x⟫ = 0 := fun k x hx => by
    rw [hC.off1 x hx, hC.off2 x hx, zero_mul, inner_zero_right, sub_zero]
  have o4 : ∀ k, ∀ x ∉ B, v (k + k₀) x • ∇ ζ x = 0 := fun k x hx => by rw [hC.off2 x hx, smul_zero]
  have o5 : ∀ k, ∀ x ∉ B, fderiv ℝ (fun y => v (k + k₀) y • ∇ ζ y) x = 0 := fun k x hx => by
    have : x ∉ tsupport ζ := fun h => hx (hC.s h)
    have h1 : (fun y => v (k + k₀) y • ∇ ζ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds this] with y hy
      rw [grad_zero_of_notMem hy, smul_zero]
    rw [h1.fderiv_eq, fderiv_fun_const]
  have goff : ∀ x ∉ B, ζ x • g x + u x • ∇ ζ x = 0 := fun x hx => by
    rw [hC.off1 x hx, hC.off2 x hx, zero_smul, smul_zero, add_zero]
  have mf2 : ∀ k, MemLp (fun y => ζ y * f y - ⟪∇ (v (k + k₀)) y, ∇ ζ y⟫) 2 (volume.restrict Ω) :=
    fun k => (hC.mem_mul hs.mf).sub (hC.mem_inner (mDV k))
  refine hH2 (fun k y => ζ y * v (k + k₀) y)
    (fun k y => ζ y * f y - ⟪∇ (v (k + k₀)) y, ∇ ζ y⟫) (fun k y => v (k + k₀) y • ∇ ζ y)
    (fun k => Z * (nr (volume.restrict Ω) (fun y => ∇ (v (k + k₀)) y - g y) +
      nr (volume.restrict Ω) (fun y => v (k + k₀) y - u y))) (2 * Z * (A + δ))
    (fun y => ζ y • g y + u y • ∇ ζ y) (fun k => hC.t.mul (tV k).1)
    (fun k => memLp_transfer hBm hGΩ (o3 k) (mf2 k))
    (fun k => (tV k).1.smul (contDiff_grad hC.t.1)) (fun k => (tV k).2.smul_right)
    (fun k => mul_nonneg hZ0 (add_nonneg (nr_nonneg _) (nr_nonneg _))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (memLp_transfer hBm hGΩ goff (hC.mem_loc hs.mu hs.mg)) ?_
  · have := ((hs.lg.add hs.lu).const_mul Z).comp (tendsto_add_atTop_nat k₀)
    simpa [Function.comp_def] using this
  · intro k
    rw [← nr_transfer hBm hGΩ (o3 k)]
    refine (nr_sub_le (hC.mem_mul hs.mf) (hC.mem_inner (mDV k))).trans ?_
    have h1 := hC.nr_mul hs.mf
    have h2 := hC.nr_inner (mDV k)
    have h3 := mul_le_mul_of_nonneg_left (hs.bf.trans (le_add_of_nonneg_right hδ.le)) hZ0
    linarith [nDV' k]
  · intro k
    rw [← nr_transfer hBm hGΩ (o4 k)]
    have h1 := nr_smul_le' (θ := ∇ ζ) hC.z2 (mV k)
    linarith [nV' k]
  · intro k
    rw [← nr_transfer hBm hGΩ (o5 k)]
    linarith [hC.nr_fderiv (μ := volume.restrict Ω) (tV k), nV' k, nDV' k]
  · intro k
    rw [← nr_transfer hBm hGΩ (o2 _ (tV k)), nr_congr (ae_of_all _ (hC.grad (tV k)))]
    linarith [hC.nr_loc (mV k) (mDV k), nV' k, nDV' k]
  · intro k
    rw [← nr_transfer hBm hGΩ (o1 (v (k + k₀)))]
    linarith [hC.nr_mul (mV k), nV' k]
  · intro k ψ hψ
    have tθ : IsTest (fun y => ζ y * ψ y) := hC.t.mul hψ.1
    have mθ := tθ.memLp 2 (volume.restrict Ω)
    have mDθ := tθ.grad_memLp 2 (volume.restrict Ω)
    rw [← integral_transfer hBm hGΩ fun x hx => by rw [o2 _ (tV k) x hx, inner_zero_left],
      ← integral_transfer hBm hGΩ fun x hx => by rw [o1 _ x hx, zero_mul],
      ← integral_transfer hBm hGΩ fun x hx => by rw [o3 k x hx, zero_mul],
      ← integral_transfer hBm hGΩ fun x hx => by rw [o4 k x hx, inner_zero_left],
      hC.localized_eq hs.mf hs.mu hs.mg (tV k) hψ (hs.eq _ tθ)]
    have q1 := abs_integral_inner_le (f := fun y => ∇ (v (k + k₀)) y - g y) ((mDV k).sub hs.mg) mDθ
    have q2 := abs_integral_mul_le (f := fun y => v (k + k₀) y - u y) ((mV k).sub hs.mu) mθ
    have hψ1 := nr_nonneg (μ := volume.restrict G) (∇ ψ)
    have hψ2 := nr_nonneg (μ := volume.restrict G) ψ
    have q3 : nr (volume.restrict Ω) (∇ fun y => ζ y * ψ y) ≤
        Z * (nr (volume.restrict G) (∇ ψ) + nr (volume.restrict G) ψ) := by
      rw [nr_transfer hBm hGΩ (o2 _ hψ), nr_congr (ae_of_all _ (hC.grad hψ))]
      linarith [hC.nr_loc (hψ.memLp 2 (volume.restrict G)) (hψ.grad_memLp 2 (volume.restrict G))]
    have q4 : nr (volume.restrict Ω) (fun y => ζ y * ψ y) ≤
        Z * (nr (volume.restrict G) (∇ ψ) + nr (volume.restrict G) ψ) := by
      rw [nr_transfer hBm hGΩ (o1 ψ)]
      linarith [hC.nr_mul (hψ.memLp 2 (volume.restrict G)), mul_nonneg hZ0 hψ1]
    refine (abs_add_le _ _).trans ((add_le_add q1 q2).trans ?_)
    have h1 := mul_le_mul_of_nonneg_left q3
      (nr_nonneg (μ := volume.restrict Ω) fun y => ∇ (v (k + k₀)) y - g y)
    have h2 := mul_le_mul_of_nonneg_left q4
      (nr_nonneg (μ := volume.restrict Ω) fun y => v (k + k₀) y - u y)
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  · have hz : Tendsto (fun k => Z * nr (volume.restrict Ω) (fun y => ∇ (v (k + k₀)) y - g y) +
        Z * nr (volume.restrict Ω) (fun y => v (k + k₀) y - u y)) atTop (𝓝 0) := by
      have := ((hs.lg.const_mul Z).add (hs.lu.const_mul Z)).comp (tendsto_add_atTop_nat k₀)
      simpa [Function.comp_def] using this
    refine squeeze_zero (fun _ => nr_nonneg _) (fun k => ?_) hz
    have oo : ∀ x ∉ B, ∇ (fun y => ζ y * v (k + k₀) y) x - (ζ x • g x + u x • ∇ ζ x) = 0 :=
      fun x hx => by rw [o2 _ (tV k) x hx, goff x hx, sub_zero]
    rw [← nr_transfer hBm hGΩ oo]
    have e : ∀ y, ∇ (fun y => ζ y * v (k + k₀) y) y - (ζ y • g y + u y • ∇ ζ y) =
        ζ y • (∇ (v (k + k₀)) y - g y) + (v (k + k₀) y - u y) • ∇ ζ y := fun y => by
      rw [hC.grad (tV k)]; module
    rw [nr_congr (ae_of_all _ e)]
    exact hC.nr_loc (u := fun y => v (k + k₀) y - u y) ((mV k).sub hs.mu) ((mDV k).sub hs.mg)

private theorem patch_h2 [NeZero n] (hΩ : IsSmoothBoundedDomain Ω) {b : E n}
    (hb : b ∈ closure Ω) : ∃ r > 0, ∀ ζ : E n → ℝ, IsTest ζ → tsupport ζ ⊆ Metric.ball b r →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (f u : E n → ℝ) (g : E n → E n) (v : ℕ → E n → ℝ) (A : ℝ),
        ApproxSol Ω f u g v A → ∀ a c : E n, ‖a‖ ≤ 1 → ‖c‖ ≤ 1 → ∀ η, TG Ω η →
          |∫ y in Ω, ⟪ζ y • g y + u y • ∇ ζ y, a⟫ * ⟪∇ η y, c⟫| ≤
            K * A * nr (volume.restrict Ω) η := by
  obtain ⟨r, hr, γ, ν, G, C, hSD, hGΩ⟩ := exists_patch hΩ hb
  obtain ⟨K₀, hK₀, hloc⟩ := local_bound (Ω := Ω) hSD
  refine ⟨r, hr, fun ζ hζ hζs => ?_⟩
  have hBm : MeasurableSet (Metric.ball b r) := measurableSet_ball
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_cutoff (isClosed_tsupport ζ) hζs
  obtain ⟨X, hX⟩ := hχ.bound
  obtain ⟨Z, hC⟩ := exists_cut hζ hζs
  have hZ0 := hC.Z0
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hX 0)
  refine ⟨K₀ * (2 * Z) * X, by positivity, ?_⟩
  intro f u g v A hs a c ha hc η hη
  have hA0 : 0 ≤ A := (nr_nonneg _).trans hs.bf
  have hχη : TG G (fun y => χ y * η y) := by
    refine ⟨hη.1.mul' hχ.1, fun x hx => ?_⟩
    have h1 : x ∈ Ω := hη.2 (tsupport_mul_subset_right (f := χ) (g := η) hx)
    have h2 : x ∈ Metric.ball b r := hχs (tsupport_mul_subset_left (f := χ) (g := η) hx)
    exact (hGΩ ▸ ⟨h1, h2⟩ : x ∈ G ∩ Metric.ball b r).1
  have hswap : ∫ y in Ω, ⟪ζ y • g y + u y • ∇ ζ y, a⟫ * ⟪∇ η y, c⟫ =
      pr G (fun y => ζ y • g y + u y • ∇ ζ y) a (fun y => ⟪∇ (fun y => χ y * η y) y, c⟫) := by
    rw [pr, ← integral_transfer hBm hGΩ fun x hx => by
      rw [hC.off1 x hx, hC.off2 x hx, zero_smul, smul_zero, add_zero, inner_zero_left, zero_mul]]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    by_cases hy : y ∈ tsupport ζ
    · have h1 : (fun y => χ y * η y) =ᶠ[𝓝 y] η := by
        filter_upwards [hχ1 y hy] with x hx
        rw [hx, one_mul]
      have h2 : ∇ (fun y => χ y * η y) y = ∇ η y := by rw [gradient, gradient, h1.fderiv_eq]
      rw [h2]
    · rw [image_eq_zero_of_notMem_tsupport hy, grad_zero_of_notMem hy, zero_smul, smul_zero,
        add_zero, inner_zero_left, zero_mul, zero_mul]
  have hnη : nr (volume.restrict G) (fun y => χ y * η y) ≤ X * nr (volume.restrict Ω) η := by
    rw [← nr_transfer hBm hGΩ fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχs h), zero_mul]]
    have := nr_smul_le (θ := χ) hX (hη.1.memLp 2 (volume.restrict Ω))
    simpa only [smul_eq_mul] using this
  rw [hswap]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη0 := nr_nonneg (μ := volume.restrict Ω) η
  have hP0 : 0 ≤ K₀ * (2 * Z) * (X * nr (volume.restrict Ω) η) := by positivity
  generalize hP : K₀ * (2 * Z) * (X * nr (volume.restrict Ω) η) = P at hP0
  have h1 := hloc _ hBm hGΩ ζ Z hC f u g v A hs (ε / (P + 1)) (by positivity) a c ha hc _ hχη
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hnη (by positivity))
  refine h2.trans ?_
  have h3 : P * (ε / (P + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc K₀ * (2 * Z * (A + ε / (P + 1))) * (X * nr (volume.restrict Ω) η) =
      K₀ * (2 * Z) * X * A * nr (volume.restrict Ω) η + P * (ε / (P + 1)) := by rw [← hP]; ring
    _ ≤ _ := by linarith

end

/-! ### The global second derivative bound -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {n : ℕ} {Ω : Set (E n)}

/-- **Global `H²` bound** in functional form. -/
private theorem global_h2 [NeZero n] (hΩ : IsSmoothBoundedDomain Ω) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f u : E n → ℝ) (g : E n → E n) (v : ℕ → E n → ℝ) (A : ℝ),
      ApproxSol Ω f u g v A → ∀ a c : E n, ‖a‖ ≤ 1 → ‖c‖ ≤ 1 → ∀ η, TG Ω η →
        |∫ y in Ω, ⟪g y, a⟫ * ⟪∇ η y, c⟫| ≤ K * A * nr (volume.restrict Ω) η := by
  choose r hr hP using fun b : closure Ω => patch_h2 hΩ b.2
  obtain ⟨t, ht⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover
    (fun b : closure Ω => Metric.ball (b : E n) (r b)) (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr _)⟩)
  obtain ⟨ζ, hζt, hζs, -, hζ1⟩ := exists_partition (K := closure Ω) isClosed_closure
    (fun b : t => ((b : closure Ω) : E n)) (fun b : t => r b) (by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩)
  choose K hK0 hK using fun b : t => hP b (ζ b) (hζt b) (hζs b)
  refine ⟨∑ b, K b, Finset.sum_nonneg fun b _ => hK0 b, ?_⟩
  intro f u g v A hs a c ha hc η hη
  have hopen := isOpen_smoothDomain hΩ
  have mη := (hη.1.cc_grad c).memLp (volume.restrict Ω)
  have hcut : ∀ b, ∃ Z, Cut (ζ b) univ Z := fun b => exists_cut (hζt b) (subset_univ _)
  have hint : ∀ b : t, Integrable (fun y => ⟪ζ b y • g y + u y • ∇ (ζ b) y, a⟫ * ⟪∇ η y, c⟫)
      (volume.restrict Ω) := fun b => by
    obtain ⟨Z, hZ⟩ := hcut b
    exact ((hZ.mem_loc hs.mu hs.mg).inner_const a).integrable_mul mη
  have hsum : ∫ y in Ω, ⟪g y, a⟫ * ⟪∇ η y, c⟫ =
      ∑ b, ∫ y in Ω, ⟪ζ b y • g y + u y • ∇ (ζ b) y, a⟫ * ⟪∇ η y, c⟫ := by
    rw [← integral_finsetSum _ fun b _ => hint b]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
    have h1 : ∑ b, ζ b y = 1 := hζ1 y (subset_closure hy)
    have h2 : ∑ b, ⟪∇ (ζ b) y, a⟫ = 0 := by
      have e : (fun x => ∑ b, ζ b x) =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [hopen.mem_nhds hy] with x hx using hζ1 x (subset_closure hx)
      have h3 := e.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_sum fun b _ => ((hζt b).1.differentiable (by simp)).differentiableAt,
        fderiv_fun_const] at h3
      have h4 := congrArg (fun L : E n →L[ℝ] ℝ => L a) h3
      simpa [inner_grad] using h4
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [inner_add_left, real_inner_smul_left]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, h2]
    ring
  rw [hsum, Finset.sum_mul, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b _ => hK b f u g v A hs a c ha hc η hη)

/-- `k` is the weak derivative of `f` on `Ω` in the direction `c`. -/
private def WD (Ω : Set (E n)) (c : E n) (f k : E n → ℝ) : Prop :=
  ∀ η, TG Ω η → ∫ y in Ω, f y * ⟪∇ η y, c⟫ = -∫ y in Ω, k y * η y

/-- An `L²`-bounded functional on test functions of the form `∫ f ∂_c η` gives a weak derivative. -/
private theorem exists_WD {f : E n → ℝ} {c : E n} {A : ℝ} (hA : 0 ≤ A)
    (hf : MemLp f 2 (volume.restrict Ω))
    (h : ∀ η, TG Ω η → |∫ y in Ω, f y * ⟪∇ η y, c⟫| ≤ A * nr (volume.restrict Ω) η) :
    ∃ k, MemLp k 2 (volume.restrict Ω) ∧ nr (volume.restrict Ω) k ≤ A ∧ WD Ω c f k := by
  let S : Submodule ℝ (E n → ℝ) :=
    { carrier := {η | TG Ω η}
      zero_mem' := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, by
        rw [show tsupport (0 : E n → ℝ) = ∅ from tsupport_eq_empty_iff.2 rfl]; exact empty_subset _⟩
      add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1,
        (tsupport_add a b).trans (union_subset ha.2 hb.2)⟩
      smul_mem' := fun r a ha => ha.mul (θ := fun _ => r) contDiff_const }
  let T : S →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    { toFun := fun η => (η.2.1.memLp 2 (volume.restrict Ω)).toLp η.1
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun r a => MemLp.toLp_const_smul r (a.2.1.memLp 2 (volume.restrict Ω)) }
  have hTn : ∀ η : S, ‖T η‖ = nr (volume.restrict Ω) η.1 := fun η =>
    nr_toLp (η.2.1.memLp 2 (volume.restrict Ω))
  have hint : ∀ η : S, Integrable (fun y => f y * ⟪∇ η.1 y, c⟫) (volume.restrict Ω) := fun η =>
    hf.integrable_mul ((η.2.1.cc_grad c).memLp _)
  let ℓ : S →ₗ[ℝ] ℝ :=
    { toFun := fun η => ∫ y in Ω, f y * ⟪∇ η.1 y, c⟫
      map_add' := fun a b => by
        rw [← integral_add (hint a) (hint b)]
        congr 1 with y
        have : ∇ (a.1 + b.1) y = ∇ a.1 y + ∇ b.1 y := by
          rw [gradient, gradient, gradient, fderiv_add
            ((a.2.1.1.differentiable (by simp)).differentiableAt)
            ((b.2.1.1.differentiable (by simp)).differentiableAt), map_add]
        change f y * ⟪∇ (a.1 + b.1) y, c⟫ = _
        rw [this, inner_add_left]; ring
      map_smul' := fun r a => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1 with y
        change f y * ⟪∇ (fun y => r * a.1 y) y, c⟫ = _
        rw [grad_smul r a.2.1.1, real_inner_smul_left]; ring }
  have hℓ : ∀ η : S, |ℓ η| ≤ A * ‖T η‖ := fun η => by rw [hTn]; exact h η.1 η.2
  have hker : LinearMap.ker T ≤ LinearMap.ker ℓ := fun η hη => by
    have h1 := hℓ η
    rw [LinearMap.mem_ker.1 hη, norm_zero, mul_zero] at h1
    exact LinearMap.mem_ker.2 (abs_nonpos_iff.1 h1)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ (Lp ℝ 2 (volume.restrict Ω)), T.dualMap φ = ℓ := by
    have : ℓ ∈ LinearMap.range T.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun w hw => hker hw
    exact this
  have hφT : ∀ η, φ (T η) = ℓ η := fun η => congrArg (fun L : Module.Dual ℝ S => L η) hφ
  let p : Submodule ℝ (Lp ℝ 2 (volume.restrict Ω)) := LinearMap.range T
  let φp : p →L[ℝ] ℝ := (φ.comp p.subtype).mkContinuous A (by
    rintro ⟨_, η, rfl⟩
    change ‖φ (T η)‖ ≤ A * ‖T η‖
    rw [hφT]; exact hℓ η)
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_extension_norm_eq p φp
  set k := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict Ω))).symm Φ with hk
  have hkn : ‖k‖ ≤ A := by
    rw [hk, LinearIsometryEquiv.norm_map, hΦn]
    exact LinearMap.mkContinuous_norm_le _ hA _
  refine ⟨fun y => -k y, (Lp.memLp k).neg, ?_, fun η hη => ?_⟩
  · have : nr (volume.restrict Ω) (fun y => -k y) = nr (volume.restrict Ω) k := by
      simp only [nr, norm_neg]
    rw [this, nr_coe]; exact hkn
  · have h1 : ℓ ⟨η, hη⟩ = ⟪k, T ⟨η, hη⟩⟫ := by
      rw [hk, InnerProductSpace.toDual_symm_apply, ← hφT]
      exact (hΦ ⟨T ⟨η, hη⟩, ⟨_, rfl⟩⟩).symm
    change ℓ ⟨η, hη⟩ = _
    rw [h1, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(hη.1.memLp 2 (volume.restrict Ω)).coeFn_toLp] with y hy
    change ⟪k y, ((hη.1.memLp 2 (volume.restrict Ω)).toLp η) y⟫ = _
    rw [hy]; simp [mul_comm]

/-- The gradient of an approximable function is its weak gradient. -/
private theorem ApproxSol.weak {f u : E n → ℝ} {g : E n → E n} {v : ℕ → E n → ℝ} {A : ℝ}
    (hs : ApproxSol Ω f u g v A) (c : E n) : WD Ω c u (fun y => ⟪g y, c⟫) := by
  intro η hη
  have mη := hη.1.memLp 2 (volume.restrict Ω)
  have mD := (hη.1.cc_grad c).memLp (volume.restrict Ω)
  have h1 := tendsto_integral_inner (fun k => (hs.tv k).memLp 2 (volume.restrict Ω)) hs.mu mD hs.lu
  have h2 := pr_tendsto hs.tv hs.mg hs.lg c (f := η) ⟨hη.1.1.continuous, hη.1.2⟩
  have h3 : ∀ k, ∫ y in Ω, ⟪v k y, ⟪∇ η y, c⟫⟫ = -pr Ω (∇ (v k)) c η := fun k => by
    rw [pr, setIntegral_eq_of_TG hη.2, integral_grad_mul (hs.tv k).1 hη.1, neg_neg,
      ← setIntegral_eq_of_TG ((tsupport_grad_inner c).trans hη.2)]
    simp [mul_comm]
  simp_rw [h3] at h1
  have := tendsto_nhds_unique h1 h2.neg
  rw [pr] at this
  rw [← this]; simp [mul_comm]

end

/-! ### Sobolev embedding at two scales -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.WeakMollification

variable {n : ℕ} {Ω : Set (E n)}

/-- Coordinate vectors. -/
private noncomputable abbrev bv (i : Fin n) : E n := EuclideanSpace.single i 1

private theorem WD.mul {c : E n} {f k ζ : E n → ℝ} (h : WD Ω c f k)
    (hf : MemLp f 2 (volume.restrict Ω))
    (hk : MemLp k 2 (volume.restrict Ω)) (hζ : ContDiff ℝ ∞ ζ) :
    WD Ω c (fun y => ζ y * f y) (fun y => ζ y * k y + ⟪∇ ζ y, c⟫ * f y) := by
  intro η hη
  have h1 := h _ (hη.mul hζ)
  have c1 : CC (fun y => ζ y * η y) := ⟨(hη.mul hζ).1.1.continuous, (hη.mul hζ).1.2⟩
  have c2 : CC (fun y => ⟪∇ ζ y, c⟫ * η y) :=
    CC.mul ⟨hη.1.1.continuous, hη.1.2⟩ (contDiff_grad_inner hζ c).continuous
  have i1 : Integrable (fun y => k y * (ζ y * η y)) (volume.restrict Ω) :=
    hk.integrable_mul (c1.memLp _)
  have i2 : Integrable (fun y => f y * (⟪∇ ζ y, c⟫ * η y)) (volume.restrict Ω) :=
    hf.integrable_mul (c2.memLp _)
  have i3 : Integrable (fun y => f y * ⟪∇ (fun y => ζ y * η y) y, c⟫) (volume.restrict Ω) :=
    hf.integrable_mul (((hη.mul hζ).1.cc_grad c).memLp _)
  have e1 : ∫ y in Ω, ζ y * f y * ⟪∇ η y, c⟫ = (∫ y in Ω, f y * ⟪∇ (fun y => ζ y * η y) y, c⟫) -
      ∫ y in Ω, f y * (⟪∇ ζ y, c⟫ * η y) := by
    rw [← integral_sub i3 i2]
    congr 1 with y
    rw [grad_mul hζ hη.1.1, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have e2 : ∫ y in Ω, (ζ y * k y + ⟪∇ ζ y, c⟫ * f y) * η y =
      (∫ y in Ω, k y * (ζ y * η y)) + ∫ y in Ω, f y * (⟪∇ ζ y, c⟫ * η y) := by
    rw [← integral_add i1 i2]; congr 1 with y; ring
  rw [e1, e2, h1]; ring

private theorem locInt {f : E n → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    LocallyIntegrableOn f Ω :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))

private theorem inner_grad_bv (ψ : E n → ℝ) (y : E n) (i : Fin n) :
    ⟪∇ ψ y, bv i⟫ = partialDeriv i ψ y := by
  rw [inner_grad]; rfl

private theorem TG.partialDeriv {ψ : E n → ℝ} (hψ : TG Ω ψ) (i : Fin n) :
    TG Ω (partialDeriv i ψ) := by
  have e : MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem.partialDeriv i ψ =
      fun y => ⟪∇ ψ y, bv i⟫ := funext fun y => (inner_grad_bv ψ y i).symm
  rw [e]
  exact ⟨⟨contDiff_grad_inner hψ.1.1 _, (hψ.1.cc_grad _).2⟩, (tsupport_grad_inner _).trans hψ.2⟩

/-- Weak derivatives up to order two give a Sobolev bound. -/
private theorem sobolev_two {U : E n → ℝ} {d : Fin n → E n → ℝ} {h : Fin n → Fin n → E n → ℝ}
    (hU : MemLp U 2 (volume.restrict Ω)) (hd : ∀ i, MemLp (d i) 2 (volume.restrict Ω))
    (hh : ∀ i j, MemLp (h i j) 2 (volume.restrict Ω)) (wd : ∀ i, WD Ω (bv i) U (d i))
    (wh : ∀ i j, WD Ω (bv j) (d i) (h i j)) {p M : ℝ≥0∞}
    (bU : eLpNorm U p (volume.restrict Ω) ≤ M) (bd : ∀ i, eLpNorm (d i) p (volume.restrict Ω) ≤ M)
    (bh : ∀ i j, eLpNorm (h i j) p (volume.restrict Ω) ≤ M) :
    sobolevNorm 2 p Ω U ≤ (multiIndices n 2).card * M := by
  rw [sobolevNorm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
  have hm2 : ∑ i, m i ≤ 2 := (Finset.mem_filter.1 hm).2
  rw [← multiWord_length] at hm2
  have hw := fun ψ : E n → ℝ => word_mixed m ψ
  have hl := multiWord_length m
  have key : ∃ g : E n → ℝ, MemLp g 2 (volume.restrict Ω) ∧ eLpNorm g p (volume.restrict Ω) ≤ M ∧
      ∀ ψ, TG Ω ψ → ∫ x in Ω, U x * mixedDeriv m ψ x = (-1) ^ (∑ i, m i) * ∫ x in Ω, g x * ψ x := by
    rcases hlist : multiWord m (List.finRange n) with _ | ⟨i, _ | ⟨j, l⟩⟩
    · refine ⟨U, hU, bU, fun ψ _ => ?_⟩
      rw [← hw, hlist, ← hl, hlist]; simp [wordDiff]
    · refine ⟨d i, hd i, bd i, fun ψ hψ => ?_⟩
      have := wd i ψ hψ
      simp_rw [inner_grad_bv] at this
      rw [← hw, hlist, ← hl, hlist]
      simpa [wordDiff] using this
    · rw [hlist] at hm2
      have hnil : l = [] := by
        rcases l with _ | ⟨a, l⟩
        · rfl
        · simp only [List.length_cons] at hm2; omega
      subst hnil
      refine ⟨h i j, hh i j, bh i j, fun ψ hψ => ?_⟩
      have h1 := wd i _ (hψ.partialDeriv j)
      have h2 := wh i j ψ hψ
      simp_rw [inner_grad_bv] at h1 h2
      rw [← hw, hlist, ← hl, hlist]
      simp only [wordDiff, List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil]
      rw [h1, h2]; ring
  obtain ⟨g, hg, hgM, hgw⟩ := key
  refine (iInf₂_le g ⟨hg.aestronglyMeasurable, locInt hU, locInt hg, fun ψ hψ => ?_⟩).trans hgM
  exact hgw ψ ⟨⟨hψ.1, hψ.2.1⟩, hψ.2.2⟩

/-- Rescaled copy of a function. -/
private theorem grad_scale {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (x₀ : E n) (s : ℝ) (y : E n) :
    ∇ (fun y => θ (s • (y - x₀))) y = s • ∇ θ (s • (y - x₀)) := by
  apply ext_inner_right ℝ
  intro w
  have h1 : HasFDerivAt (fun y : E n => s • (y - x₀)) (s • ContinuousLinearMap.id ℝ (E n)) y :=
    ((hasFDerivAt_id y).sub_const x₀).const_smul s
  have h2 := ((hθ.differentiable (by simp)).differentiableAt
    (x := s • (y - x₀))).hasFDerivAt.comp y h1
  rw [inner_grad]
  change fderiv ℝ (θ ∘ fun y : E n => s • (y - x₀)) y w = _
  rw [h2.fderiv, real_inner_smul_left, inner_grad]
  simp

/-- A family of cutoffs at scale `ρ`, with derivatives bounded by powers of `ρ⁻¹`. -/
private theorem exists_scaled_cutoff (n : ℕ) : ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (x₀ : E n) (ρ : ℝ), 0 < ρ →
    ∃ ζ : E n → ℝ, IsTest ζ ∧ ζ x₀ = 1 ∧ (∀ y ∉ Metric.ball x₀ ρ, ζ y = 0) ∧
      (∀ y ∉ Metric.ball x₀ ρ, ∇ ζ y = 0) ∧
      (∀ i, ∀ y ∉ Metric.ball x₀ ρ, ∇ (fun y => ⟪∇ ζ y, bv i⟫) y = 0) ∧
      (∀ y, |ζ y| ≤ Z) ∧ (∀ i y, |⟪∇ ζ y, bv i⟫| ≤ Z * ρ⁻¹) ∧
      ∀ i j y, |⟪∇ (fun y => ⟪∇ ζ y, bv i⟫) y, bv j⟫| ≤ Z * (ρ⁻¹) ^ 2 := by
  let b : ContDiffBump (0 : E n) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb : IsTest b := ⟨b.contDiff, b.hasCompactSupport⟩
  have hbi : ∀ i, IsTest (fun y => ⟪∇ b y, bv i⟫) := fun i =>
    ⟨contDiff_grad_inner hb.1 _, (hb.cc_grad _).2⟩
  obtain ⟨Z₁, h1⟩ := hb.bound
  obtain ⟨Z₂, h2⟩ := hb.grad_bound
  choose Z₃ h3 using fun i => (hbi i).grad_bound
  have hZ3 : ∀ i, 0 ≤ Z₃ i := fun i => (norm_nonneg _).trans (h3 i 0)
  have hZ1 : 0 ≤ Z₁ := (abs_nonneg _).trans (h1 0)
  have hZ2 : 0 ≤ Z₂ := (norm_nonneg _).trans (h2 0)
  have hS : 0 ≤ ∑ i, Z₃ i := Finset.sum_nonneg fun i _ => hZ3 i
  refine ⟨Z₁ + Z₂ + ∑ i, Z₃ i, by positivity, fun x₀ ρ hρ => ?_⟩
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  set ζ : E n → ℝ := fun y => b (ρ⁻¹ • (y - x₀)) with hζ
  have haff : ContDiff ℝ ∞ (fun y : E n => ρ⁻¹ • (y - x₀)) := by fun_prop
  have hsm : ContDiff ℝ ∞ ζ := b.contDiff.comp haff
  have hg1 : ∀ y, ∇ ζ y = ρ⁻¹ • ∇ b (ρ⁻¹ • (y - x₀)) := grad_scale hb.1 x₀ ρ⁻¹
  have hg2 : ∀ i y, ⟪∇ ζ y, bv i⟫ = ρ⁻¹ * ⟪∇ b (ρ⁻¹ • (y - x₀)), bv i⟫ := fun i y => by
    rw [hg1, real_inner_smul_left]
  have hg3 : ∀ i y, ∇ (fun y => ⟪∇ ζ y, bv i⟫) y =
      ρ⁻¹ • ρ⁻¹ • ∇ (fun y => ⟪∇ b y, bv i⟫) (ρ⁻¹ • (y - x₀)) := fun i y => by
    simp_rw [hg2]
    rw [grad_smul ρ⁻¹ (f := fun y => ⟪∇ b (ρ⁻¹ • (y - x₀)), bv i⟫) ((hbi i).1.comp haff),
      grad_scale (hbi i).1 x₀ ρ⁻¹]
  have hts : tsupport ζ ⊆ Metric.ball x₀ ρ := by
    have h4 : tsupport ζ ⊆ Metric.closedBall x₀ (ρ / 2) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      by_contra hyb
      apply hy
      refine b.zero_of_le_dist ?_
      rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hyb
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρi.le]
      change (1 : ℝ) / 2 ≤ _
      rw [← div_eq_inv_mul, le_div_iff₀ hρ]; linarith
    exact h4.trans (Metric.closedBall_subset_ball (by linarith))
  have hoff2 : ∀ y ∉ Metric.ball x₀ ρ, ∇ ζ y = 0 := fun y hy =>
    grad_zero_of_notMem fun h => hy (hts h)
  refine ⟨ζ, ⟨hsm, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ ρ)
    ((subset_tsupport _).trans (hts.trans Metric.ball_subset_closedBall))⟩, ?_, fun y hy =>
      image_eq_zero_of_notMem_tsupport fun h => hy (hts h), hoff2, fun i y hy =>
      grad_zero_of_notMem fun h => hy (hts (tsupport_grad_inner _ h)), fun y => ?_, fun i y => ?_,
      fun i j y => ?_⟩
  · simp only [hζ, sub_self, smul_zero]; exact b.one_of_mem_closedBall (by simp [b])
  · exact (h1 _).trans (by linarith)
  · rw [hg2, abs_mul, abs_of_pos hρi, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hρi.le
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖(bv i : E n)‖ = 1 := by simp [bv]
    rw [this, mul_one]; linarith [h2 (ρ⁻¹ • (y - x₀))]
  · rw [hg3, real_inner_smul_left, real_inner_smul_left, ← mul_assoc, ← sq, abs_mul,
      abs_of_pos (by positivity : 0 < ρ⁻¹ ^ 2), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖(bv j : E n)‖ = 1 := by simp [bv]
    rw [this, mul_one]
    have h5 := Finset.single_le_sum (f := Z₃) (fun i _ => hZ3 i) (Finset.mem_univ i)
    linarith [h3 i (ρ⁻¹ • (y - x₀))]

end

/-! ### Continuity up to the boundary of functions with two derivatives -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.CylinderSobolev

private theorem int_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

/-- The integrability exponent `7/4`, between `3/2` and `2`. -/
private noncomputable def pe : ℝ≥0∞ := ENNReal.ofReal (7 / 4)

private theorem pe_toReal : pe.toReal = 7 / 4 := ENNReal.toReal_ofReal (by norm_num)

private theorem one_lt_pe : 1 < pe := by
  rw [pe, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num

private theorem pe_le_two : pe ≤ 2 := by
  rw [pe, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem three_div_pe : ((3 : ℕ) : ℝ≥0∞) / pe < ((2 : ℕ) : ℝ≥0∞) := by
  rw [pe, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- Hölder on small balls: a gain `ρ ^ (3/14)` from `L²` to `L^{7/4}`. -/
private theorem eLpNorm_small (Ω : Set (E 3)) {F : E 3 → ℝ} (hF : MemLp F 2 (volume.restrict Ω))
    {x₀ : E 3}
    {ρ : ℝ} (hρ : 0 < ρ) (hoff : ∀ y ∉ Metric.ball x₀ ρ, F y = 0) :
    eLpNorm F pe (volume.restrict Ω) ≤ ENNReal.ofReal
      ((volume (Metric.ball (0 : E 3) 1)).toReal ^ (1 / 14 : ℝ) * ρ ^ (3 / 14 : ℝ) *
        nr (volume.restrict Ω) F) := by
  have hsupp : Function.support F ⊆ Metric.ball x₀ ρ := fun y hy => by
    by_contra h; exact hy (hoff y h)
  rw [← eLpNorm_restrict_eq_of_support_subset hF.aestronglyMeasurable hsupp]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ pe_le_two
    hF.aestronglyMeasurable.restrict).trans ?_
  have h1 : eLpNorm F 2 ((volume.restrict Ω).restrict (Metric.ball x₀ ρ)) ≤
      ENNReal.ofReal (nr (volume.restrict Ω) F) := by
    rw [ofReal_nr hF]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h2 : ((volume.restrict Ω).restrict (Metric.ball x₀ ρ)) univ ≤
      ENNReal.ofReal (ρ ^ 3) * volume (Metric.ball (0 : E 3) 1) := by
    rw [Measure.restrict_apply_univ]
    refine (Measure.le_iff'.1 Measure.restrict_le_self _).trans ?_
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin]
  have hfin : volume (Metric.ball (0 : E 3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h3 : (((volume.restrict Ω).restrict (Metric.ball x₀ ρ)) univ) ^
      (1 / pe.toReal - 1 / (2 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal
        ((volume (Metric.ball (0 : E 3) 1)).toReal ^ (1 / 14 : ℝ) * ρ ^ (3 / 14 : ℝ)) := by
    have e : 1 / pe.toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 14 := by
      rw [pe_toReal]; norm_num
    rw [e]
    refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), mul_comm, ← Real.rpow_natCast,
      ← Real.rpow_mul hρ.le]
    norm_num
  calc _ ≤ _ := mul_le_mul' h1 h3
    _ = _ := by rw [← ENNReal.ofReal_mul (nr_nonneg _), mul_comm]

/-- **Continuity up to the boundary with a scale.** A function with two weak derivatives in `L²`
has a continuous representative on the closure, bounded with a gain at every scale. -/
private theorem embed {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : E 3 → ℝ) (g : E 3 → E 3) (h : Fin 3 → Fin 3 → E 3 → ℝ) (U₀ D H : ℝ),
      MemLp u 2 (volume.restrict Ω) → MemLp g 2 (volume.restrict Ω) →
      (∀ i j, MemLp (h i j) 2 (volume.restrict Ω)) → (∀ i, WD Ω (bv i) u (fun y => ⟪g y, bv i⟫)) →
      (∀ i j, WD Ω (bv j) (fun y => ⟪g y, bv i⟫) (h i j)) → nr (volume.restrict Ω) u ≤ U₀ →
      nr (volume.restrict Ω) g ≤ D → (∀ i j, nr (volume.restrict Ω) (h i j) ≤ H) →
      ∃ c : C(closure Ω, ℝ), (∀ᵐ x ∂(volume.restrict Ω), ∀ hx : x ∈ closure Ω, c ⟨x, hx⟩ = u x) ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ x, |c x| ≤
          C * ρ ^ (3 / 14 : ℝ) * (H + ρ⁻¹ * D + ρ⁻¹ ^ 2 * U₀) := by
  have hLip := isBoundedLipschitzDomain hΩ
  have hopen := isOpen_smoothDomain hΩ
  have hne : Ω.Nonempty := hΩ.isConnected.nonempty
  obtain ⟨hex, C₁, -, hC₁, hsup, hbound⟩ :=
    WantedExt.Analysis.SobolevEmbeddingContinuousWanted.sobolev_embedding_continuous 3 (by norm_num)
      Ω hLip hne pe one_lt_pe.le 2 (by norm_num) (Or.inr ⟨one_lt_pe, three_div_pe⟩)
  obtain ⟨Z, hZ0, hcut⟩ := exists_scaled_cutoff 3
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩ.isBounded.measure_lt_top.ne
  set V : ℝ := (volume (Metric.ball (0 : E 3) 1)).toReal ^ (1 / 14 : ℝ) with hV
  have hV0 : 0 ≤ V := by positivity
  set N : ℝ := ((multiIndices 3 2).card : ℝ) with hN
  refine ⟨C₁.toReal * N * V * (2 * Z), by positivity, ?_⟩
  intro u g h U₀ D H hu hg hh wd wh bu bg bh
  have hgi : ∀ i, MemLp (fun y => ⟪g y, bv i⟫) 2 (volume.restrict Ω) := fun i => hg.inner_const _
  have hbv : ∀ i : Fin 3, ‖(bv i : E 3)‖ = 1 := fun i => by simp [bv]
  have bgi : ∀ i, nr (volume.restrict Ω) (fun y => ⟪g y, bv i⟫) ≤ D := fun i => by
    have := nr_mono (f := fun y => ⟪g y, (bv i : E 3)⟫) hg zero_le_one (ae_of_all _ fun y => by
      rw [one_mul]
      exact (norm_inner_le_norm _ _).trans (by rw [hbv, mul_one]))
    rw [one_mul] at this
    exact this.trans bg
  have hU0 : 0 ≤ U₀ := (nr_nonneg _).trans bu
  have hD0 : 0 ≤ D := (nr_nonneg _).trans bg
  have hH0 : 0 ≤ H := (nr_nonneg _).trans (bh 0 0)
  have hmono : ∀ {F : E 3 → ℝ}, MemLp F 2 (volume.restrict Ω) → MemLp F pe (volume.restrict Ω) :=
    fun hF => hF.mono_exponent pe_le_two
  -- the representative of `u`
  have hSu : MemSobolevOn 2 pe Ω u := by
    refine ⟨hmono hu, ?_⟩
    set M : ℝ≥0∞ := eLpNorm u pe (volume.restrict Ω) +
      ((∑ i, eLpNorm (fun y => ⟪g y, bv i⟫) pe (volume.restrict Ω)) +
        ∑ i, ∑ j, eLpNorm (h i j) pe (volume.restrict Ω)) with hM
    have hMf : M < ⊤ := by
      refine ENNReal.add_lt_top.2 ⟨(hmono hu).eLpNorm_lt_top, ENNReal.add_lt_top.2 ⟨?_, ?_⟩⟩
      · exact ENNReal.sum_lt_top.2 fun i _ => (hmono (hgi i)).eLpNorm_lt_top
      · exact ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => (hmono (hh i j)).eLpNorm_lt_top
    refine (sobolev_two (p := pe) (M := M) hu hgi hh wd wh le_self_add (fun i => ?_)
      (fun i j => ?_)).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hMf)
    · exact (Finset.single_le_sum (f := fun i => eLpNorm (fun y => ⟪g y, (bv i : E 3)⟫) pe
        (volume.restrict Ω)) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
        (le_self_add.trans le_add_self)
    · refine le_trans ?_ (le_add_self.trans le_add_self)
      exact (Finset.single_le_sum (f := fun j => eLpNorm (h i j) pe (volume.restrict Ω))
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, eLpNorm (h i j) pe (volume.restrict Ω))
          (fun _ _ => zero_le) (Finset.mem_univ i))
  obtain ⟨c, hc, -⟩ := hex u hSu
  refine ⟨c, hc, fun ρ hρ hρ1 x => ?_⟩
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hρi1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).2 hρ1
  obtain ⟨ζ, tζ, ζ1, o1, o2, o3, z1, z2, z3⟩ := hcut x ρ hρ
  set θ : Fin 3 → E 3 → ℝ := fun i y => ⟪∇ ζ y, bv i⟫ with hθ
  have hθs : ∀ i, ContDiff ℝ ∞ (θ i) := fun i => contDiff_grad_inner tζ.1 _
  set M₂ : ℝ := 2 * Z * (H + ρ⁻¹ * D + ρ⁻¹ ^ 2 * U₀) with hM₂
  -- multiplication by a bounded smooth factor
  have hmul : ∀ (a : E 3 → ℝ) (B : ℝ) (F : E 3 → ℝ) (T : ℝ), Continuous a → (∀ y, |a y| ≤ B) →
      MemLp F 2 (volume.restrict Ω) → nr (volume.restrict Ω) F ≤ T →
      MemLp (fun y => a y * F y) 2 (volume.restrict Ω) ∧
        nr (volume.restrict Ω) (fun y => a y * F y) ≤ B * T := by
    intro a B F T ha hB hF hT
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have hb : ∀ y, ‖a y * F y‖ ≤ B * ‖F y‖ := fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
    exact ⟨MemLp.of_le_mul (c := B) hF (ha.aestronglyMeasurable.mul hF.aestronglyMeasurable)
      (ae_of_all _ hb), (nr_mono hF hB0 (ae_of_all _ hb)).trans (mul_le_mul_of_nonneg_left hT hB0)⟩
  have hθc : ∀ i, Continuous (θ i) := fun i => (hθs i).continuous
  have hθd : ∀ i j, Continuous (fun y => ⟪∇ (θ i) y, bv j⟫) := fun i j =>
    (contDiff_grad_inner (hθs i) _).continuous
  obtain ⟨mU, nU⟩ := hmul ζ Z u U₀ tζ.1.continuous z1 hu bu
  have mg := fun i => hmul ζ Z _ D tζ.1.continuous z1 (hgi i) (bgi i)
  have mu := fun i => hmul (θ i) _ u U₀ (hθc i) (z2 i) hu bu
  have mh := fun i j => hmul ζ Z _ H tζ.1.continuous z1 (hh i j) (bh i j)
  have mt := fun i j => hmul (θ j) _ _ D (hθc j) (z2 j) (hgi i) (bgi i)
  have mw := fun i j => hmul _ _ u U₀ (hθd i j) (z3 i j) hu bu
  set d : Fin 3 → E 3 → ℝ := fun i y => ζ y * ⟪g y, bv i⟫ + θ i y * u y with hd
  set k : Fin 3 → Fin 3 → E 3 → ℝ := fun i j y =>
    (ζ y * h i j y + θ j y * ⟪g y, bv i⟫) + (θ i y * ⟪g y, bv j⟫ + ⟪∇ (θ i) y, bv j⟫ * u y) with hk
  have md : ∀ i, MemLp (d i) 2 (volume.restrict Ω) := fun i => (mg i).1.add (mu i).1
  have mk1 : ∀ i j, MemLp (fun y => ζ y * h i j y + θ j y * ⟪g y, bv i⟫) 2 (volume.restrict Ω) :=
    fun i j => (mh i j).1.add (mt i j).1
  have mk2 : ∀ i j, MemLp (fun y => θ i y * ⟪g y, bv j⟫ + ⟪∇ (θ i) y, bv j⟫ * u y) 2
      (volume.restrict Ω) := fun i j => (mt j i).1.add (mw i j).1
  have mk : ∀ i j, MemLp (k i j) 2 (volume.restrict Ω) := fun i j => (mk1 i j).add (mk2 i j)
  have wd' : ∀ i, WD Ω (bv i) (fun y => ζ y * u y) (d i) := fun i => (wd i).mul hu (hgi i) tζ.1
  have wh' : ∀ i j, WD Ω (bv j) (d i) (k i j) := by
    intro i j η hη
    have a1 := (wh i j).mul (hgi i) (hh i j) tζ.1 η hη
    have a2 := (wd j).mul hu (hgi j) (hθs i) η hη
    have cη := (hη.1.cc_grad (bv j)).memLp (volume.restrict Ω)
    have mη := hη.1.memLp 2 (volume.restrict Ω)
    have b1 : ∫ y in Ω, d i y * ⟪∇ η y, bv j⟫ = (∫ y in Ω, ζ y * ⟪g y, bv i⟫ * ⟪∇ η y, bv j⟫) +
        ∫ y in Ω, θ i y * u y * ⟪∇ η y, bv j⟫ := by
      rw [← integral_add (int_mul (mg i).1 cη) (int_mul (mu i).1 cη)]
      congr 1 with y; simp only [hd]; ring
    have b2 : ∫ y in Ω, k i j y * η y =
        (∫ y in Ω, (ζ y * h i j y + ⟪∇ ζ y, bv j⟫ * ⟪g y, bv i⟫) * η y) +
        ∫ y in Ω, (θ i y * ⟪g y, bv j⟫ + ⟪∇ (θ i) y, bv j⟫ * u y) * η y := by
      rw [← integral_add (int_mul (mk1 i j) mη) (int_mul (mk2 i j) mη)]
      congr 1 with y; simp only [hk]; ring
    rw [b1, b2, a1, a2]; ring
  have hZH : 0 ≤ Z * H := by positivity
  have hZD : 0 ≤ Z * (ρ⁻¹ * D) := by positivity
  have hZU : 0 ≤ Z * (ρ⁻¹ ^ 2 * U₀) := by positivity
  have i1 : D ≤ ρ⁻¹ * D := le_mul_of_one_le_left hD0 hρi1
  have i2 : ρ⁻¹ * U₀ ≤ ρ⁻¹ ^ 2 * U₀ := by
    rw [sq, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hρi1
  have i3 : U₀ ≤ ρ⁻¹ * U₀ := le_mul_of_one_le_left hU0 hρi1
  have i1' := mul_le_mul_of_nonneg_left i1 hZ0
  have i2' := mul_le_mul_of_nonneg_left i2 hZ0
  have i3' := mul_le_mul_of_nonneg_left i3 hZ0
  have nU' : nr (volume.restrict Ω) (fun y => ζ y * u y) ≤ M₂ := by rw [hM₂]; linarith
  have nd' : ∀ i, nr (volume.restrict Ω) (d i) ≤ M₂ := fun i => by
    have := nr_add_le (mg i).1 (mu i).1
    rw [hM₂]; linarith [(mg i).2, (mu i).2]
  have nk' : ∀ i j, nr (volume.restrict Ω) (k i j) ≤ M₂ := fun i j => by
    have a1 := nr_add_le (mk1 i j) (mk2 i j)
    have a2 := nr_add_le (mh i j).1 (mt i j).1
    have a3 := nr_add_le (mt j i).1 (mw i j).1
    rw [hM₂]; linarith [(mh i j).2, (mt i j).2, (mt j i).2, (mw i j).2]
  have small : ∀ {F : E 3 → ℝ}, MemLp F 2 (volume.restrict Ω) → (∀ y ∉ Metric.ball x.1 ρ, F y = 0) →
      nr (volume.restrict Ω) F ≤ M₂ → eLpNorm F pe (volume.restrict Ω) ≤
        ENNReal.ofReal (V * ρ ^ (3 / 14 : ℝ) * M₂) := fun hF hoff hn =>
    (eLpNorm_small Ω hF hρ hoff).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn (by positivity)))
  have hsob := sobolev_two (p := pe) mU md mk wd' wh'
    (small mU (fun y hy => by rw [o1 y hy, zero_mul]) nU')
    (fun i => small (md i) (fun y hy => by
      simp only [hd, hθ, o1 y hy, o2 y hy, inner_zero_left, zero_mul, add_zero]) (nd' i))
    (fun i j => small (mk i j) (fun y hy => by
      simp only [hk, hθ, o1 y hy, o2 y hy, o3 i y hy, inner_zero_left, zero_mul, add_zero])
        (nk' i j))
  have hSU : MemSobolevOn 2 pe Ω (fun y => ζ y * u y) := ⟨hmono mU, hsob.trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)⟩
  let c' : C(closure Ω, ℝ) := ⟨fun y => ζ y * c y, by
    have := tζ.1.continuous; fun_prop⟩
  have hc' : ∀ᵐ y ∂(volume.restrict Ω), ∀ hy : y ∈ closure Ω, c' ⟨y, hy⟩ = ζ y * u y := by
    filter_upwards [hc] with y hy hy'
    change ζ y * c ⟨y, hy'⟩ = _
    rw [hy hy']
  have h1 := hsup _ hSU c' hc'
  have h2 := (hbound _ hSU).trans (mul_le_mul_of_nonneg_left hsob zero_le)
  rw [h1] at h2
  have h3 := (le_iSup (fun y => (‖c' y‖₊ : ℝ≥0∞)) x).trans h2
  have h4 : c' x = c x := by change ζ x * c x = c x; rw [ζ1, one_mul]
  rw [h4] at h3
  have h5 := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top hC₁.ne (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top)) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h5
  simp only [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs, ENNReal.toReal_natCast] at h5
  refine h5.trans (le_of_eq ?_)
  rw [hM₂]; ring

end

/-! ### The energy space and the Neumann resolvent -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

variable {n : ℕ} (Ω : Set (E n))

/-- Scalar `L²` space of the domain. -/
private abbrev HO : Type := Lp ℝ 2 (volume.restrict Ω)
/-- Vector `L²` space of the domain. -/
private abbrev GO : Type := Lp (E n) 2 (volume.restrict Ω)

/-- The space of test functions. -/
private def TS (n : ℕ) : Submodule ℝ (E n → ℝ) where
  carrier := {v | IsTest v}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun r _ ha => ha.mul' (f := fun _ => r) contDiff_const

/-- Value and gradient of a test function. -/
private noncomputable def grL : TS n →ₗ[ℝ] WithLp 2 (HO Ω × GO Ω) where
  toFun v := WithLp.toLp 2 ((v.2.memLp 2 (volume.restrict Ω)).toLp v.1,
    (v.2.grad_memLp 2 (volume.restrict Ω)).toLp (∇ v.1))
  map_add' a b := by
    have h : ∇ (a.1 + b.1) = ∇ a.1 + ∇ b.1 := by
      ext1 y
      rw [Pi.add_apply, gradient, gradient, gradient, fderiv_add
        ((a.2.1.differentiable (by simp)).differentiableAt)
        ((b.2.1.differentiable (by simp)).differentiableAt), map_add]
    rw [← WithLp.toLp_add]
    congr 1
    refine Prod.ext (MemLp.toLp_add (a.2.memLp 2 _) (b.2.memLp 2 _)) ?_
    exact (MemLp.toLp_congr ((a + b).2.grad_memLp 2 _)
      ((a.2.grad_memLp 2 _).add (b.2.grad_memLp 2 _)) (Filter.EventuallyEq.of_eq h)).trans
      (MemLp.toLp_add (a.2.grad_memLp 2 _) (b.2.grad_memLp 2 _))
  map_smul' r a := by
    have h : ∇ (r • a.1) = r • ∇ a.1 := by
      ext1 y; exact grad_smul r a.2.1 y
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1
    refine Prod.ext (MemLp.toLp_const_smul r (a.2.memLp 2 _)) ?_
    exact (MemLp.toLp_congr ((r • a).2.grad_memLp 2 _) ((a.2.grad_memLp 2 _).const_smul r)
      (Filter.EventuallyEq.of_eq h)).trans (MemLp.toLp_const_smul r (a.2.grad_memLp 2 _))

/-- The energy space `H¹(Ω)`, realized as the closure of the test functions. -/
private noncomputable def VV : Submodule ℝ (WithLp 2 (HO Ω × GO Ω)) :=
  (LinearMap.range (grL Ω)).topologicalClosure

private noncomputable instance : CompleteSpace (VV Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The value of an element of the energy space. -/
private noncomputable def io : VV Ω →L[ℝ] HO Ω :=
  (ContinuousLinearMap.fst ℝ (HO Ω) (GO Ω)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (HO Ω) (GO Ω)).toContinuousLinearMap.comp
      (VV Ω).subtypeL)

/-- The gradient of an element of the energy space. -/
private noncomputable def gd : VV Ω →L[ℝ] GO Ω :=
  (ContinuousLinearMap.snd ℝ (HO Ω) (GO Ω)).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (HO Ω) (GO Ω)).toContinuousLinearMap.comp
      (VV Ω).subtypeL)

variable {Ω}

private theorem inner_VV (U W : VV Ω) : ⟪U, W⟫ = ⟪io Ω U, io Ω W⟫ + ⟪gd Ω U, gd Ω W⟫ := by
  rw [Submodule.coe_inner, WithLp.prod_inner_apply]; rfl

private theorem norm_VV_sq (U : VV Ω) : ‖U‖ ^ 2 = ‖io Ω U‖ ^ 2 + ‖gd Ω U‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_VV, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private theorem norm_io_le (U : VV Ω) : ‖io Ω U‖ ≤ ‖U‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_VV_sq]
  linarith [sq_nonneg ‖gd Ω U‖]

private theorem norm_gd_le (U : VV Ω) : ‖gd Ω U‖ ≤ ‖U‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_VV_sq]
  linarith [sq_nonneg ‖io Ω U‖]

private theorem norm_VV_le (U : VV Ω) : ‖U‖ ≤ ‖io Ω U‖ + ‖gd Ω U‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_VV_sq]
  nlinarith [mul_nonneg (norm_nonneg (io Ω U)) (norm_nonneg (gd Ω U))]

private theorem VV_ext {U W : VV Ω} (h1 : io Ω U = io Ω W) (h2 : gd Ω U = gd Ω W) : U = W := by
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (HO Ω) (GO Ω)).injective
  exact Prod.ext h1 h2

/-- A test function as an element of the energy space. -/
private noncomputable def tV (v : E n → ℝ) (hv : IsTest v) : VV Ω :=
  ⟨grL Ω ⟨v, hv⟩, Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩

private theorem io_tV {v : E n → ℝ} (hv : IsTest v) :
    io Ω (tV v hv) = (hv.memLp 2 (volume.restrict Ω)).toLp v := rfl

private theorem gd_tV {v : E n → ℝ} (hv : IsTest v) :
    gd Ω (tV v hv) = (hv.grad_memLp 2 (volume.restrict Ω)).toLp (∇ v) := rfl

private theorem nr_toLp_sub {F : Type*} [NormedAddCommGroup F] {μ : Measure (E n)} {f g : E n → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ = nr μ (fun y => f y - g y) := by
  rw [← MemLp.toLp_sub, nr_toLp]; rfl

private theorem nr_toLp_sub_coe {F : Type*} [NormedAddCommGroup F] {μ : Measure (E n)} {f : E n → F}
    (hf : MemLp f 2 μ) (g : Lp F 2 μ) : nr μ (fun y => f y - g y) = ‖hf.toLp f - g‖ := by
  rw [← nr_toLp_sub hf (Lp.memLp g), Lp.toLp_coeFn]

/-- Every element of the energy space is a limit of test functions. -/
private theorem VV_seq (U : VV Ω) : ∃ v : ℕ → E n → ℝ, ∃ hv : ∀ k, IsTest (v k),
    Tendsto (fun k => tV (Ω := Ω) (v k) (hv k)) atTop (𝓝 U) := by
  obtain ⟨x, hx, hxl⟩ := mem_closure_iff_seq_limit.1 U.2
  choose w hw using hx
  refine ⟨fun k => (w k).1, fun k => (w k).2, ?_⟩
  rw [tendsto_subtype_rng]
  refine hxl.congr fun k => ?_
  rw [← hw]; rfl

private theorem VV_approx (U : VV Ω) : ∃ v : ℕ → E n → ℝ, (∀ k, IsTest (v k)) ∧
    Tendsto (fun k => nr (volume.restrict Ω) (fun y => v k y - io Ω U y)) atTop (𝓝 0) ∧
    Tendsto (fun k => nr (volume.restrict Ω) (fun y => ∇ (v k) y - gd Ω U y)) atTop (𝓝 0) := by
  obtain ⟨v, hv, hl⟩ := VV_seq U
  refine ⟨v, hv, ?_, ?_⟩
  · have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (((io Ω).continuous.tendsto U).comp hl)
    refine h1.congr fun k => ?_
    rw [nr_toLp_sub_coe ((hv k).memLp 2 _)]; rfl
  · have h1 := tendsto_iff_norm_sub_tendsto_zero.1 (((gd Ω).continuous.tendsto U).comp hl)
    refine h1.congr fun k => ?_
    rw [nr_toLp_sub_coe ((hv k).grad_memLp 2 _)]; rfl

/-- The gradient component is the weak gradient. -/
private theorem VV_WD (U : VV Ω) (c : E n) : WD Ω c (io Ω U) (fun y => ⟪gd Ω U y, c⟫) := by
  obtain ⟨v, hv, h1, h2⟩ := VV_approx U
  intro η hη
  have mη := hη.1.memLp 2 (volume.restrict Ω)
  have mD := (hη.1.cc_grad c).memLp (volume.restrict Ω)
  have h3 := tendsto_integral_inner (fun k => (hv k).memLp 2 (volume.restrict Ω)) (Lp.memLp _) mD h1
  have h4 := pr_tendsto hv (Lp.memLp (gd Ω U)) h2 c (f := η) ⟨hη.1.1.continuous, hη.1.2⟩
  have h5 : ∀ k, ∫ y in Ω, ⟪v k y, ⟪∇ η y, c⟫⟫ = -pr Ω (∇ (v k)) c η := fun k => by
    rw [pr, setIntegral_eq_of_TG hη.2, integral_grad_mul (hv k).1 hη.1, neg_neg,
      ← setIntegral_eq_of_TG ((tsupport_grad_inner c).trans hη.2)]
    simp [mul_comm]
  simp_rw [h5] at h3
  have := tendsto_nhds_unique h3 h4.neg
  rw [pr] at this
  rw [← this]; simp [mul_comm]

/-- **Density.** On a bounded Lipschitz domain every weakly differentiable `L²` function belongs to
the energy space. -/
private theorem exists_VV_of_WD (hΩ : IsBoundedLipschitzDomain Ω) {u : E n → ℝ} {g : E n → E n}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hw : ∀ i, WD Ω (bv i) u (fun y => ⟪g y, bv i⟫)) :
    ∃ U : VV Ω, io Ω U = hu.toLp u ∧ gd Ω U = hg.toLp g := by
  have hgi : ∀ i, MemLp (fun y => ⟪g y, bv i⟫) 2 (volume.restrict Ω) := fun i => hg.inner_const _
  obtain ⟨v, hv, h1, h2⟩ := exists_test_tendsto hΩ hu hgi (fun i φ hφ => by
    have := hw i φ ⟨⟨hφ.1, hφ.2.1⟩, hφ.2.2⟩
    simp_rw [inner_grad_bv] at this
    exact this)
  have hcoord : ∀ x : E n, ∀ i, ⟪x, bv i⟫ = x i := fun x i => by
    rw [EuclideanSpace.inner_single_right]; simp
  have l1 : Tendsto (fun k => io Ω (tV (v k) (hv k))) atTop (𝓝 (hu.toLp u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine this.congr fun k => ?_
    rw [io_tV, ← MemLp.toLp_sub, Lp.norm_toLp]; rfl
  have l2 : Tendsto (fun k => gd Ω (tV (v k) (hv k))) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun k => ∑ i, (eLpNorm (partialDeriv i (v k) - fun y => ⟪g y, bv i⟫) 2
        (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2 i)
      simpa [Function.comp_def] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h3
    have mk : ∀ i, MemLp (fun y => ⟪∇ (v k) y - g y, bv i⟫) 2 (volume.restrict Ω) := fun i =>
      (((hv k).grad_memLp 2 _).sub hg).inner_const _
    have e1 : ∀ i, (eLpNorm (partialDeriv i (v k) - fun y => ⟪g y, bv i⟫) 2
        (volume.restrict Ω)).toReal =
          nr (volume.restrict Ω) (fun y => ⟪∇ (v k) y - g y, bv i⟫) := by
      intro i
      rw [nr_eq_toReal (mk i)]
      congr 2 with y
      rw [Pi.sub_apply, inner_sub_left, inner_grad_bv]
    simp_rw [e1]
    rw [gd_tV, nr_toLp_sub]
    have e2 : nr (volume.restrict Ω) (fun y => ∇ (v k) y - g y) ≤
        nr (volume.restrict Ω) (fun y => ∑ i, ‖⟪∇ (v k) y - g y, bv i⟫‖) := by
      have := nr_mono (f := fun y => ∇ (v k) y - g y)
        (g := fun y => ∑ i, ‖⟪∇ (v k) y - g y, (bv i : E n)⟫‖)
        (memLp_finsetSum _ fun i _ => (mk i).norm) zero_le_one (ae_of_all _ fun y => by
          rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
          have hs := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (∇ (v k) y - g y)
          conv_lhs => rw [← hs]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, hcoord]; simp)
      rwa [one_mul] at this
    refine e2.trans ?_
    have e3 : ∀ s : Finset (Fin n), nr (volume.restrict Ω)
        (fun y => ∑ i ∈ s, ‖⟪∇ (v k) y - g y, (bv i : E n)⟫‖) ≤
        ∑ i ∈ s, nr (volume.restrict Ω) (fun y => ⟪∇ (v k) y - g y, (bv i : E n)⟫) := by
      intro s
      induction s using Finset.induction with
      | empty => simp [nr]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine (nr_add_le (mk a).norm (memLp_finsetSum _ fun i _ => (mk i).norm)).trans ?_
        refine add_le_add (le_of_eq ?_) ih
        simp only [nr, norm_norm]
    exact e3 _
  have hcau : CauchySeq fun k => tV (Ω := Ω) (v k) (hv k) := by
    have c1 := l1.cauchySeq
    have c2 := l2.cauchySeq
    rw [Metric.cauchySeq_iff'] at c1 c2 ⊢
    intro ε hε
    obtain ⟨N₁, h1⟩ := c1 (ε / 4) (by positivity)
    obtain ⟨N₂, h2⟩ := c2 (ε / 4) (by positivity)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have a1 := h1 k ((le_max_left _ _).trans hk)
    have a2 := h1 _ (le_max_left N₁ N₂)
    have b1 := h2 k ((le_max_right _ _).trans hk)
    have b2 := h2 _ (le_max_right N₁ N₂)
    have a3 := (dist_triangle_right _ _ _).trans_lt (add_lt_add a1 a2)
    have b3 := (dist_triangle_right _ _ _).trans_lt (add_lt_add b1 b2)
    rw [dist_eq_norm, ← map_sub] at a3 b3
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_VV_le _) ?_
    linarith
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨U, tendsto_nhds_unique (((io Ω).continuous.tendsto U).comp hU) l1,
    tendsto_nhds_unique (((gd Ω).continuous.tendsto U).comp hU) l2⟩

/-- The resolvent `(1 - Δ)⁻¹` of the Neumann Laplacian. -/
private noncomputable def Rn (Ω : Set (E n)) : HO Ω →L[ℝ] HO Ω := (io Ω).comp (io Ω).adjoint

private theorem inner_adj (f : HO Ω) (W : VV Ω) : ⟪(io Ω).adjoint f, W⟫ = ⟪f, io Ω W⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

private theorem norm_adj_le (f : HO Ω) : ‖(io Ω).adjoint f‖ ≤ ‖f‖ := by
  have h1 : ‖(io Ω).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun U => by
      rw [one_mul]; exact norm_io_le U
  exact ((io Ω).adjoint.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

private theorem adj_approxSol (f : HO Ω) : ∃ v, ApproxSol Ω f (io Ω ((io Ω).adjoint f))
    (gd Ω ((io Ω).adjoint f)) v ‖f‖ := by
  set U := (io Ω).adjoint f with hU
  obtain ⟨v, hv, h1, h2⟩ := VV_approx U
  refine ⟨v, Lp.memLp _, Lp.memLp _, Lp.memLp _, hv, h1, h2, fun ψ hψ => ?_, ?_, ?_, ?_⟩
  · have h3 := inner_adj f (tV ψ hψ)
    rw [← hU, inner_VV, io_tV, gd_tV, L2.inner_def, L2.inner_def, L2.inner_def, add_comm] at h3
    have e1 := (hψ.memLp 2 (volume.restrict Ω)).coeFn_toLp
    have e2 := (hψ.grad_memLp 2 (volume.restrict Ω)).coeFn_toLp
    have a1 : ∫ y in Ω, ⟪gd Ω U y, (hψ.grad_memLp 2 (volume.restrict Ω)).toLp (∇ ψ) y⟫ =
        ∫ y in Ω, ⟪gd Ω U y, ∇ ψ y⟫ :=
      integral_congr_ae (by filter_upwards [e2] with y hy; rw [hy])
    have a2 : ∀ F : HO Ω, ∫ y in Ω, ⟪F y, (hψ.memLp 2 (volume.restrict Ω)).toLp ψ y⟫ =
        ∫ y in Ω, F y * ψ y := fun F =>
      integral_congr_ae (by filter_upwards [e1] with y hy; rw [hy]; simp [mul_comm])
    rw [a1, a2, a2] at h3
    exact h3
  · rw [nr_coe]
  · rw [nr_coe]; exact (norm_io_le _).trans (norm_adj_le f)
  · rw [nr_coe]; exact (norm_gd_le _).trans (norm_adj_le f)

end

/-! ### Compactness and spectral decomposition of positive operators -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

section abstract_hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem sum_sq_le_of_orthonormal {ι : Type*} {b : ι → H} (hb : Orthonormal ℝ b)
    (φ : H →L[ℝ] ℝ)
    (s : Finset ι) : ∑ i ∈ s, φ (b i) ^ 2 ≤ ‖φ‖ ^ 2 := by
  set k := (InnerProductSpace.toDual ℝ H).symm φ with hk
  have h1 := hb.sum_inner_products_le k (s := s)
  have h2 : ∀ i, φ (b i) = ⟪b i, k⟫ := fun i => by
    rw [real_inner_comm, hk, InnerProductSpace.toDual_symm_apply]
  have h3 : ‖k‖ = ‖φ‖ := by rw [hk, LinearIsometryEquiv.norm_map]
  rw [h3] at h1
  refine (Finset.sum_le_sum fun i _ => ?_).trans h1
  rw [h2, Real.norm_eq_abs, sq_abs]

/-- A bounded operator with square-summable values on a Hilbert basis is compact. -/
private theorem isCompact_of_summable_sq {ι : Type*} (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H)
    (hs : Summable fun i => ‖T (b i)‖ ^ 2) : IsCompactOperator T := by
  classical
  set F : Finset ι → H →L[ℝ] H := fun s => ∑ i ∈ s, (innerSL ℝ (b i)).smulRight (T (b i)) with hF
  have hFa : ∀ s x, F s x = ∑ i ∈ s, ⟪b i, x⟫ • T (b i) := fun s x => by
    simp [hF]
  have hbd : ∀ s : Finset ι, ‖F s - T‖ ≤ √(∑' i : {i // i ∉ s}, ‖T (b i)‖ ^ 2) := by
    intro s
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h1 : HasSum (fun i => ⟪b i, x⟫ • T (b i)) (T x) := by
      have := (b.hasSum_repr x).mapL T
      simpa [b.repr_apply_apply] using this
    have h2 : HasSum (fun i : {i // i ∉ s} => ⟪b i, x⟫ • T (b i)) (T x - F s x) := by
      rw [hFa]
      refine (Finset.hasSum_compl_iff (f := fun i => ⟪b i, x⟫ • T (b i)) s).2 ?_
      rwa [sub_add_cancel]
    have h3 : ∀ t : Finset {i // i ∉ s}, ‖∑ i ∈ t, ⟪b i, x⟫ • T (b i)‖ ≤
        √(∑' i : {i // i ∉ s}, ‖T (b i)‖ ^ 2) * ‖x‖ := by
      intro t
      refine (norm_sum_le _ _).trans ?_
      simp_rw [norm_smul]
      refine (Real.sum_mul_le_sqrt_mul_sqrt t _ _).trans ?_
      rw [mul_comm]
      have ho : Orthonormal ℝ fun i : {i // i ∉ s} => b i :=
        b.orthonormal.comp _ Subtype.val_injective
      refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · exact (hs.subtype _).sum_le_tsum t fun _ _ => sq_nonneg _
      · exact ho.sum_inner_products_le x
    rw [sub_apply, norm_sub_rev]
    exact le_of_tendsto' h2.norm h3
  have hlim : Tendsto F atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 := (tendsto_tsum_compl_atTop_zero fun i => ‖T (b i)‖ ^ 2)
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h4
    rw [Real.sqrt_zero] at h5
    exact squeeze_zero (fun _ => norm_nonneg _) hbd h5
  refine isCompactOperator_of_tendsto hlim (Eventually.of_forall fun s => ?_)
  have h6 : ∀ i, IsCompactOperator ((innerSL ℝ (b i)).smulRight (T (b i)) : H →L[ℝ] H) := by
    intro i
    have : ((innerSL ℝ (b i)).smulRight (T (b i)) : H →L[ℝ] H) =
        (ContinuousLinearMap.toSpanSingleton ℝ (T (b i))).comp (innerSL ℝ (b i)) := by
      ext x; simp
    rw [this]
    have h7 : IsCompactOperator (ContinuousLinearMap.toSpanSingleton ℝ (T (b i))) :=
      isCompactOperator_of_locallyCompactSpace_rng _
    exact h7.comp_clm (innerSL ℝ (b i))
  simp only [hF]
  induction s using Finset.induction with
  | empty => simpa using isCompactOperator_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h6 a).add ih

/-- An eigenbasis of a compact self-adjoint operator. -/
private theorem exists_eigenbasis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hsa : (T : H →ₗ[ℝ] H).IsSymmetric) : ∃ (κ : Type)
    (b : HilbertBasis κ ℝ H) (r : κ → ℝ), ∀ i, T (b i) = r i • b i := by
  have hE : ∀ μ : ℝ, CompleteSpace (Module.End.eigenspace (T : H →ₗ[ℝ] H) μ) := fun μ => by
    have : IsClosed (Module.End.eigenspace (T : H →ₗ[ℝ] H) μ : Set H) := by
      have e : (Module.End.eigenspace (T : H →ₗ[ℝ] H) μ : Set H) = {x | T x = μ • x} := by
        ext x; exact Module.End.mem_eigenspace_iff
      rw [e]
      exact isClosed_eq T.continuous (continuous_const_smul μ)
    exact this.completeSpace_coe
  choose w hw hwe using fun μ : ℝ =>
    exists_hilbertBasis ℝ (Module.End.eigenspace (T : H →ₗ[ℝ] H) μ)
  have hof := hsa.orthogonalFamily_eigenspaces
  have ho := hof.orthonormal_sigma_orthonormal (α := fun μ => w μ) (v_family := fun μ => hw μ)
    fun μ => (hw μ).orthonormal
  refine ⟨Σ μ : ℝ, w μ, HilbertBasis.mkOfOrthogonalEqBot ho ?_, fun a => a.1, fun a => ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    have h1 : x ∈ (⨆ μ, Module.End.eigenspace (T : H →ₗ[ℝ] H) μ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.iSup_induction _ (motive := fun u => ⟪u, x⟫ = 0) hu (fun μ y hy => ?_)
        (inner_zero_left _) (fun y z hy hz => by rw [inner_add_left, hy, hz, add_zero])
      have h2 := (hw μ).hasSum_repr ⟨y, hy⟩
      have h3 := (h2.mapL ((innerSL ℝ x).comp (Submodule.subtypeL _)))
      have h4 : ∀ i, ((innerSL ℝ x).comp (Submodule.subtypeL _))
          ((hw μ).repr ⟨y, hy⟩ i • hw μ i) = 0 := fun i => by
        have h5 := (Submodule.mem_orthogonal _ _).1 hx ((hw μ i : _) : H)
          (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
        rw [map_smul]
        change _ • ⟪x, ((hw μ i : _) : H)⟫ = _
        rw [real_inner_comm, h5, smul_zero]
      simp only [h4] at h3
      have h6 := h3.unique hasSum_zero
      rw [real_inner_comm]
      exact h6
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsa] at h1
    exact h1
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact Module.End.mem_eigenspace_iff.1 (hw a.1 a.2).2

end abstract_hilbert

end

/-! ### The resolvent into continuous functions -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

section domain
variable {Ω : Set (E 3)}

/-- Extension by zero of a function on the closure. -/
private noncomputable def ex (c : C(closure Ω, ℝ)) : E 3 → ℝ := Function.extend Subtype.val c 0

private theorem ex_apply (c : C(closure Ω, ℝ)) {x : E 3} (hx : x ∈ closure Ω) :
    ex c x = c ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply c 0 ⟨x, hx⟩

private theorem ex_measurable (c : C(closure Ω, ℝ)) : Measurable (ex c) :=
  (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurable_extend
    c.continuous.measurable measurable_const

variable [CompactSpace (closure Ω)]

private theorem abs_ex_le (c : C(closure Ω, ℝ)) (x : E 3) : |ex c x| ≤ ‖c‖ := by
  by_cases hx : x ∈ closure Ω
  · rw [ex_apply c hx]; exact c.norm_coe_le_norm ⟨x, hx⟩
  · have : ex c x = 0 := Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2)
    rw [this, abs_zero]; exact norm_nonneg _

private theorem volume_domain_lt_top : volume Ω < ⊤ :=
  (measure_mono subset_closure).trans_lt (isCompact_iff_compactSpace.2 ‹_›).measure_lt_top

private instance : IsFiniteMeasure (volume.restrict Ω) :=
  isFiniteMeasure_restrict.2 volume_domain_lt_top.ne

private theorem ex_memLp (c : C(closure Ω, ℝ)) (p : ℝ≥0∞) : MemLp (ex c) p (volume.restrict Ω) :=
  MemLp.of_bound (ex_measurable c).aestronglyMeasurable ‖c‖ (ae_of_all _ (abs_ex_le c))

/-- Continuous functions on the closure as elements of `L²`. -/
private noncomputable def jc (Ω : Set (E 3)) [CompactSpace (closure Ω)] :
    C(closure Ω, ℝ) →L[ℝ] HO Ω :=
  LinearMap.mkContinuous
    { toFun := fun c => (ex_memLp c 2).toLp (ex c)
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ closure Ω
        · simp [ex_apply _ hx]
        · simp only [ex, Pi.add_apply]
          rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2),
            Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2),
            Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2)]
          simp
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ closure Ω
        · simp [ex_apply _ hx]
        · simp only [ex, Pi.smul_apply]
          rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2),
            Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hx a.2)]
          simp } (√((volume.restrict Ω) univ).toReal) (fun c => by
    change ‖(ex_memLp c 2).toLp (ex c)‖ ≤ _
    rw [nr_toLp, nr]
    have h1 : ∫ x in Ω, ‖ex c x‖ ^ 2 ≤ ∫ _x in Ω, ‖c‖ ^ 2 :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (integrable_const _)
        (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (abs_ex_le c x) 2)
    rw [integral_const, smul_eq_mul] at h1
    refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    rfl)

private theorem jc_coe (c : C(closure Ω, ℝ)) : jc Ω c =ᵐ[volume.restrict Ω] ex c :=
  (ex_memLp c 2).coeFn_toLp

omit [CompactSpace (closure Ω)] in
/-- Continuous functions on the closure that agree almost everywhere are equal. -/
private theorem eq_of_ae_eq (hΩ : IsOpen Ω) {c c' : C(closure Ω, ℝ)}
    (h : ex c =ᵐ[volume.restrict Ω] ex c') : c = c' := by
  have h1 : ∀ x ∈ Ω, ex c x = ex c' x := by
    intro x hx
    by_contra hne
    let S : Set (E 3) := {y | y ∈ Ω ∧ ex c y ≠ ex c' y}
    have hSo : IsOpen S := by
      have hc : ContinuousOn (fun y => ex c y - ex c' y) Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : Ω.domRestrict (fun y => ex c y - ex c' y) =
            fun y : Ω => c ⟨y, subset_closure y.2⟩ - c' ⟨y, subset_closure y.2⟩ := by
          ext y; simp [ex_apply _ (subset_closure y.2)]
        rw [this]; fun_prop
      have := hc.isOpen_inter_preimage hΩ (isOpen_ne (x := (0 : ℝ)))
      convert this using 1
      ext y; simp [S, sub_eq_zero]
    have hS0 : volume S = 0 := by
      have h2 := ae_iff.1 h
      rw [Measure.restrict_apply' hΩ.measurableSet] at h2
      exact measure_mono_null
        (show S ⊆ {a | ¬ex c a = ex c' a} ∩ Ω from fun y hy => ⟨hy.2, hy.1⟩) h2
    exact (hSo.measure_pos volume ⟨x, hx, hne⟩).ne' hS0
  ext z
  have hd : Dense {z : closure Ω | (z : E 3) ∈ Ω} := by
    rw [Subtype.dense_iff]
    intro y hy
    have : Subtype.val '' {z : closure Ω | (z : E 3) ∈ Ω} = Ω := by
      ext w; constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hw; exact ⟨⟨w, subset_closure hw⟩, hw, rfl⟩
    rw [this]; exact hy
  have := Continuous.ext_on hd c.continuous c'.continuous (fun w hw => by
    have := h1 w hw
    rwa [ex_apply _ w.2, ex_apply _ w.2] at this)
  exact congrFun this z

private theorem jc_injective (hΩ : IsOpen Ω) : Function.Injective (jc Ω) := fun c c' h =>
  eq_of_ae_eq hΩ ((jc_coe c).symm.trans ((by rw [h] : jc Ω c =ᵐ[volume.restrict Ω] jc Ω c').trans
    (jc_coe c')))

private theorem arith_young {f R g r : ℝ} (hf : 0 ≤ f) (hR : 0 ≤ R) (hD : g ^ 2 ≤ f * R) :
    r * g ≤ f + r ^ 2 * R := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have : r ^ 2 * g ^ 2 ≤ r ^ 2 * (f * R) := mul_le_mul_of_nonneg_left hD (by positivity)
  nlinarith [mul_nonneg hf (mul_nonneg (sq_nonneg r) hR), sq_nonneg f, sq_nonneg (r ^ 2 * R)]

private theorem arith_sum {K f a b : ℝ} (hK : 0 ≤ K) (hf : 0 ≤ f) (ha : 0 ≤ a) (hb : b ≤ f + a) :
    K * f + b + a ≤ 2 * ((K + 1) * (f + a)) := by
  nlinarith [mul_nonneg hK ha, mul_nonneg hK hf]

/-- **The resolvent maps `L²` into continuous functions on the closure**, with a gain at every
scale. -/
private theorem exists_Rh (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (Rh : HO Ω →L[ℝ] C(closure Ω, ℝ)) (C : ℝ),
    0 ≤ C ∧ (∀ f, jc Ω (Rh f) = Rn Ω f) ∧ ∀ f ρ, 0 < ρ → ρ ≤ 1 →
      ‖Rh f‖ ≤ C * ρ ^ (3 / 14 : ℝ) * (‖f‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖) := by
  have hopen := isOpen_smoothDomain hΩ
  obtain ⟨K, hK, hH2⟩ := global_h2 hΩ
  obtain ⟨C, hC, hemb⟩ := embed hΩ
  have key : ∀ f : HO Ω, ∃ c : C(closure Ω, ℝ), jc Ω c = Rn Ω f ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ‖c‖ ≤ 2 * C * (K + 1) * ρ ^ (3 / 14 : ℝ) * (‖f‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖) := by
    intro f
    obtain ⟨v, hs⟩ := adj_approxSol f
    set U := (io Ω).adjoint f with hU
    have hbv : ∀ i : Fin 3, ‖(bv i : E 3)‖ ≤ 1 := fun i => by simp [bv]
    have mg : ∀ i, MemLp (fun y => ⟪gd Ω U y, bv i⟫) 2 (volume.restrict Ω) := fun i =>
      (Lp.memLp (gd Ω U)).inner_const _
    choose h mh nh wh using fun i j => exists_WD (Ω := Ω) (c := bv j)
      (mul_nonneg hK (norm_nonneg f)) (mg i) (hH2 f _ _ v _ hs (bv i) (bv j) (hbv i) (hbv j))
    have hD : ‖gd Ω U‖ ^ 2 ≤ ‖f‖ * ‖Rn Ω f‖ := by
      have h1 := norm_VV_sq U
      have h2 : ‖U‖ ^ 2 ≤ ‖f‖ * ‖Rn Ω f‖ := by
        rw [← real_inner_self_eq_norm_sq, hU, inner_adj]
        exact real_inner_le_norm _ _
      linarith [sq_nonneg ‖io Ω U‖]
    obtain ⟨c, hc, hcb⟩ := hemb _ _ h ‖Rn Ω f‖ ‖gd Ω U‖ (K * ‖f‖) hs.mu hs.mg mh
      (fun i => VV_WD U _) wh (by rw [nr_coe]; exact le_rfl) (by rw [nr_coe]) nh
    refine ⟨c, ?_, fun ρ hρ hρ1 => ?_⟩
    · apply Lp.ext
      filter_upwards [jc_coe c, hc, ae_restrict_mem hopen.measurableSet] with x h1 h2 h3
      rw [h1, ex_apply c (subset_closure h3), h2 (subset_closure h3)]; rfl
    · have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
      have hf0 := norm_nonneg f
      have hR0 := norm_nonneg (Rn Ω f)
      have hy : ρ⁻¹ * ‖gd Ω U‖ ≤ ‖f‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖ := by
        exact arith_young hf0 hR0 hD
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      refine (hcb ρ hρ hρ1 x).trans ?_
      have hP : 0 ≤ C * ρ ^ (3 / 14 : ℝ) := by positivity
      have hs2 : 0 ≤ ρ⁻¹ ^ 2 * ‖Rn Ω f‖ := by positivity
      have h5 : K * ‖f‖ + ρ⁻¹ * ‖gd Ω U‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖ ≤
          2 * ((K + 1) * (‖f‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖)) := by
        exact arith_sum hK hf0 hs2 hy
      calc C * ρ ^ (3 / 14 : ℝ) * (K * ‖f‖ + ρ⁻¹ * ‖gd Ω U‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖) ≤
          C * ρ ^ (3 / 14 : ℝ) * (2 * ((K + 1) * (‖f‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖))) :=
            mul_le_mul_of_nonneg_left h5 hP
        _ = _ := by ring
  choose cc hcc hcb using key
  have hinj := jc_injective hopen
  let L : HO Ω →ₗ[ℝ] C(closure Ω, ℝ) :=
    { toFun := cc
      map_add' := fun a b => hinj (by rw [map_add, hcc, hcc, hcc, map_add])
      map_smul' := fun r a => hinj (by rw [RingHom.id_apply, map_smul, hcc, hcc, map_smul]) }
  have hRn : ∀ f, ‖Rn Ω f‖ ≤ ‖f‖ := fun f => (norm_io_le _).trans (norm_adj_le f)
  refine ⟨L.mkContinuous (2 * C * (K + 1) * 2) fun f => ?_, 2 * C * (K + 1), by positivity, hcc,
    hcb⟩
  have h1 := hcb f 1 one_pos le_rfl
  simp only [Real.one_rpow, inv_one, one_pow, one_mul, mul_one] at h1
  refine h1.trans ?_
  have : ‖f‖ + ‖Rn Ω f‖ ≤ 2 * ‖f‖ := by linarith [hRn f]
  calc _ ≤ 2 * C * (K + 1) * (2 * ‖f‖) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end domain

end

/-! ### Spectral data of the Neumann Laplacian -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.InnerProductSpace.HilbertBasisDiagonal

section diag
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {κ : Type*}
  (b : HilbertBasis κ ℝ H)

/-- Diagonal operator with multiplier `m` (zero if `m` is unbounded). -/
private noncomputable def Dg (m : κ → ℝ) : H →L[ℝ] H :=
  open scoped Classical in
  if h : ∃ C, ∀ i, ‖m i‖ ≤ C then diagonalOperator b m h.choose_spec else 0

variable {b}

private theorem inner_Dg {m : κ → ℝ} {C : ℝ} (hm : ∀ i, |m i| ≤ C) (f : H) (i : κ) :
    ⟪b i, Dg b m f⟫ = m i * ⟪b i, f⟫ := by
  have h : ∃ C, ∀ i, ‖m i‖ ≤ C := ⟨C, hm⟩
  rw [Dg, dite_eq_left h, ← b.repr_apply_apply, repr_diagonalOperator_apply]

private theorem hasSum_sq (f : H) : HasSum (fun i => ⟪b i, f⟫ ^ 2) (‖f‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at this
  refine this.congr_fun fun i => ?_
  rw [real_inner_comm f, sq]

private theorem basis_ext {f g : H} (h : ∀ i, ⟪b i, f⟫ = ⟪b i, g⟫) : f = g := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

private theorem norm_Dg_le {m : κ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hm : ∀ i, |m i| ≤ C) (f : H) :
    ‖Dg b m f‖ ≤ C * ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  refine hasSum_le (fun i => ?_) (hasSum_sq (b := b) _) ((hasSum_sq (b := b) f).mul_left (C ^ 2))
  rw [inner_Dg hm, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm i) 2

private theorem Dg_tendsto {m : ℕ → κ → ℝ} {m₀ : κ → ℝ} {C : ℝ} (hm : ∀ n i, |m n i| ≤ C)
    (hl : ∀ i, Tendsto (fun n => m n i) atTop (𝓝 (m₀ i))) (f : H) :
    Tendsto (fun n => Dg b (m n) f) atTop (𝓝 (Dg b m₀ f)) := by
  have hm₀ : ∀ i, |m₀ i| ≤ C := fun i => le_of_tendsto' (hl i).abs fun n => hm n i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ n, ‖Dg b (m n) f - Dg b m₀ f‖ ^ 2 = ∑' i, ((m n i - m₀ i) * ⟪b i, f⟫) ^ 2 := by
    intro n
    rw [← (hasSum_sq (b := b) (Dg b (m n) f - Dg b m₀ f)).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [inner_sub_right, inner_Dg (hm n), inner_Dg hm₀]; ring
  have h2 : Tendsto (fun n => ‖Dg b (m n) f - Dg b m₀ f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [h1]
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n i => ((m n i - m₀ i) * ⟪b i, f⟫) ^ 2) (g := fun _ => (0 : ℝ))
      (bound := fun i => (2 * C) ^ 2 * ⟪b i, f⟫ ^ 2) ((hasSum_sq (b := b) f).summable.mul_left _)
      (fun i => by
        have h3 := ((hl i).sub_const (m₀ i)).mul_const ⟪b i, f⟫
        have h4 := h3.pow 2
        simpa using h4)
      (Eventually.of_forall fun n i => by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
        linarith [hm n i, hm₀ i])
    simpa using this
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_def]
  rw [Real.sqrt_sq (norm_nonneg _)]

end diag

/-- Spectral data of the Neumann Laplacian on a domain. -/
private structure NS (Ω : Set (E 3)) [CompactSpace (closure Ω)] where
  /-- index type -/
  κ : Type
  cκ : Countable κ
  /-- eigenbasis -/
  e : HilbertBasis κ ℝ (HO Ω)
  /-- eigenvalues -/
  l : κ → ℝ
  l0 : ∀ k, 0 ≤ l k
  /-- eigenfunctions in the energy space -/
  Ek : κ → VV Ω
  ioE : ∀ k, io Ω (Ek k) = e k
  weak : ∀ k (W : VV Ω), ⟪gd Ω (Ek k), gd Ω W⟫ = l k * ⟪e k, io Ω W⟫
  /-- the resolvent into continuous functions -/
  Rh : HO Ω →L[ℝ] C(closure Ω, ℝ)
  /-- constant -/
  C : ℝ
  C0 : 0 ≤ C
  jRh : ∀ f, jc Ω (Rh f) = Rn Ω f
  bRh : ∀ f ρ, 0 < ρ → ρ ≤ 1 → ‖Rh f‖ ≤ C * ρ ^ (3 / 14 : ℝ) * (‖f‖ + ρ⁻¹ ^ 2 * ‖Rn Ω f‖)
  Re : ∀ k, Rn Ω (e k) = (1 + l k)⁻¹ • e k

variable {Ω : Set (E 3)}

private theorem inner_Rn (f g : HO Ω) : ⟪Rn Ω f, g⟫ = ⟪f, Rn Ω g⟫ :=
  (real_inner_comm g (Rn Ω f)).trans ((inner_adj g ((io Ω).adjoint f)).symm.trans
    ((real_inner_comm ((io Ω).adjoint f) ((io Ω).adjoint g)).trans
      (inner_adj f ((io Ω).adjoint g))))

private theorem inner_Rn_self (f : HO Ω) : ⟪f, Rn Ω f⟫ = ‖(io Ω).adjoint f‖ ^ 2 :=
  (inner_adj f ((io Ω).adjoint f)).symm.trans (real_inner_self_eq_norm_sq _)

private theorem weak_adj (f : HO Ω) (W : VV Ω) :
    ⟪gd Ω ((io Ω).adjoint f), gd Ω W⟫ = ⟪f, io Ω W⟫ - ⟪Rn Ω f, io Ω W⟫ :=
  eq_sub_of_add_eq' ((inner_VV ((io Ω).adjoint f) W).symm.trans (inner_adj f W))

private theorem inner_gd_smul (r : ℝ) (U W : VV Ω) :
    ⟪gd Ω (r • U), gd Ω W⟫ = r * ⟪gd Ω U, gd Ω W⟫ :=
  (congrArg (fun z => ⟪z, gd Ω W⟫) (map_smul (gd Ω) r U)).trans (real_inner_smul_left _ _ _)

private theorem adj_injective (hΩ : IsOpen Ω) {f : HO Ω} (h : (io Ω).adjoint f = 0) : f = 0 := by
  have h1 : ∀ v (hv : IsTest v), ∫ y in Ω, f y * v y = 0 := fun v hv => by
    have h2 := inner_adj f (tV v hv)
    rw [h, inner_zero_left, io_tV, L2.inner_def] at h2
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [(hv.memLp 2 (volume.restrict Ω)).coeFn_toLp] with y hy
    rw [hy]; simp [mul_comm]
  have hloc : LocallyIntegrableOn f Ω := locInt (Lp.memLp f)
  have h3 : ∀ᵐ x ∂volume, x ∈ Ω → f x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs => ?_
    rw [← h1 g ⟨hg, hgc⟩, setIntegral_eq_of_TG hgs]
    simp [mul_comm]
  apply Lp.ext
  filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 h3, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)]
    with x h4 h5
  rw [h4, h5]; rfl

/-- **Spectral theorem for the Neumann Laplacian** on a smooth bounded domain. -/
private theorem exists_NS [CompactSpace (closure Ω)] (hΩ : IsSmoothBoundedDomain Ω) :
    Nonempty (NS Ω) := by
  have hopen := isOpen_smoothDomain hΩ
  obtain ⟨Rh, C, hC, hj, hb⟩ := exists_Rh hΩ
  -- square summability of the resolvent on orthonormal families
  have hsq : ∀ {ι : Type} (b : ι → HO Ω), Orthonormal ℝ b →
      Summable fun i => ‖Rn Ω (b i)‖ ^ 2 := by
    intro ι b hb
    refine summable_of_sum_le (c := ∫ _x in Ω, ‖Rh‖ ^ 2) (fun _ => sq_nonneg _) fun s => ?_
    have h1 : ∀ i, ‖Rn Ω (b i)‖ ^ 2 = ∫ x in Ω, ex (Rh (b i)) x ^ 2 := fun i => by
      rw [← hj, ← nr_coe, nr_sq]
      refine integral_congr_ae ?_
      filter_upwards [jc_coe (Rh (b i))] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    simp_rw [h1]
    rw [← integral_finsetSum _ fun i _ => ((ex_memLp (Rh (b i)) 2).integrable_sq)]
    refine integral_mono_ae
      (integrable_finsetSum _ fun i _ => (ex_memLp (Rh (b i)) 2).integrable_sq)
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
    have hx' := subset_closure hx
    simp_rw [ex_apply _ hx']
    set φ : HO Ω →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (⟨x, hx'⟩ : closure Ω)).comp Rh with hφ
    have h2 := sum_sq_le_of_orthonormal hb φ s
    refine h2.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Rh) fun f => ?_
    exact ((Rh f).norm_coe_le_norm _).trans (Rh.le_opNorm f)
  obtain ⟨w, b₀, -⟩ := exists_hilbertBasis ℝ (HO Ω)
  have hcomp : IsCompactOperator (Rn Ω) := isCompact_of_summable_sq b₀ _ (hsq b₀ b₀.orthonormal)
  obtain ⟨κ, e, r, hr⟩ := exists_eigenbasis (Rn Ω) hcomp (fun f g => inner_Rn f g)
  have hen : ∀ k, ‖e k‖ = 1 := fun k => e.orthonormal.1 k
  have hrsq : ∀ k, r k = ‖(io Ω).adjoint (e k)‖ ^ 2 := fun k => by
    refine Eq.trans ?_ (inner_Rn_self (e k))
    rw [hr k, inner_smul_right (e k) (e k) (r k), real_inner_self_eq_norm_sq (e k), hen k]; ring
  have hrpos : ∀ k, 0 < r k := fun k => by
    rw [hrsq]
    refine pow_pos (norm_pos_iff.2 fun h => ?_) 2
    have := adj_injective hopen h
    have h2 := hen k
    rw [this, norm_zero] at h2; exact zero_ne_one h2
  have hr1 : ∀ k, r k ≤ 1 := fun k => by
    rw [hrsq]
    exact pow_le_one₀ (norm_nonneg _) ((norm_adj_le _).trans (hen k).le)
  have hcount : Countable κ := by
    have h1 := (hsq e e.orthonormal).countable_support
    have h2 : Function.support (fun k => ‖Rn Ω (e k)‖ ^ 2) = univ := by
      refine eq_univ_of_forall fun k => ?_
      rw [Function.mem_support, hr, norm_smul, hen, mul_one, Real.norm_eq_abs]
      exact pow_ne_zero 2 (abs_pos.2 (hrpos k).ne').ne'
    rw [h2] at h1
    exact countable_univ_iff.1 h1
  refine ⟨⟨κ, hcount, e, fun k => (r k)⁻¹ - 1, fun k => ?_, fun k => (r k)⁻¹ • (io Ω).adjoint (e k),
    fun k => ?_, fun k W => ?_, Rh, C, hC, hj, hb, fun k => ?_⟩⟩
  · exact sub_nonneg.2 ((one_le_inv₀ (hrpos k)).2 (hr1 k))
  · refine (map_smul (io Ω) (r k)⁻¹ ((io Ω).adjoint (e k))).trans ?_
    change (r k)⁻¹ • Rn Ω (e k) = e k
    rw [hr k, smul_smul, inv_mul_cancel₀ (hrpos k).ne', one_smul]
  · refine (inner_gd_smul (r k)⁻¹ ((io Ω).adjoint (e k)) W).trans ?_
    rw [weak_adj (e k) W, hr k, real_inner_smul_left (e k) (io Ω W) (r k)]
    have h2 := (hrpos k).ne'
    field_simp
  · rw [hr k]; congr 1; rw [add_sub_cancel, inv_inv]

end

/-! ### The heat semigroup and its positivity -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

section smoothabs
variable {n : ℕ}

/-- Smooth approximation of the absolute value. -/
private noncomputable def sa (δ a : ℝ) : ℝ := √(a ^ 2 + δ ^ 2) - δ

private theorem sa_nonneg (δ a : ℝ) : 0 ≤ sa δ a := by
  rw [sa, sub_nonneg]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])

private theorem sa_le {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : sa δ a ≤ |a| := by
  rw [sa, sub_le_iff_le_add]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg a, sq_abs a]

private theorem abs_sub_le_sa (δ a : ℝ) : |a| - δ ≤ sa δ a := by
  rw [sa, sub_le_sub_iff_right]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg δ])

private theorem sa_test {δ : ℝ} (hδ : 0 < δ) {v : E n → ℝ} (hv : IsTest v) :
    IsTest (fun y => sa δ (v y)) := by
  refine ⟨?_, hv.2.comp_left (g := sa δ) ?_⟩
  · refine ContDiff.sub (ContDiff.sqrt ((hv.1.pow 2).add contDiff_const) fun y => ?_) contDiff_const
    positivity
  · rw [sa, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le, sub_self]

private theorem norm_grad_sa_le {δ : ℝ} (hδ : 0 < δ) {v : E n → ℝ} (hv : IsTest v) (y : E n) :
    ‖∇ (fun y => sa δ (v y)) y‖ ≤ ‖∇ v y‖ := by
  rw [norm_grad, norm_grad]
  have hp : 0 < v y ^ 2 + δ ^ 2 := by positivity
  have h1 : HasDerivAt (sa δ) (v y / √(v y ^ 2 + δ ^ 2)) (v y) := by
    have h2 : HasDerivAt (fun a : ℝ => a ^ 2 + δ ^ 2) (2 * v y) (v y) := by
      simpa using ((hasDerivAt_id (v y)).pow 2).add_const (δ ^ 2)
    have h3 := (h2.sqrt hp.ne').sub_const δ
    refine h3.congr_deriv ?_
    have := Real.sqrt_ne_zero'.2 hp
    field_simp
  have h4 := h1.comp_hasFDerivAt y ((hv.1.differentiable (by simp)).differentiableAt
    (x := y)).hasFDerivAt
  change ‖fderiv ℝ (sa δ ∘ v) y‖ ≤ _
  rw [h4.fderiv, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg δ])

end smoothabs

variable {Ω : Set (E 3)} [CompactSpace (closure Ω)]

section abstract_energy
variable {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [NormedAddCommGroup B]
  [InnerProductSpace ℝ B]

private theorem energy_id {ε : ℝ} {a₀ : A} {b₀ f : B}
    (h : ε * ⟪a₀, a₀⟫ + ⟪b₀, b₀⟫ = ⟪f, b₀⟫) : ε * ‖a₀‖ ^ 2 + ‖b₀‖ ^ 2 = ⟪f, b₀⟫ := by
  rw [← h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem energy_le {ε : ℝ} (hε : 0 < ε) {a a₀ : A} {b b₀ f : B}
    (h1 : ε * ⟪a₀, a⟫ + ⟪b₀, b⟫ = ⟪f, b⟫) (h2 : ε * ⟪a₀, a₀⟫ + ⟪b₀, b₀⟫ = ⟪f, b₀⟫) :
    ‖b - b₀‖ ^ 2 ≤ ε * ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ⟪f, b⟫ + ⟪f, b₀⟫ := by
  have h3 := energy_id h2
  have h4 : 0 ≤ ε * ‖a - a₀‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_comm a₀ a] at h4
  rw [norm_sub_sq_real, real_inner_comm b₀ b]
  linarith

private theorem inner_comb {ε : ℝ} {f h r : B} (hf : ε • h + (1 - ε) • r = f) (w : B) :
    ⟪f, w⟫ = ε * ⟪h, w⟫ + (1 - ε) * ⟪r, w⟫ := by
  rw [← hf, inner_add_left, real_inner_smul_left, real_inner_smul_left]

end abstract_energy

/-- Solutions of `u - ε Δ u = f` with `f ≥ 0` are nonnegative. -/
private theorem nonneg_of_weak {ε : ℝ} (hε : 0 < ε) {f : HO Ω} (hf : 0 ≤ f) (U : VV Ω)
    (hU : ∀ W : VV Ω, ε * ⟪gd Ω U, gd Ω W⟫ + ⟪io Ω U, io Ω W⟫ = ⟪f, io Ω W⟫) : 0 ≤ io Ω U := by
  obtain ⟨v, hv, hl⟩ := VV_seq U
  set δ : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => inv_pos.2 (by positivity)
  have hδl : Tendsto δ atTop (𝓝 0) := by
    simpa [hδ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set W : ℕ → VV Ω := fun k => tV _ (sa_test (hδ0 k) (hv k)) with hW
  have hio : Tendsto (fun k => io Ω (tV (v k) (hv k))) atTop (𝓝 (io Ω U)) :=
    ((io Ω).continuous.tendsto U).comp hl
  have hgd : Tendsto (fun k => gd Ω (tV (v k) (hv k))) atTop (𝓝 (gd Ω U)) :=
    ((gd Ω).continuous.tendsto U).comp hl
  -- the smoothed absolute values converge to the absolute value
  have hWabs : Tendsto (fun k => io Ω (W k)) atTop (𝓝 |io Ω U|) := by
    have h1 : Tendsto (fun k => |io Ω (tV (v k) (hv k))|) atTop (𝓝 |io Ω U|) :=
      ((continuous_id.sup continuous_neg).tendsto (io Ω U)).comp hio
    have h2 : Tendsto (fun k => io Ω (W k) - |io Ω (tV (v k) (hv k))|) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h3 : Tendsto (fun k => δ k * nr (volume.restrict Ω) (fun _ : E 3 => (1 : ℝ))) atTop
          (𝓝 0) := by simpa using hδl.mul_const _
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h3
      rw [← nr_coe]
      refine nr_mono (memLp_const _) (hδ0 k).le ?_
      filter_upwards [Lp.coeFn_sub (io Ω (W k)) |io Ω (tV (v k) (hv k))|,
        Lp.coeFn_abs (io Ω (tV (v k) (hv k))), ((hv k).memLp 2 (volume.restrict Ω)).coeFn_toLp,
        ((sa_test (hδ0 k) (hv k)).memLp 2 (volume.restrict Ω)).coeFn_toLp] with y a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2]
      change ‖((sa_test (hδ0 k) (hv k)).memLp 2 (volume.restrict Ω)).toLp _ y -
        |((hv k).memLp 2 (volume.restrict Ω)).toLp _ y|‖ ≤ _
      rw [a3, a4, norm_one, mul_one, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [abs_sub_le_sa (δ k) (v k y)]
      · linarith [sa_le (hδ0 k) (v k y), (hδ0 k)]
    simpa using h2.add h1
  have hn1 : ∀ k, ‖io Ω (W k)‖ ≤ ‖io Ω (tV (v k) (hv k))‖ := fun k => by
    rw [hW, io_tV, io_tV, nr_toLp, nr_toLp]
    have := nr_mono (f := fun y => sa (δ k) (v k y)) ((hv k).memLp 2 (volume.restrict Ω))
      zero_le_one (ae_of_all _ fun y => by
        rw [one_mul, Real.norm_of_nonneg (sa_nonneg (δ k) _)]; exact sa_le (hδ0 k) _)
    rwa [one_mul] at this
  have hn2 : ∀ k, ‖gd Ω (W k)‖ ≤ ‖gd Ω (tV (v k) (hv k))‖ := fun k => by
    rw [hW, gd_tV, gd_tV, nr_toLp, nr_toLp]
    have := nr_mono (f := ∇ fun y => sa (δ k) (v k y)) ((hv k).grad_memLp 2 (volume.restrict Ω))
      zero_le_one (ae_of_all _ fun y => by rw [one_mul]; exact norm_grad_sa_le (hδ0 k) (hv k) y)
    rwa [one_mul] at this
  -- energy comparison
  have hid : ∀ X : VV Ω, ‖io Ω X - io Ω U‖ ^ 2 ≤
      ε * ‖gd Ω X‖ ^ 2 + ‖io Ω X‖ ^ 2 - 2 * ⟪f, io Ω X⟫ + ⟪f, io Ω U⟫ := by
    exact fun X => energy_le hε (hU X) (hU U)
  have hbound : ∀ k, ‖io Ω (W k) - io Ω U‖ ^ 2 ≤ ε * ‖gd Ω (tV (v k) (hv k))‖ ^ 2 +
      ‖io Ω (tV (v k) (hv k))‖ ^ 2 - 2 * ⟪f, io Ω (W k)⟫ + ⟪f, io Ω U⟫ := fun k => by
    refine (hid (W k)).trans ?_
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (hn1 k) 2
    have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn2 k) 2) hε.le
    linarith
  have hlim : Tendsto (fun k => ε * ‖gd Ω (tV (v k) (hv k))‖ ^ 2 + ‖io Ω (tV (v k) (hv k))‖ ^ 2 -
      2 * ⟪f, io Ω (W k)⟫ + ⟪f, io Ω U⟫) atTop (𝓝 (ε * ‖gd Ω U‖ ^ 2 + ‖io Ω U‖ ^ 2 -
        2 * ⟪f, |io Ω U|⟫ + ⟪f, io Ω U⟫)) :=
    ((((hgd.norm.pow 2).const_mul ε).add (hio.norm.pow 2)).sub
      ((tendsto_const_nhds.inner hWabs).const_mul 2)).add_const _
  have hle : ⟪f, io Ω U⟫ ≤ ⟪f, |io Ω U|⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [Lp.coeFn_abs (io Ω U), (Lp.coeFn_nonneg f).2 hf] with y a1 a2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [a1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) a2
  have hneg : ε * ‖gd Ω U‖ ^ 2 + ‖io Ω U‖ ^ 2 - 2 * ⟪f, |io Ω U|⟫ + ⟪f, io Ω U⟫ ≤ 0 := by
    have h4 := energy_id (hU U)
    linarith
  have hzero : Tendsto (fun k => ‖io Ω (W k) - io Ω U‖ ^ 2) atTop (𝓝 (‖|io Ω U| - io Ω U‖ ^ 2)) :=
    ((hWabs.sub_const _).norm).pow 2
  have hfin := (le_of_tendsto_of_tendsto' hzero hlim hbound).trans hneg
  have h5 : ‖|io Ω U| - io Ω U‖ = 0 := by
    have := le_antisymm hfin (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  rw [← sub_eq_zero.1 (norm_eq_zero.1 h5)]
  exact abs_nonneg _

namespace NS
variable (S : NS Ω)

/-- The heat semigroup. -/
private noncomputable def T (t : ℝ) : HO Ω →L[ℝ] HO Ω := Dg S.e fun k => Real.exp (-(S.l k * t))

private theorem abs_exp_le {t : ℝ} (ht : 0 ≤ t) (k : S.κ) : |Real.exp (-(S.l k * t))| ≤ 1 := by
  rw [Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (S.l0 k) ht))

private theorem inner_eRn (f : HO Ω) (k : S.κ) : ⟪S.e k, Rn Ω f⟫ = (1 + S.l k)⁻¹ * ⟪S.e k, f⟫ :=
  (inner_Rn (S.e k) f).symm.trans ((congrArg (fun z => ⟪z, f⟫) (S.Re k)).trans
    (real_inner_smul_left _ _ _))

/-- The resolvents preserve nonnegativity. -/
private theorem res_nonneg {ε : ℝ} (hε : 0 < ε) {f : HO Ω} (hf : 0 ≤ f) :
    0 ≤ Dg S.e (fun k => (1 + ε * S.l k)⁻¹) f := by
  set m : S.κ → ℝ := fun k => (1 + S.l k) * (1 + ε * S.l k)⁻¹ with hm
  have hp : ∀ k, 0 < 1 + ε * S.l k := fun k => by have := mul_nonneg hε.le (S.l0 k); linarith
  have hmb : ∀ k, |m k| ≤ 1 + ε⁻¹ := fun k => by
    have h1 := S.l0 k
    rw [hm, abs_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.2 (hp k).le)), ← div_eq_mul_inv,
      div_le_iff₀ (hp k)]
    have h2 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
    have h3 : 0 < ε⁻¹ := inv_pos.2 hε
    have h4 := mul_nonneg hε.le h1
    calc 1 + S.l k = 1 + ε⁻¹ * ε * S.l k := by rw [h2, one_mul]
      _ ≤ (1 + ε⁻¹) * (1 + ε * S.l k) := by nlinarith
  have hib : ∀ k, |(1 + ε * S.l k)⁻¹| ≤ 1 := fun k => by
    rw [abs_of_pos (inv_pos.2 (hp k))]
    exact inv_le_one_of_one_le₀ (by linarith [mul_nonneg hε.le (S.l0 k)])
  set h := Dg S.e m f with hh
  have e1 : io Ω ((io Ω).adjoint h) = Dg S.e (fun k => (1 + ε * S.l k)⁻¹) f := by
    refine basis_ext (b := S.e) fun k => ?_
    refine (S.inner_eRn h k).trans ?_
    rw [hh, inner_Dg hmb, inner_Dg hib, hm]
    have := S.l0 k
    have h2 : (1 + S.l k) ≠ 0 := by positivity
    field_simp
  have e2 : ε • h + (1 - ε) • Rn Ω h = f := by
    refine basis_ext (b := S.e) fun k => ?_
    refine (real_inner_comm _ _).trans ((inner_comb rfl (S.e k)).trans ?_)
    rw [real_inner_comm (S.e k) h, real_inner_comm (S.e k) (Rn Ω h), S.inner_eRn, hh,
      inner_Dg hmb, hm]
    have h1 := S.l0 k
    have h2 : (1 + S.l k) ≠ 0 := by positivity
    have h3 := (hp k).ne'
    field_simp; ring
  rw [← e1]
  refine nonneg_of_weak hε hf _ fun W => ?_
  rw [weak_adj h W]
  refine Eq.trans ?_ (inner_comb e2 (io Ω W)).symm
  change ε * (⟪h, io Ω W⟫ - ⟪Rn Ω h, io Ω W⟫) + ⟪Rn Ω h, io Ω W⟫ = _
  ring

/-- **Positivity of the heat semigroup.** -/
private theorem T_nonneg {t : ℝ} (ht : 0 ≤ t) {f : HO Ω} (hf : 0 ≤ f) : 0 ≤ S.T t f := by
  rcases ht.eq_or_lt with rfl | ht
  · have : S.T 0 f = f := basis_ext (b := S.e) fun k => by
      rw [T, inner_Dg (S.abs_exp_le le_rfl)]; simp
    rw [this]; exact hf
  have hp : ∀ (n : ℕ) k, 0 < 1 + t / (n + 1) * S.l k := fun n k => by
    have := S.l0 k; positivity
  have hib : ∀ (n : ℕ) k, |(1 + t / (n + 1) * S.l k)⁻¹| ≤ 1 := fun n k => by
    rw [abs_of_pos (inv_pos.2 (hp n k))]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by have := S.l0 k; positivity))
  have hpow : ∀ (n m : ℕ), 0 ≤ Dg S.e (fun k => ((1 + t / (n + 1) * S.l k)⁻¹) ^ m) f := by
    intro n m
    induction m with
    | zero =>
      have : Dg S.e (fun k => ((1 + t / (n + 1) * S.l k)⁻¹) ^ 0) f = f :=
        basis_ext (b := S.e) fun k => by rw [inner_Dg (C := 1) (fun _ => by simp)]; simp
      rw [this]; exact hf
    | succ m ih =>
      have := S.res_nonneg (ε := t / (n + 1)) (by positivity) ih
      convert this using 1
      refine basis_ext (b := S.e) fun k => ?_
      have hb : ∀ (j : ℕ) k, |((1 + t / (n + 1) * S.l k)⁻¹) ^ j| ≤ 1 := fun j k => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hib n k)
      rw [inner_Dg (hb _), inner_Dg (hib n), inner_Dg (hb _)]; ring
  have hlim : Tendsto (fun n : ℕ => Dg S.e (fun k => ((1 + t / (n + 1) * S.l k)⁻¹) ^ (n + 1)) f)
      atTop (𝓝 (S.T t f)) := by
    refine Dg_tendsto (C := 1) (fun n k => ?_) (fun k => ?_) f
    · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hib n k)
    · have h1 := (Real.tendsto_one_add_div_pow_exp (S.l k * t)).comp (tendsto_add_atTop_nat 1)
      have h2 := h1.inv₀ (Real.exp_pos _).ne'
      rw [← Real.exp_neg] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, inv_pow]
      congr 3; ring
  exact ge_of_tendsto' hlim fun n => hpow n (n + 1)

end NS

end

/-! ### Scalar weak differential equations in time -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- Smooth compactly supported functions of time. -/
private def TT (T : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Iio T

/-- **Weak derivative in time.** A function with weak derivative `q` and initial value `a` is the
corresponding primitive. -/
private theorem ac_of_weak {T a : ℝ} (hT : 0 < T) {p q : ℝ → ℝ}
    (hp : Integrable p (volume.restrict (Ioo 0 T))) (hq : Integrable q (volume.restrict (Ioo 0 T)))
    (h : ∀ η, TT T η → (∫ t in Ioo 0 T, p t * deriv η t) + ∫ t in Ioo 0 T, q t * η t = -(a * η 0)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), p t = a + ∫ s in (0 : ℝ)..t, q s := by
  have hqi : IntervalIntegrable q volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]; exact hq
  have hQc : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, q s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' hqi (left_mem_uIcc)
    rwa [uIcc_of_le hT.le] at this
  have hQi : Integrable (fun t => ∫ s in (0 : ℝ)..t, q s) (volume.restrict (Ioo 0 T)) :=
    (hQc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hri : Integrable (fun t => p t - (a + ∫ s in (0 : ℝ)..t, q s)) (volume.restrict (Ioo 0 T)) :=
    hp.sub ((integrable_const a).add hQi)
  have key : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → p t - (a + ∫ s in (0 : ℝ)..t, q s) = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict hri.locallyIntegrable) ?_
    intro φ hφ hφc hφs
    -- the primitive of `φ` vanishing near `T`
    set P : ℝ → ℝ := fun t => ∫ s in T..t, φ s with hP
    have hPd : ∀ t, HasDerivAt P (φ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable _ _)
        (hφ.continuous.stronglyMeasurableAtFilter _ _) hφ.continuous.continuousAt
    have hPs : ContDiff ℝ ∞ P := by
      rw [contDiff_infty_iff_deriv]
      refine ⟨fun t => (hPd t).differentiableAt, ?_⟩
      rwa [show deriv P = φ from funext fun t => (hPd t).deriv]
    let b : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by linarith, by linarith⟩
    have hb1 : ∀ t ∈ Ioo (-(T + 1)) (T + 1), b t = 1 := fun t ht =>
      b.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]; exact ⟨ht.1.le, ht.2.le⟩)
    set η : ℝ → ℝ := fun t => b t * P t with hη
    have hφ0 : ∀ t, t ∉ Ioo 0 T → φ t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h' => ht (hφs h')
    -- support near `T`
    obtain ⟨m, hmT, hm⟩ : ∃ m < T, ∀ t, m < t → φ t = 0 := by
      by_cases hne : (tsupport φ).Nonempty
      · obtain ⟨m, hm, hmax⟩ := hφc.isCompact.exists_isMaxOn hne continuousOn_id
        exact ⟨m, (hφs hm).2, fun t ht => image_eq_zero_of_notMem_tsupport fun h' =>
          absurd (hmax h') (not_le.2 ht)⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨T - 1, by linarith, fun t _ => image_eq_zero_of_notMem_tsupport (by rw [hne]; simp)⟩
    have hP0 : ∀ t, m < t → P t = 0 := fun t ht => by
      rw [hP]
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s hs => hm s ?_)
      exact (lt_min hmT ht).trans hs.1
    have hηT : TT T η := by
      refine ⟨b.contDiff.mul hPs, b.hasCompactSupport.mul_right, ?_⟩
      have : tsupport η ⊆ Iic m := closure_minimal (fun t ht => by
        by_contra hlt
        exact ht (by simp only [hη, hP0 t (not_le.1 hlt), mul_zero])) isClosed_Iic
      exact this.trans fun t ht => lt_of_le_of_lt ht hmT
    have hηd : ∀ t ∈ Ioo 0 T, deriv η t = φ t := fun t ht => by
      have : η =ᶠ[𝓝 t] P := by
        filter_upwards [Ioo_mem_nhds (show -(T + 1) < t by linarith [ht.1])
          (show t < T + 1 by linarith [ht.2])] with s hs
        simp only [hη, hb1 s hs, one_mul]
      rw [this.deriv_eq, (hPd t).deriv]
    have hηv : ∀ t ∈ Ico 0 T, η t = P t := fun t ht => by
      simp only [hη, hb1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩, one_mul]
    have h1 := h η hηT
    have e1 : ∫ t in Ioo 0 T, p t * deriv η t = ∫ t in Ioo 0 T, p t * φ t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp only [hηd t ht]
    have e2 : ∫ t in Ioo 0 T, q t * η t = ∫ t in Ioo 0 T, q t * P t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht => by
        simp only [hηv t (Ioo_subset_Ico_self ht)]
    have hφi : Integrable φ (volume.restrict (Ioo 0 T)) :=
      (hφ.continuous.integrable_of_hasCompactSupport hφc).restrict
    have e3 : P 0 = -∫ t in Ioo 0 T, φ t := by
      rw [hP]; simp only
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
    -- Fubini on the triangle
    have e4 : ∫ t in Ioo 0 T, q t * P t = -∫ s in Ioo 0 T, (∫ t in (0 : ℝ)..s, q t) * φ s := by
      have i1 : Integrable (fun z : ℝ × ℝ => q z.1 * φ z.2)
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := hq.mul_prod hφi
      have i2 : Integrable (fun z : ℝ × ℝ => {z : ℝ × ℝ | z.1 < z.2}.indicator
          (fun z => q z.1 * φ z.2) z)
          ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) :=
        i1.indicator (measurableSet_lt measurable_fst measurable_snd)
      have sw := integral_integral_swap (f := fun t s => {z : ℝ × ℝ | z.1 < z.2}.indicator
        (fun z => q z.1 * φ z.2) (t, s)) i2
      have l1 : ∀ t ∈ Ioo 0 T, ∫ s in Ioo 0 T, {z : ℝ × ℝ | z.1 < z.2}.indicator
          (fun z => q z.1 * φ z.2) (t, s) = -(q t * P t) := by
        intro t ht
        have : ∀ s, {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => q z.1 * φ z.2) (t, s) =
            (Ioi t).indicator (fun s => q t * φ s) s := fun s => by
          simp only [indicator, mem_ofPred_eq, mem_Ioi]
        simp_rw [this]
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          show Ioi t ∩ Ioo 0 T = Ioo t T by
            ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
            constructor
            · rintro ⟨a, b, c⟩; exact ⟨a, c⟩
            · rintro ⟨a, b⟩; exact ⟨a, ht.1.trans a, b⟩,
          integral_const_mul, hP]
        simp only
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.2.le,
          integral_Ioc_eq_integral_Ioo]; ring
      have l2 : ∀ s ∈ Ioo 0 T, ∫ t in Ioo 0 T, {z : ℝ × ℝ | z.1 < z.2}.indicator
          (fun z => q z.1 * φ z.2) (t, s) = (∫ t in (0 : ℝ)..s, q t) * φ s := by
        intro s hs
        have : ∀ t, {z : ℝ × ℝ | z.1 < z.2}.indicator (fun z => q z.1 * φ z.2) (t, s) =
            (Iio s).indicator (fun t => q t * φ s) t := fun t => by
          simp only [indicator, mem_ofPred_eq, mem_Iio]
        simp_rw [this]
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio s ∩ Ioo 0 T = Ioo 0 s by
            ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
            constructor
            · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
            · rintro ⟨a, b⟩; exact ⟨b, a, b.trans hs.2⟩,
          integral_mul_const, intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
      rw [setIntegral_congr_fun measurableSet_Ioo l1, setIntegral_congr_fun measurableSet_Ioo l2,
        integral_neg] at sw
      linarith
    rw [e1, e2, hηv 0 ⟨le_rfl, hT⟩, e3, e4] at h1
    have hφb : ∃ C, ∀ x, ‖φ x‖ ≤ C := hφ.continuous.bounded_above_of_compact_support hφc
    obtain ⟨C, hC⟩ := hφb
    have j1 : Integrable (fun t => p t * φ t) (volume.restrict (Ioo 0 T)) :=
      hp.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have j2 : Integrable (fun t => (∫ s in (0 : ℝ)..t, q s) * φ t) (volume.restrict (Ioo 0 T)) :=
      hQi.mul_bdd hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have e5 : ∫ t, φ t • (p t - (a + ∫ s in (0 : ℝ)..t, q s)) =
        ∫ t in Ioo 0 T, φ t • (p t - (a + ∫ s in (0 : ℝ)..t, q s)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [hφ0 t ht, zero_smul]).symm
    rw [e5]
    have e6 : ∫ t in Ioo 0 T, φ t • (p t - (a + ∫ s in (0 : ℝ)..t, q s)) =
        (∫ t in Ioo 0 T, p t * φ t) - a * (∫ t in Ioo 0 T, φ t) -
          ∫ t in Ioo 0 T, (∫ s in (0 : ℝ)..t, q s) * φ t := by
      have j3 : Integrable (fun t => p t * φ t - a * φ t) (volume.restrict (Ioo 0 T)) :=
        j1.sub (hφi.const_mul a)
      rw [← integral_const_mul, ← integral_sub j1 (hφi.const_mul a), ← integral_sub j3 j2]
      congr 1 with t; simp only [smul_eq_mul]; ring
    rw [e6]; linarith
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 key] with t ht
  linarith

/-- **Variation of constants for a weak linear equation.** -/
private theorem voc_of_weak {T a m : ℝ} (hT : 0 < T) {p q : ℝ → ℝ}
    (hp : Integrable p (volume.restrict (Ioo 0 T))) (hq : Integrable q (volume.restrict (Ioo 0 T)))
    (h : ∀ η, TT T η → (∫ t in Ioo 0 T, p t * deriv η t) +
      ∫ t in Ioo 0 T, (q t - m * p t) * η t = -(a * η 0)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), p t = Real.exp (-(m * t)) * a +
      ∫ s in (0 : ℝ)..t, Real.exp (-(m * (t - s))) * q s := by
  have hec : Continuous fun t : ℝ => Real.exp (m * t) := by fun_prop
  have hbd : ∃ C, ∀ t ∈ Ioo 0 T, ‖Real.exp (m * t)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hec.continuousOn
    exact ⟨C, fun t ht => hC t (Ioo_subset_Icc_self ht)⟩
  obtain ⟨C, hC⟩ := hbd
  have hC' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖Real.exp (m * t)‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t ht
  have ip : Integrable (fun t => p t * Real.exp (m * t)) (volume.restrict (Ioo 0 T)) :=
    hp.mul_bdd hec.aestronglyMeasurable hC'
  have iq : Integrable (fun t => q t * Real.exp (m * t)) (volume.restrict (Ioo 0 T)) :=
    hq.mul_bdd hec.aestronglyMeasurable hC'
  have h1 := ac_of_weak (a := a) hT ip iq (fun η hη => by
    have hη' : TT T (fun t => Real.exp (m * t) * η t) := by
      refine ⟨(by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (m * t)).mul hη.1,
        hη.2.1.mul_left, ?_⟩
      exact (tsupport_mul_subset_right (f := fun t => Real.exp (m * t)) (g := η)).trans hη.2.2
    have h2 := h _ hη'
    have hd : ∀ t, deriv (fun t => Real.exp (m * t) * η t) t =
        Real.exp (m * t) * deriv η t + m * Real.exp (m * t) * η t := fun t => by
      have e1 : HasDerivAt (fun t : ℝ => Real.exp (m * t)) (Real.exp (m * t) * m) t := by
        simpa using ((hasDerivAt_id t).const_mul m).exp
      have e2 := ((hη.1.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
      have e3 : HasDerivAt (fun t => Real.exp (m * t) * η t)
          (Real.exp (m * t) * m * η t + Real.exp (m * t) * deriv η t) t := e1.mul e2
      rw [e3.deriv]; ring
    simp_rw [hd] at h2
    simp only [mul_zero, Real.exp_zero, one_mul] at h2
    rw [← h2]
    obtain ⟨C₁, hC₁⟩ := hη.1.continuous.bounded_above_of_compact_support hη.2.1
    obtain ⟨C₂, hC₂⟩ := (hη.1.continuous_deriv (by simp)).bounded_above_of_compact_support
      hη.2.1.deriv
    have j1 : Integrable (fun t => p t * Real.exp (m * t) * deriv η t)
        (volume.restrict (Ioo 0 T)) :=
      ip.mul_bdd (hη.1.continuous_deriv (by simp)).aestronglyMeasurable (ae_of_all _ hC₂)
    have j2 : Integrable (fun t => q t * Real.exp (m * t) * η t) (volume.restrict (Ioo 0 T)) :=
      iq.mul_bdd hη.1.continuous.aestronglyMeasurable (ae_of_all _ hC₁)
    have j3 : Integrable (fun t => p t * Real.exp (m * t) * η t) (volume.restrict (Ioo 0 T)) :=
      ip.mul_bdd hη.1.continuous.aestronglyMeasurable (ae_of_all _ hC₁)
    have k1 : ∫ t in Ioo 0 T, p t * (Real.exp (m * t) * deriv η t + m * Real.exp (m * t) * η t) =
        (∫ t in Ioo 0 T, p t * Real.exp (m * t) * deriv η t) +
          m * ∫ t in Ioo 0 T, p t * Real.exp (m * t) * η t := by
      rw [← integral_const_mul, ← integral_add j1 (j3.const_mul m)]
      congr 1 with t; ring
    have k2 : ∫ t in Ioo 0 T, (q t - m * p t) * (Real.exp (m * t) * η t) =
        (∫ t in Ioo 0 T, q t * Real.exp (m * t) * η t) -
          m * ∫ t in Ioo 0 T, p t * Real.exp (m * t) * η t := by
      rw [← integral_const_mul, ← integral_sub j2 (j3.const_mul m)]
      congr 1 with t; ring
    rw [k1, k2]; ring)
  filter_upwards [h1] with t ht
  have e1 : Real.exp (-(m * t)) * Real.exp (m * t) = 1 := by rw [← Real.exp_add]; simp
  calc p t = Real.exp (-(m * t)) * (p t * Real.exp (m * t)) := by
        rw [mul_comm (p t), ← mul_assoc, e1, one_mul]
    _ = Real.exp (-(m * t)) * a + Real.exp (-(m * t)) *
        ∫ s in (0 : ℝ)..t, q s * Real.exp (m * s) := by
        rw [ht]; ring
    _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [show -(m * (t - s)) = -(m * t) + m * s by ring, Real.exp_add]; ring

end

/-! ### Time slices of functions on the cylinder -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

/-- The measure of the cylinder as a product. -/
private theorem muQ (Ω : Set (E 3)) (T : ℝ) : (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)) =
    (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) := by
  rw [Measure.prod_restrict]; rfl

/-- The time slice of a function on the cylinder, as an element of `L²(Ω)`. -/
private noncomputable def sl (Ω : Set (E 3)) (F : E 3 × ℝ → ℝ) (t : ℝ) : HO Ω :=
  open scoped Classical in
  if h : MemLp (fun x => F (x, t)) 2 (volume.restrict Ω) then h.toLp _ else 0

private theorem sl_coe {F : E 3 × ℝ → ℝ} {t : ℝ}
    (h : MemLp (fun x => F (x, t)) 2 (volume.restrict Ω)) :
    sl Ω F t =ᵐ[volume.restrict Ω] fun x => F (x, t) := by
  rw [sl, dite_eq_left h]; exact h.coeFn_toLp

private theorem slice_memLp {G : Type*} [NormedAddCommGroup G] {F : E 3 × ℝ → G}
    (hF : MemLp F 2 (volume.restrict (cylinder Ω T))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), MemLp (fun x => F (x, t)) 2 (volume.restrict Ω) := by
  rw [muQ] at hF
  have h1 : Integrable (fun z => ‖F z‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) :=
    hF.integrable_norm_pow (by norm_num)
  have h2 := h1.prod_left_ae
  have h3 := hF.aestronglyMeasurable.prod_swap.prodMk_left
  filter_upwards [h2, h3] with t h4 h5
  exact (memLp_two_iff_integrable_sq_norm h5).2 h4

private theorem sl_congr {F G : E 3 × ℝ → ℝ} (h : F =ᵐ[volume.restrict (cylinder Ω T)] G) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), sl Ω F t = sl Ω G t := by
  rw [muQ] at h
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω), F (x, t) = G (x, t) := by
    have := (Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 T))
      (ν := volume.restrict Ω)).quasiMeasurePreserving.ae h
    exact Measure.ae_ae_of_ae_prod this
  filter_upwards [h1] with t ht
  have h2 : (fun x => F (x, t)) =ᵐ[volume.restrict Ω] fun x => G (x, t) := ht
  by_cases hm : MemLp (fun x => F (x, t)) 2 (volume.restrict Ω)
  · rw [sl, sl, dite_eq_left hm, dite_eq_left (hm.ae_eq h2)]
    exact MemLp.toLp_congr _ _ h2
  · rw [sl, sl, dite_eq_right hm, dite_eq_right fun h' => hm (h'.ae_eq h2.symm)]

private theorem inner_sl (h : HO Ω) {F : E 3 × ℝ → ℝ} {t : ℝ}
    (hF : MemLp (fun x => F (x, t)) 2 (volume.restrict Ω)) :
    ⟪h, sl Ω F t⟫ = ∫ x in Ω, F (x, t) * h x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sl_coe hF] with x hx
  rw [hx]; simp

private theorem sl_eq_iff {F : E 3 × ℝ → ℝ} {t : ℝ}
    (hF : MemLp (fun x => F (x, t)) 2 (volume.restrict Ω))
    (h : HO Ω) : sl Ω F t = h ↔ (fun x => F (x, t)) =ᵐ[volume.restrict Ω] h := by
  constructor
  · rintro rfl; exact (sl_coe hF).symm
  · intro h1; exact Lp.ext ((sl_coe hF).trans h1)

private theorem sl_comb {F G : E 3 × ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (hG : MemLp G 2 (volume.restrict (cylinder Ω T))) (a b : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      sl Ω (fun z => a * F z + b * G z) t = a • sl Ω F t + b • sl Ω G t := by
  filter_upwards [slice_memLp hF, slice_memLp hG] with t h1 h2
  have h3 : MemLp (fun x => a * F (x, t) + b * G (x, t)) 2 (volume.restrict Ω) :=
    (h1.const_mul a).add (h2.const_mul b)
  rw [sl_eq_iff h3]
  filter_upwards [sl_coe h1, sl_coe h2, Lp.coeFn_add (a • sl Ω F t) (b • sl Ω G t),
    Lp.coeFn_smul a (sl Ω F t), Lp.coeFn_smul b (sl Ω G t)] with x e1 e2 e3 e4 e5
  rw [e3, Pi.add_apply, e4, e5, Pi.smul_apply, Pi.smul_apply, e1, e2]; rfl

section
variable [CompactSpace (closure Ω)]

private instance : IsFiniteMeasure (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)) := by
  rw [muQ]; infer_instance

omit [CompactSpace (closure Ω)] in
/-- A function of space alone is square integrable on the cylinder. -/
private theorem memLp_space (T : ℝ) (h : HO Ω) :
    MemLp (fun z : E 3 × ℝ => h z.1) 2 (volume.restrict (cylinder Ω T)) := by
  rw [muQ]; exact (Lp.memLp h).comp_fst _

omit [CompactSpace (closure Ω)] in
/-- Pairings of slices with a fixed function, integrated in time. -/
private theorem integral_sl {F : E 3 × ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (h : HO Ω) {θ : ℝ → ℝ} (hθ : AEStronglyMeasurable θ (volume.restrict (Ioo 0 T))) {C : ℝ}
    (hC : ∀ t, ‖θ t‖ ≤ C) :
    ∫ z in cylinder Ω T, F z * (θ z.2 * h z.1) = ∫ t in Ioo 0 T, ⟪h, sl Ω F t⟫ * θ t := by
  have h1 : Integrable (fun z : E 3 × ℝ => F z * h z.1) (volume.restrict (cylinder Ω T)) :=
    int_mul hF (memLp_space T h)
  have h2 : Integrable (fun z : E 3 × ℝ => F z * h z.1 * θ z.2)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    rw [muQ] at h1
    exact h1.mul_bdd hθ.comp_snd (ae_of_all _ fun z => hC z.2)
  have e : ∀ z : E 3 × ℝ, F z * (θ z.2 * h z.1) = F z * h z.1 * θ z.2 := fun z => by ring
  simp_rw [e]
  rw [muQ, integral_prod_symm _ h2]
  refine integral_congr_ae ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [inner_sl h ht, ← integral_mul_const]

omit [CompactSpace (closure Ω)] in
private theorem integrable_inner_sl {F : E 3 × ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (h : HO Ω) : Integrable (fun t => ⟪h, sl Ω F t⟫) (volume.restrict (Ioo 0 T)) := by
  have h1 : Integrable (fun z : E 3 × ℝ => F z * h z.1) (volume.restrict (cylinder Ω T)) :=
    int_mul hF (memLp_space T h)
  rw [muQ] at h1
  refine h1.integral_prod_right.congr ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [inner_sl h ht]

/-- The slice map is measurable. -/
private theorem aesm_sl (S : NS Ω) {F : E 3 × ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (cylinder Ω T))) :
    AEStronglyMeasurable (sl Ω F) (volume.restrict (Ioo 0 T)) := by
  have := S.cκ
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset S.κ))
    (f := fun s t => ∑ k ∈ s, ⟪S.e k, sl Ω F t⟫ • S.e k) (fun s => ?_) (ae_of_all _ fun t => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (integrable_inner_sl hF (S.e k)).aestronglyMeasurable.smul_const _
  · have := S.e.hasSum_repr (sl Ω F t)
    rw [HasSum, SummationFilter.unconditional_filter] at this
    simpa only [S.e.repr_apply_apply] using this

omit [CompactSpace (closure Ω)] in
private theorem sq_norm_sl {F : E 3 × ℝ → ℝ} {t : ℝ}
    (hF : MemLp (fun x => F (x, t)) 2 (volume.restrict Ω)) :
    ‖sl Ω F t‖ ^ 2 = ∫ x in Ω, F (x, t) ^ 2 := by
  rw [← nr_coe, nr_sq]
  refine integral_congr_ae ?_
  filter_upwards [sl_coe hF] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

private theorem memLp_sl (S : NS Ω) {F : E 3 × ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (cylinder Ω T))) :
    MemLp (sl Ω F) 2 (volume.restrict (Ioo 0 T)) := by
  rw [memLp_two_iff_integrable_sq_norm (aesm_sl S hF)]
  have h1 : Integrable (fun z => F z ^ 2) (volume.restrict (cylinder Ω T)) := hF.integrable_sq
  rw [muQ] at h1
  refine h1.integral_prod_right.congr ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [sq_norm_sl ht]

omit [CompactSpace (closure Ω)] in
private theorem nr_sl {F : E 3 × ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (cylinder Ω T))) :
    nr (volume.restrict (Ioo 0 T)) (sl Ω F) = nr (volume.restrict (cylinder Ω T)) F := by
  have h1 : Integrable (fun z => ‖F z‖ ^ 2) (volume.restrict (cylinder Ω T)) :=
    hF.integrable_norm_pow (by norm_num)
  rw [nr, nr, muQ] at *
  rw [integral_prod_symm _ h1]
  congr 1
  rw [← muQ] at hF
  refine integral_congr_ae ?_
  filter_upwards [slice_memLp hF] with t ht
  rw [sq_norm_sl ht]
  simp only [Real.norm_eq_abs, sq_abs]

omit [CompactSpace (closure Ω)] in
/-- A function on the cylinder is determined by its slices. -/
private theorem ae_eq_of_sl {F G : E 3 × ℝ → ℝ} (hF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (hG : MemLp G 2 (volume.restrict (cylinder Ω T)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), sl Ω F t = sl Ω G t) :
    F =ᵐ[volume.restrict (cylinder Ω T)] G := by
  have hd : MemLp (fun z => F z - G z) 2 (volume.restrict (cylinder Ω T)) := hF.sub hG
  have h1 : nr (volume.restrict (cylinder Ω T)) (fun z => F z - G z) = 0 := by
    rw [← nr_sl hd]
    have : sl Ω (fun z => F z - G z) =ᵐ[volume.restrict (Ioo 0 T)] fun _ => 0 := by
      have e := sl_comb hF hG 1 (-1)
      filter_upwards [h, e] with t h2 h3
      have : (fun z => F z - G z) = fun z => 1 * F z + -1 * G z := by ext z; ring
      rw [this, h3, h2]; simp
    rw [nr_congr this]; simp [nr]
  have h2 := nr_eq_toReal hd
  rw [h1] at h2
  have h3 := (ENNReal.toReal_eq_zero_iff _).1 h2.symm
  rcases h3 with h3 | h3
  · rw [eLpNorm_eq_zero_iff (by norm_num)] at h3
    filter_upwards [h3] with z hz
    exact sub_eq_zero.1 hz
  · exact absurd h3 hd.eLpNorm_ne_top

end

end

/-! ### Modes of weak solutions -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

/-- Product of a function of time and a function of space. -/
private def tn (η : ℝ → ℝ) (v : E 3 → ℝ) (z : E 3 × ℝ) : ℝ := η z.2 * v z.1

private theorem tn_test {η : ℝ → ℝ} {v : E 3 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hv : IsTest v) {A : Set (E 3)} {B : Set ℝ} (hA : tsupport v ⊆ A) (hB : tsupport η ⊆ B) :
    IsSpaceTimeTestFunction (A ×ˢ B) (tn η v) := by
  have hs : Function.support (tn η v) ⊆ tsupport v ×ˢ tsupport η := fun z hz =>
    ⟨subset_tsupport _ (right_ne_zero_of_mul hz), subset_tsupport _ (left_ne_zero_of_mul hz)⟩
  refine ⟨(hη.comp contDiff_snd).mul (hv.1.comp contDiff_fst),
    HasCompactSupport.of_support_subset_isCompact (hv.2.isCompact.prod hηc.isCompact) hs, ?_⟩
  exact (closure_minimal hs ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans
    (prod_mono hA hB)

private theorem fderiv_tn {η : ℝ → ℝ} {v : E 3 → ℝ} (hη : ContDiff ℝ ∞ η) (hv : IsTest v)
    (z : E 3 × ℝ)
    (h : E 3) (s : ℝ) : fderiv ℝ (tn η v) z (h, s) =
      deriv η z.2 * s * v z.1 + η z.2 * ⟪∇ v z.1, h⟫ := by
  have h1 : HasFDerivAt (fun z : E 3 × ℝ => η z.2)
      ((fderiv ℝ η z.2).comp (ContinuousLinearMap.snd ℝ (E 3) ℝ)) z :=
    ((hη.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : E 3 × ℝ => v z.1)
      ((fderiv ℝ v z.1).comp (ContinuousLinearMap.fst ℝ (E 3) ℝ)) z :=
    ((hv.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (fun z : E 3 × ℝ => η z.2 * v z.1) _ z := h1.mul h2
  change fderiv ℝ (fun z : E 3 × ℝ => η z.2 * v z.1) z (h, s) = _
  rw [h3.fderiv, inner_grad]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', smul_eq_mul]
  have : fderiv ℝ η z.2 s = deriv η z.2 * s := by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [this]; ring

/-- A weak solution package: value, time derivative, Neumann Laplacian, gradient, initial value. -/
private structure WS (Ω : Set (E 3)) (T : ℝ) (u ut Lu : E 3 × ℝ → ℝ) (g : E 3 × ℝ → E 3)
    (a : E 3 → ℝ) : Prop where
  time : HasWeakTimeDerivInitial Ω T u ut a
  mg : MemLp g 2 (volume.restrict (cylinder Ω T))
  lap : HasNeumannLaplacian Ω T u (fun i z => g z i) Lu

section
variable [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
private theorem nr_tn_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, ‖η t‖ ≤ C) {v : E 3 → F} (hv : MemLp v 2 (volume.restrict Ω)) :
    nr (volume.restrict (cylinder Ω T)) (fun z : E 3 × ℝ => η z.2 • v z.1) ≤
      C * √((volume.restrict (Ioo 0 T)) univ).toReal * nr (volume.restrict Ω) v := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h1 : MemLp (fun z : E 3 × ℝ => v z.1) 2 (volume.restrict (cylinder Ω T)) := by
    rw [muQ]; exact hv.comp_fst _
  refine (nr_mono h1 hC0 (ae_of_all _ fun z => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hC0
  have h2 : Integrable (fun z : E 3 × ℝ => ‖v z.1‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
    rw [muQ] at h1; exact h1.integrable_norm_pow (by norm_num)
  rw [nr, nr, muQ, integral_prod_symm _ h2]
  simp only [integral_const, smul_eq_mul]
  rw [Real.sqrt_mul (by positivity)]; rfl

omit [CompactSpace (closure Ω)] in
/-- Tensor products converge when the space factors do. -/
private theorem tn_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ → ℝ} {C : ℝ}
    (hC : ∀ t, ‖η t‖ ≤ C) {v : ℕ → E 3 → F} {v₀ : E 3 → F}
    (hv : ∀ k, MemLp (v k) 2 (volume.restrict Ω)) (hv₀ : MemLp v₀ 2 (volume.restrict Ω))
    (hl : Tendsto (fun k => nr (volume.restrict Ω) (fun x => v k x - v₀ x)) atTop (𝓝 0)) :
    Tendsto (fun k => nr (volume.restrict (cylinder Ω T))
      (fun z : E 3 × ℝ => η z.2 • v k z.1 - η z.2 • v₀ z.1)) atTop (𝓝 0) := by
  have h1 := hl.const_mul (C * √((volume.restrict (Ioo 0 T)) univ).toReal)
  rw [mul_zero] at h1
  refine squeeze_zero (fun _ => nr_nonneg _) (fun k => ?_) h1
  simp_rw [← smul_sub]
  exact nr_tn_le hC (v := fun x => v k x - v₀ x) ((hv k).sub hv₀)

omit [CompactSpace (closure Ω)] in
private theorem memLp_tn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ → ℝ} {C : ℝ}
    (hηm : AEStronglyMeasurable η (volume.restrict (Ioo 0 T))) (hC : ∀ t, ‖η t‖ ≤ C) {v : E 3 → F}
    (hv : MemLp v 2 (volume.restrict Ω)) :
    MemLp (fun z : E 3 × ℝ => η z.2 • v z.1) 2 (volume.restrict (cylinder Ω T)) := by
  have h1 : MemLp (fun z : E 3 × ℝ => v z.1) 2 (volume.restrict (cylinder Ω T)) := by
    rw [muQ]; exact hv.comp_fst _
  refine MemLp.of_le_mul (c := C) h1 (AEStronglyMeasurable.smul ?_ h1.aestronglyMeasurable)
    (ae_of_all _ fun z => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  rw [muQ]; exact hηm.comp_snd

omit [CompactSpace (closure Ω)] in
/-- Weak time derivative, mode by mode. -/
private theorem WS.mode_time {u ut Lu : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a : E 3 → ℝ}
    (h : WS Ω T u ut Lu g a) (V : VV Ω) {η : ℝ → ℝ} (hη : TT T η) :
    (∫ t in Ioo 0 T, ⟪io Ω V, sl Ω u t⟫ * deriv η t) +
      ∫ t in Ioo 0 T, ⟪io Ω V, sl Ω ut t⟫ * η t =
        -((∫ x in Ω, a x * io Ω V x) * η 0) := by
  obtain ⟨hu, hut, ha, hid⟩ := h.time
  obtain ⟨v, hv, hl, -⟩ := VV_approx V
  obtain ⟨C₁, hC₁⟩ := hη.1.continuous.bounded_above_of_compact_support hη.2.1
  have hdc : Continuous (deriv η) := hη.1.continuous_deriv (by simp)
  obtain ⟨C₂, hC₂⟩ := hdc.bounded_above_of_compact_support hη.2.1.deriv
  have mv := fun k => (hv k).memLp 2 (volume.restrict Ω)
  have l1 := tendsto_integral_inner
    (fun k => memLp_tn (T := T) hdc.aestronglyMeasurable hC₂ (mv k))
    (memLp_tn hdc.aestronglyMeasurable hC₂ (Lp.memLp (io Ω V))) hu
    (tn_tendsto hC₂ mv (Lp.memLp _) hl)
  have l2 := tendsto_integral_inner
    (fun k => memLp_tn (T := T) hη.1.continuous.aestronglyMeasurable hC₁ (mv k))
    (memLp_tn hη.1.continuous.aestronglyMeasurable hC₁ (Lp.memLp (io Ω V))) hut
    (tn_tendsto hC₁ mv (Lp.memLp _) hl)
  have l3 := (tendsto_integral_inner mv (Lp.memLp (io Ω V)) ha hl).mul_const (η 0)
  have e : ∀ k, (∫ z in cylinder Ω T, ⟪deriv η z.2 • v k z.1, u z⟫) +
      (∫ z in cylinder Ω T, ⟪η z.2 • v k z.1, ut z⟫) = -((∫ x in Ω, ⟪v k x, a x⟫) * η 0) := by
    intro k
    have h1 := hid (tn η (v k)) (tn_test hη.1 hη.2.1 (hv k) (subset_univ _) hη.2.2)
    simp_rw [fderiv_tn hη.1 (hv k), inner_zero_right] at h1
    convert h1 using 1
    · congr 1
      congr 1 with z; simp
    · congr 1
      rw [← integral_mul_const]
      congr 1 with x; simp only [tn]; simp; ring
  have l4 := l1.add l2
  simp_rw [e] at l4
  have l5 := tendsto_nhds_unique l4 l3.neg
  rw [← integral_sl hu (io Ω V) hdc.aestronglyMeasurable hC₂,
    ← integral_sl hut (io Ω V) hη.1.continuous.aestronglyMeasurable hC₁]
  have s1 : ∀ x y : ℝ, ⟪x, y⟫ = y * x := fun x y => by simp
  simp only [s1, smul_eq_mul] at l5
  exact l5

omit [CompactSpace (closure Ω)] in
/-- Time averages of a weakly differentiable function belong to the energy space. -/
private theorem WS.average (hΩ : IsSmoothBoundedDomain Ω) {u ut Lu : E 3 × ℝ → ℝ}
    {g : E 3 × ℝ → E 3}
    {a : E 3 → ℝ} (h : WS Ω T u ut Lu g a) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθs : tsupport θ ⊆ Ioo 0 T) : ∃ V : VV Ω,
      (∀ f : HO Ω, ⟪f, io Ω V⟫ = ∫ z in cylinder Ω T, u z * (θ z.2 * f z.1)) ∧
      ∀ G : GO Ω, ⟪G, gd Ω V⟫ = ∫ z in cylinder Ω T, ⟪θ z.2 • G z.1, g z⟫ := by
  obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hu := h.time.1
  have hg := h.mg
  have hθm : AEStronglyMeasurable θ (volume.restrict (Ioo 0 T)) :=
    hθ.continuous.aestronglyMeasurable
  -- general facts on time averages
  have gen : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      {f : E 3 × ℝ → F}, MemLp f 2 (volume.restrict (cylinder Ω T)) →
      MemLp (fun x => ∫ t in Ioo 0 T, θ t • f (x, t)) 2 (volume.restrict Ω) ∧
      ∀ G : E 3 → F, MemLp G 2 (volume.restrict Ω) →
        ∫ x in Ω, ⟪G x, ∫ t in Ioo 0 T, θ t • f (x, t)⟫ =
        ∫ z in cylinder Ω T, ⟪θ z.2 • G z.1, f z⟫ := by
    intro F _ _ _ f hf
    have hf' := hf
    rw [muQ] at hf'
    have i1 : Integrable (fun z => ‖f z‖ ^ 2)
        ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) :=
      hf'.integrable_norm_pow (by norm_num)
    have hm : AEStronglyMeasurable (fun z : E 3 × ℝ => θ z.2 • f z)
        ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) :=
      hθm.comp_snd.smul hf'.aestronglyMeasurable
    have hbd : ∀ᵐ x ∂(volume.restrict Ω), ‖∫ t in Ioo 0 T, θ t • f (x, t)‖ ^ 2 ≤
        (C ^ 2 * ((volume.restrict (Ioo 0 T)) univ).toReal) * ∫ t in Ioo 0 T, ‖f (x, t)‖ ^ 2 := by
      have hsm := hf'.aestronglyMeasurable.prodMk_left
      filter_upwards [i1.prod_right_ae, hsm] with x h1 h2
      have m1 : MemLp (fun t => f (x, t)) 2 (volume.restrict (Ioo 0 T)) :=
        (memLp_two_iff_integrable_sq_norm h2).2 h1
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      have m2 : MemLp (fun _ : ℝ => C) 2 (volume.restrict (Ioo 0 T)) := memLp_const _
      have h3 : ‖∫ t in Ioo 0 T, θ t • f (x, t)‖ ≤ ∫ t in Ioo 0 T, C * ‖f (x, t)‖ := by
        refine norm_integral_le_of_norm_le (int_mul m2 m1.norm) (ae_of_all _ fun t => ?_)
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
      have h4 := abs_integral_mul_le m2 m1.norm
      have h5 := h3.trans ((le_abs_self _).trans h4)
      refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (le_of_eq ?_)
      rw [mul_pow, nr_sq, nr_sq]
      simp only [Real.norm_eq_abs, sq_abs, integral_const, smul_eq_mul]
      rw [mul_comm (C ^ 2)]; rfl
    have hmem : MemLp (fun x => ∫ t in Ioo 0 T, θ t • f (x, t)) 2 (volume.restrict Ω) := by
      rw [memLp_two_iff_integrable_sq_norm hm.integral_prod_right']
      refine Integrable.mono' (i1.integral_prod_left.const_mul
        (C ^ 2 * ((volume.restrict (Ioo 0 T)) univ).toReal))
        (hm.integral_prod_right'.norm.pow 2) ?_
      filter_upwards [hbd] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
    refine ⟨hmem, fun G hG => ?_⟩
    have mG : MemLp (fun z : E 3 × ℝ => θ z.2 • G z.1) 2 (volume.restrict (cylinder Ω T)) :=
      memLp_tn hθm hC hG
    have i2 := integrable_inner_of_memLp mG hf
    rw [muQ] at i2
    rw [muQ, integral_prod _ i2]
    refine integral_congr_ae ?_
    have hsm := hf'.aestronglyMeasurable.prodMk_left
    filter_upwards [i1.prod_right_ae, hsm] with x h1 h2
    have m1 : MemLp (fun t => f (x, t)) 2 (volume.restrict (Ioo 0 T)) :=
      (memLp_two_iff_integrable_sq_norm h2).2 h1
    have i3 : Integrable (fun t => θ t • f (x, t)) (volume.restrict (Ioo 0 T)) :=
      (m1.integrable (by norm_num)).bdd_smul C hθm (ae_of_all _ hC)
    rw [← integral_inner i3 (G x)]
    congr 1 with t
    rw [inner_smul_right, real_inner_smul_left]
  obtain ⟨mU, hU⟩ := gen hu
  obtain ⟨mG, hG⟩ := gen hg
  have wd : ∀ i, WD Ω (bv i) (fun x => ∫ t in Ioo 0 T, θ t • u (x, t))
      (fun x => ⟪∫ t in Ioo 0 T, θ t • g (x, t), bv i⟫) := by
    intro i η hη
    have h1 := h.lap.1.2.2 (tn θ η) (tn_test hθ hθc hη.1 hη.2 hθs) i
    simp_rw [fderiv_tn hθ hη.1] at h1
    have h2 := hU (fun x => ⟪∇ η x, bv i⟫) ((hη.1.cc_grad _).memLp _)
    have h3 := hG (fun x => η x • bv i) ((hη.1.1.continuous.smul
      continuous_const).memLp_of_hasCompactSupport hη.1.2.smul_right)
    have e1 : ∫ x in Ω, (∫ t in Ioo 0 T, θ t • u (x, t)) * ⟪∇ η x, bv i⟫ =
        ∫ x in Ω, ⟪⟪∇ η x, bv i⟫, ∫ t in Ioo 0 T, θ t • u (x, t)⟫ := by
      congr 1
    have e2 : ∫ x in Ω, ⟪∫ t in Ioo 0 T, θ t • g (x, t), bv i⟫ * η x =
        ∫ x in Ω, ⟪η x • bv i, ∫ t in Ioo 0 T, θ t • g (x, t)⟫ := by
      congr 1 with x; rw [real_inner_smul_left, real_inner_comm]; ring
    rw [e1, e2, h2, h3]
    have hcoord : ∀ z, ⟪(bv i : E 3), g z⟫ = g z i := fun z => by
      rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
    convert h1 using 1
    · congr 1 with z; simp
    · congr 1; congr 1 with z
      rw [real_inner_smul_left, real_inner_smul_left, hcoord]; simp only [tn]; ring
  obtain ⟨V, hV1, hV2⟩ := exists_VV_of_WD (isBoundedLipschitzDomain hΩ) mU mG wd
  refine ⟨V, fun f => ?_, fun G => ?_⟩
  · rw [hV1, L2.inner_def]
    have h2 := hU f (Lp.memLp f)
    rw [integral_congr_ae (g := fun x => ⟪f x, ∫ t in Ioo 0 T, θ t • u (x, t)⟫) (by
      filter_upwards [mU.coeFn_toLp] with x hx; rw [hx]), h2]
    congr 1
  · rw [hV2, L2.inner_def]
    have h2 := hG G (Lp.memLp G)
    rw [integral_congr_ae (g := fun x => ⟪G x, ∫ t in Ioo 0 T, θ t • g (x, t)⟫) (by
      filter_upwards [mG.coeFn_toLp] with x hx; rw [hx]), h2]

/-- Neumann Laplacian, mode by mode. -/
private theorem WS.mode_lap (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) {u ut Lu : E 3 × ℝ → ℝ}
    {g : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu g a) (k : S.κ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ⟪S.e k, sl Ω Lu t⟫ = -(S.l k * ⟪S.e k, sl Ω u t⟫) := by
  have hu := h.time.1
  have hL := h.lap.2.1
  have iu := integrable_inner_sl hu (S.e k)
  have iL := integrable_inner_sl hL (S.e k)
  have hsum : Integrable (fun t => ⟪S.e k, sl Ω Lu t⟫ + S.l k * ⟪S.e k, sl Ω u t⟫)
      (volume.restrict (Ioo 0 T)) := iL.add (iu.const_mul _)
  have key : ∀ᵐ t ∂volume, t ∈ Ioo 0 T →
      ⟪S.e k, sl Ω Lu t⟫ + S.l k * ⟪S.e k, sl Ω u t⟫ = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict hsum.locallyIntegrable) ?_
    intro θ hθ hθc hθs
    obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθc
    have hθm : AEStronglyMeasurable θ (volume.restrict (Ioo 0 T)) :=
      hθ.continuous.aestronglyMeasurable
    -- Neumann identity against `θ ⊗ e k`
    have n1 : ∫ z in cylinder Ω T, Lu z * (θ z.2 * S.e k z.1) =
        -∫ z in cylinder Ω T, ⟪θ z.2 • gd Ω (S.Ek k) z.1, g z⟫ := by
      obtain ⟨v, hv, hl1, hl2⟩ := VV_approx (S.Ek k)
      rw [S.ioE] at hl1
      have mv := fun k => (hv k).memLp 2 (volume.restrict Ω)
      have mg := fun k => (hv k).grad_memLp 2 (volume.restrict Ω)
      have l1 := tendsto_integral_inner (fun j => memLp_tn (T := T) hθm hC (mv j))
        (memLp_tn hθm hC (Lp.memLp (S.e k))) hL (tn_tendsto hC mv (Lp.memLp _) hl1)
      have l2 := tendsto_integral_inner (fun j => memLp_tn (T := T) hθm hC (mg j))
        (memLp_tn hθm hC (Lp.memLp (gd Ω (S.Ek k)))) h.mg (tn_tendsto hC mg (Lp.memLp _) hl2)
      have e : ∀ j, ∫ z in cylinder Ω T, ⟪θ z.2 • v j z.1, Lu z⟫ =
          -∫ z in cylinder Ω T, ⟪θ z.2 • ∇ (v j) z.1, g z⟫ := by
        intro j
        have h1 := h.lap.2.2 (tn θ (v j)) (by
          have := tn_test hθ hθc (hv j) (subset_univ _) (subset_univ (tsupport θ))
          rwa [univ_prod_univ] at this)
        simp_rw [fderiv_tn hθ (hv j)] at h1
        convert h1 using 1
        · congr 1
        · congr 1; congr 1 with z
          rw [real_inner_smul_left, ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [EuclideanSpace.basisFun_apply, mul_zero, zero_mul, zero_add]
          have : ⟪(EuclideanSpace.single i 1 : E 3), g z⟫ = g z i := by
            rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp
          rw [this]; ring
      simp_rw [e] at l1
      have := tendsto_nhds_unique l1 l2.neg
      rw [← this]
      congr 1
    obtain ⟨V, hV1, hV2⟩ := h.average hΩ hθ hθc hθs
    have n2 := S.weak k V
    rw [hV2, hV1] at n2
    have m1 := integral_sl hL (S.e k) hθm hC
    have m2 := integral_sl hu (S.e k) hθm hC
    have e5 : ∫ t, θ t • (⟪S.e k, sl Ω Lu t⟫ + S.l k * ⟪S.e k, sl Ω u t⟫) =
        ∫ t in Ioo 0 T, θ t • (⟪S.e k, sl Ω Lu t⟫ + S.l k * ⟪S.e k, sl Ω u t⟫) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => ht (hθs h'), zero_smul]).symm
    rw [e5]
    have j1 : Integrable (fun t => ⟪S.e k, sl Ω Lu t⟫ * θ t) (volume.restrict (Ioo 0 T)) :=
      iL.mul_bdd hθm (ae_of_all _ hC)
    have j2 : Integrable (fun t => ⟪S.e k, sl Ω u t⟫ * θ t) (volume.restrict (Ioo 0 T)) :=
      iu.mul_bdd hθm (ae_of_all _ hC)
    have e6 : ∫ t in Ioo 0 T, θ t • (⟪S.e k, sl Ω Lu t⟫ + S.l k * ⟪S.e k, sl Ω u t⟫) =
        (∫ t in Ioo 0 T, ⟪S.e k, sl Ω Lu t⟫ * θ t) +
          S.l k * ∫ t in Ioo 0 T, ⟪S.e k, sl Ω u t⟫ * θ t := by
      rw [← integral_const_mul, ← integral_add j1 (j2.const_mul _)]
      congr 1 with t; simp only [smul_eq_mul]; ring
    rw [e6, ← m1, ← m2, n1, n2]; ring
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).2 key] with t ht
  linarith

end

end

/-! ### The scalar modal equation -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- Solution of `c y' + m y = θ`, `y 0 = a`. -/
private noncomputable def ysol (c m : ℝ) (θ : C(ℝ, ℝ)) (a t : ℝ) : ℝ :=
  Real.exp (-(m / c * t)) * (a + ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * θ s))

/-- The derivative of `ysol`. -/
private noncomputable def ysol' (c m : ℝ) (θ : C(ℝ, ℝ)) (a t : ℝ) : ℝ :=
  c⁻¹ * (θ t - m * ysol c m θ a t)

variable {c m : ℝ}

private theorem ysol_deriv (θ : C(ℝ, ℝ)) (a t : ℝ) :
    HasDerivAt (ysol c m θ a) (ysol' c m θ a t) t := by
  have hc : Continuous fun s : ℝ => Real.exp (m / c * s) * (c⁻¹ * θ s) := by fun_prop
  have h1 : HasDerivAt (fun t => a + ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * θ s))
      (Real.exp (m / c * t) * (c⁻¹ * θ t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add a
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(m / c * t)))
      (Real.exp (-(m / c * t)) * -(m / c)) t := by
    simpa using (((hasDerivAt_id t).const_mul (m / c)).neg).exp
  have h3 : HasDerivAt (ysol c m θ a) _ t := h2.mul h1
  refine h3.congr_deriv ?_
  have e : Real.exp (-(m / c * t)) * Real.exp (m / c * t) = 1 := by rw [← Real.exp_add]; simp
  rw [ysol', ysol]
  calc _ = -(m / c) * (Real.exp (-(m / c * t)) *
        (a + ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * θ s))) +
        (Real.exp (-(m / c * t)) * Real.exp (m / c * t)) * (c⁻¹ * θ t) := by ring
    _ = _ := by rw [e]; ring

private theorem ysol_zero (θ : C(ℝ, ℝ)) (a : ℝ) : ysol c m θ a 0 = a := by simp [ysol]

private theorem ysol_cont (θ : C(ℝ, ℝ)) (a : ℝ) : Continuous (ysol c m θ a) :=
  continuous_iff_continuousAt.2 fun t => (ysol_deriv θ a t).continuousAt

private theorem ysol'_cont (θ : C(ℝ, ℝ)) (a : ℝ) : Continuous (ysol' c m θ a) := by
  have := ysol_cont (c := c) (m := m) θ a
  unfold ysol'; fun_prop

private theorem ysol_add (θ θ' : C(ℝ, ℝ)) (a a' t : ℝ) :
    ysol c m (θ + θ') (a + a') t = ysol c m θ a t + ysol c m θ' a' t := by
  have hc : ∀ θ : C(ℝ, ℝ), Continuous fun s : ℝ => Real.exp (m / c * s) * (c⁻¹ * θ s) :=
    fun θ => by fun_prop
  have : ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * (θ + θ') s) =
      (∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * θ s)) +
        ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * θ' s) := by
    rw [← intervalIntegral.integral_add ((hc θ).intervalIntegrable _ _)
      ((hc θ').intervalIntegrable _ _)]
    congr 1 with s; simp; ring
  rw [ysol, this, ysol, ysol]; ring

private theorem ysol_smul (r : ℝ) (θ : C(ℝ, ℝ)) (a t : ℝ) :
    ysol c m (r • θ) (r • a) t = r * ysol c m θ a t := by
  have : ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * (r • θ) s) =
      r * ∫ s in (0 : ℝ)..t, Real.exp (m / c * s) * (c⁻¹ * θ s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with s; simp; ring
  rw [ysol, this, ysol, smul_eq_mul]; ring

private theorem ysol'_add (θ θ' : C(ℝ, ℝ)) (a a' t : ℝ) :
    ysol' c m (θ + θ') (a + a') t = ysol' c m θ a t + ysol' c m θ' a' t := by
  simp only [ysol', ysol_add, ContinuousMap.add_apply]; ring

private theorem ysol'_smul (r : ℝ) (θ : C(ℝ, ℝ)) (a t : ℝ) :
    ysol' c m (r • θ) (r • a) t = r * ysol' c m θ a t := by
  rw [ysol', ysol', ysol_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Energy bounds for the scalar equation. -/
private theorem ysol_energy (hc : 0 < c) (hm : 0 ≤ m) {T : ℝ} (hT : 0 < T) (θ : C(ℝ, ℝ)) (a : ℝ) :
    c ^ 2 * (∫ t in Ioo 0 T, ysol' c m θ a t ^ 2) + m ^ 2 * (∫ t in Ioo 0 T, ysol c m θ a t ^ 2) ≤
      (∫ t in Ioo 0 T, θ t ^ 2) + c * m * a ^ 2 := by
  set y := ysol c m θ a with hy
  set y' := ysol' c m θ a with hy'
  have cy : Continuous y := ysol_cont θ a
  have cy' : Continuous y' := ysol'_cont θ a
  have hI : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f (volume.restrict (Ioo 0 T)) := fun hf =>
    (hf.integrableOn_Icc (a := 0) (b := T)).mono_set Ioo_subset_Icc_self
  have h1 : ∫ t in Ioo 0 T, 2 * y t * y' t = y T ^ 2 - a ^ 2 := by
    have hd : ∀ t, HasDerivAt (fun t => y t ^ 2) (2 * y t * y' t) t := fun t => by
      have := (ysol_deriv (c := c) (m := m) θ a t).pow 2
      refine this.congr_deriv ?_
      simp only [hy, hy']; norm_num
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hd t)
      ((by fun_prop : Continuous fun t => 2 * y t * y' t).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at this
    rw [this, hy, ysol_zero]
  have h2 : ∀ t, θ t ^ 2 = c ^ 2 * y' t ^ 2 + m ^ 2 * y t ^ 2 + c * m * (2 * y t * y' t) := by
    intro t
    have : θ t = c * y' t + m * y t := by
      simp only [hy', hy, ysol']; field_simp; ring
    rw [this]; ring
  have h3 : ∫ t in Ioo 0 T, θ t ^ 2 = c ^ 2 * (∫ t in Ioo 0 T, y' t ^ 2) +
      m ^ 2 * (∫ t in Ioo 0 T, y t ^ 2) + c * m * (y T ^ 2 - a ^ 2) := by
    rw [← h1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI (by fun_prop)) (hI (by fun_prop)),
      ← integral_add (hI (by fun_prop)) (hI (by fun_prop))]
    exact integral_congr_ae (ae_of_all _ h2)
  rw [h3]
  have : 0 ≤ c * m * y T ^ 2 := by positivity
  linarith

/-- The solution itself is controlled by its derivative and initial value. -/
private theorem ysol_l2 {T : ℝ} (hT : 0 < T) (θ : C(ℝ, ℝ)) (a : ℝ) :
    ∫ t in Ioo 0 T, ysol c m θ a t ^ 2 ≤
      2 * T * a ^ 2 + 2 * T ^ 2 * ∫ t in Ioo 0 T, ysol' c m θ a t ^ 2 := by
  set y := ysol c m θ a with hy
  set y' := ysol' c m θ a with hy'
  have cy : Continuous y := ysol_cont θ a
  have cy' : Continuous y' := ysol'_cont θ a
  have hI : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f (volume.restrict (Ioo 0 T)) := fun hf =>
    (hf.integrableOn_Icc (a := 0) (b := T)).mono_set Ioo_subset_Icc_self
  set I := ∫ t in Ioo 0 T, y' t ^ 2 with hIdef
  have hb : ∀ t ∈ Ioo 0 T, y t ^ 2 ≤ 2 * a ^ 2 + 2 * T * I := by
    intro t ht
    have h1 : y t = a + ∫ s in Ioo 0 t, y' s := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (fun s _ => ysol_deriv (c := c) (m := m) θ a s) (cy'.intervalIntegrable _ _)
      rw [ysol_zero, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at this
      rw [hy, this]; ring
    have h2 : (∫ s in Ioo 0 t, y' s) ^ 2 ≤ T * I := by
      have hJ : ∫ s in Ioo 0 t, y' s ^ 2 ≤ I :=
        setIntegral_mono_set (hI (cy'.pow 2)) (ae_of_all _ fun _ => sq_nonneg _)
          (ae_of_all _ fun s hs => Ioo_subset_Ioo_right ht.2.le hs)
      have hq : ∀ r : ℝ, 0 ≤ t * (r * r) + (-2 * ∫ s in Ioo 0 t, y' s) * r +
          ∫ s in Ioo 0 t, y' s ^ 2 := by
        intro r
        have hi : ∀ {f : ℝ → ℝ}, Continuous f → Integrable f (volume.restrict (Ioo 0 t)) :=
          fun hf => (hf.integrableOn_Icc (a := 0) (b := t)).mono_set Ioo_subset_Icc_self
        have h3 : 0 ≤ ∫ s in Ioo 0 t, (y' s - r) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have h4 : ∫ s in Ioo 0 t, (y' s - r) ^ 2 = (∫ s in Ioo 0 t, y' s ^ 2) -
            2 * r * (∫ s in Ioo 0 t, y' s) + t * r ^ 2 := by
          have e1 : ∫ _s in Ioo 0 t, r ^ 2 = t * r ^ 2 := by
            rw [setIntegral_const]; simp [Measure.real, ht.1.le]
          have i1 := hi (f := fun s => y' s ^ 2) (by fun_prop)
          have i2 := hi (f := fun s => 2 * r * y' s) (by fun_prop)
          have i3 := hi (f := fun s => y' s ^ 2 - 2 * r * y' s) (by fun_prop)
          have i4 := hi (f := fun _ => r ^ 2) (by fun_prop)
          rw [← e1, ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i3 i4]
          congr 1 with s; ring
        rw [h4] at h3; nlinarith
      have h5 := discrim_le_zero hq
      rw [discrim] at h5
      have hI0 : 0 ≤ ∫ s in Ioo 0 t, y' s ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have h6 : (∫ s in Ioo 0 t, y' s) ^ 2 ≤ t * ∫ s in Ioo 0 t, y' s ^ 2 := by nlinarith
      exact h6.trans (mul_le_mul ht.2.le hJ hI0 hT.le)
    rw [h1]
    nlinarith [sq_nonneg (a - ∫ s in Ioo 0 t, y' s)]
  calc ∫ t in Ioo 0 T, y t ^ 2 ≤ ∫ _t in Ioo 0 T, (2 * a ^ 2 + 2 * T * I) :=
        setIntegral_mono_on (hI (cy.pow 2)) (hI continuous_const) measurableSet_Ioo hb
    _ = _ := by rw [setIntegral_const]; simp [Measure.real, hT.le]; ring

end

/-! ### Extension from dense data and tensor products -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- Extension of a bounded solution map from dense data. -/
private theorem exists_extension {X P Q : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] (D : X →ₗ[ℝ] P)
    (R : X →ₗ[ℝ] Q) {C : ℝ} (hb : ∀ x, ‖R x‖ ≤ C * ‖D x‖) (hd : DenseRange D) (p : P) :
    ∃ q, (p, q) ∈ closure (range fun x => (D x, R x)) := by
  obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.1 (hd p)
  choose x hx using hs
  have hc : CauchySeq fun n => R (x n) := by
    have h1 : CauchySeq fun n => D (x n) := by simpa only [hx] using hl.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 (ε / (|C| + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h2 := hN m hm n hn
    rw [dist_eq_norm, ← map_sub] at h2 ⊢
    refine (hb _).trans_lt ?_
    have h3 : C * ‖D (x m - x n)‖ ≤ (|C| + 1) * ‖D (x m - x n)‖ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _)
    refine h3.trans_lt ?_
    rwa [lt_div_iff₀ (by positivity), mul_comm] at h2
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨q, mem_closure_iff_seq_limit.2 ⟨fun n => (D (x n), R (x n)), fun n => ⟨x n, rfl⟩, ?_⟩⟩
  exact (by simpa only [hx] using hl : Tendsto (fun n => D (x n)) atTop (𝓝 p)).prodMk_nhds hq

variable {Ω : Set (E 3)} {T : ℝ}

/-- Scalar `L²` space of the cylinder. -/
private abbrev HQ (Ω : Set (E 3)) (T : ℝ) : Type := Lp ℝ 2 (volume.restrict (cylinder Ω T))

section
variable [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
private theorem memLp_tc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ → ℝ}
    (hη : Continuous η) (T : ℝ) {v : E 3 → F} (hv : MemLp v 2 (volume.restrict Ω)) :
    MemLp (fun z : E 3 × ℝ => η z.2 • v z.1) 2 (volume.restrict (cylinder Ω T)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hη.continuousOn
  have h1 : MemLp (fun z : E 3 × ℝ => v z.1) 2 (volume.restrict (cylinder Ω T)) := by
    rw [muQ]; exact hv.comp_fst _
  refine MemLp.of_le_mul (c := C) h1 (AEStronglyMeasurable.smul
    (hη.comp continuous_snd).aestronglyMeasurable h1.aestronglyMeasurable) ?_
  have hm : ∀ᵐ z ∂(volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)), z.2 ∈ Ioo 0 T := by
    rw [muQ]
    exact (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)
      (ν := volume.restrict (Ioo 0 T))).ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hm] with z hz
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC _ (Ioo_subset_Icc_self hz)) (norm_nonneg _)

/-- Tensor of a continuous function of time and an `L²` function of space. -/
private noncomputable def tL {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ)
    {η : ℝ → ℝ} (hη : Continuous η) (v : Lp F 2 (volume.restrict Ω)) :
    Lp F 2 (volume.restrict (cylinder Ω T)) := (memLp_tc hη T (Lp.memLp v)).toLp _

omit [CompactSpace (closure Ω)] in
private theorem inner_tL {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {η η' : ℝ → ℝ}
    (hη : Continuous η) (hη' : Continuous η') (v v' : Lp F 2 (volume.restrict Ω)) :
    ⟪tL T hη v, tL T hη' v'⟫ = (∫ t in Ioo 0 T, η t * η' t) * ⟪v, v'⟫ := by
  have h1 := memLp_tc hη T (Lp.memLp v)
  have h2 := memLp_tc hη' T (Lp.memLp v')
  have h3 := integrable_inner_of_memLp h1 h2
  have e1 : ⟪tL T hη v, tL T hη' v'⟫ =
      ∫ z in cylinder Ω T, ⟪η z.2 • v z.1, η' z.2 • v' z.1⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with z a1 a2
    rw [tL, tL, a1, a2]
  rw [e1]
  rw [muQ] at h3 ⊢
  rw [integral_prod_symm _ h3, ← integral_mul_const]
  congr 1 with t
  rw [L2.inner_def, ← integral_const_mul]
  congr 1 with x
  rw [real_inner_smul_left, inner_smul_right]; ring

omit [CompactSpace (closure Ω)] in
private theorem tL_add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {η η' η'' : ℝ → ℝ}
    (hη : Continuous η) (hη' : Continuous η') (hη'' : Continuous η'')
    (h : ∀ t, η'' t = η t + η' t) (v : Lp F 2 (volume.restrict Ω)) :
    tL T hη'' v = tL T hη v + tL T hη' v := by
  rw [tL, tL, tL, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]; rw [h, add_smul]

omit [CompactSpace (closure Ω)] in
private theorem tL_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {η η'' : ℝ → ℝ}
    (hη : Continuous η) (hη'' : Continuous η'') (r : ℝ) (h : ∀ t, η'' t = r * η t)
    (v : Lp F 2 (volume.restrict Ω)) : tL T hη'' v = r • tL T hη v := by
  rw [tL, tL, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
  simp only [Pi.smul_apply]; rw [h, mul_smul]

omit [CompactSpace (closure Ω)] in
/-- Squared norm of an orthogonal finite combination of tensors. -/
private theorem norm_sq_sum_tL {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {κ : Type}
    (s : Finset κ) {η : κ → ℝ → ℝ} (hη : ∀ k, Continuous (η k))
    (v : κ → Lp F 2 (volume.restrict Ω)) (ho : ∀ j k, j ≠ k → ⟪v j, v k⟫ = 0) :
    ‖∑ k ∈ s, tL T (hη k) (v k)‖ ^ 2 = ∑ k ∈ s, (∫ t in Ioo 0 T, η k t ^ 2) * ‖v k‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [inner_tL, real_inner_self_eq_norm_sq]; congr 2 with t; ring
  · intro j _ hj
    rw [inner_tL, ho k j hj.symm, mul_zero]
  · intro h; exact absurd hk h

end

end

/-! ### Smooth separated functions as test data -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

section testslices
variable {ψ : E 3 × ℝ → ℝ}

private theorem slice_test (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) (t : ℝ) :
    IsTest (fun x => ψ (x, t)) := by
  refine ⟨h1.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact (h2.isCompact.image continuous_fst) ?_
  exact fun x hx => ⟨(x, t), subset_tsupport _ hx, rfl⟩

private theorem slice_tsupport {A : Set (E 3)} {B : Set ℝ} (h : tsupport ψ ⊆ A ×ˢ B)
    (hc : HasCompactSupport ψ) (t : ℝ) : tsupport (fun x => ψ (x, t)) ⊆ A := by
  have : tsupport (fun x => ψ (x, t)) ⊆ Prod.fst '' tsupport ψ :=
    closure_minimal (fun x hx => ⟨(x, t), subset_tsupport _ hx, rfl⟩)
      (hc.isCompact.image continuous_fst).isClosed
  exact this.trans fun x ⟨z, hz, e⟩ => e ▸ (h hz).1

private theorem slice_grad (h1 : ContDiff ℝ ∞ ψ) (x : E 3) (t : ℝ) (h : E 3) :
    ⟪∇ (fun x => ψ (x, t)) x, h⟫ = fderiv ℝ ψ (x, t) (h, 0) := by
  rw [inner_grad]
  have h2 : HasFDerivAt (fun x : E 3 => (x, t)) (ContinuousLinearMap.inl ℝ (E 3) ℝ) x :=
    hasFDerivAt_prodMk_left x t
  have h3 := ((h1.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt.comp x h2
  change fderiv ℝ (ψ ∘ fun x : E 3 => (x, t)) x h = _
  rw [h3.fderiv]; rfl

private theorem slice_time (h1 : ContDiff ℝ ∞ ψ) (x : E 3) (t : ℝ) :
    HasDerivAt (fun t => ψ (x, t)) (fderiv ℝ ψ (x, t) (0, 1)) t := by
  have h2 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : E 3), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((h1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h2

private theorem cont_fderiv (h1 : ContDiff ℝ ∞ ψ) (h : E 3 × ℝ) :
    Continuous fun z => fderiv ℝ ψ z h :=
  (h1.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem memLp_cc {f : E 3 × ℝ → ℝ} (h1 : Continuous f) (h2 : HasCompactSupport f) :
    MemLp f 2 (volume.restrict (cylinder Ω T)) := h1.memLp_of_hasCompactSupport h2

end testslices

/-- The defining identities of a weak solution of the heat equation, as inner products. -/
private structure Good (Ω : Set (E 3)) (T c : ℝ) [CompactSpace (closure Ω)] (f : HQ Ω T) (A : VV Ω)
    (u ut Lu : HQ Ω T) (g : Lp (E 3) 2 (volume.restrict (cylinder Ω T))) : Prop where
  eq : c • ut - Lu = f
  w1 : ∀ ψ : E 3 × ℝ → ℝ, IsSpaceTimeTestFunction (univ ×ˢ Iio T) ψ →
    (∫ z in cylinder Ω T, u z * fderiv ℝ ψ z (0, 1)) + (∫ z in cylinder Ω T, ut z * ψ z) =
      -∫ x in Ω, io Ω A x * ψ (x, 0)
  w2 : ∀ ψ : E 3 × ℝ → ℝ, IsSpaceTimeTestFunction (cylinder Ω T) ψ → ∀ i : Fin 3,
    ∫ z in cylinder Ω T, u z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) =
      -∫ z in cylinder Ω T, g z i * ψ z
  w3 : ∀ v : E 3 × ℝ → ℝ, IsSpaceTimeTestFunction univ v →
    ∫ z in cylinder Ω T, Lu z * v z =
      -∫ z in cylinder Ω T, ∑ i, g z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0)

section
variable [CompactSpace (closure Ω)] {c : ℝ}

omit [CompactSpace (closure Ω)] in
private theorem inner_test {α : Type} [MeasurableSpace α] {μ : Measure α} (F : Lp ℝ 2 μ) {f : α → ℝ}
    (hf : MemLp f 2 μ) : ⟪F, hf.toLp f⟫ = ∫ z, F z * f z ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]; simp [mul_comm]

omit [CompactSpace (closure Ω)] in
private theorem inner_test_vec {α : Type} [MeasurableSpace α] {μ : Measure α} (F : Lp (E 3) 2 μ)
    {f : α → E 3} (hf : MemLp f 2 μ) : ⟪F, hf.toLp f⟫ = ∫ z, ∑ i, F z i * f z i ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The set of weak solutions is closed. -/
private theorem isClosed_good (Ω : Set (E 3)) [CompactSpace (closure Ω)] (T c : ℝ) :
    IsClosed {p : (HQ Ω T × VV Ω) × (HQ Ω T × HQ Ω T × HQ Ω T ×
      Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ))) |
      Good Ω T c p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
  have e : {p : (HQ Ω T × VV Ω) × (HQ Ω T × HQ Ω T × HQ Ω T ×
      Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ))) |
      Good Ω T c p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} =
      {p | c • p.2.2.1 - p.2.2.2.1 = p.1.1} ∩
      (⋂ (ψ : E 3 × ℝ → ℝ) (_ : IsSpaceTimeTestFunction (univ ×ˢ Iio T) ψ),
        {p | (∫ z in cylinder Ω T, p.2.1 z * fderiv ℝ ψ z (0, 1)) +
          (∫ z in cylinder Ω T, p.2.2.1 z * ψ z) = -∫ x in Ω, io Ω p.1.2 x * ψ (x, 0)}) ∩
      (⋂ (ψ : E 3 × ℝ → ℝ) (_ : IsSpaceTimeTestFunction (cylinder Ω T) ψ) (i : Fin 3),
        {p | ∫ z in cylinder Ω T, p.2.1 z * fderiv ℝ ψ z (EuclideanSpace.single i 1, 0) =
          -∫ z in cylinder Ω T, p.2.2.2.2 z i * ψ z}) ∩
      (⋂ (v : E 3 × ℝ → ℝ) (_ : IsSpaceTimeTestFunction univ v),
        {p | ∫ z in cylinder Ω T, p.2.2.2.1 z * v z = -∫ z in cylinder Ω T,
          ∑ i, p.2.2.2.2 z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0)}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.eq, h.w1⟩, h.w2⟩, h.w3⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
  rw [e]
  have hD : ∀ {ψ : E 3 × ℝ → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ h : E 3 × ℝ,
      MemLp (fun z => fderiv ℝ ψ z h) 2 (volume.restrict (cylinder Ω T)) := fun h1 h2 h =>
    memLp_cc (cont_fderiv h1 h) (h2.fderiv_apply (𝕜 := ℝ) h)
  refine (((isClosed_eq (by fun_prop) (by fun_prop)).inter ?_).inter ?_).inter ?_
  · refine isClosed_iInter fun ψ => isClosed_iInter fun hψ => ?_
    have m1 := hD hψ.1 hψ.2.1 (0, 1)
    have m2 : MemLp ψ 2 (volume.restrict (cylinder Ω T)) := memLp_cc hψ.1.continuous hψ.2.1
    have m3 : MemLp (fun x => ψ (x, 0)) 2 (volume.restrict Ω) :=
      (slice_test hψ.1 hψ.2.1 0).memLp 2 _
    simp_rw [← inner_test _ m1, ← inner_test _ m2, ← inner_test _ m3]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_iInter fun ψ => isClosed_iInter fun hψ => isClosed_iInter fun i => ?_
    have m1 := hD hψ.1 hψ.2.1 (EuclideanSpace.single i 1, 0)
    have m2 : MemLp (fun z => ψ z • (bv i : E 3)) 2 (volume.restrict (cylinder Ω T)) :=
      (hψ.1.continuous.smul continuous_const).memLp_of_hasCompactSupport hψ.2.1.smul_right
    have e2 : ∀ G : Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)),
        ∫ z in cylinder Ω T, G z i * ψ z = ⟪G, m2.toLp _⟫ := fun G => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [m2.coeFn_toLp] with z hz
      rw [hz, inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
    simp_rw [← inner_test _ m1, e2]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · refine isClosed_iInter fun v => isClosed_iInter fun hv => ?_
    have m1 : MemLp v 2 (volume.restrict (cylinder Ω T)) := memLp_cc hv.1.continuous hv.2.1
    have m2 : MemLp (fun z => ∑ i, fderiv ℝ v z (EuclideanSpace.single i 1, 0) • (bv i : E 3)) 2
        (volume.restrict (cylinder Ω T)) := memLp_finsetSum _ fun i _ =>
      ((cont_fderiv hv.1 _).smul continuous_const).memLp_of_hasCompactSupport
        (hv.2.1.fderiv_apply (𝕜 := ℝ) _).smul_right
    have e2 : ∀ G : Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)),
        ∫ z in cylinder Ω T, ∑ i, G z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0) =
          ⟪G, m2.toLp _⟫ := fun G => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [m2.coeFn_toLp] with z hz
      rw [hz, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
    simp_rw [← inner_test _ m1, e2]
    exact isClosed_eq (by fun_prop) (by fun_prop)

end

end

/-! ### Separated solutions of the heat equation -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ} [CompactSpace (closure Ω)] {c : ℝ}

private theorem Good.zero : Good Ω T c 0 0 0 0 0 0 := by
  have h0 : ∀ {F : Type} [NormedAddCommGroup F] {α : Type} [MeasurableSpace α] {μ : Measure α},
      ((0 : Lp F 2 μ) : α → F) =ᵐ[μ] 0 := fun {F} _ {α} _ {μ} => Lp.coeFn_zero F 2 μ
  have z1 : ∀ {f : E 3 × ℝ → ℝ}, ∫ z in cylinder Ω T, (0 : HQ Ω T) z * f z = 0 := fun {f} => by
    rw [integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [h0 (F := ℝ)] with z hz; rw [hz]; simp)]
    simp
  refine ⟨by simp, fun ψ hψ => ?_, fun ψ hψ i => ?_, fun v hv => ?_⟩
  · rw [z1, z1, map_zero, integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [h0 (F := ℝ) (μ := volume.restrict Ω)] with z hz; rw [hz]; simp)]
    simp
  · rw [z1, integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [h0 (F := E 3)] with z hz; rw [hz]; simp)]
    simp
  · rw [z1, integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [h0 (F := E 3)] with z hz; rw [hz]; simp)]
    simp

private theorem Good.add {f f' u u' ut ut' Lu Lu' : HQ Ω T} {A A' : VV Ω}
    {g g' : Lp (E 3) 2 (volume.restrict (cylinder Ω T))} (h : Good Ω T c f A u ut Lu g)
    (h' : Good Ω T c f' A' u' ut' Lu' g') :
    Good Ω T c (f + f') (A + A') (u + u') (ut + ut') (Lu + Lu') (g + g') := by
  have a1 : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} (F G : Lp ℝ 2 μ) {φ : α → ℝ},
      MemLp φ 2 μ → ∫ z, (F + G) z * φ z ∂μ = (∫ z, F z * φ z ∂μ) + ∫ z, G z * φ z ∂μ :=
    fun F G φ hφ => by
      rw [← integral_add (int_mul (Lp.memLp F) hφ) (int_mul (Lp.memLp G) hφ)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add F G] with z hz
      rw [hz, Pi.add_apply]; ring
  have mg : ∀ (G : Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ))) (i : Fin 3),
      MemLp (fun z => G z i) 2 (volume.restrict (cylinder Ω T)) := fun G i => by
    have := (Lp.memLp G).inner_const (𝕜 := ℝ) (bv i)
    refine this.ae_eq (ae_of_all _ fun z => ?_)
    simp only; rw [EuclideanSpace.inner_single_right]; simp
  have hD : ∀ {ψ : E 3 × ℝ → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ h : E 3 × ℝ,
      MemLp (fun z => fderiv ℝ ψ z h) 2 (volume.restrict (cylinder Ω T)) := fun h1 h2 h =>
    memLp_cc (cont_fderiv h1 h) (h2.fderiv_apply (𝕜 := ℝ) h)
  refine ⟨?_, fun ψ hψ => ?_, fun ψ hψ i => ?_, fun v hv => ?_⟩
  · rw [← h.eq, ← h'.eq, smul_add]; abel
  · rw [a1 _ _ (hD hψ.1 hψ.2.1 _), a1 _ _ (memLp_cc hψ.1.continuous hψ.2.1), map_add,
      a1 _ _ ((slice_test hψ.1 hψ.2.1 0).memLp 2 _)]
    linarith [h.w1 ψ hψ, h'.w1 ψ hψ]
  · have mψ : MemLp ψ 2 (volume.restrict (cylinder Ω T)) := memLp_cc hψ.1.continuous hψ.2.1
    have e : ∫ z in cylinder Ω T, (g + g') z i * ψ z =
        (∫ z in cylinder Ω T, g z i * ψ z) + ∫ z in cylinder Ω T, g' z i * ψ z := by
      rw [← integral_add (int_mul (mg g i) mψ) (int_mul (mg g' i) mψ)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add g g'] with z hz
      rw [hz]; simp; ring
    rw [a1 _ _ (hD hψ.1 hψ.2.1 _), e, h.w2 ψ hψ i, h'.w2 ψ hψ i]; ring
  · have e : ∫ z in cylinder Ω T, ∑ i, (g + g') z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0) =
        (∫ z in cylinder Ω T, ∑ i, g z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0)) +
        ∫ z in cylinder Ω T, ∑ i, g' z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0) := by
      rw [← integral_add (integrable_finsetSum _ fun i _ => int_mul (mg g i) (hD hv.1 hv.2.1 _))
        (integrable_finsetSum _ fun i _ => int_mul (mg g' i) (hD hv.1 hv.2.1 _))]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add g g'] with z hz
      rw [hz, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [a1 _ _ (memLp_cc hv.1.continuous hv.2.1), e, h.w3 v hv, h'.w3 v hv]; ring

omit [CompactSpace (closure Ω)] in
private theorem tL_coe {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ → ℝ}
    (hη : Continuous η) (v : Lp F 2 (volume.restrict Ω)) :
    tL T hη v =ᵐ[volume.restrict (cylinder Ω T)] fun z : E 3 × ℝ => η z.2 • v z.1 :=
  (memLp_tc hη T (Lp.memLp v)).coeFn_toLp

omit [CompactSpace (closure Ω)] in
private theorem tL_smul_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {η : ℝ → ℝ}
    (hη : Continuous η) (r : ℝ) (v : Lp F 2 (volume.restrict Ω)) :
    tL T hη (r • v) = r • tL T hη v := by
  apply Lp.ext
  have h1 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)),
      (r • v) z.1 = r • v z.1 := by
    rw [muQ]
    exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω)
      (ν := volume.restrict (Ioo 0 T))).ae (Lp.coeFn_smul r v)
  filter_upwards [tL_coe (T := T) hη (r • v), tL_coe (T := T) hη v,
    Lp.coeFn_smul r (tL T hη v), h1] with z a1 a2 a3 a4
  rw [a1, a3, Pi.smul_apply, a2, a4, smul_comm]

set_option maxHeartbeats 600000 in
-- three weak identities are checked in one structure
/-- Separated solutions `y(t) V(x)`, for `V` with Neumann Laplacian `LV`. -/
private theorem Good.tensor (hT : 0 < T) (V : VV Ω) (LV : HO Ω)
    (hV : ∀ W : VV Ω, ⟪gd Ω V, gd Ω W⟫ = -⟪LV, io Ω W⟫) {y y' : ℝ → ℝ} (cy : Continuous y)
    (cy' : Continuous y') (hyd : ∀ t, HasDerivAt y (y' t) t) :
    Good Ω T c (c • tL T cy' (io Ω V) - tL T cy LV) (y 0 • V) (tL T cy (io Ω V))
      (tL T cy' (io Ω V)) (tL T cy LV) (tL T cy (gd Ω V)) := by
  have mt : ∀ {η : ℝ → ℝ} (hη : Continuous η) (w : HO Ω),
      MemLp (fun z : E 3 × ℝ => η z.2 * w z.1) 2 (volume.restrict (cylinder Ω T)) :=
        fun hη w => memLp_tc hη T (Lp.memLp w)
  have it : ∀ {η : ℝ → ℝ} (hη : Continuous η) (w : HO Ω) (φ : E 3 × ℝ → ℝ),
      ∫ z in cylinder Ω T, tL T hη w z * φ z =
        ∫ z in cylinder Ω T, η z.2 * w z.1 * φ z := fun hη w φ => by
    refine integral_congr_ae ?_
    filter_upwards [tL_coe hη w] with z hz
    rw [hz]; rfl
  have hD : ∀ {ψ : E 3 × ℝ → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ h : E 3 × ℝ,
      MemLp (fun z => fderiv ℝ ψ z h) 2 (volume.restrict (cylinder Ω T)) := fun h1 h2 h =>
    memLp_cc (cont_fderiv h1 h) (h2.fderiv_apply (𝕜 := ℝ) h)
  refine ⟨rfl, fun ψ hψ => ?_, fun ψ hψ i => ?_, fun v hv => ?_⟩
  · rw [it cy, it cy']
    have mψ : MemLp ψ 2 (volume.restrict (cylinder Ω T)) := memLp_cc hψ.1.continuous hψ.2.1
    have i1 := int_mul (mt cy (io Ω V)) (hD hψ.1 hψ.2.1 (0, 1))
    have i2 := int_mul (mt cy' (io Ω V)) mψ
    rw [← integral_add i1 i2]
    have i3 := i1.add i2
    rw [muQ] at i3 ⊢
    have i3' : Integrable (fun z : E 3 × ℝ => y z.2 * io Ω V z.1 * fderiv ℝ ψ z (0, 1) +
      y' z.2 * io Ω V z.1 * ψ z) ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := i3
    rw [integral_prod _ i3']
    have hx : ∀ x, ∫ t in Ioo 0 T, (y t * io Ω V x * fderiv ℝ ψ (x, t) (0, 1) +
        y' t * io Ω V x * ψ (x, t)) = -(y 0 * io Ω V x * ψ (x, 0)) := by
      intro x
      have hd : ∀ t, HasDerivAt (fun t => io Ω V x * (y t * ψ (x, t)))
          (y t * io Ω V x * fderiv ℝ ψ (x, t) (0, 1) + y' t * io Ω V x * ψ (x, t)) t := fun t => by
        have := ((hyd t).mul (slice_time hψ.1 x t)).const_mul
          (io Ω V x)
        refine this.congr_deriv ?_
        ring
      have hcc : Continuous fun t => y t * io Ω V x * fderiv ℝ ψ (x, t) (0, 1) +
          y' t * io Ω V x * ψ (x, t) := by
        have c1 : Continuous fun t : ℝ => fderiv ℝ ψ (x, t) (0, 1) :=
          (cont_fderiv hψ.1 (0, 1)).comp (by fun_prop)
        have c2 : Continuous fun t : ℝ => ψ (x, t) := hψ.1.continuous.comp (by fun_prop)
        exact ((cy.mul continuous_const).mul c1).add ((cy'.mul continuous_const).mul c2)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun t _ => hd t)
        (hcc.intervalIntegrable _ _)
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at this
      rw [this, image_eq_zero_of_notMem_tsupport (x := (x, T)) fun h =>
        lt_irrefl T (hψ.2.2 h).2]
      ring
    simp_rw [hx]
    rw [integral_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (y 0) (io Ω V)] with x h1
    rw [map_smul, h1]; rfl
  · rw [it cy]
    have e1 : ∫ z in cylinder Ω T, tL T cy (gd Ω V) z i * ψ z =
        ∫ z in cylinder Ω T, ⟪y z.2 • gd Ω V z.1, ψ z • (bv i : E 3)⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [tL_coe cy (gd Ω V)] with z hz
      rw [hz, inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
    have m2 : MemLp (fun z => ψ z • (bv i : E 3)) 2 (volume.restrict (cylinder Ω T)) :=
      (hψ.1.continuous.smul continuous_const).memLp_of_hasCompactSupport hψ.2.1.smul_right
    have i1 := int_mul (mt cy (io Ω V)) (hD hψ.1 hψ.2.1 (EuclideanSpace.single i 1, 0))
    have i2 := integrable_inner_of_memLp (memLp_tc cy T (Lp.memLp (gd Ω V))) m2
    rw [e1]
    rw [muQ] at i1 i2 ⊢
    rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
    congr 1 with t
    have hs : TG Ω (fun x => ψ (x, t)) :=
      ⟨slice_test hψ.1 hψ.2.1 t, slice_tsupport hψ.2.2 hψ.2.1 t⟩
    have h1 := VV_WD V (bv i) _ hs
    simp_rw [slice_grad hψ.1] at h1
    have h2 : ∫ x in Ω, y t * io Ω V x * fderiv ℝ ψ (x, t) (EuclideanSpace.single i 1, 0) =
        y t * ∫ x in Ω, io Ω V x * fderiv ℝ ψ (x, t) (bv i, 0) := by
      rw [← integral_const_mul]; congr 1 with x; ring
    have h3 : ∫ x in Ω, ⟪y t • gd Ω V x, ψ (x, t) • (bv i : E 3)⟫ =
        y t * ∫ x in Ω, ⟪gd Ω V x, bv i⟫ * ψ (x, t) := by
      rw [← integral_const_mul]; congr 1 with x
      rw [real_inner_smul_left, inner_smul_right]; ring
    rw [h2, h3, h1]; ring
  · have m1 : MemLp v 2 (volume.restrict (cylinder Ω T)) := memLp_cc hv.1.continuous hv.2.1
    have m2 : MemLp (fun z => ∑ i, fderiv ℝ v z (EuclideanSpace.single i 1, 0) • (bv i : E 3)) 2
        (volume.restrict (cylinder Ω T)) := memLp_finsetSum _ fun i _ =>
      ((cont_fderiv hv.1 _).smul continuous_const).memLp_of_hasCompactSupport
        (hv.2.1.fderiv_apply (𝕜 := ℝ) _).smul_right
    have e1 : ∫ z in cylinder Ω T, ∑ i, tL T cy (gd Ω V) z i *
        fderiv ℝ v z (EuclideanSpace.single i 1, 0) = ∫ z in cylinder Ω T,
          ⟪y z.2 • gd Ω V z.1,
            ∑ i, fderiv ℝ v z (EuclideanSpace.single i 1, 0) • (bv i : E 3)⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [tL_coe cy (gd Ω V)] with z hz
      rw [hz, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
    have i1 := int_mul (mt cy LV) m1
    have i2 := integrable_inner_of_memLp (memLp_tc cy T (Lp.memLp (gd Ω V))) m2
    rw [it cy, e1]
    rw [muQ] at i1 i2 ⊢
    rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
    congr 1 with t
    have hs := slice_test hv.1 hv.2.1 t
    have h1 := hV (tV _ hs)
    rw [io_tV, gd_tV, inner_test, L2.inner_def] at h1
    have h2 : ∫ x in Ω, ⟪gd Ω V x, (hs.grad_memLp 2 (volume.restrict Ω)).toLp _ x⟫ =
        ∫ x in Ω, ⟪gd Ω V x,
          ∑ i, fderiv ℝ v (x, t) (EuclideanSpace.single i 1, 0) • (bv i : E 3)⟫ := by
      refine integral_congr_ae ?_
      filter_upwards [(hs.grad_memLp 2 (volume.restrict Ω)).coeFn_toLp] with x hx
      rw [hx]
      congr 1
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (∇ (fun x => v (x, t)) x)
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, ← slice_grad hv.1 x t (EuclideanSpace.single i 1),
        EuclideanSpace.inner_single_right]
      simp
    rw [h2] at h1
    have h3 : ∫ x in Ω, ⟪y t • gd Ω V x,
        ∑ i, fderiv ℝ v (x, t) (EuclideanSpace.single i 1, 0) • (bv i : E 3)⟫ =
        y t * ∫ x in Ω, ⟪gd Ω V x,
          ∑ i, fderiv ℝ v (x, t) (EuclideanSpace.single i 1, 0) • (bv i : E 3)⟫ := by
      rw [← integral_const_mul]; congr 1 with x; rw [real_inner_smul_left]
    have h4 : ∫ x in Ω, y t * LV x * v (x, t) = y t * ∫ x in Ω, LV x * v (x, t) := by
      rw [← integral_const_mul]; congr 1 with x; ring
    simp only
    rw [h3, h4, h1]; ring

private theorem Good.cast {f f' : HQ Ω T} {A A' : VV Ω} {u u' ut ut' Lu Lu' : HQ Ω T}
    {g : Lp (E 3) 2 (volume.restrict (cylinder Ω T))} (h : Good Ω T c f A u ut Lu g) (h1 : f = f')
    (h2 : A = A') (h3 : u = u') (h4 : ut = ut') (h5 : Lu = Lu') :
    Good Ω T c f' A' u' ut' Lu' g := by
  subst h1 h2 h3 h4 h5; exact h

omit [CompactSpace (closure Ω)] in
private theorem single_eq (hc : 0 < c) (l : ℝ) (θ : C(ℝ, ℝ)) (a : ℝ) (v : HO Ω) :
    c • tL T (ysol'_cont (c := c) (m := l) θ a) v -
      tL T (ysol_cont (c := c) (m := l) θ a) (-l • v) = tL T θ.continuous v := by
  have cy := ysol_cont (c := c) (m := l) θ a
  have cy' := ysol'_cont (c := c) (m := l) θ a
  rw [tL_smul_right, neg_smul, sub_neg_eq_add,
    tL_add (T := T) (η := fun t => c * ysol' c l θ a t)
      (η' := fun t => l * ysol c l θ a t) (by fun_prop)
      (by fun_prop) θ.continuous (fun t => by simp only [ysol']; field_simp; ring),
    tL_smul cy' (by fun_prop) c (fun _ => rfl), tL_smul cy (by fun_prop) l (fun _ => rfl)]

/-- The elementary solutions. -/
private theorem Good.single (S : NS Ω) (hT : 0 < T) (hc : 0 < c) (k : S.κ) (θ : C(ℝ, ℝ)) (a : ℝ) :
    Good Ω T c (tL T θ.continuous (S.e k)) (a • S.Ek k)
      (tL T (ysol_cont (c := c) (m := S.l k) θ a) (S.e k))
      (tL T (ysol'_cont (c := c) (m := S.l k) θ a) (S.e k))
      (-(S.l k) • tL T (ysol_cont (c := c) (m := S.l k) θ a) (S.e k))
      (tL T (ysol_cont (c := c) (m := S.l k) θ a) (gd Ω (S.Ek k))) := by
  have cy := ysol_cont (c := c) (m := S.l k) θ a
  have cy' := ysol'_cont (c := c) (m := S.l k) θ a
  have h := Good.tensor (c := c) hT (S.Ek k) (-(S.l k) • S.e k)
    (fun W => (S.weak k W).trans (by rw [real_inner_smul_left]; ring)) cy cy' (ysol_deriv θ a)
  have e1 := S.ioE k
  refine h.cast ?_ (congrArg (fun r : ℝ => r • S.Ek k) (ysol_zero θ a))
    (congrArg (fun v => tL T cy v) e1) (congrArg (fun v => tL T cy' v) e1)
    (tL_smul_right cy _ _)
  exact (congrArg (fun v => c • tL T cy' v - tL T cy (-(S.l k) • S.e k)) e1).trans
    (single_eq hc (S.l k) θ a (S.e k))

end

/-! ### Existence for the Neumann heat equation -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ} [CompactSpace (closure Ω)] {c : ℝ}

/-- Finite combinations of tensors `θ ⊗ e k` are dense. -/
private theorem dense_tL (S : NS Ω) (T : ℝ) :
    Dense ((Submodule.span ℝ (range fun p : C(ℝ, ℝ) × S.κ => tL T p.1.continuous (S.e p.2)) :
      Submodule ℝ (HQ Ω T)) : Set (HQ Ω T)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro h hh
  have hm := Lp.memLp h
  have key : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ⟪S.e k, sl Ω h t⟫ = 0 := by
    intro k
    have hi := integrable_inner_sl hm (S.e k)
    have : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → ⟪S.e k, sl Ω h t⟫ = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (locallyIntegrableOn_of_locallyIntegrable_restrict hi.locallyIntegrable) ?_
      intro θ hθ hθc hθs
      obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθc
      have h1 := (Submodule.mem_orthogonal _ _).1 hh (tL T (⟨θ, hθ.continuous⟩ : C(ℝ, ℝ)).continuous
        (S.e k)) (Submodule.subset_span ⟨(⟨θ, hθ.continuous⟩, k), rfl⟩)
      have h2 : ⟪tL T (⟨θ, hθ.continuous⟩ : C(ℝ, ℝ)).continuous (S.e k), h⟫ =
          ∫ z in cylinder Ω T, h z * (θ z.2 * S.e k z.1) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [tL_coe (T := T) (⟨θ, hθ.continuous⟩ : C(ℝ, ℝ)).continuous (S.e k)] with z hz
        rw [hz]; simp
      rw [h2, integral_sl hm (S.e k) hθ.continuous.aestronglyMeasurable hC] at h1
      rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => ht (hθs h'), zero_smul]]
      congr 1 with t; simp [mul_comm]
    exact (ae_restrict_iff' measurableSet_Ioo).2 this
  have := S.cκ
  have hz : MemLp (fun _ : E 3 × ℝ => (0 : ℝ)) 2 (volume.restrict (cylinder Ω T)) := MemLp.zero
  have h0 : h =ᵐ[volume.restrict (cylinder Ω T)] fun _ => 0 := by
    refine ae_eq_of_sl hm hz ?_
    filter_upwards [ae_all_iff.2 key] with t ht
    refine basis_ext (b := S.e) fun k => ?_
    have hz' : MemLp (fun _ : E 3 => (0 : ℝ)) 2 (volume.restrict Ω) := MemLp.zero
    rw [ht k, inner_sl (S.e k) (F := fun _ => 0) hz']; simp
  rw [Submodule.mem_bot]
  exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)

omit [CompactSpace (closure Ω)] in
private theorem gd_eq_zero (hΩ : IsOpen Ω) {W : VV Ω} (h : io Ω W = 0) : W = 0 := by
  refine VV_ext (h.trans (map_zero _).symm) ?_
  rw [map_zero]
  apply Lp.ext
  have hw : ∀ i, ∀ᵐ x ∂(volume.restrict Ω), ⟪gd Ω W x, bv i⟫ = 0 := by
    intro i
    have hm : MemLp (fun x => ⟪gd Ω W x, bv i⟫) 2 (volume.restrict Ω) :=
      (Lp.memLp (gd Ω W)).inner_const _
    refine (ae_restrict_iff' hΩ.measurableSet).2 ?_
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (locInt hm) fun η hη hηc hηs => ?_
    have h1 := VV_WD W (bv i) η ⟨⟨hη, hηc⟩, hηs⟩
    rw [h, integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx; rw [hx]; simp)] at h1
    simp only [integral_zero] at h1
    have h2 : ∫ x in Ω, ⟪gd Ω W x, bv i⟫ * η x = 0 := by linarith
    rw [← h2, setIntegral_eq_of_TG hηs]; simp [mul_comm]
  filter_upwards [ae_all_iff.2 hw, Lp.coeFn_zero (E 3) 2 (volume.restrict Ω)] with x h1 h2
  rw [h2]
  ext i
  have := h1 i
  rw [EuclideanSpace.inner_single_right] at this
  simpa using this

private theorem inner_Ek (S : NS Ω) (k : S.κ) (W : VV Ω) :
    ⟪S.Ek k, W⟫ = (1 + S.l k) * ⟪S.e k, io Ω W⟫ :=
  (inner_VV _ _).trans ((congrArg₂ (· + ·) (congrArg (fun z => ⟪z, io Ω W⟫) (S.ioE k))
    (S.weak k W)).trans (by ring))

/-- Finite combinations of eigenfunctions are dense in the energy space. -/
private theorem dense_Ek (S : NS Ω) (hΩ : IsOpen Ω) :
    Dense ((Submodule.span ℝ (range S.Ek) : Submodule ℝ (VV Ω)) : Set (VV Ω)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro W hW
  rw [Submodule.mem_bot]
  refine gd_eq_zero hΩ (basis_ext (b := S.e) fun k => ?_)
  have h1 := (Submodule.mem_orthogonal _ _).1 hW _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [inner_Ek] at h1
  rw [inner_zero_right]
  exact (mul_eq_zero.1 h1).resolve_left (by linarith [S.l0 k])

/-- Data map. -/
private noncomputable def DD (S : NS Ω) (T : ℝ) (k : S.κ) : C(ℝ, ℝ) × ℝ →ₗ[ℝ] HQ Ω T × VV Ω where
  toFun p := (tL T p.1.continuous (S.e k), p.2 • S.Ek k)
  map_add' p q := Prod.ext (tL_add p.1.continuous q.1.continuous (p.1 + q.1).continuous
    (fun _ => rfl) (S.e k)) (add_smul _ _ _)
  map_smul' r p := Prod.ext (tL_smul p.1.continuous (r • p.1).continuous r (fun _ => rfl) (S.e k))
    (mul_smul _ _ _)

/-- Solution map. -/
private noncomputable def RR (S : NS Ω) (T c : ℝ) (k : S.κ) :
    C(ℝ, ℝ) × ℝ →ₗ[ℝ] HQ Ω T × HQ Ω T × HQ Ω T ×
    Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)) where
  toFun p := (tL T (ysol_cont (c := c) (m := S.l k) p.1 p.2) (S.e k),
    tL T (ysol'_cont (c := c) (m := S.l k) p.1 p.2) (S.e k),
    -(S.l k) • tL T (ysol_cont (c := c) (m := S.l k) p.1 p.2) (S.e k),
    tL T (ysol_cont (c := c) (m := S.l k) p.1 p.2) (gd Ω (S.Ek k)))
  map_add' p q := by
    have h1 := tL_add (T := T) (ysol_cont (c := c) (m := S.l k) p.1 p.2)
      (ysol_cont (c := c) (m := S.l k) q.1 q.2) (ysol_cont (c := c) (m := S.l k) (p.1 + q.1)
        (p.2 + q.2)) (ysol_add _ _ _ _) (S.e k)
    refine Prod.ext h1 (Prod.ext (tL_add (ysol'_cont p.1 p.2) (ysol'_cont q.1 q.2)
      (ysol'_cont (p.1 + q.1) (p.2 + q.2)) (ysol'_add _ _ _ _) _) (Prod.ext ?_
      (tL_add (ysol_cont p.1 p.2) (ysol_cont q.1 q.2) (ysol_cont (p.1 + q.1) (p.2 + q.2))
        (ysol_add _ _ _ _) _)))
    change -(S.l k) • tL T (ysol_cont (c := c) (m := S.l k) (p.1 + q.1) (p.2 + q.2)) (S.e k) = _
    rw [h1, smul_add]; rfl
  map_smul' r p := by
    have h1 := tL_smul (T := T) (ysol_cont (c := c) (m := S.l k) p.1 p.2)
      (ysol_cont (c := c) (m := S.l k) (r • p.1) (r • p.2)) r (ysol_smul r _ _) (S.e k)
    refine Prod.ext h1 (Prod.ext (tL_smul (ysol'_cont p.1 p.2) (ysol'_cont (r • p.1) (r • p.2)) r
      (ysol'_smul r _ _) _) (Prod.ext ?_
      (tL_smul (ysol_cont p.1 p.2) (ysol_cont (r • p.1) (r • p.2)) r (ysol_smul r _ _) _)))
    change -(S.l k) • tL T (ysol_cont (c := c) (m := S.l k) (r • p.1) (r • p.2)) (S.e k) = _
    rw [h1, smul_comm]; rfl

private theorem arith_bounds {f A u ut Lu g c T N : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hf : f ≤ N ^ 2) (hA : A ≤ N ^ 2) (hut0 : 0 ≤ ut) (hLu0 : 0 ≤ Lu)
    (h1 : c ^ 2 * ut + Lu ≤ f + c * A)
    (h2 : u ≤ 2 * T * A + 2 * T ^ 2 * ut) (h3 : 2 * g ≤ u + Lu) :
    let C := 1 + (1 + c) / c ^ 2 + (1 + c) + 2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2)
    u ≤ C * N ^ 2 ∧ ut ≤ C * N ^ 2 ∧ Lu ≤ C * N ^ 2 ∧ g ≤ C * N ^ 2 := by
  intro C
  have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
  have hc2 : 0 < c ^ 2 := by positivity
  have k1 : f + c * A ≤ (1 + c) * N ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hA hc.le]
  have q0 : 0 ≤ (1 + c) / c ^ 2 := by positivity
  have k2 : ut ≤ (1 + c) / c ^ 2 * N ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc2]; nlinarith
  have k3 : Lu ≤ (1 + c) * N ^ 2 := by nlinarith
  have k4 : u ≤ (2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2)) * N ^ 2 := by
    have a1 : 2 * T * A ≤ 2 * T * N ^ 2 := mul_le_mul_of_nonneg_left hA (by positivity)
    have a2 : 2 * T ^ 2 * ut ≤ 2 * T ^ 2 * ((1 + c) / c ^ 2 * N ^ 2) :=
      mul_le_mul_of_nonneg_left k2 (by positivity)
    nlinarith
  have b1 : 0 ≤ (1 + c) / c ^ 2 * N ^ 2 := mul_nonneg q0 hN2
  have b2 : 0 ≤ (1 + c) * N ^ 2 := by positivity
  have b3 : 0 ≤ (2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2)) * N ^ 2 := by positivity
  have hC : C * N ^ 2 = N ^ 2 + (1 + c) / c ^ 2 * N ^ 2 + (1 + c) * N ^ 2 +
      (2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2)) * N ^ 2 := by simp only [C]; ring
  rw [hC]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Data map on finite expansions. -/
private noncomputable def DL (S : NS Ω) (T : ℝ) : (S.κ →₀ C(ℝ, ℝ) × ℝ) →ₗ[ℝ] HQ Ω T × VV Ω :=
  Finsupp.lsum ℝ (DD S T)

/-- Solution map on finite expansions. -/
private noncomputable def RL (S : NS Ω) (T c : ℝ) :
    (S.κ →₀ C(ℝ, ℝ) × ℝ) →ₗ[ℝ] HQ Ω T × HQ Ω T × HQ Ω T ×
    Lp (E 3) 2 (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)) := Finsupp.lsum ℝ (RR S T c)

private theorem DL_single (S : NS Ω) (k : S.κ) (p : C(ℝ, ℝ) × ℝ) :
    DL S T (Finsupp.single k p) = DD S T k p := Finsupp.lsum_single ℝ (DD S T) k p

private theorem RL_single (S : NS Ω) (k : S.κ) (p : C(ℝ, ℝ) × ℝ) :
    RL S T c (Finsupp.single k p) = RR S T c k p := Finsupp.lsum_single ℝ (RR S T c) k p

private theorem DL_eq (S : NS Ω) (x : S.κ →₀ C(ℝ, ℝ) × ℝ) :
    DL S T x = ∑ k ∈ x.support, DD S T k (x k) := by
  rw [DL, Finsupp.lsum_apply]; rfl

private theorem RL_eq (S : NS Ω) (x : S.κ →₀ C(ℝ, ℝ) × ℝ) :
    RL S T c x = ∑ k ∈ x.support, RR S T c k (x k) := by
  rw [RL, Finsupp.lsum_apply]; rfl

section norms
variable (S : NS Ω) (x : S.κ →₀ C(ℝ, ℝ) × ℝ)

private theorem NS.en (k : S.κ) : ‖S.e k‖ = 1 := S.e.orthonormal.1 k

private theorem NS.eo (j k : S.κ) (h : j ≠ k) : ⟪S.e j, S.e k⟫ = 0 := S.e.orthonormal.2 h

private theorem NS.gg (j k : S.κ) : ⟪gd Ω (S.Ek j), gd Ω (S.Ek k)⟫ = S.l j * ⟪S.e j, S.e k⟫ :=
  (S.weak j (S.Ek k)).trans (by rw [S.ioE])

private theorem NS.gn (k : S.κ) : ‖gd Ω (S.Ek k)‖ ^ 2 = S.l k :=
  (real_inner_self_eq_norm_sq _).symm.trans ((S.gg k k).trans (by
    rw [real_inner_self_eq_norm_sq, S.en]; ring))

private theorem norm_DL1 : ‖(DL S T x).1‖ ^ 2 = ∑ k ∈ x.support, ∫ t in Ioo 0 T, (x k).1 t ^ 2 := by
  rw [DL_eq, Prod.fst_sum]
  refine (norm_sq_sum_tL _ (fun k => (x k).1.continuous) (fun k => S.e k) S.eo).trans ?_
  exact Finset.sum_congr rfl fun k _ => by rw [S.en]; ring

private theorem norm_sq_sum_orth {H κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset κ) (a : κ → ℝ) (v : κ → H) (ho : ∀ j k, j ≠ k → ⟪v j, v k⟫ = 0) :
    ‖∑ k ∈ s, a k • v k‖ ^ 2 = ∑ k ∈ s, ‖v k‖ ^ 2 * a k ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum, Finset.sum_eq_single k]
  · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  · intro j _ hj
    rw [real_inner_smul_left, inner_smul_right, ho k j hj.symm]; ring
  · intro h; exact absurd hk h

private theorem NS.Eo (j k : S.κ) (h : j ≠ k) : ⟪S.Ek j, S.Ek k⟫ = 0 :=
  (inner_Ek S j (S.Ek k)).trans (by rw [S.ioE, S.eo j k h, mul_zero])

private theorem NS.En (k : S.κ) : ‖S.Ek k‖ ^ 2 = 1 + S.l k :=
  (real_inner_self_eq_norm_sq _).symm.trans ((inner_Ek S k (S.Ek k)).trans (by
    rw [S.ioE, real_inner_self_eq_norm_sq, S.en]; ring))

private theorem norm_DL2 : ‖(DL S T x).2‖ ^ 2 = ∑ k ∈ x.support, (1 + S.l k) * (x k).2 ^ 2 := by
  rw [DL_eq, Prod.snd_sum]
  refine (norm_sq_sum_orth _ (fun k => (x k).2) S.Ek S.Eo).trans ?_
  exact Finset.sum_congr rfl fun k _ => by rw [S.En]

private theorem norm_RL1 : ‖(RL S T c x).1‖ ^ 2 =
    ∑ k ∈ x.support, ∫ t in Ioo 0 T, ysol c (S.l k) (x k).1 (x k).2 t ^ 2 := by
  rw [RL_eq, Prod.fst_sum]
  refine (norm_sq_sum_tL _ (fun k => ysol_cont (c := c) (m := S.l k) (x k).1 (x k).2)
    (fun k => S.e k) S.eo).trans ?_
  exact Finset.sum_congr rfl fun k _ => by rw [S.en]; ring

private theorem norm_RL2 : ‖(RL S T c x).2.1‖ ^ 2 =
    ∑ k ∈ x.support, ∫ t in Ioo 0 T, ysol' c (S.l k) (x k).1 (x k).2 t ^ 2 := by
  rw [RL_eq, Prod.snd_sum, Prod.fst_sum]
  refine (norm_sq_sum_tL _ (fun k => ysol'_cont (c := c) (m := S.l k) (x k).1 (x k).2)
    (fun k => S.e k) S.eo).trans ?_
  exact Finset.sum_congr rfl fun k _ => by rw [S.en]; ring

private theorem norm_RL3 : ‖(RL S T c x).2.2.1‖ ^ 2 = ∑ k ∈ x.support,
    S.l k ^ 2 * ∫ t in Ioo 0 T, ysol c (S.l k) (x k).1 (x k).2 t ^ 2 := by
  rw [RL_eq, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum]
  have e1 : ∑ k ∈ x.support, (RR S T c k (x k)).2.2.1 = ∑ k ∈ x.support, tL T
      ((ysol_cont (c := c) (m := S.l k) (x k).1 (x k).2).const_mul (-(S.l k))) (S.e k) :=
    Finset.sum_congr rfl fun k _ => (tL_smul
      (ysol_cont (c := c) (m := S.l k) (x k).1 (x k).2)
      ((ysol_cont (c := c) (m := S.l k) (x k).1 (x k).2).const_mul (-(S.l k)))
      (-(S.l k)) (fun _ => rfl) (S.e k)).symm
  rw [e1]
  refine (norm_sq_sum_tL _ (fun k => (ysol_cont (c := c) (m := S.l k) (x k).1
    (x k).2).const_mul (-(S.l k))) (fun k => S.e k) S.eo).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [S.en, one_pow, mul_one, ← integral_const_mul]
  congr 1 with t; ring

private theorem norm_RL4 : ‖(RL S T c x).2.2.2‖ ^ 2 = ∑ k ∈ x.support,
    S.l k * ∫ t in Ioo 0 T, ysol c (S.l k) (x k).1 (x k).2 t ^ 2 := by
  rw [RL_eq, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum]
  refine (norm_sq_sum_tL _ (fun k => ysol_cont (c := c) (m := S.l k) (x k).1 (x k).2)
    (fun k => gd Ω (S.Ek k)) (fun j k h => by rw [S.gg, S.eo j k h, mul_zero])).trans ?_
  exact Finset.sum_congr rfl fun k _ => by rw [S.gn]; ring

private theorem arith_g (l I : ℝ) (h : 0 ≤ I) : 2 * (l * I) ≤ I + l ^ 2 * I := by
  nlinarith [mul_nonneg (sq_nonneg (l - 1)) h]

private theorem arith_max {a₁ a₂ a₃ a₄ d₁ d₂ N c : ℝ} (hc : 0 < c) (hT : 0 < T) (hN : 0 ≤ N)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (h₃ : d₁ ≤ N) (h₄ : d₂ ≤ N)
    (i1 : c ^ 2 * a₂ ^ 2 + a₃ ^ 2 ≤ d₁ ^ 2 + c * d₂ ^ 2)
    (i2 : a₁ ^ 2 ≤ 2 * T * d₂ ^ 2 + 2 * T ^ 2 * a₂ ^ 2) (i3 : 2 * a₄ ^ 2 ≤ a₁ ^ 2 + a₃ ^ 2) :
    max a₁ (max a₂ (max a₃ a₄)) ≤
      √(1 + (1 + c) / c ^ 2 + (1 + c) + 2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2)) * N := by
  obtain ⟨j1, j2, j3, j4⟩ := arith_bounds hc hT (pow_le_pow_left₀ h₁ h₃ 2)
    (pow_le_pow_left₀ h₂ h₄ 2) (sq_nonneg _) (sq_nonneg _) i1 i2 i3
  have hC0 : 0 ≤ 1 + (1 + c) / c ^ 2 + (1 + c) + 2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2) := by
    positivity
  have hroot : ∀ a : ℝ, a ^ 2 ≤ (1 + (1 + c) / c ^ 2 + (1 + c) + 2 * T +
      2 * T ^ 2 * ((1 + c) / c ^ 2)) * N ^ 2 → a ≤ √(1 + (1 + c) / c ^ 2 + (1 + c) + 2 * T +
      2 * T ^ 2 * ((1 + c) / c ^ 2)) * N := fun a ha => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hC0]; exact ha
  exact max_le (hroot _ j1) (max_le (hroot _ j2) (max_le (hroot _ j3) (hroot _ j4)))

private theorem bound_RL (hT : 0 < T) (hc : 0 < c) : ‖RL S T c x‖ ≤
    √(1 + (1 + c) / c ^ 2 + (1 + c) + 2 * T + 2 * T ^ 2 * ((1 + c) / c ^ 2)) * ‖DL S T x‖ := by
  have i1 : c ^ 2 * ‖(RL S T c x).2.1‖ ^ 2 + ‖(RL S T c x).2.2.1‖ ^ 2 ≤
      ‖(DL S T x).1‖ ^ 2 + c * ‖(DL S T x).2‖ ^ 2 := by
    rw [norm_DL1, norm_DL2, norm_RL2, norm_RL3, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (ysol_energy hc (S.l0 k) hT (x k).1 (x k).2).trans ?_
    have : 0 ≤ c * (x k).2 ^ 2 := by positivity
    linarith
  have i2 : ‖(RL S T c x).1‖ ^ 2 ≤
      2 * T * ‖(DL S T x).2‖ ^ 2 + 2 * T ^ 2 * ‖(RL S T c x).2.1‖ ^ 2 := by
    rw [norm_DL2, norm_RL1, norm_RL2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (ysol_l2 (c := c) (m := S.l k) hT (x k).1 (x k).2).trans ?_
    have : 0 ≤ 2 * T * (S.l k * (x k).2 ^ 2) := by have := S.l0 k; positivity
    linarith
  have i3 : 2 * ‖(RL S T c x).2.2.2‖ ^ 2 ≤ ‖(RL S T c x).1‖ ^ 2 + ‖(RL S T c x).2.2.1‖ ^ 2 := by
    rw [norm_RL1, norm_RL3, norm_RL4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    exact arith_g _ _ (integral_nonneg fun _ => sq_nonneg _)
  exact arith_max hc hT (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_fst_le (DL S T x))
    (norm_snd_le (DL S T x)) i1 i2 i3

end norms

private theorem dense_DL (S : NS Ω) (hΩ : IsOpen Ω) : DenseRange (DL S T) := by
  have h1 : ∀ p ∈ Submodule.span ℝ (range fun p : C(ℝ, ℝ) × S.κ => tL T p.1.continuous (S.e p.2)),
      (p, (0 : VV Ω)) ∈ LinearMap.range (DL S T) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨⟨θ, k⟩, rfl⟩ := hp
      refine ⟨Finsupp.single k (θ, 0), ?_⟩
      rw [DL_single]; exact Prod.ext rfl (zero_smul _ _)
    | zero => exact Submodule.zero_mem _
    | add p q _ _ hp hq => simpa using Submodule.add_mem _ hp hq
    | smul r p _ hp => simpa using Submodule.smul_mem _ r hp
  have h2 : ∀ p ∈ Submodule.span ℝ (range S.Ek), ((0 : HQ Ω T), p) ∈ LinearMap.range (DL S T) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨k, rfl⟩ := hp
      refine ⟨Finsupp.single k (0, 1), ?_⟩
      rw [DL_single]
      refine Prod.ext ?_ (one_smul _ _)
      have := tL_smul (T := T) (0 : C(ℝ, ℝ)).continuous (0 : C(ℝ, ℝ)).continuous 0
        (fun t => by simp) (S.e k)
      rw [zero_smul] at this
      exact this
    | zero => exact Submodule.zero_mem _
    | add p q _ _ hp hq => simpa using Submodule.add_mem _ hp hq
    | smul r p _ hp => simpa using Submodule.smul_mem _ r hp
  refine ((dense_tL S T).prod (dense_Ek S hΩ)).mono fun p hp => ?_
  have := Submodule.add_mem _ (h1 _ hp.1) (h2 _ hp.2)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at this
  exact this

private theorem good_RL (S : NS Ω) (hT : 0 < T) (hc : 0 < c) (x : S.κ →₀ C(ℝ, ℝ) × ℝ) :
    Good Ω T c (DL S T x).1 (DL S T x).2 (RL S T c x).1 (RL S T c x).2.1 (RL S T c x).2.2.1
      (RL S T c x).2.2.2 := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact Good.zero
  | add x y hx hy => rw [map_add, map_add]; exact hx.add hy
  | single k p => rw [DL_single, RL_single]; exact Good.single S hT hc k p.1 p.2

/-- **Existence for the Neumann heat equation** with square-integrable source and initial value in
the energy space. -/
private theorem heat_exists (S : NS Ω) (hΩ : IsOpen Ω) (hT : 0 < T) (hc : 0 < c) (f : HQ Ω T)
    (A : VV Ω) :
    ∃ u ut Lu g, Good Ω T c f A u ut Lu g := by
  obtain ⟨q, hq⟩ := exists_extension (DL S T) (RL S T c) (fun x => bound_RL S x hT hc)
    (dense_DL S hΩ) (f, A)
  have h1 := closure_minimal (range_subset_iff.2 (good_RL S hT hc) :
    (range fun x => (DL S T x, RL S T c x)) ⊆ _) (isClosed_good Ω T c) hq
  exact ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, h1⟩

end

/-! ### Kernels in the modal variation of constants -/

section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {Ω : Set (E 3)} [CompactSpace (closure Ω)]

/-- A Hilbert-valued function with measurable modes is measurable. -/
private theorem aesm_of_modes (S : NS Ω) {ν : Measure ℝ} {v : ℝ → HO Ω}
    (h : ∀ k, AEStronglyMeasurable (fun t => ⟪S.e k, v t⟫) ν) : AEStronglyMeasurable v ν := by
  have := S.cκ
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset S.κ))
    (f := fun s t => ∑ k ∈ s, ⟪S.e k, v t⟫ • S.e k) (fun s => ?_) (ae_of_all _ fun t => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun k _ => (h k).smul_const _
  · have := S.e.hasSum_repr (v t)
    rw [HasSum, SummationFilter.unconditional_filter] at this
    simpa only [S.e.repr_apply_apply] using this

private theorem aesm_Dg (S : NS Ω) {ν : Measure ℝ} {h : ℝ → HO Ω} (hh : AEStronglyMeasurable h ν)
    {σ : ℝ → S.κ → ℝ} (hσ : ∀ k, AEStronglyMeasurable (fun s => σ s k) ν) {N : ℝ → ℝ}
    (hN : ∀ᵐ s ∂ν, ∀ k, |σ s k| ≤ N s) :
    AEStronglyMeasurable (fun s => Dg S.e (σ s) (h s)) ν := by
  refine aesm_of_modes S fun k => ?_
  have h1 : AEStronglyMeasurable (fun s => σ s k * ⟪S.e k, h s⟫) ν :=
    (hσ k).mul (aestronglyMeasurable_const.inner hh)
  refine h1.congr ?_
  filter_upwards [hN] with s hs
  rw [inner_Dg hs]

/-- Hilbert-valued kernel integral. -/
private theorem kerH (S : NS Ω) {ν : Measure ℝ} {h : ℝ → HO Ω} (hh : AEStronglyMeasurable h ν)
    {σ : ℝ → S.κ → ℝ} (hσ : ∀ k, AEStronglyMeasurable (fun s => σ s k) ν) {N : ℝ → ℝ}
    (hN : ∀ᵐ s ∂ν, ∀ k, |σ s k| ≤ N s) (hN0 : ∀ᵐ s ∂ν, 0 ≤ N s)
    (hi : Integrable (fun s => N s * ‖h s‖) ν) :
    (∀ k, ⟪S.e k, ∫ s, Dg S.e (σ s) (h s) ∂ν⟫ = ∫ s, σ s k * ⟪S.e k, h s⟫ ∂ν) ∧
      ‖∫ s, Dg S.e (σ s) (h s) ∂ν‖ ≤ ∫ s, N s * ‖h s‖ ∂ν ∧
      Integrable (fun s => Dg S.e (σ s) (h s)) ν := by
  have hb : ∀ᵐ s ∂ν, ‖Dg S.e (σ s) (h s)‖ ≤ N s * ‖h s‖ := by
    filter_upwards [hN, hN0] with s h1 h2 using norm_Dg_le h2 h1 _
  have hI : Integrable (fun s => Dg S.e (σ s) (h s)) ν := hi.mono' (aesm_Dg S hh hσ hN) hb
  refine ⟨fun k => ?_, norm_integral_le_of_norm_le hi hb, hI⟩
  rw [← integral_inner hI]
  refine integral_congr_ae ?_
  filter_upwards [hN] with s hs
  rw [inner_Dg hs]

/-- Kernel integral with values in continuous functions on the closure. -/
private theorem kerC (S : NS Ω) {ν : Measure ℝ} {h : ℝ → HO Ω} (hh : AEStronglyMeasurable h ν)
    {σ : ℝ → S.κ → ℝ} (hσ : ∀ k, AEStronglyMeasurable (fun s => σ s k) ν) {N N' ρ W : ℝ → ℝ}
    (hN' : ∀ᵐ s ∂ν, ∀ k, (1 + S.l k) * |σ s k| ≤ N' s) (hN : ∀ᵐ s ∂ν, ∀ k, |σ s k| ≤ N s)
    (hN0 : ∀ᵐ s ∂ν, 0 ≤ N s ∧ 0 ≤ N' s) (hρ : ∀ᵐ s ∂ν, 0 < ρ s ∧ ρ s ≤ 1)
    (hW : ∀ᵐ s ∂ν, S.C * ρ s ^ (3 / 14 : ℝ) * (N' s * ‖h s‖ + (ρ s)⁻¹ ^ 2 * (N s * ‖h s‖)) ≤ W s)
    (hi : Integrable W ν) {v : HO Ω} (hv : ∀ k, ⟪S.e k, v⟫ = ∫ s, σ s k * ⟪S.e k, h s⟫ ∂ν) :
    ∃ c : C(closure Ω, ℝ), jc Ω c = v ∧ ‖c‖ ≤ ∫ s, W s ∂ν := by
  set q : ℝ → HO Ω := fun s => Dg S.e (fun k => (1 + S.l k) * σ s k) (h s) with hq
  have h1 : ∀ k, 0 ≤ 1 + S.l k := fun k => by linarith [S.l0 k]
  have hN'' : ∀ᵐ s ∂ν, ∀ k, |(1 + S.l k) * σ s k| ≤ N' s := by
    filter_upwards [hN'] with s hs k
    rw [abs_mul, abs_of_nonneg (h1 k)]; exact hs k
  have hqm : AEStronglyMeasurable q ν :=
    aesm_Dg S hh (fun k => (hσ k).const_mul (1 + S.l k)) hN''
  have hRq : ∀ᵐ s ∂ν, Rn Ω (q s) = Dg S.e (σ s) (h s) := by
    filter_upwards [hN'', hN] with s a1 a2
    refine basis_ext (b := S.e) fun k => ?_
    rw [S.inner_eRn, hq, inner_Dg a1, inner_Dg a2, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (by linarith [S.l0 k]), one_mul]
  have hbd : ∀ᵐ s ∂ν, ‖S.Rh (q s)‖ ≤ W s := by
    filter_upwards [hRq, hN'', hN, hN0, hρ, hW] with s a1 a2 a3 a4 a5 a6
    refine (S.bRh (q s) (ρ s) a5.1 a5.2).trans (le_trans ?_ a6)
    have b1 : ‖q s‖ ≤ N' s * ‖h s‖ := norm_Dg_le a4.2 a2 _
    have b2 : ‖Rn Ω (q s)‖ ≤ N s * ‖h s‖ := by rw [a1]; exact norm_Dg_le a4.1 a3 _
    have b3 : 0 ≤ S.C * ρ s ^ (3 / 14 : ℝ) :=
      mul_nonneg S.C0 (Real.rpow_nonneg a5.1.le _)
    exact mul_le_mul_of_nonneg_left (add_le_add b1
      (mul_le_mul_of_nonneg_left b2 (sq_nonneg _))) b3
  have hI : Integrable (fun s => S.Rh (q s)) ν :=
    hi.mono' (S.Rh.continuous.comp_aestronglyMeasurable hqm) hbd
  refine ⟨∫ s, S.Rh (q s) ∂ν, ?_, norm_integral_le_of_norm_le hi hbd⟩
  rw [← (jc Ω).integral_comp_comm hI]
  refine basis_ext (b := S.e) fun k => ?_
  rw [hv, ← integral_inner ((jc Ω).integrable_comp hI)]
  refine integral_congr_ae ?_
  filter_upwards [hRq, hN] with s a1 a2
  rw [S.jRh, a1, inner_Dg a2]

/-- The elementary symbol bound. -/
private theorem rpow_mul_exp_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hp2 : p ≤ 2) :
    x ^ p * Real.exp (-x) ≤ 2 := by
  have h1 : x ^ p ≤ 1 + x ^ 2 := by
    rcases le_total x 1 with h | h
    · exact (Real.rpow_le_one hx h hp).trans (by nlinarith [sq_nonneg x])
    · calc x ^ p ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hp2
        _ = x ^ 2 := by norm_num
        _ ≤ _ := by linarith
  have h2 : 1 + x ^ 2 ≤ 2 * Real.exp x := by
    have := Real.quadratic_le_exp_of_nonneg hx
    nlinarith [sq_nonneg x]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  exact h1.trans h2

/-- Bound for `l ^ p exp (-l τ / c)`. -/
private theorem symbol_le {l τ c p : ℝ} (hl : 0 ≤ l) (hτ : 0 < τ) (hc : 0 < c) (hp : 0 ≤ p)
    (hp2 : p ≤ 2) :
    l ^ p * Real.exp (-(l / c * τ)) ≤ 2 * c ^ p * τ ^ (-p) := by
  have h1 := rpow_mul_exp_le (x := l / c * τ) (by positivity) hp hp2
  have h2 : l ^ p = (l / c * τ) ^ p * (c ^ p * τ ^ (-p)) := by
    rw [Real.rpow_neg hτ.le, Real.mul_rpow (by positivity) hτ.le, Real.div_rpow hl hc.le]
    have := (Real.rpow_pos_of_pos hc p).ne'
    have := (Real.rpow_pos_of_pos hτ p).ne'
    field_simp
  rw [h2]
  have h3 : 0 ≤ c ^ p * τ ^ (-p) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h3]

/-- The weighted singular integral. -/
private noncomputable def Gs (q γ : ℝ) : ℝ := (1 / γ) ^ (1 - q) * Real.Gamma (1 - q)

private theorem Gs_nonneg {q γ : ℝ} (hq : q < 1) (hγ : 0 < γ) : 0 ≤ Gs q γ :=
  mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le

private theorem Gs_tendsto {q : ℝ} (hq : q < 1) : Tendsto (Gs q) atTop (𝓝 0) := by
  have h1 : Tendsto (fun γ : ℝ => (1 / γ) ^ (1 - q)) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (y := 1 - q) (by linarith)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    rw [one_div, Real.inv_rpow hγ.le, Real.rpow_neg hγ.le]
  have h2 := h1.mul_const (Real.Gamma (1 - q))
  rw [zero_mul] at h2
  exact h2

/-- Integral of a singular kernel against an exponential. -/
private theorem sing_int {q γ t : ℝ} (hq : q < 1) (hγ : 0 < γ) :
    IntegrableOn (fun s => (t - s) ^ (-q) * Real.exp (γ * s)) (Ioo 0 t) ∧
      ∫ s in Ioo 0 t, (t - s) ^ (-q) * Real.exp (γ * s) ≤ Real.exp (γ * t) * Gs q γ := by
  have h0 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - q) (r := γ) (by linarith) hγ
  have hint : IntegrableOn (fun τ : ℝ => τ ^ (1 - q - 1) * Real.exp (-(γ * τ))) (Ioi 0) := by
    by_contra hni
    rw [integral_undef hni] at h0
    have : 0 < (1 / γ) ^ (1 - q) * Real.Gamma (1 - q) :=
      mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
    linarith
  have e : ∀ s ∈ Ioo 0 t, (t - s) ^ (-q) * Real.exp (γ * s) =
      Real.exp (γ * t) * ((t - s) ^ (1 - q - 1) * Real.exp (-(γ * (t - s)))) := fun s _ => by
    rw [show 1 - q - 1 = -q by ring, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hmp : MeasurePreserving (fun s : ℝ => t - s) (volume.restrict (Ioo 0 t))
      (volume.restrict (Ioo 0 t)) := by
    have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).restrict_preimage
      (s := Ioo 0 t) measurableSet_Ioo
    convert h1 using 2
    ext s; simp only [mem_Ioo, mem_preimage]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have hint' : IntegrableOn (fun τ : ℝ => τ ^ (1 - q - 1) * Real.exp (-(γ * τ))) (Ioo 0 t) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hcomp : IntegrableOn (fun s : ℝ => (t - s) ^ (1 - q - 1) * Real.exp (-(γ * (t - s))))
      (Ioo 0 t) := hmp.integrable_comp_of_integrable hint'
  constructor
  · refine Integrable.congr (Integrable.const_mul hcomp (Real.exp (γ * t))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using (e s hs).symm
  · rw [setIntegral_congr_fun measurableSet_Ioo e, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h2 : ∫ s in Ioo 0 t, (t - s) ^ (1 - q - 1) * Real.exp (-(γ * (t - s))) =
        ∫ τ in Ioo 0 t, τ ^ (1 - q - 1) * Real.exp (-(γ * τ)) :=
      hmp.integral_comp' (f := (MeasurableEquiv.subLeft t))
        (fun τ : ℝ => τ ^ (1 - q - 1) * Real.exp (-(γ * τ)))
    rw [h2, Gs, ← h0]
    refine setIntegral_mono_set hint ?_ (ae_of_all _ fun s hs => Ioo_subset_Ioi_self hs)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have : (0 : ℝ) < τ := hτ
    positivity

end

/-! ### The maximum principle -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

/-- An integral inequality with zero data forces zero. -/
private theorem gron_zero {t₁ K : ℝ} {p : ℝ → ℝ} (hK : 0 ≤ K) (hp0 : ∀ s, 0 ≤ p s)
    (hp : IntegrableOn p (Ioo 0 t₁))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 t₁)), p t ≤ K * ∫ s in Ioo 0 t, p s) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 t₁)), p t = 0 := by
  rcases le_or_gt t₁ 0 with h0 | ht₁
  · rw [Ioo_eq_empty (not_lt.2 h0)]; simp
  set b : ℝ → ℝ := fun t => ∫ s in Ioo 0 t, p s with hb
  have hb0 : ∀ t, 0 ≤ b t := fun t => integral_nonneg fun _ => hp0 _
  have hbm : ∀ t ≤ t₁, b t ≤ b t₁ := fun t ht =>
    setIntegral_mono_set hp (ae_of_all _ hp0) (ae_of_all _ fun s hs => ⟨hs.1, hs.2.trans_le ht⟩)
  -- iterate the inequality with an exponential weight
  have step : ∀ B : ℝ, 0 ≤ B → (∀ t ≤ t₁, b t ≤ B * Real.exp (2 * K * t)) →
      ∀ t ≤ t₁, b t ≤ B / 2 * Real.exp (2 * K * t) := by
    intro B hB hBt t ht
    rcases le_or_gt t 0 with h0 | ht0
    · have : b t = 0 := by simp only [hb]; rw [Ioo_eq_empty (not_lt.2 h0)]; simp
      rw [this]; positivity
    have h1 : b t ≤ ∫ s in Ioo 0 t, K * (B * Real.exp (2 * K * s)) := by
      have hsub : Ioo 0 t ⊆ Ioo 0 t₁ := Ioo_subset_Ioo_right ht
      have hc : Continuous fun s : ℝ => K * (B * Real.exp (2 * K * s)) := by fun_prop
      refine setIntegral_mono_ae_restrict (hp.mono_set hsub)
        (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h, ae_restrict_mem
        measurableSet_Ioo] with s h2 h3
      exact h2.trans (mul_le_mul_of_nonneg_left (hBt s (h3.2.le.trans ht)) hK)
    have h2 : ∫ s in Ioo 0 t, K * (B * Real.exp (2 * K * s)) =
        B / 2 * Real.exp (2 * K * t) - B / 2 := by
      have hd : ∀ s : ℝ, HasDerivAt (fun s => B / 2 * Real.exp (2 * K * s))
          (K * (B * Real.exp (2 * K * s))) s := fun s => by
        have := (((hasDerivAt_id s).const_mul (2 * K)).exp).const_mul (B / 2)
        refine this.congr_deriv ?_
        simp; ring
      have hc : Continuous fun s : ℝ => K * (B * Real.exp (2 * K * s)) := by fun_prop
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s)
        (hc.intervalIntegrable _ _)
      rw [intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo] at this
      rw [this]; simp
    rw [h2] at h1; linarith
  have hit : ∀ n : ℕ, ∀ t ≤ t₁, b t ≤ b t₁ * Real.exp (2 * K * |t₁|) / 2 ^ n *
      Real.exp (2 * K * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rcases le_or_gt t 0 with h0 | ht0
      · have : b t = 0 := by simp only [hb]; rw [Ioo_eq_empty (not_lt.2 h0)]; simp
        rw [this]; have := hb0 t₁; positivity
      · rw [pow_zero, div_one, mul_assoc]
        refine (hbm t ht).trans (le_mul_of_one_le_right (hb0 _) ?_)
        rw [← Real.exp_add]
        exact Real.one_le_exp (by positivity)
    | succ n ih =>
      intro t ht
      refine (step _ (by have := hb0 t₁; positivity) ih t ht).trans (le_of_eq ?_)
      rw [pow_succ]; field_simp
  have hz : b t₁ = 0 := by
    refine le_antisymm ?_ (hb0 _)
    have hl : Tendsto (fun n : ℕ => b t₁ * Real.exp (2 * K * |t₁|) / 2 ^ n * Real.exp (2 * K * t₁))
        atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (b t₁ * Real.exp (2 * K * |t₁|) * Real.exp (2 * K * t₁))
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      rw [one_div, inv_pow]; field_simp
    exact ge_of_tendsto' hl fun n => hit n t₁ le_rfl
  have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hp0) hp).1 hz
  filter_upwards [h1] with t ht using ht

variable {Ω : Set (E 3)} {T c : ℝ} [CompactSpace (closure Ω)]

/-- Solutions produced by the existence theorem are weak solutions. -/
private theorem Good.ws {f : HQ Ω T} {A : VV Ω} {u ut Lu : HQ Ω T}
    {g : Lp (E 3) 2 (volume.restrict (cylinder Ω T))} (h : Good Ω T c f A u ut Lu g) :
    WS Ω T u ut Lu g (io Ω A) := by
  have mg : ∀ i : Fin 3, MemLp (fun z => g z i) 2 (volume.restrict (cylinder Ω T)) := fun i => by
    have := (Lp.memLp g).inner_const (𝕜 := ℝ) (bv i)
    refine this.ae_eq (ae_of_all _ fun z => ?_)
    simp only; rw [EuclideanSpace.inner_single_right]; simp
  exact ⟨⟨Lp.memLp _, Lp.memLp _, Lp.memLp _, h.w1⟩, Lp.memLp _,
    ⟨⟨Lp.memLp _, mg, h.w2⟩, Lp.memLp _, h.w3⟩⟩

private theorem Good.eq_ae {f : HQ Ω T} {A : VV Ω} {u ut Lu : HQ Ω T}
    {g : Lp (E 3) 2 (volume.restrict (cylinder Ω T))} (h : Good Ω T c f A u ut Lu g) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = f z := by
  have h1 := h.eq
  filter_upwards [Lp.coeFn_sub (c • ut) Lu, Lp.coeFn_smul c ut] with z h2 h3
  rw [← h1, h2, Pi.sub_apply, h3]; rfl

/-- Variation of constants, mode by mode, with a zeroth-order shift. -/
private theorem WS.voc (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu F : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu g a) {Λ : ℝ}
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z + Λ * u z = F z) (k : S.κ) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ⟪S.e k, sl Ω u t⟫ =
      Real.exp (-((S.l k + Λ) / c * t)) * (∫ x in Ω, a x * S.e k x) +
        ∫ s in Ioo 0 t, Real.exp (-((S.l k + Λ) / c * (t - s))) * (c⁻¹ * ⟪S.e k, sl Ω F s⟫) := by
  have mu := h.time.1
  have mu' := h.time.2.1
  have mL := h.lap.2.1
  have h1 := h.mode_lap hΩ S k
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      c * ⟪S.e k, sl Ω ut t⟫ = ⟪S.e k, sl Ω F t⟫ - (S.l k + Λ) * ⟪S.e k, sl Ω u t⟫ := by
    have e : F =ᵐ[volume.restrict (cylinder Ω T)]
        fun z => 1 * (c * ut z + -1 * Lu z) + Λ * u z := by
      filter_upwards [heq] with z hz; rw [← hz]; ring
    have m1 : MemLp (fun z => c * ut z + -1 * Lu z) 2 (volume.restrict (cylinder Ω T)) :=
      (mu'.const_mul c).add (mL.const_mul (-1))
    filter_upwards [sl_congr e, sl_comb m1 mu 1 Λ, sl_comb mu' mL c (-1), h1] with t e1 e2 e3 e4
    rw [e1, e2, e3, one_smul, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, e4]
    ring
  have h3 := voc_of_weak (a := ∫ x in Ω, a x * S.e k x) (m := (S.l k + Λ) / c) hT
    (integrable_inner_sl mu (S.e k)) ((integrable_inner_sl mF (S.e k)).const_mul c⁻¹)
    (fun η hη => by
      have h4 := h.mode_time (S.Ek k) hη
      rw [S.ioE] at h4
      rw [← h4]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [h2] with t h5
      have : ⟪S.e k, sl Ω ut t⟫ = c⁻¹ * (c * ⟪S.e k, sl Ω ut t⟫) := by field_simp
      rw [this, h5]; field_simp)
  filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with t h4 h5
  rw [h4, intervalIntegral.integral_of_le h5.1.le, integral_Ioc_eq_integral_Ioo]

omit [CompactSpace (closure Ω)] in
private theorem smul_nonneg_HO {r : ℝ} (hr : 0 ≤ r) {f : HO Ω} (hf : 0 ≤ f) : 0 ≤ r • f := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [(Lp.coeFn_nonneg f).2 hf, Lp.coeFn_smul r f] with x h1 h2
  rw [h2]; exact mul_nonneg hr h1

/-- The shifted heat operators preserve nonnegativity. -/
private theorem pos_shift (S : NS Ω) (hc : 0 < c) {Λ τ : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ) {f : HO Ω}
    (hf : 0 ≤ f) : 0 ≤ Dg S.e (fun k => Real.exp (-((S.l k + Λ) / c * τ))) f := by
  have h1 := S.T_nonneg (t := τ / c) (by positivity) hf
  have h2 : Dg S.e (fun k => Real.exp (-((S.l k + Λ) / c * τ))) f =
      Real.exp (-(Λ / c * τ)) • S.T (τ / c) f := by
    refine basis_ext (b := S.e) fun k => ?_
    rw [inner_smul_right, NS.T, inner_Dg (S.abs_exp_le (by positivity)), inner_Dg (C := 1)
      (fun k => by
        rw [Real.abs_exp]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := S.l0 k; positivity))),
      ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [h2]
  exact smul_nonneg_HO (Real.exp_pos _).le h1

omit [CompactSpace (closure Ω)] in
private theorem nonneg_iff_inner {z : HO Ω} (h : ∀ ψ : HO Ω, 0 ≤ ψ → 0 ≤ ⟪ψ, z⟫) : 0 ≤ z := by
  have h1 := h (z⁻) (negPart_nonneg z)
  have h2 : ⟪z⁻, z⟫ = -‖z⁻‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    have e : ∀ᵐ x ∂(volume.restrict Ω), z⁻ x = max (-(z x)) 0 := by
      have e1 : z⁻ = (-z) ⊔ 0 := rfl
      filter_upwards [Lp.coeFn_sup (-z) 0, Lp.coeFn_neg z, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)]
        with x a1 a2 a3
      rw [e1, a1, Pi.sup_apply, a2, a3]; rfl
    filter_upwards [e] with x hx
    rw [hx]; simp only [RCLike.inner_apply, conj_trivial]
    rcases le_total (-(z x)) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  rw [h2] at h1
  have h3 : ‖z⁻‖ = 0 := by
    have := sq_nonneg ‖z⁻‖
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  exact negPart_eq_zero.1 (norm_eq_zero.1 h3)

omit [CompactSpace (closure Ω)] in
private theorem inner_nonneg_of {ψ z : HO Ω} (h1 : 0 ≤ ψ) (h2 : 0 ≤ z) : 0 ≤ ⟪ψ, z⟫ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg ψ).2 h1, (Lp.coeFn_nonneg z).2 h2] with x a1 a2
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_nonneg a2 a1

omit [CompactSpace (closure Ω)] in
/-- Bochner integrals of nonnegative elements are nonnegative. -/
private theorem int_nonneg {ν : Measure ℝ} {f : ℝ → HO Ω} (hf : Integrable f ν)
    (h : ∀ᵐ s ∂ν, 0 ≤ f s) :
    0 ≤ ∫ s, f s ∂ν := by
  refine nonneg_iff_inner fun ψ hψ => ?_
  rw [← integral_inner hf]
  exact integral_nonneg_of_ae (by filter_upwards [h] with s hs using inner_nonneg_of hψ hs)

/-- **Maximum principle.** If `c uₜ - Δ u ≤ Λ |u|` before time `t₁` and the initial value is
nonpositive, then `u ≤ 0` before time `t₁`. -/
private theorem max_principle (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu F : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu g a) {Λ t₁ : ℝ}
    (hΛ : 0 ≤ Λ) (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = F z)
    (ha : ∀ᵐ x ∂(volume.restrict Ω), a x ≤ 0) (ht₁ : t₁ ≤ T)
    (hF : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ → F z ≤ Λ * |u z|) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ → u z ≤ 0 := by
  have := S.cκ
  have mu := h.time.1
  have ma := h.time.2.2.1
  have mF' : MemLp (fun z => 1 * F z + Λ * u z) 2 (volume.restrict (cylinder Ω T)) :=
    (mF.const_mul 1).add (mu.const_mul Λ)
  have hvoc := ae_all_iff.2 (h.voc hΩ S hT hc (Λ := Λ) mF' (by
    filter_upwards [heq] with z hz; rw [hz]; ring))
  -- positive part of the slices
  set p : ℝ → HO Ω := fun t => (sl Ω u t)⁺ with hp
  have hsub : Ioo 0 t₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht₁
  have hpm : MemLp p 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_le (memLp_sl S mu) ?_ (ae_of_all _ fun t => ?_)
    · have hc1 : Continuous fun x : HO Ω => x⁺ := by
        have : (fun x : HO Ω => x⁺) = fun x => x ⊔ 0 := rfl
        rw [this]; exact continuous_id.sup continuous_const
      exact hc1.comp_aestronglyMeasurable (aesm_sl S mu)
    · refine norm_le_norm_of_abs_le_abs ?_
      rw [abs_of_nonneg (posPart_nonneg _)]
      exact sup_le (le_abs_self _) (abs_nonneg _)
  -- the source is dominated by the positive part
  have hD : ∀ᵐ s ∂(volume.restrict (Ioo 0 t₁)),
      0 ≤ (2 * Λ) • p s - sl Ω (fun z => 1 * F z + Λ * u z) s := by
    have h1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω),
        s < t₁ → F (x, s) ≤ Λ * |u (x, s)| := by
      rw [muQ] at hF
      exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
        (μ := volume.restrict (Ioo 0 T)) (ν := volume.restrict Ω)).quasiMeasurePreserving.ae hF)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h1,
      ae_restrict_of_ae_restrict_of_subset hsub (slice_memLp mF'),
      ae_restrict_of_ae_restrict_of_subset hsub (slice_memLp mu),
      ae_restrict_mem measurableSet_Ioo] with s a1 a2 a3 a4
    rw [← Lp.coeFn_nonneg]
    have e1 : p s = sl Ω u s ⊔ 0 := rfl
    filter_upwards [a1, sl_coe (F := fun z => 1 * F z + Λ * u z) a2, sl_coe a3,
        Lp.coeFn_sub ((2 * Λ) • p s)
      (sl Ω (fun z => 1 * F z + Λ * u z) s), Lp.coeFn_smul (2 * Λ) (p s),
      Lp.coeFn_sup (sl Ω u s) 0, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x b1 b2 b3 b4 b5 b6 b7
    rw [b4, Pi.sub_apply, b5, Pi.smul_apply, e1, b6, Pi.sup_apply, b7, b2, b3]
    have b8 := b1 a4.2
    simp only [Pi.zero_apply, smul_eq_mul]
    change 0 ≤ 2 * Λ * max (u (x, s)) 0 - _
    rcases le_total (u (x, s)) 0 with hn | hn
    · rw [max_eq_right hn]; rw [abs_of_nonpos hn] at b8; linarith
    · rw [max_eq_left hn]; rw [abs_of_nonneg hn] at b8; linarith
  have hpn : ∀ s, 0 ≤ ‖p s‖ := fun _ => norm_nonneg _
  have hpi : IntegrableOn (fun s => ‖p s‖) (Ioo 0 T) := (hpm.integrable (by norm_num)).norm
  have hFi : IntegrableOn (fun s => ‖sl Ω (fun z => 1 * F z + Λ * u z) s‖) (Ioo 0 T) :=
    ((memLp_sl S mF').integrable (by norm_num)).norm
  have ha' : 0 ≤ -(ma.toLp a) := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [ha, ma.coeFn_toLp, Lp.coeFn_neg (ma.toLp a)] with x a1 a2 a3
    rw [a3, Pi.neg_apply, a2]; simpa using a1
  have hak : ∀ k, ⟪S.e k, ma.toLp a⟫ = ∫ x in Ω, a x * S.e k x := fun k => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ma.coeFn_toLp] with x hx
    rw [hx]; simp
  have hineq : ∀ᵐ t ∂(volume.restrict (Ioo 0 t₁)),
      ‖p t‖ ≤ (2 * Λ / c) * ∫ s in Ioo 0 t, ‖p s‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hvoc,
      ae_restrict_mem measurableSet_Ioo] with t h1 h2
    have hst : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right (h2.2.le.trans ht₁)
    have hst₁ : Ioo 0 t ⊆ Ioo 0 t₁ := Ioo_subset_Ioo_right h2.2.le
    set σ : ℝ → S.κ → ℝ := fun s k => Real.exp (-((S.l k + Λ) / c * (t - s))) with hσ
    have hσm : ∀ k, AEStronglyMeasurable (fun s => σ s k) (volume.restrict (Ioo 0 t)) := fun k =>
      (by fun_prop : Continuous fun s => σ s k).aestronglyMeasurable
    have hσb : ∀ τ : ℝ, 0 ≤ τ → ∀ k, |Real.exp (-((S.l k + Λ) / c * τ))| ≤ 1 := fun τ hτ k => by
      rw [Real.abs_exp]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := S.l0 k; positivity))
    have hσ1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ∀ k, |σ s k| ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs k
      exact hσb _ (by linarith [hs.2]) k
    have h01 : ∀ᵐ _s ∂(volume.restrict (Ioo 0 t)), (0 : ℝ) ≤ 1 := ae_of_all _ fun _ => zero_le_one
    have kp := kerH S (hpm.aestronglyMeasurable.mono_set hst) hσm hσ1 h01
      (by simp_rw [one_mul]; exact hpi.mono_set hst)
    have kF := kerH S ((aesm_sl S mF').mono_set hst) hσm hσ1 h01 (by
      simp_rw [one_mul (‖_‖)]; exact hFi.mono_set hst)
    set z₁ := Dg S.e (fun k => Real.exp (-((S.l k + Λ) / c * t))) (-(ma.toLp a)) with hz₁
    set z₂ := ∫ s in Ioo 0 t, Dg S.e (σ s) ((2 * Λ) • p s - sl Ω (fun z => 1 * F z + Λ * u z) s)
      with hz₂
    set z₃ := ∫ s in Ioo 0 t, Dg S.e (σ s) (p s) with hz₃
    have n1 : 0 ≤ z₁ := pos_shift S hc hΛ h2.1.le ha'
    have hI2 : ∀ s, Dg S.e (σ s) ((2 * Λ) • p s - sl Ω (fun z => 1 * F z + Λ * u z) s) =
        (2 * Λ) • Dg S.e (σ s) (p s) - Dg S.e (σ s) (sl Ω (fun z => 1 * F z + Λ * u z) s) :=
      fun s => by rw [map_sub, map_smul]
    have n2 : 0 ≤ z₂ := by
      refine int_nonneg ?_ ?_
      · simp_rw [hI2]; exact (kp.2.2.smul (2 * Λ)).sub kF.2.2
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hst₁ hD,
          ae_restrict_mem measurableSet_Ioo] with s a1 a2
        exact pos_shift S hc hΛ (by linarith [a2.2]) a1
    have n3 : 0 ≤ z₃ := by
      refine int_nonneg kp.2.2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s a2
      exact pos_shift S hc hΛ (by linarith [a2.2]) (posPart_nonneg _)
    have hz : (2 * Λ / c) • z₃ - sl Ω u t = z₁ + c⁻¹ • z₂ := by
      refine basis_ext (b := S.e) fun k => ?_
      have e2 : ⟪S.e k, z₂⟫ = 2 * Λ * (∫ s in Ioo 0 t, σ s k * ⟪S.e k, p s⟫) -
          ∫ s in Ioo 0 t, σ s k * ⟪S.e k, sl Ω (fun z => 1 * F z + Λ * u z) s⟫ := by
        have kpI : Integrable (fun s => (2 * Λ) • Dg S.e (σ s) (p s))
          (volume.restrict (Ioo 0 t)) := kp.2.2.smul (2 * Λ)
        rw [hz₂]; simp_rw [hI2]
        rw [integral_sub kpI kF.2.2, inner_sub_right, integral_smul,
          inner_smul_right, kp.1, kF.1]
      have e3 : ∫ s in Ioo 0 t, Real.exp (-((S.l k + Λ) / c * (t - s))) *
          (c⁻¹ * ⟪S.e k, sl Ω (fun z => 1 * F z + Λ * u z) s⟫) =
          c⁻¹ * ∫ s in Ioo 0 t, σ s k * ⟪S.e k, sl Ω (fun z => 1 * F z + Λ * u z) s⟫ := by
        rw [← integral_const_mul]; congr 1 with s; simp only [hσ]; ring
      rw [inner_sub_right, inner_smul_right, inner_add_right, inner_smul_right, e2, h1 k, e3, hz₃,
        kp.1, hz₁, inner_Dg (hσb t h2.1.le), inner_neg_right, hak]
      field_simp; ring
    have hle : sl Ω u t ≤ (2 * Λ / c) • z₃ := by
      rw [← sub_nonneg, hz]
      exact add_nonneg n1 (smul_nonneg_HO (inv_nonneg.2 hc.le) n2)
    have h3 : 0 ≤ (2 * Λ / c) • z₃ := smul_nonneg_HO (by positivity) n3
    have h4 : p t ≤ (2 * Λ / c) • z₃ := sup_le hle h3
    have h5 : ‖p t‖ ≤ ‖(2 * Λ / c) • z₃‖ := by
      refine norm_le_norm_of_abs_le_abs ?_
      rw [abs_of_nonneg h3, abs_of_nonneg (posPart_nonneg _)]; exact h4
    refine h5.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using kp.2.1
  have hzero := gron_zero (by positivity) hpn (hpi.mono_set hsub) hineq
  -- back to the cylinder
  have hmeas : MeasurableSet {z : E 3 × ℝ | z.2 < t₁} := measurableSet_lt measurable_snd
    measurable_const
  have mpos : MemLp (fun z => max (u z) 0) 2 (volume.restrict (cylinder Ω T)) := by
    refine MemLp.of_le mu (mu.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have mw : MemLp ({z : E 3 × ℝ | z.2 < t₁}.indicator fun z => max (u z) 0) 2
      (volume.restrict (cylinder Ω T)) := mpos.indicator hmeas.nullMeasurableSet
  have hw0 : ({z : E 3 × ℝ | z.2 < t₁}.indicator fun z => max (u z) 0)
      =ᵐ[volume.restrict (cylinder Ω T)] fun _ => 0 := by
    refine ae_eq_of_sl mw MemLp.zero ?_
    have hz' : MemLp (fun _ : E 3 => (0 : ℝ)) 2 (volume.restrict Ω) := MemLp.zero
    have hzero' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), t < t₁ → ‖p t‖ = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hzero ⊢
      filter_upwards [hzero] with t h1 h2 h3 using h1 ⟨h2.1, h3⟩
    filter_upwards [hzero', slice_memLp mw, slice_memLp mu] with t h1 h2 h3
    have e0 : sl Ω (fun _ => (0 : ℝ)) t = 0 := by
      refine (sl_eq_iff (F := fun _ => (0 : ℝ)) hz' 0).2 ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
      rw [hx]; rfl
    rw [e0, sl_eq_iff h2]
    by_cases ht : t < t₁
    · have h4 : sl Ω u t ⊔ 0 = 0 := norm_eq_zero.1 (h1 ht)
      filter_upwards [sl_coe h3, Lp.coeFn_sup (sl Ω u t) 0,
        Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x a1 a2 a3
      rw [h4, a3, Pi.sup_apply, a1, a3] at a2
      rw [a3, indicator_of_mem (by exact ht)]
      exact a2.symm
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x a3
      rw [a3, indicator_of_notMem (by exact ht)]; rfl
  filter_upwards [hw0] with z h1 h2
  rw [indicator_of_mem (by exact h2)] at h1
  exact (le_max_left _ _).trans h1.le

end

/-! ### Weighted uniform bounds -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} [CompactSpace (closure Ω)]

/-- The symbol `l ^ p exp (-l τ / c)`. -/
private noncomputable def sy (S : NS Ω) (c p τ : ℝ) (k : S.κ) : ℝ :=
  S.l k ^ p * Real.exp (-(S.l k / c * τ))

private theorem sy_nonneg (S : NS Ω) (c p τ : ℝ) (k : S.κ) : 0 ≤ sy S c p τ k :=
  mul_nonneg (Real.rpow_nonneg (S.l0 k) _) (Real.exp_pos _).le

private theorem sy_le (S : NS Ω) {c p τ : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hp2 : p ≤ 2) (hτ : 0 < τ)
    (k : S.κ) :
    |sy S c p τ k| ≤ 2 * c ^ p * τ ^ (-p) := by
  rw [abs_of_nonneg (sy_nonneg S c p τ k)]; exact symbol_le (S.l0 k) hτ hc hp hp2

private theorem sy_aesm (S : NS Ω) (c p t : ℝ) (k : S.κ) (ν : Measure ℝ) :
    AEStronglyMeasurable (fun s => sy S c p (t - s) k) ν :=
  (by unfold sy; fun_prop : Continuous fun s => sy S c p (t - s) k).aestronglyMeasurable

/-- Hilbert-space bound of a kernel integral with an exponential weight. -/
private theorem KH (S : NS Ω) {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p < 1) {t B γ : ℝ}
    (hB : 0 ≤ B)
    (hγ : 0 < γ) {h : ℝ → HO Ω} (hh : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)))
    (hb : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖h s‖ ≤ B * Real.exp (γ * s)) :
    (∀ k, ⟪S.e k, ∫ s in Ioo 0 t, Dg S.e (sy S c p (t - s)) (h s)⟫ =
      ∫ s in Ioo 0 t, sy S c p (t - s) k * ⟪S.e k, h s⟫) ∧
    ‖∫ s in Ioo 0 t, Dg S.e (sy S c p (t - s)) (h s)‖ ≤
      2 * c ^ p * B * (Real.exp (γ * t) * Gs p γ) ∧
    Integrable (fun s => Dg S.e (sy S c p (t - s)) (h s)) (volume.restrict (Ioo 0 t)) := by
  obtain ⟨i1, i2⟩ := sing_int (t := t) hp1 hγ
  have hcp : 0 ≤ 2 * c ^ p := by positivity
  have hN : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ∀ k,
      |sy S c p (t - s) k| ≤ 2 * c ^ p * (t - s) ^ (-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs k
    exact sy_le S hc hp (by linarith) (by linarith [hs.2]) k
  have hN0 : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), 0 ≤ 2 * c ^ p * (t - s) ^ (-p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have : 0 ≤ t - s := by linarith [hs.2]
    positivity
  have hdom : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), 2 * c ^ p * (t - s) ^ (-p) * ‖h s‖ ≤
      2 * c ^ p * B * ((t - s) ^ (-p) * Real.exp (γ * s)) := by
    filter_upwards [hb, hN0] with s h1 h2
    calc _ ≤ 2 * c ^ p * (t - s) ^ (-p) * (B * Real.exp (γ * s)) := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by ring
  have hi : Integrable (fun s => 2 * c ^ p * (t - s) ^ (-p) * ‖h s‖)
      (volume.restrict (Ioo 0 t)) := by
    refine Integrable.mono' (Integrable.const_mul i1 (2 * c ^ p * B)) ?_ ?_
    · have : Measurable fun s : ℝ => 2 * c ^ p * (t - s) ^ (-p) := by fun_prop
      exact this.aestronglyMeasurable.mul hh.norm
    · filter_upwards [hdom, hN0] with s h1 h2
      rw [Real.norm_of_nonneg (mul_nonneg h2 (norm_nonneg _))]; exact h1
  obtain ⟨a1, a2, a3⟩ := kerH S hh (fun k => sy_aesm S c p t k _) hN hN0 hi
  refine ⟨a1, a2.trans ?_, a3⟩
  refine (integral_mono_ae hi (Integrable.const_mul i1 (2 * c ^ p * B)) hdom).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left i2 (by positivity)

private theorem arith_KC {τ T c p b C : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hc : 0 < c) (hb : 0 ≤ b)
    (hC : 0 ≤ C) : C * √(τ / (1 + T)) ^ (3 / 14 : ℝ) *
      ((2 * c ^ p * τ ^ (-p) + 2 * c ^ (p + 1) * τ ^ (-(p + 1))) * b +
        (√(τ / (1 + T)))⁻¹ ^ 2 * (2 * c ^ p * τ ^ (-p) * b)) ≤
      C * (2 * c ^ p * T + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p) *
        (τ ^ (-(p + 25 / 28)) * b) := by
  have hT : 0 < 1 + T := by linarith
  have h1 : (√(τ / (1 + T)))⁻¹ ^ 2 = (1 + T) * τ⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_div, div_eq_mul_inv]
  have h2 : τ ^ (-p) = τ * τ ^ (-(p + 1)) := by
    nth_rewrite 2 [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; ring
  have h3 : √(τ / (1 + T)) ^ (3 / 14 : ℝ) ≤ τ ^ (3 / 28 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have : (1 / 2 * (3 / 14) : ℝ) = 3 / 28 := by norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (div_le_self hτ.le (by linarith)) (by norm_num)
  have h4 : τ ^ (3 / 28 : ℝ) * τ ^ (-(p + 1)) = τ ^ (-(p + 25 / 28)) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  have hq : 0 ≤ τ ^ (-(p + 1)) := by positivity
  have hcp : 0 ≤ c ^ p := by positivity
  have hcp1 : 0 ≤ c ^ (p + 1) := by positivity
  rw [h1, h2]
  have h5 : (2 * c ^ p * (τ * τ ^ (-(p + 1))) + 2 * c ^ (p + 1) * τ ^ (-(p + 1))) * b +
      (1 + T) * τ⁻¹ * (2 * c ^ p * (τ * τ ^ (-(p + 1))) * b) =
      (2 * c ^ p * τ + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p) * (τ ^ (-(p + 1)) * b) := by
    field_simp
  rw [h5, ← h4]
  have hK : 2 * c ^ p * τ + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p ≤
      2 * c ^ p * T + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p := by
    have := mul_le_mul_of_nonneg_left hτT (by positivity : 0 ≤ 2 * c ^ p); linarith
  calc _ ≤ C * τ ^ (3 / 28 : ℝ) * ((2 * c ^ p * T + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p) *
        (τ ^ (-(p + 1)) * b)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hC)
          (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- Uniform bound of a kernel integral with an exponential weight. -/
private theorem KC (S : NS Ω) {c p T : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hp1 : p + 25 / 28 < 1)
    {t B γ : ℝ}
    (ht0 : 0 < t) (htT : t ≤ T) (hB : 0 ≤ B) (hγ : 0 < γ) {h : ℝ → HO Ω}
    (hh : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)))
    (hb : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖h s‖ ≤ B * Real.exp (γ * s)) {v : HO Ω}
    (hv : ∀ k, ⟪S.e k, v⟫ = ∫ s in Ioo 0 t, sy S c p (t - s) k * ⟪S.e k, h s⟫) :
    ∃ q : C(closure Ω, ℝ), jc Ω q = v ∧ ‖q‖ ≤
      S.C * (2 * c ^ p * T + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p) * B *
        (Real.exp (γ * t) * Gs (p + 25 / 28) γ) := by
  have hT : 0 < T := ht0.trans_le htT
  obtain ⟨i1, i2⟩ := sing_int (t := t) hp1 hγ
  set K : ℝ := 2 * c ^ p * T + 2 * c ^ (p + 1) + 2 * (1 + T) * c ^ p with hK
  have hK0 : 0 ≤ K := by positivity
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), 0 < t - s ∧ t - s ≤ T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨q, hq1, hq2⟩ := kerC S hh (σ := fun s => sy S c p (t - s))
    (fun k => sy_aesm S c p t k _) (N := fun s => 2 * c ^ p * (t - s) ^ (-p))
    (N' := fun s => 2 * c ^ p * (t - s) ^ (-p) + 2 * c ^ (p + 1) * (t - s) ^ (-(p + 1)))
    (ρ := fun s => √((t - s) / (1 + T)))
    (W := fun s => S.C * K * B * ((t - s) ^ (-(p + 25 / 28)) * Real.exp (γ * s)))
    (by
      filter_upwards [hmem] with s hs k
      have h1 := sy_le S hc hp (by linarith) hs.1 k
      have h2 := sy_le S hc (p := p + 1) (by linarith) (by linarith) hs.1 k
      have h3 : S.l k * |sy S c p (t - s) k| = |sy S c (p + 1) (t - s) k| := by
        rw [abs_of_nonneg (sy_nonneg S _ _ _ k), abs_of_nonneg (sy_nonneg S _ _ _ k), sy, sy,
          Real.rpow_add_one' (S.l0 k) (by linarith)]
        ring
      rw [add_mul, one_mul, h3]; exact add_le_add h1 h2)
    (by filter_upwards [hmem] with s hs k using sy_le S hc hp (by linarith) hs.1 k)
    (by filter_upwards [hmem] with s hs; have := hs.1; constructor <;> positivity)
    (by
      filter_upwards [hmem] with s hs
      refine ⟨Real.sqrt_pos.2 (div_pos hs.1 (by linarith)), ?_⟩
      rw [Real.sqrt_le_one]
      rw [div_le_one (by linarith)]; linarith [hs.2])
    (by
      filter_upwards [hmem, hb] with s hs h1
      refine (arith_KC hs.1 hs.2 hc (norm_nonneg _) S.C0).trans ?_
      have h2 : 0 ≤ (t - s) ^ (-(p + 25 / 28)) := Real.rpow_nonneg hs.1.le _
      calc _ ≤ S.C * K * ((t - s) ^ (-(p + 25 / 28)) * (B * Real.exp (γ * s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) (mul_nonneg S.C0 hK0)
        _ = _ := by ring)
    (Integrable.const_mul i1 _) hv
  refine ⟨q, hq1, hq2.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left i2 (mul_nonneg (mul_nonneg S.C0 hK0) hB)

private theorem ae_sub {T t : ℝ} (ht : t ≤ T) {P : ℝ → Prop}
    (h : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), P s) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), P s :=
  ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht) h

variable {T c : ℝ}

/-- Mode formula with zero initial value. -/
private theorem WS.voc0 (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu F : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} (h : WS Ω T u ut Lu g 0)
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = F z) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ k, ⟪S.e k, sl Ω u t⟫ =
      ∫ s in Ioo 0 t, sy S c 0 (t - s) k * ⟪S.e k, c⁻¹ • sl Ω F s⟫ := by
  have := S.cκ
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [h.voc hΩ S hT hc (Λ := 0) mF (by
    filter_upwards [heq] with z hz; rw [← hz]; ring) k] with t ht
  rw [ht]
  simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, zero_add, add_zero]
  congr 1 with s
  rw [sy, Real.rpow_zero, one_mul, inner_smul_right]

/-- Weighted uniform estimate for the heat equation with zero initial value. -/
private theorem heat_est (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu F : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} (h : WS Ω T u ut Lu g 0)
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = F z) {B γ : ℝ} (hB : 0 ≤ B)
    (hγ : 0 < γ) (hb : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω F s‖ ≤ B * Real.exp (γ * s)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ q : C(closure Ω, ℝ), jc Ω q = sl Ω u t ∧
      ‖q‖ ≤ S.C * (2 * c ^ (0 : ℝ) * T + 2 * c ^ ((0 : ℝ) + 1) + 2 * (1 + T) * c ^ (0 : ℝ)) *
        (c⁻¹ * B) * (Real.exp (γ * t) * Gs (0 + 25 / 28) γ) := by
  filter_upwards [h.voc0 hΩ S hT hc mF heq, ae_restrict_mem measurableSet_Ioo] with t h1 h2
  refine KC S hc le_rfl (by norm_num) h2.1 h2.2.le (by positivity) hγ (h := fun s => c⁻¹ • sl Ω F s)
    (((aesm_sl S mF).mono_set (Ioo_subset_Ioo_right h2.2.le)).const_smul c⁻¹) ?_ h1
  filter_upwards [ae_sub h2.2.le hb] with s hs
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)

/-- Constant of the coupled estimate. -/
private noncomputable def cK (S : NS Ω) (T a b κ : ℝ) : ℝ :=
  S.C * (2 * a ^ (0 : ℝ) * T + 2 * a ^ ((0 : ℝ) + 1) + 2 * (1 + T) * a ^ (0 : ℝ)) *
      (a⁻¹ * (1 + |κ| * b⁻¹)) +
    S.C * (2 * a ^ (1 / 28 : ℝ) * T + 2 * a ^ ((1 / 28 : ℝ) + 1) + 2 * (1 + T) * a ^ (1 / 28 : ℝ)) *
      (a⁻¹ * |κ| * b⁻¹ * (2 * b ^ (27 / 28 : ℝ) * b⁻¹))

/-- The combined singular weight. -/
private noncomputable def Gw (γ : ℝ) : ℝ := Gs (25 / 28) γ + Gs (26 / 28) γ * Gs (27 / 28) γ

private theorem Gw_tendsto : Tendsto Gw atTop (𝓝 0) := by
  have h1 := (Gs_tendsto (q := 25 / 28) (by norm_num)).add
    ((Gs_tendsto (q := 26 / 28) (by norm_num)).mul (Gs_tendsto (q := 27 / 28) (by norm_num)))
  rw [mul_zero, add_zero] at h1
  exact h1

/-- The fractional power of order `27/28` of a solution, with its bound. -/
private theorem frac_phi (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) {b : ℝ}
    (hb : 0 < b) {φ φt Lφ F₂ : E 3 × ℝ → ℝ} {gφ : E 3 × ℝ → E 3} (hφ : WS Ω T φ φt Lφ gφ 0)
    (mF₂ : MemLp F₂ 2 (volume.restrict (cylinder Ω T)))
    (e2 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), b * φt z - Lφ z = F₂ z) {B γ : ℝ} (hB : 0 ≤ B)
    (hγ : 0 < γ)
    (b2 : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω F₂ s‖ ≤ B * Real.exp (γ * s)) :
    ∃ h2 : ℝ → HO Ω, AEStronglyMeasurable h2 (volume.restrict (Ioo 0 T)) ∧
      (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ k,
        ⟪S.e k, h2 s⟫ = S.l k ^ (27 / 28 : ℝ) * ⟪S.e k, sl Ω φ s⟫) ∧
      ∀ s ∈ Ioo 0 T, ‖h2 s‖ ≤
        2 * b ^ (27 / 28 : ℝ) * (b⁻¹ * B) * (Real.exp (γ * s) * Gs (27 / 28) γ) := by
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 hb.le
  have v2 := hφ.voc0 hΩ S hT hb mF₂ e2
  set h2 : ℝ → HO Ω := fun s => ∫ r in Ioo 0 s, Dg S.e (sy S b (27 / 28) (s - r)) (b⁻¹ • sl Ω F₂ r)
    with hh2
  have h2K : ∀ s ∈ Ioo 0 T, (∀ k, ⟪S.e k, h2 s⟫ =
      ∫ r in Ioo 0 s, sy S b (27 / 28) (s - r) k * ⟪S.e k, b⁻¹ • sl Ω F₂ r⟫) ∧
      ‖h2 s‖ ≤ 2 * b ^ (27 / 28 : ℝ) * (b⁻¹ * B) * (Real.exp (γ * s) * Gs (27 / 28) γ) := by
    intro s hs
    have := KH S (p := 27 / 28) hb (by norm_num) (by norm_num) (t := s) (B := b⁻¹ * B)
      (by positivity) hγ (h := fun r => b⁻¹ • sl Ω F₂ r)
      (((aesm_sl S mF₂).mono_set (Ioo_subset_Ioo_right hs.2.le)).const_smul b⁻¹) (by
        filter_upwards [ae_sub hs.2.le b2] with r hr
        rw [norm_smul, Real.norm_of_nonneg hb0, mul_assoc]
        exact mul_le_mul_of_nonneg_left hr hb0)
    exact ⟨this.1, this.2.1⟩
  have h2modes : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ k,
      ⟪S.e k, h2 s⟫ = S.l k ^ (27 / 28 : ℝ) * ⟪S.e k, sl Ω φ s⟫ := by
    filter_upwards [v2, ae_restrict_mem measurableSet_Ioo] with s a1 a2 k
    rw [(h2K s a2).1 k, a1 k, ← integral_const_mul]
    congr 1 with r
    simp only [sy, Real.rpow_zero, one_mul]; ring
  refine ⟨h2, aesm_of_modes S fun k => ?_, h2modes, fun s hs => (h2K s hs).2⟩
  refine ((integrable_inner_sl hφ.time.1 (S.e k)).aestronglyMeasurable.const_mul
    (S.l k ^ (27 / 28 : ℝ))).congr ?_
  filter_upwards [h2modes] with s hs using (hs k).symm

private theorem alg_modes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {e f f₂ L φ φt h2 G : H}
    {a b κ l l1 l2 : ℝ} (hl : l1 * l2 = l) (hG : G = (1 : ℝ) • f + (-κ) • φt)
    (hφt : φt = b⁻¹ • f₂ + b⁻¹ • L) (hL : ⟪e, L⟫ = -(l * ⟪e, φ⟫)) (hh : ⟪e, h2⟫ = l2 * ⟪e, φ⟫) :
    ⟪e, a⁻¹ • G⟫ = ⟪e, a⁻¹ • (f - (κ * b⁻¹) • f₂)⟫ + l1 * ⟪e, (a⁻¹ * κ * b⁻¹) • h2⟫ := by
  rw [inner_smul_right, hG, inner_add_right, inner_smul_right, inner_smul_right, hφt,
    inner_add_right, inner_smul_right, inner_smul_right, hL, inner_smul_right, inner_sub_right,
    inner_smul_right, inner_smul_right, hh]
  linear_combination (-(a⁻¹ * κ * b⁻¹ * ⟪e, φ⟫)) * hl

/-- Modes of the forcing term in the coupled equation. -/
private theorem force_modes (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) {a b κ : ℝ} (hb : 0 < b)
    {φ φt Lφ F F₂ : E 3 × ℝ → ℝ} {gφ : E 3 × ℝ → E 3} (hφ : WS Ω T φ φt Lφ gφ 0)
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (mF₂ : MemLp F₂ 2 (volume.restrict (cylinder Ω T)))
    (e2 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), b * φt z - Lφ z = F₂ z) {h2 : ℝ → HO Ω}
    (h2modes : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ k,
      ⟪S.e k, h2 s⟫ = S.l k ^ (27 / 28 : ℝ) * ⟪S.e k, sl Ω φ s⟫) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ∀ k,
      ⟪S.e k, a⁻¹ • sl Ω (fun z => 1 * F z + -κ * φt z) s⟫ =
        ⟪S.e k, a⁻¹ • (sl Ω F s - (κ * b⁻¹) • sl Ω F₂ s)⟫ +
          S.l k ^ (1 / 28 : ℝ) * ⟪S.e k, (a⁻¹ * κ * b⁻¹) • h2 s⟫ := by
  have := S.cκ
  have e3 : φt =ᵐ[volume.restrict (cylinder Ω T)] fun z => b⁻¹ * F₂ z + b⁻¹ * Lφ z := by
    filter_upwards [e2] with z hz; rw [← hz]; field_simp; ring
  filter_upwards [sl_comb mF hφ.time.2.1 1 (-κ), sl_congr e3, sl_comb mF₂ hφ.lap.2.1 b⁻¹ b⁻¹,
    ae_all_iff.2 (hφ.mode_lap hΩ S), h2modes] with s c1 c2 c3 c4 c5 k
  refine alg_modes ?_ c1 (c2.trans c3) (c4 k) (c5 k)
  rw [← Real.rpow_add' (S.l0 k) (by norm_num)]; norm_num

/-- Assembly of the two kernel contributions at a fixed time. -/
private theorem assemble (S : NS Ω) {a : ℝ} (ha : 0 < a) {t γ B₁ B₂ : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (h1 : 0 ≤ B₁) (h2 : 0 ≤ B₂) (hγ : 0 < γ) {G q₁ q₂ : ℝ → HO Ω} {v : HO Ω}
    (m1 : AEStronglyMeasurable q₁ (volume.restrict (Ioo 0 t)))
    (m2 : AEStronglyMeasurable q₂ (volume.restrict (Ioo 0 t)))
    (n1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖q₁ s‖ ≤ B₁ * Real.exp (γ * s))
    (n2 : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ‖q₂ s‖ ≤ B₂ * Real.exp (γ * s))
    (hv : ∀ k, ⟪S.e k, v⟫ = ∫ s in Ioo 0 t, sy S a 0 (t - s) k * ⟪S.e k, G s⟫)
    (hG : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), ∀ k,
      ⟪S.e k, G s⟫ = ⟪S.e k, q₁ s⟫ + S.l k ^ (1 / 28 : ℝ) * ⟪S.e k, q₂ s⟫) :
    ∃ q : C(closure Ω, ℝ), jc Ω q = v ∧ ‖q‖ ≤
      S.C * (2 * a ^ (0 : ℝ) * T + 2 * a ^ ((0 : ℝ) + 1) + 2 * (1 + T) * a ^ (0 : ℝ)) * B₁ *
        (Real.exp (γ * t) * Gs (0 + 25 / 28) γ) +
      S.C * (2 * a ^ (1 / 28 : ℝ) * T + 2 * a ^ ((1 / 28 : ℝ) + 1) +
        2 * (1 + T) * a ^ (1 / 28 : ℝ)) * B₂ * (Real.exp (γ * t) * Gs (1 / 28 + 25 / 28) γ) := by
  have k1 := KH S ha (p := 0) le_rfl zero_lt_one h1 hγ m1 n1
  have k2 := KH S ha (p := 1 / 28) (by norm_num) (by norm_num) h2 hγ m2 n2
  obtain ⟨u1, hu1, hu1'⟩ := KC S ha (p := 0) le_rfl (by norm_num) ht htT h1 hγ m1 n1 k1.1
  obtain ⟨u2, hu2, hu2'⟩ := KC S ha (p := 1 / 28) (by norm_num) (by norm_num)
    ht htT h2 hγ m2 n2 k2.1
  refine ⟨u1 + u2, ?_, (norm_add_le _ _).trans (add_le_add hu1' hu2')⟩
  rw [map_add, hu1, hu2]
  refine basis_ext (b := S.e) fun k => ?_
  have j1 : Integrable (fun s => sy S a 0 (t - s) k * ⟪S.e k, q₁ s⟫)
      (volume.restrict (Ioo 0 t)) := by
    refine (k1.2.2.const_inner (𝕜 := ℝ) (S.e k)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact inner_Dg (sy_le S ha le_rfl (by norm_num) (by linarith [hs.2])) _ _
  have j2 : Integrable (fun s => sy S a (1 / 28) (t - s) k * ⟪S.e k, q₂ s⟫)
      (volume.restrict (Ioo 0 t)) := by
    refine (k2.2.2.const_inner (𝕜 := ℝ) (S.e k)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact inner_Dg (sy_le S ha (by norm_num) (by norm_num) (by linarith [hs.2])) _ _
  rw [inner_add_right, k1.1, k2.1, hv k, ← integral_add j1 j2]
  refine integral_congr_ae ?_
  filter_upwards [hG] with s hs
  rw [hs k]
  simp only [sy, Real.rpow_zero, one_mul]; ring

private theorem arith_coupled {X₁ X₂ y₁ y₂ B e g₁ g₂ g₃ : ℝ} (h1 : 0 ≤ X₁) (h2 : 0 ≤ X₂)
    (h3 : 0 ≤ y₁)
    (h4 : 0 ≤ y₂) (hB : 0 ≤ B) (he : 0 ≤ e) (hg1 : 0 ≤ g₁) (hg2 : 0 ≤ g₂) (hg3 : 0 ≤ g₃) :
    X₁ * (y₁ * B) * (e * g₁) + X₂ * (y₂ * B * g₃) * (e * g₂) ≤
      (X₁ * y₁ + X₂ * y₂) * B * e * (g₁ + g₂ * g₃) := by
  have a1 : 0 ≤ X₁ * y₁ * B * e * (g₂ * g₃) := by positivity
  have a2 : 0 ≤ X₂ * y₂ * B * e * g₁ := by positivity
  linarith

private theorem norm_comb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f f₂ : H}
    {a b κ X : ℝ} (ha0 : 0 ≤ a⁻¹) (hb0 : 0 ≤ b⁻¹) (d1 : ‖f‖ ≤ X) (d2 : ‖f₂‖ ≤ X) :
    ‖a⁻¹ • (f - (κ * b⁻¹) • f₂)‖ ≤ a⁻¹ * (1 + |κ| * b⁻¹) * X := by
  rw [norm_smul, Real.norm_of_nonneg ha0]
  have d3 : ‖f - (κ * b⁻¹) • f₂‖ ≤ X + |κ| * b⁻¹ * X := by
    refine (norm_sub_le _ _).trans (add_le_add d1 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb0]
    exact mul_le_mul_of_nonneg_left d2 (by positivity)
  calc _ ≤ a⁻¹ * (X + |κ| * b⁻¹ * X) := mul_le_mul_of_nonneg_left d3 ha0
    _ = _ := by ring

/-- Weighted uniform estimate for the heat equation forced by the time derivative of another
solution of a heat equation. -/
private theorem coupled_est (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) {a b κ : ℝ}
    (ha : 0 < a)
    (hb : 0 < b) {u ut Lu φ φt Lφ F F₂ : E 3 × ℝ → ℝ} {g gφ : E 3 × ℝ → E 3}
    (hu : WS Ω T u ut Lu g 0) (hφ : WS Ω T φ φt Lφ gφ 0)
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (mF₂ : MemLp F₂ 2 (volume.restrict (cylinder Ω T)))
    (e1 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), a * ut z + κ * φt z - Lu z = F z)
    (e2 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), b * φt z - Lφ z = F₂ z) {B γ : ℝ} (hB : 0 ≤ B)
    (hγ : 0 < γ) (b1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω F s‖ ≤ B * Real.exp (γ * s))
    (b2 : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω F₂ s‖ ≤ B * Real.exp (γ * s)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ q : C(closure Ω, ℝ), jc Ω q = sl Ω u t ∧
      ‖q‖ ≤ cK S T a b κ * B * Real.exp (γ * t) * Gw γ := by
  have ha0 : 0 ≤ a⁻¹ := inv_nonneg.2 ha.le
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 hb.le
  have mF' : MemLp (fun z => 1 * F z + -κ * φt z) 2 (volume.restrict (cylinder Ω T)) :=
    (mF.const_mul 1).add (hφ.time.2.1.const_mul (-κ))
  have v1 := hu.voc0 hΩ S hT ha mF' (by filter_upwards [e1] with z hz; rw [← hz]; ring)
  have hGε := Gs_nonneg (q := 27 / 28) (by norm_num) hγ
  obtain ⟨h2, h2m, h2modes, h2b⟩ := frac_phi hΩ S hT hb hφ mF₂ e2 hB hγ b2
  have hmode := force_modes (a := a) (κ := κ) hΩ S hb hφ mF mF₂ e2 h2modes
  filter_upwards [v1, ae_restrict_mem measurableSet_Ioo] with t w1 w2
  have hst : t ≤ T := w2.2.le
  have B1 : 0 ≤ a⁻¹ * (1 + |κ| * b⁻¹) * B := by positivity
  have B2 : 0 ≤ a⁻¹ * |κ| * b⁻¹ * (2 * b ^ (27 / 28 : ℝ) * b⁻¹) * B * Gs (27 / 28) γ := by
    positivity
  have hs1 := aesm_sl S mF
  have hs2 := aesm_sl S mF₂
  obtain ⟨q, hq1, hq2⟩ := assemble S ha w2.1 hst B1 B2 hγ
    (q₁ := fun s => a⁻¹ • (sl Ω F s - (κ * b⁻¹) • sl Ω F₂ s))
    (q₂ := fun s => (a⁻¹ * κ * b⁻¹) • h2 s)
    (((hs1.sub (hs2.const_smul (κ * b⁻¹))).const_smul a⁻¹).mono_set (Ioo_subset_Ioo_right hst))
    ((h2m.const_smul (a⁻¹ * κ * b⁻¹)).mono_set (Ioo_subset_Ioo_right hst)) (by
      filter_upwards [ae_sub hst b1, ae_sub hst b2] with s d1 d2
      rw [mul_assoc]
      exact norm_comb ha0 hb0 d1 d2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s d1
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
      calc _ ≤ a⁻¹ * |κ| * b⁻¹ * (2 * b ^ (27 / 28 : ℝ) * (b⁻¹ * B) *
            (Real.exp (γ * s) * Gs (27 / 28) γ)) :=
            mul_le_mul_of_nonneg_left (h2b s ⟨d1.1, d1.2.trans_le hst⟩) (by positivity)
        _ = _ := by ring) w1 (ae_sub hst hmode)
  refine ⟨q, hq1, hq2.trans ?_⟩
  rw [show (0 : ℝ) + 25 / 28 = 25 / 28 by norm_num,
    show (1 / 28 : ℝ) + 25 / 28 = 26 / 28 by norm_num, cK, Gw]
  have hC := S.C0
  exact arith_coupled (by positivity) (by positivity) (by positivity) (by positivity) hB
    (Real.exp_pos _).le (Gs_nonneg (by norm_num) hγ) (Gs_nonneg (by norm_num) hγ) hGε

end

/-! ### Continuity in time with values in continuous functions -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} [CompactSpace (closure Ω)] {T c : ℝ}

private theorem arith_KC2 {τ T p b C A : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hA : 0 ≤ A) : C * √(τ / (1 + T)) ^ (3 / 14 : ℝ) *
      (A * τ ^ (-(p + 1)) * b + (√(τ / (1 + T)))⁻¹ ^ 2 * (A * τ ^ (-p) * b)) ≤
      C * A * (2 + T) * (τ ^ (-(p + 25 / 28)) * b) := by
  have hT : 0 < 1 + T := by linarith
  have hT2 : 0 ≤ 2 + T := by linarith
  have h1 : (√(τ / (1 + T)))⁻¹ ^ 2 = (1 + T) * τ⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity), inv_div, div_eq_mul_inv]
  have h2 : τ ^ (-p) = τ * τ ^ (-(p + 1)) := by
    nth_rewrite 2 [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; ring
  have h3 : √(τ / (1 + T)) ^ (3 / 14 : ℝ) ≤ τ ^ (3 / 28 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have : (1 / 2 * (3 / 14) : ℝ) = 3 / 28 := by norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (div_le_self hτ.le (by linarith)) (by norm_num)
  have h4 : τ ^ (3 / 28 : ℝ) * τ ^ (-(p + 1)) = τ ^ (-(p + 25 / 28)) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  have hq : 0 ≤ τ ^ (-(p + 1)) := by positivity
  rw [h1, h2]
  have h5 : A * τ ^ (-(p + 1)) * b + (1 + T) * τ⁻¹ * (A * (τ * τ ^ (-(p + 1))) * b) =
      A * (2 + T) * (τ ^ (-(p + 1)) * b) := by field_simp; ring
  rw [h5, ← h4]
  calc _ ≤ C * τ ^ (3 / 28 : ℝ) * (A * (2 + T) * (τ ^ (-(p + 1)) * b)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) (by positivity)
    _ = _ := by ring

/-- Uniform bound of a kernel integral with power-type symbol bounds on a time interval. -/
private theorem KC2 (S : NS Ω) (hT : 0 < T) {p A : ℝ} (hp1 : p + 25 / 28 < 1) (hA : 0 ≤ A)
    {t₀ t B : ℝ}
    (ht₀ : 0 ≤ t₀) (htT : t ≤ T) (hB : 0 ≤ B) {h : ℝ → HO Ω} {σ : ℝ → S.κ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict (Ioo t₀ t)))
    (hσ : ∀ k, AEStronglyMeasurable (fun s => σ s k) (volume.restrict (Ioo t₀ t)))
    (s1 : ∀ s ∈ Ioo t₀ t, ∀ k, |σ s k| ≤ A * (t - s) ^ (-p))
    (s2 : ∀ s ∈ Ioo t₀ t, ∀ k, (1 + S.l k) * |σ s k| ≤ A * (t - s) ^ (-(p + 1)))
    (hb : ∀ᵐ s ∂(volume.restrict (Ioo t₀ t)), ‖h s‖ ≤ B) :
    ∃ q : C(closure Ω, ℝ), (∀ k, ⟪S.e k, jc Ω q⟫ = ∫ s in Ioo t₀ t, σ s k * ⟪S.e k, h s⟫) ∧
      ‖q‖ ≤ S.C * A * (2 + T) * B * (Real.exp t * Gs (p + 25 / 28) 1) := by
  obtain ⟨i1, i2⟩ := sing_int (t := t) hp1 one_pos
  have hsub : Ioo t₀ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left ht₀
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioo t₀ t)), s ∈ Ioo t₀ t ∧ 0 < t - s ∧ t - s ≤ T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact ⟨hs, by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨j1, -⟩ := sing_int (q := p) (t := t) (by linarith) one_pos
  have hdom : ∀ᵐ s ∂(volume.restrict (Ioo t₀ t)), ‖A * (t - s) ^ (-p) * ‖h s‖‖ ≤
      A * B * ((t - s) ^ (-p) * Real.exp (1 * s)) := by
    filter_upwards [hmem, hb] with s hs h1
    have h2 : 0 ≤ (t - s) ^ (-p) := Real.rpow_nonneg hs.2.1.le _
    have h3 : 1 ≤ Real.exp (1 * s) := Real.one_le_exp (by linarith [hs.1.1])
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ A * (t - s) ^ (-p) * (B * Real.exp (1 * s)) :=
          mul_le_mul_of_nonneg_left (h1.trans (le_mul_of_one_le_right hB h3)) (by positivity)
      _ = _ := by ring
  have hNi : Integrable (fun s => A * (t - s) ^ (-p) * ‖h s‖) (volume.restrict (Ioo t₀ t)) := by
    refine Integrable.mono' (Integrable.const_mul (j1.mono_set hsub) (A * B)) ?_ hdom
    have : Measurable fun s : ℝ => A * (t - s) ^ (-p) := by fun_prop
    exact this.aestronglyMeasurable.mul hh.norm
  obtain ⟨hv, -, -⟩ := kerH S hh hσ (N := fun s => A * (t - s) ^ (-p))
    (by filter_upwards [hmem] with s hs k using s1 s hs.1 k)
    (by filter_upwards [hmem] with s hs; have := hs.2.1; positivity) hNi
  have hK0 : 0 ≤ S.C * A * (2 + T) * B := by have := S.C0; positivity
  obtain ⟨q, hq1, hq2⟩ := kerC S hh hσ (N := fun s => A * (t - s) ^ (-p))
    (N' := fun s => A * (t - s) ^ (-(p + 1))) (ρ := fun s => √((t - s) / (1 + T)))
    (W := fun s => S.C * A * (2 + T) * B * ((t - s) ^ (-(p + 25 / 28)) * Real.exp (1 * s)))
    (by filter_upwards [hmem] with s hs k using s2 s hs.1 k)
    (by filter_upwards [hmem] with s hs k using s1 s hs.1 k)
    (by filter_upwards [hmem] with s hs; have := hs.2.1; constructor <;> positivity)
    (by
      filter_upwards [hmem] with s hs
      refine ⟨Real.sqrt_pos.2 (div_pos hs.2.1 (by linarith)), ?_⟩
      rw [Real.sqrt_le_one]
      rw [div_le_one (by linarith)]; linarith [hs.2.2])
    (by
      filter_upwards [hmem, hb] with s hs h1
      refine (arith_KC2 hs.2.1 hs.2.2 (norm_nonneg _) S.C0 hA).trans ?_
      have h2 : 0 ≤ (t - s) ^ (-(p + 25 / 28)) := Real.rpow_nonneg hs.2.1.le _
      have h3 : 1 ≤ Real.exp (1 * s) := Real.one_le_exp (by linarith [hs.1.1])
      have h4 : ‖h s‖ ≤ B * Real.exp (1 * s) := h1.trans (le_mul_of_one_le_right hB h3)
      have h5 : 0 ≤ S.C * A * (2 + T) := by have := S.C0; positivity
      calc _ ≤ S.C * A * (2 + T) * ((t - s) ^ (-(p + 25 / 28)) * (B * Real.exp (1 * s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h2) h5
        _ = _ := by ring)
    ((i1.mono_set hsub).const_mul _) hv
  refine ⟨q, fun k => by rw [hq1, hv], hq2.trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  refine le_trans (setIntegral_mono_set i1 ?_ (ae_of_all _ fun s hs => hsub hs)) (by
    simpa using i2)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have : 0 ≤ t - s := by linarith [hs.2]
  positivity

private theorem one_sub_exp_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hq1 : q ≤ 1) :
    1 - Real.exp (-x) ≤ x ^ q := by
  rcases le_total x 1 with h | h
  · have h1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    refine h1.trans ?_
    rcases hx.eq_or_lt with rfl | hx0
    · rw [Real.zero_rpow hq.ne']
    · calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hx0 h hq1
  · have : 1 ≤ x ^ q := Real.one_le_rpow h hq.le
    linarith [Real.exp_pos (-x)]

/-- Symbol of the time increment. -/
private theorem sy_diff (S : NS Ω) (hc : 0 < c) {q τ δ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (k : S.κ) : |sy S c 0 (τ + δ) k - sy S c 0 τ k| ≤ (δ / c) ^ q * sy S c q τ k := by
  have hl := S.l0 k
  have e : sy S c 0 (τ + δ) k - sy S c 0 τ k =
      -(Real.exp (-(S.l k / c * τ)) * (1 - Real.exp (-(S.l k * (δ / c))))) := by
    rw [sy, sy, Real.rpow_zero, one_mul, one_mul, mul_sub, mul_one, ← Real.exp_add]
    rw [neg_sub]; congr 2; ring
  have h1 : 0 ≤ 1 - Real.exp (-(S.l k * (δ / c))) := by
    rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h1), sy]
  have h2 := one_sub_exp_le (x := S.l k * (δ / c)) (by positivity) hq hq1
  rw [Real.mul_rpow hl (by positivity)] at h2
  calc _ ≤ Real.exp (-(S.l k / c * τ)) * (S.l k ^ q * (δ / c) ^ q) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

private theorem sy_succ (S : NS Ω) {p τ : ℝ} (hp : 0 ≤ p) (k : S.κ) :
    S.l k * sy S c p τ k = sy S c (p + 1) τ k := by
  rw [sy, sy, Real.rpow_add_one' (S.l0 k) (by linarith)]; ring

private theorem arith_a0 {τ T c : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hc : 0 < c) {l y : ℝ}
    (h1 : y ≤ 2) (h2 : l * y ≤ 2 * c * τ ^ (-1 : ℝ)) :
    y ≤ (2 + 2 * T + 2 * c) * τ ^ (-(0 : ℝ)) ∧
      (1 + l) * y ≤ (2 + 2 * T + 2 * c) * τ ^ (-((0 : ℝ) + 1)) := by
  have hi : τ ^ (-1 : ℝ) = τ⁻¹ := Real.rpow_neg_one τ
  have hti : 0 < τ⁻¹ := inv_pos.2 hτ
  have e : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  rw [neg_zero, Real.rpow_zero, zero_add, hi]
  rw [hi] at h2
  constructor
  · linarith
  · have h3 : 2 ≤ 2 * T * τ⁻¹ := by nlinarith
    nlinarith

private theorem arith_q {τ T c q X : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (hc : 0 < c) (hX : 0 ≤ X)
    {l y z : ℝ}
    (hz : z ≤ X * y) (hl : 0 ≤ l) (h1 : y ≤ 2 * c ^ q * τ ^ (-q))
    (h2 : l * y ≤ 2 * c ^ (q + 1) * τ ^ (-(q + 1))) :
    z ≤ X * (2 * c ^ q + 2 * c ^ q * T + 2 * c ^ (q + 1)) * τ ^ (-q) ∧
      (1 + l) * z ≤ X * (2 * c ^ q + 2 * c ^ q * T + 2 * c ^ (q + 1)) * τ ^ (-(q + 1)) := by
  have p1 : 0 ≤ c ^ q := by positivity
  have p2 : 0 ≤ c ^ (q + 1) := by positivity
  have p3 : 0 ≤ τ ^ (-(q + 1)) := by positivity
  have p4 : 0 ≤ τ ^ (-q) := by positivity
  have hT : 0 < T := hτ.trans_le hτT
  have e : τ ^ (-q) = τ * τ ^ (-(q + 1)) := by
    nth_rewrite 2 [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]; congr 1; ring
  constructor
  · refine hz.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) hX
    refine mul_le_mul_of_nonneg_right ?_ p4
    have : 0 ≤ 2 * c ^ q * T := by positivity
    linarith
  · have h3 : (1 + l) * z ≤ X * ((1 + l) * y) := by
      calc (1 + l) * z ≤ (1 + l) * (X * y) := mul_le_mul_of_nonneg_left hz (by linarith)
        _ = _ := by ring
    refine h3.trans ?_
    rw [mul_assoc X]
    refine mul_le_mul_of_nonneg_left ?_ hX
    have h4 : 2 * c ^ q * τ ^ (-q) ≤ 2 * c ^ q * T * τ ^ (-(q + 1)) := by
      rw [e]
      calc 2 * c ^ q * (τ * τ ^ (-(q + 1))) = 2 * c ^ q * τ ^ (-(q + 1)) * τ := by ring
        _ ≤ 2 * c ^ q * τ ^ (-(q + 1)) * T := mul_le_mul_of_nonneg_left hτT (by positivity)
        _ = _ := by ring
    have h5 : 0 ≤ 2 * c ^ q * τ ^ (-(q + 1)) := by positivity
    linarith

private theorem sy_a0 (S : NS Ω) (hc : 0 < c) {τ : ℝ} (hτ : 0 < τ) (hτT : τ ≤ T) (k : S.κ) :
    |sy S c 0 τ k| ≤ (2 + 2 * T + 2 * c) * τ ^ (-(0 : ℝ)) ∧
      (1 + S.l k) * |sy S c 0 τ k| ≤ (2 + 2 * T + 2 * c) * τ ^ (-((0 : ℝ) + 1)) := by
  have h1 := sy_le S hc (p := 0) le_rfl (by norm_num) hτ k
  have h2 := sy_le S hc (p := 1) zero_le_one (by norm_num) hτ k
  rw [abs_of_nonneg (sy_nonneg S _ _ _ k)] at h1 h2 ⊢
  have h3 := sy_succ S (c := c) (p := 0) (τ := τ) le_rfl k
  rw [zero_add] at h3
  refine arith_a0 hτ hτT hc (by simpa using h1) ?_
  rw [h3]; simpa using h2

/-- **Hölder continuity in time** of the solution with bounded source, uniformly on the closure. -/
private theorem holder_rep (hΩ : IsOpen Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c) {h : ℝ → HO Ω}
    (hh : AEStronglyMeasurable h (volume.restrict (Ioo 0 T))) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖h s‖ ≤ B) :
    ∃ (Φ : ℝ → C(closure Ω, ℝ)) (K : ℝ), 0 ≤ K ∧ Φ 0 = 0 ∧
      (∀ t ∈ Icc 0 T, ∀ k, ⟪S.e k, jc Ω (Φ t)⟫ =
        ∫ s in Ioo 0 t, sy S c 0 (t - s) k * ⟪S.e k, h s⟫) ∧
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, t ≤ t' → ‖Φ t' - Φ t‖ ≤ K * (t' - t) ^ (1 / 28 : ℝ) := by
  have hA0 : 0 ≤ 2 + 2 * T + 2 * c := by positivity
  have key : ∀ t ∈ Icc 0 T, ∃ q : C(closure Ω, ℝ), ∀ k, ⟪S.e k, jc Ω q⟫ =
      ∫ s in Ioo 0 t, sy S c 0 (t - s) k * ⟪S.e k, h s⟫ := by
    intro t ht
    obtain ⟨q, hq, -⟩ := KC2 S hT (p := 0) (by norm_num) hA0 le_rfl ht.2 hB
      (hh.mono_set (Ioo_subset_Ioo_right ht.2)) (fun k => sy_aesm S c 0 t k _)
      (fun s hs k => (sy_a0 (T := T) S hc (by linarith [hs.2]) (by linarith [hs.1, ht.2]) k).1)
      (fun s hs k => (sy_a0 (T := T) S hc (by linarith [hs.2]) (by linarith [hs.1, ht.2]) k).2)
      (ae_sub ht.2 hb)
    exact ⟨q, hq⟩
  choose! Φ hΦ using key
  set X : ℝ := 2 * c ^ (1 / 28 : ℝ) + 2 * c ^ (1 / 28 : ℝ) * T + 2 * c ^ ((1 / 28 : ℝ) + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  set M : ℝ := (2 + T) * B * (Real.exp T * Gs (1 / 28 + 25 / 28) 1) with hM
  have hGp : 0 ≤ Gs (1 / 28 + 25 / 28) 1 := Gs_nonneg (by norm_num) one_pos
  have hM0 : 0 ≤ M := by positivity
  have hC := S.C0
  refine ⟨Φ, S.C * (c⁻¹ ^ (1 / 28 : ℝ) * X + (2 + 2 * T + 2 * c)) * M, by positivity, ?_, hΦ, ?_⟩
  · refine jc_injective hΩ (basis_ext (b := S.e) fun k => ?_)
    rw [hΦ 0 ⟨le_rfl, hT.le⟩, map_zero, inner_zero_right, Ioo_self]; simp
  · intro t ht t' ht' htt
    set δ := t' - t with hδ
    have hδ0 : 0 ≤ δ := by linarith
    have hδc : (δ / c) ^ (1 / 28 : ℝ) = c⁻¹ ^ (1 / 28 : ℝ) * δ ^ (1 / 28 : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow hδ0 (by positivity), mul_comm]
    have side1 : ∀ s ∈ Ioo 0 t, ∀ k, |sy S c 0 (t' - s) k - sy S c 0 (t - s) k| ≤
          (δ / c) ^ (1 / 28 : ℝ) * X * (t - s) ^ (-(1 / 28 : ℝ)) ∧
        (1 + S.l k) * |sy S c 0 (t' - s) k - sy S c 0 (t - s) k| ≤
          (δ / c) ^ (1 / 28 : ℝ) * X * (t - s) ^ (-((1 / 28 : ℝ) + 1)) := by
      intro s hs k
      have hτ : 0 < t - s := by linarith [hs.2]
      have d1 := sy_diff S hc (q := 1 / 28) (τ := t - s) (by norm_num) (by norm_num) hδ0 k
      rw [show t - s + δ = t' - s by rw [hδ]; ring] at d1
      have d2 := sy_le S hc (p := 1 / 28) (by norm_num) (by norm_num) hτ k
      have d3 := sy_le S hc (p := 1 / 28 + 1) (by norm_num) (by norm_num) hτ k
      rw [abs_of_nonneg (sy_nonneg S _ _ _ k)] at d2 d3
      rw [← sy_succ S (by norm_num) k] at d3
      exact arith_q hτ (by linarith [hs.1, ht.2]) hc (by positivity) d1 (S.l0 k) d2 d3
    obtain ⟨q1, h1, n1⟩ := KC2 S hT (p := 1 / 28) (A := (δ / c) ^ (1 / 28 : ℝ) * X) (by norm_num)
      (by positivity) le_rfl ht.2 hB (hh.mono_set (Ioo_subset_Ioo_right ht.2))
      (σ := fun s k => sy S c 0 (t' - s) k - sy S c 0 (t - s) k)
      (fun k => (sy_aesm S c 0 t' k _).sub (sy_aesm S c 0 t k _))
      (fun s hs k => (side1 s hs k).1) (fun s hs k => (side1 s hs k).2) (ae_sub ht.2 hb)
    have hpow : ∀ s ∈ Ioo t t', ∀ p : ℝ, (t' - s) ^ (-p) ≤
        δ ^ (1 / 28 : ℝ) * (t' - s) ^ (-(1 / 28 + p)) := by
      intro s hs p
      have hτ : 0 < t' - s := by linarith [hs.2]
      have : (t' - s) ^ (-p) = (t' - s) ^ (1 / 28 : ℝ) * (t' - s) ^ (-(1 / 28 + p)) := by
        rw [← Real.rpow_add hτ]; congr 1; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.le (by linarith [hs.1]) (by norm_num))
        (by positivity)
    have side2 : ∀ s ∈ Ioo t t', ∀ k, |sy S c 0 (t' - s) k| ≤
          δ ^ (1 / 28 : ℝ) * (2 + 2 * T + 2 * c) * (t' - s) ^ (-(1 / 28 : ℝ)) ∧
        (1 + S.l k) * |sy S c 0 (t' - s) k| ≤
          δ ^ (1 / 28 : ℝ) * (2 + 2 * T + 2 * c) * (t' - s) ^ (-((1 / 28 : ℝ) + 1)) := by
      intro s hs k
      have hs0 := sy_a0 (T := T) S hc (by linarith [hs.2] : 0 < t' - s)
        (by linarith [hs.1, ht'.2, ht.1]) k
      have e1 := mul_le_mul_of_nonneg_left (hpow s hs 0) hA0
      have e2 := mul_le_mul_of_nonneg_left (hpow s hs (0 + 1)) hA0
      rw [add_zero] at e1
      rw [zero_add] at e2 hs0
      exact ⟨(hs0.1.trans e1).trans (le_of_eq (by ring)),
        (hs0.2.trans e2).trans (le_of_eq (by ring))⟩
    obtain ⟨q2, h2, n2⟩ := KC2 S hT (p := 1 / 28) (A := δ ^ (1 / 28 : ℝ) * (2 + 2 * T + 2 * c))
      (by norm_num) (by positivity) ht.1 ht'.2 hB
      (hh.mono_set (Ioo_subset_Ioo ht.1 ht'.2)) (σ := fun s k => sy S c 0 (t' - s) k)
      (fun k => sy_aesm S c 0 t' k _) (fun s hs k => (side2 s hs k).1)
      (fun s hs k => (side2 s hs k).2)
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ht.1 ht'.2) hb)
    have hsplit : Φ t' - Φ t = q1 + q2 := by
      refine jc_injective hΩ (basis_ext (b := S.e) fun k => ?_)
      have hi : ∀ (r a b : ℝ), 0 ≤ a → b ≤ T → b ≤ r → Integrable (fun s => sy S c 0 (r - s) k *
          ⟪S.e k, h s⟫) (volume.restrict (Ioo a b)) := by
        intro r a b ha hbT hbr
        refine Integrable.of_bound (C := 2 * B) ((sy_aesm S c 0 r k _).mul
          (aestronglyMeasurable_const.inner (hh.mono_set (Ioo_subset_Ioo ha hbT)))) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hbT) hb,
          ae_restrict_mem measurableSet_Ioo] with s e1 e2
        rw [norm_mul]
        refine mul_le_mul ?_ ((norm_inner_le_norm _ _).trans (by rw [S.en, one_mul]; exact e1))
          (norm_nonneg _) zero_le_two
        have := sy_le S hc (p := 0) le_rfl (by norm_num) (by linarith [e2.2] : 0 < r - s) k
        simpa using this
      have hun : ∫ s in Ioo 0 t', sy S c 0 (t' - s) k * ⟪S.e k, h s⟫ =
          (∫ s in Ioo 0 t, sy S c 0 (t' - s) k * ⟪S.e k, h s⟫) +
            ∫ s in Ioo t t', sy S c 0 (t' - s) k * ⟪S.e k, h s⟫ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc ht.1 htt]
        refine setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ?_ ?_
        · exact (integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).2
            (hi t' 0 t le_rfl ht.2 htt)
        · exact (integrableOn_Ioc_iff_integrableOn_Ioo eNorm_ne_top).2
            (hi t' t t' ht.1 ht'.2 le_rfl)
      rw [map_sub, map_add, inner_sub_right, inner_add_right, hΦ t' ht' k, hΦ t ht k,
        h1 k, h2 k, hun]
      have : ∫ s in Ioo 0 t, (sy S c 0 (t' - s) k - sy S c 0 (t - s) k) * ⟪S.e k, h s⟫ =
          (∫ s in Ioo 0 t, sy S c 0 (t' - s) k * ⟪S.e k, h s⟫) -
            ∫ s in Ioo 0 t, sy S c 0 (t - s) k * ⟪S.e k, h s⟫ := by
        rw [← integral_sub (hi t' 0 t le_rfl ht.2 htt) (hi t 0 t le_rfl ht.2 le_rfl)]
        simp_rw [sub_mul]
      rw [this]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hexp : ∀ r ≤ T, Real.exp r * Gs (1 / 28 + 25 / 28) 1 ≤
        Real.exp T * Gs (1 / 28 + 25 / 28) 1 := fun r hr =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hr) hGp
    have f1 : ‖q1‖ ≤ S.C * (c⁻¹ ^ (1 / 28 : ℝ) * X) * M * δ ^ (1 / 28 : ℝ) := by
      refine n1.trans ((mul_le_mul_of_nonneg_left (hexp t ht.2) (by positivity)).trans ?_)
      rw [hδc, hM]; exact le_of_eq (by ring)
    have f2 : ‖q2‖ ≤ S.C * (2 + 2 * T + 2 * c) * M * δ ^ (1 / 28 : ℝ) := by
      refine n2.trans ((mul_le_mul_of_nonneg_left (hexp t' ht'.2) (by positivity)).trans ?_)
      rw [hM]; exact le_of_eq (by ring)
    calc _ ≤ _ := add_le_add f1 f2
      _ = _ := by ring

end

/-! ### The linear system: existence and slice bounds -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

section
variable [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
/-- A square-integrable function with vanishing slices vanishes. -/
private theorem zero_of_slices {w : E 3 × ℝ → ℝ} (mw : MemLp w 2 (volume.restrict (cylinder Ω T)))
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω), w (x, t) = 0) :
    w =ᵐ[volume.restrict (cylinder Ω T)] fun _ => 0 := by
  refine ae_eq_of_sl mw MemLp.zero ?_
  have hz' : MemLp (fun _ : E 3 => (0 : ℝ)) 2 (volume.restrict Ω) := MemLp.zero
  filter_upwards [h, slice_memLp mw] with t h1 h2
  have e0 : sl Ω (fun _ => (0 : ℝ)) t = 0 := by
    refine (sl_eq_iff (F := fun _ => (0 : ℝ)) hz' 0).2 ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx]; rfl
  rw [e0, sl_eq_iff h2]
  filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x a1 a2
  rw [a1, a2]; rfl

/-- Uniform bounds on slices give pointwise bounds on the cylinder. -/
private theorem bound_of_slices {u : E 3 × ℝ → ℝ} (mu : MemLp u 2 (volume.restrict (cylinder Ω T)))
    {R : ℝ → ℝ} (hR : Continuous R) (hR0 : ∀ t, 0 ≤ R t)
    (h : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ q : C(closure Ω, ℝ), jc Ω q = sl Ω u t ∧ ‖q‖ ≤ R t) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |u z| ≤ R z.2 := by
  have mw : MemLp (fun z : E 3 × ℝ => max (|u z| - R z.2) 0) 2
      (volume.restrict (cylinder Ω T)) := by
    refine MemLp.of_le mu ((mu.aestronglyMeasurable.norm.sub
      (hR.comp continuous_snd).aestronglyMeasurable).sup aestronglyMeasurable_const)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by rw [Real.norm_eq_abs]; linarith [hR0 z.2]) (norm_nonneg _)
  have h1 := zero_of_slices mw (by
    filter_upwards [h, slice_memLp mu] with t ⟨q, hq, hqR⟩ h2
    filter_upwards [sl_coe h2, jc_coe q] with x a1 a2
    have : u (x, t) = ex q x := by rw [← a1, ← hq, a2]
    rw [this, max_eq_right]
    linarith [abs_ex_le q x])
  filter_upwards [h1] with z hz
  have := le_max_left (|u z| - R z.2) 0
  rw [hz] at this; linarith

private theorem lin_int {α : Type*} [MeasurableSpace α] {ν : Measure α} {F F' φ : α → ℝ}
    (hF : MemLp F 2 ν) (hF' : MemLp F' 2 ν) (hφ : MemLp φ 2 ν) (r s : ℝ) :
    ∫ z, (r * F z + s * F' z) * φ z ∂ν = r * (∫ z, F z * φ z ∂ν) + s * ∫ z, F' z * φ z ∂ν := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((int_mul hF hφ).const_mul r)
    ((int_mul hF' hφ).const_mul s)]
  congr 1 with z; ring

omit [CompactSpace (closure Ω)] in
/-- Weak solutions form a linear space. -/
private theorem WS.comb {u ut Lu u' ut' Lu' : E 3 × ℝ → ℝ} {g g' : E 3 × ℝ → E 3} {a a' : E 3 → ℝ}
    (h : WS Ω T u ut Lu g a) (h' : WS Ω T u' ut' Lu' g' a') (r s : ℝ) :
    WS Ω T (fun z => r * u z + s * u' z) (fun z => r * ut z + s * ut' z)
      (fun z => r * Lu z + s * Lu' z) (fun z => r • g z + s • g' z)
      (fun x => r * a x + s * a' x) := by
  have hc : ∀ {ν : Measure (E 3 × ℝ)} {F F' : E 3 × ℝ → ℝ}, MemLp F 2 ν → MemLp F' 2 ν →
      MemLp (fun z => r * F z + s * F' z) 2 ν := fun h1 h2 => (h1.const_mul r).add (h2.const_mul s)
  have hD : ∀ {ψ : E 3 × ℝ → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ h : E 3 × ℝ,
      MemLp (fun z => fderiv ℝ ψ z h) 2 (volume.restrict (cylinder Ω T)) := fun h1 h2 h =>
    memLp_cc (cont_fderiv h1 h) (h2.fderiv_apply (𝕜 := ℝ) h)
  obtain ⟨m1, m2, m3, m4⟩ := h.time
  obtain ⟨n1, n2, n3, n4⟩ := h'.time
  obtain ⟨⟨-, k2, k3⟩, k4, k5⟩ := h.lap
  obtain ⟨⟨-, l2, l3⟩, l4, l5⟩ := h'.lap
  refine ⟨⟨hc m1 n1, hc m2 n2, (m3.const_mul r).add (n3.const_mul s), fun ψ hψ => ?_⟩,
    (h.mg.const_smul r).add (h'.mg.const_smul s), ⟨⟨hc m1 n1, fun i => ?_, fun ψ hψ i => ?_⟩,
      hc k4 l4, fun v hv => ?_⟩⟩
  · rw [lin_int m1 n1 (hD hψ.1 hψ.2.1 _), lin_int m2 n2 (memLp_cc hψ.1.continuous hψ.2.1),
      lin_int m3 n3 ((slice_test hψ.1 hψ.2.1 0).memLp 2 _)]
    linear_combination r * m4 ψ hψ + s * n4 ψ hψ
  · exact ((k2 i).const_mul r).add ((l2 i).const_mul s)
  · have := lin_int (k2 i) (l2 i) (memLp_cc hψ.1.continuous hψ.2.1) r s
    rw [lin_int m1 n1 (hD hψ.1 hψ.2.1 _), k3 ψ hψ i, l3 ψ hψ i]
    refine Eq.trans ?_ (congrArg Neg.neg this.symm)
    ring
  · have e : ∫ z in cylinder Ω T, ∑ i, (r • g z + s • g' z) i *
        fderiv ℝ v z (EuclideanSpace.single i 1, 0) =
        r * (∫ z in cylinder Ω T, ∑ i, g z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0)) +
        s * ∫ z in cylinder Ω T, ∑ i, g' z i * fderiv ℝ v z (EuclideanSpace.single i 1, 0) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((integrable_finsetSum _ fun i _ => int_mul (k2 i) (hD hv.1 hv.2.1 _)).const_mul r)
        ((integrable_finsetSum _ fun i _ => int_mul (l2 i) (hD hv.1 hv.2.1 _)).const_mul s)]
      congr 1 with z
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [lin_int k4 l4 (memLp_cc hv.1.continuous hv.2.1), e]
    linear_combination r * k5 v hv + s * l5 v hv

omit [CompactSpace (closure Ω)] in
/-- Weak solutions may be changed on null sets. -/
private theorem WS.congr {u u' ut Lu : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a a' : E 3 → ℝ}
    (h : WS Ω T u ut Lu g a) (hu : u =ᵐ[volume.restrict (cylinder Ω T)] u')
    (ha : a =ᵐ[volume.restrict Ω] a') : WS Ω T u' ut Lu g a' := by
  obtain ⟨m1, m2, m3, m4⟩ := h.time
  obtain ⟨⟨-, k2, k3⟩, k4, k5⟩ := h.lap
  have e : ∀ φ : E 3 × ℝ → ℝ, ∫ z in cylinder Ω T, u' z * φ z = ∫ z in cylinder Ω T, u z * φ z :=
    fun φ => integral_congr_ae (by filter_upwards [hu] with z hz; rw [hz])
  have e' : ∀ φ : E 3 → ℝ, ∫ x in Ω, a' x * φ x = ∫ x in Ω, a x * φ x :=
    fun φ => integral_congr_ae (by filter_upwards [ha] with z hz; rw [hz])
  refine ⟨⟨m1.ae_eq hu, m2, m3.ae_eq ha, fun ψ hψ => ?_⟩, h.mg,
    ⟨⟨m1.ae_eq hu, k2, fun ψ hψ i => ?_⟩, k4, k5⟩⟩
  · rw [e, e']; exact m4 ψ hψ
  · rw [e]; exact k3 ψ hψ i

/-- The linear system with zero initial values. -/
private def LS (Ω : Set (E 3)) (T α β χ : ℝ) (f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ) : Prop :=
  ∃ μt φt wt Lμ Lφ Lw : E 3 × ℝ → ℝ, ∃ gμ gφ gw : E 3 × ℝ → E 3,
    WS Ω T μ μt Lμ gμ 0 ∧ WS Ω T φ φt Lφ gφ 0 ∧ WS Ω T w wt Lw gw 0 ∧
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), α * μt z + φt z - Lμ z = f₁ z ∧
      β * φt z - Lφ z = f₂ z ∧ wt z + χ * φt z - Lw z = f₃ z

variable {α β χ : ℝ}

omit [CompactSpace (closure Ω)] in
private theorem LS.comb {f₁ f₂ f₃ μ φ w f₁' f₂' f₃' μ' φ' w' : E 3 × ℝ → ℝ}
    (h : LS Ω T α β χ f₁ f₂ f₃ μ φ w) (h' : LS Ω T α β χ f₁' f₂' f₃' μ' φ' w') (r s : ℝ) :
    LS Ω T α β χ (fun z => r * f₁ z + s * f₁' z) (fun z => r * f₂ z + s * f₂' z)
      (fun z => r * f₃ z + s * f₃' z) (fun z => r * μ z + s * μ' z) (fun z => r * φ z + s * φ' z)
      (fun z => r * w z + s * w' z) := by
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, h1, h2, h3, h4⟩ := h
  obtain ⟨μt', φt', wt', Lμ', Lφ', Lw', gμ', gφ', gw', h1', h2', h3', h4'⟩ := h'
  have e0 : (fun x : E 3 => r * (0 : E 3 → ℝ) x + s * (0 : E 3 → ℝ) x) = 0 := by
    ext x; simp
  have c1 := h1.comb h1' r s
  have c2 := h2.comb h2' r s
  have c3 := h3.comb h3' r s
  rw [e0] at c1 c2 c3
  refine ⟨_, _, _, _, _, _, _, _, _, c1, c2, c3, ?_⟩
  filter_upwards [h4, h4'] with z ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  exact ⟨by linear_combination r * a1 + s * b1, by linear_combination r * a2 + s * b2,
    by linear_combination r * a3 + s * b3⟩

/-- Existence for a single heat equation with zero initial value. -/
private theorem heat0 (hΩ : IsOpen Ω) (S : NS Ω) (hT : 0 < T) {c : ℝ} (hc : 0 < c) {f : E 3 × ℝ → ℝ}
    (mf : MemLp f 2 (volume.restrict (cylinder Ω T))) :
    ∃ u ut Lu : E 3 × ℝ → ℝ, ∃ g : E 3 × ℝ → E 3, WS Ω T u ut Lu g 0 ∧
      ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = f z := by
  obtain ⟨u, ut, Lu, g, h⟩ := heat_exists S hΩ hT hc (mf.toLp f) 0
  refine ⟨u, ut, Lu, g, h.ws.congr EventuallyEq.rfl ?_, ?_⟩
  · rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _
  · filter_upwards [h.eq_ae, mf.coeFn_toLp] with z h1 h2; rw [h1, h2]

/-- **Existence for the linear system.** -/
private theorem LS_exists (hΩ : IsOpen Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α) (hβ : 0 < β)
    {f₁ f₂ f₃ : E 3 × ℝ → ℝ} (m1 : MemLp f₁ 2 (volume.restrict (cylinder Ω T)))
    (m2 : MemLp f₂ 2 (volume.restrict (cylinder Ω T)))
    (m3 : MemLp f₃ 2 (volume.restrict (cylinder Ω T))) :
    ∃ μ φ w, LS Ω T α β χ f₁ f₂ f₃ μ φ w := by
  obtain ⟨φ, φt, Lφ, gφ, hφ, eφ⟩ := heat0 hΩ S hT hβ m2
  have m1' : MemLp (fun z => f₁ z - φt z) 2 (volume.restrict (cylinder Ω T)) := m1.sub hφ.time.2.1
  have m3' : MemLp (fun z => f₃ z - χ * φt z) 2 (volume.restrict (cylinder Ω T)) :=
    m3.sub (hφ.time.2.1.const_mul χ)
  obtain ⟨μ, μt, Lμ, gμ, hμ, eμ⟩ := heat0 hΩ S hT hα m1'
  obtain ⟨w, wt, Lw, gw, hw, ew⟩ := heat0 hΩ S hT one_pos m3'
  refine ⟨μ, φ, w, μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, hμ, hφ, hw, ?_⟩
  filter_upwards [eφ, eμ, ew] with z a1 a2 a3
  exact ⟨by linarith, a1, by linarith⟩

/-- **Weighted uniform bound for the linear system.** -/
private theorem LS_bdd (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    (χ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ), LS Ω T α β χ f₁ f₂ f₃ μ φ w →
      MemLp f₁ 2 (volume.restrict (cylinder Ω T)) → MemLp f₂ 2 (volume.restrict (cylinder Ω T)) →
      MemLp f₃ 2 (volume.restrict (cylinder Ω T)) → ∀ B γ : ℝ, 0 ≤ B → 0 < γ →
      (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω f₁ s‖ ≤ B * Real.exp (γ * s) ∧
        ‖sl Ω f₂ s‖ ≤ B * Real.exp (γ * s) ∧ ‖sl Ω f₃ s‖ ≤ B * Real.exp (γ * s)) →
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (∃ q : C(closure Ω, ℝ), jc Ω q = sl Ω μ t ∧ ‖q‖ ≤ K * B * Real.exp (γ * t) * Gw γ) ∧
        (∃ q : C(closure Ω, ℝ), jc Ω q = sl Ω φ t ∧ ‖q‖ ≤ K * B * Real.exp (γ * t) * Gw γ) ∧
        (∃ q : C(closure Ω, ℝ), jc Ω q = sl Ω w t ∧ ‖q‖ ≤ K * B * Real.exp (γ * t) * Gw γ) := by
  have hC := S.C0
  set K₁ := cK S T α β 1 with hK₁
  set K₂ := S.C * (2 * β ^ (0 : ℝ) * T + 2 * β ^ ((0 : ℝ) + 1) + 2 * (1 + T) * β ^ (0 : ℝ)) * β⁻¹
    with hK₂
  set K₃ := cK S T 1 β χ with hK₃
  have k1 : 0 ≤ K₁ := by rw [hK₁, cK]; positivity
  have k2 : 0 ≤ K₂ := by positivity
  have k3 : 0 ≤ K₃ := by rw [hK₃, cK]; positivity
  refine ⟨K₁ + K₂ + K₃, by positivity, ?_⟩
  rintro f₁ f₂ f₃ μ φ w ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, h1, h2, h3, h4⟩ m1 m2 m3 B γ hB hγ hb
  have g1 := Gs_nonneg (q := 25 / 28) (by norm_num) hγ
  have g2 := Gs_nonneg (q := 26 / 28) (by norm_num) hγ
  have g3 := Gs_nonneg (q := 27 / 28) (by norm_num) hγ
  have hGw : 0 ≤ Gw γ := by rw [Gw]; positivity
  have b1 := hb.mono fun _ h => h.1
  have b2 := hb.mono fun _ h => h.2.1
  have b3 := hb.mono fun _ h => h.2.2
  have r1 := coupled_est (κ := 1) hΩ S hT hα hβ h1 h2 m1 m2
    (h4.mono fun z h => by rw [one_mul]; exact h.1) (h4.mono fun z h => h.2.1) hB hγ b1 b2
  have r2 := heat_est hΩ S hT hβ h2 m2 (h4.mono fun z h => h.2.1) hB hγ b2
  have r3 := coupled_est (a := 1) (κ := χ) hΩ S hT one_pos hβ h3 h2 m3 m2
    (h4.mono fun z h => by rw [one_mul]; exact h.2.2) (h4.mono fun z h => h.2.1) hB hγ b3 b2
  filter_upwards [r1, r2, r3] with t ⟨q1, a1, a1'⟩ ⟨q2, a2, a2'⟩ ⟨q3, a3, a3'⟩
  have hE := (Real.exp_pos (γ * t)).le
  have hP : 0 ≤ B * Real.exp (γ * t) * Gw γ := by positivity
  refine ⟨⟨q1, a1, a1'.trans ?_⟩, ⟨q2, a2, a2'.trans ?_⟩, ⟨q3, a3, a3'.trans ?_⟩⟩
  · calc K₁ * B * Real.exp (γ * t) * Gw γ = K₁ * (B * Real.exp (γ * t) * Gw γ) := by ring
      _ ≤ (K₁ + K₂ + K₃) * (B * Real.exp (γ * t) * Gw γ) :=
        mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by ring
  · have hle : Gs (0 + 25 / 28) γ ≤ Gw γ := by
      rw [show (0 : ℝ) + 25 / 28 = 25 / 28 by norm_num, Gw]
      exact le_add_of_nonneg_right (by positivity)
    calc _ = K₂ * (B * Real.exp (γ * t) * Gs (0 + 25 / 28) γ) := by rw [hK₂]; ring
      _ ≤ K₂ * (B * Real.exp (γ * t) * Gw γ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) k2
      _ ≤ (K₁ + K₂ + K₃) * (B * Real.exp (γ * t) * Gw γ) :=
        mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by ring
  · calc K₃ * B * Real.exp (γ * t) * Gw γ = K₃ * (B * Real.exp (γ * t) * Gw γ) := by ring
      _ ≤ (K₁ + K₂ + K₃) * (B * Real.exp (γ * t) * Gw γ) :=
        mul_le_mul_of_nonneg_right (by linarith) hP
      _ = _ := by ring

end

end

/-! ### The linear system: uniqueness and pointwise bounds -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ}

section linf
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

private theorem linf_ae_le (f : Lp ℝ ⊤ ν) : ∀ᵐ x ∂ν, |f x| ≤ ‖f‖ := by
  have h1 := eNorm_ae_le_eLpNormEssSup f ν
  filter_upwards [h1] with x hx
  have h2 : eLpNorm f ⊤ ν = eLpNormEssSup f ν := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  rw [← h2] at hx
  have h3 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hx
  rw [← Lp.norm_def] at h3
  simpa using h3

private theorem linf_norm_le {f : Lp ℝ ⊤ ν} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x ∂ν, |f x| ≤ C) :
    ‖f‖ ≤ C := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hC ?_
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact eLpNormEssSup_le_of_ae_bound (by simpa using h)

private theorem linf_memLp [IsFiniteMeasure ν] (f : Lp ℝ ⊤ ν) : MemLp f 2 ν :=
  (Lp.memLp f).mono_exponent le_top

end linf

/-- Bounded functions on the cylinder. -/
private abbrev XQ (Ω : Set (E 3)) (T : ℝ) : Type :=
  Lp ℝ ⊤ (volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ))

section
variable [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
private theorem time_pos_ae :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)), z.2 ∈ Ioo 0 T := by
  rw [muQ]
  exact (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)
    (ν := volume.restrict (Ioo 0 T))).ae (ae_restrict_mem measurableSet_Ioo)

omit [CompactSpace (closure Ω)] in
private theorem slices_ae {P : E 3 × ℝ → Prop} (h : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), P z) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ᵐ x ∂(volume.restrict Ω), P (x, t) := by
  rw [muQ] at h
  exact Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume.restrict (Ioo 0 T))
    (ν := volume.restrict Ω)).quasiMeasurePreserving.ae h)

omit [CompactSpace (closure Ω)] in
/-- Slice norms under a pointwise linear bound. -/
private theorem sl_norm_le {F a b c : E 3 × ℝ → ℝ} (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (ma : MemLp a 2 (volume.restrict (cylinder Ω T)))
    (mb : MemLp b 2 (volume.restrict (cylinder Ω T)))
    (mc : MemLp c 2 (volume.restrict (cylinder Ω T))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |F z| ≤ C * (|a z| + |b z| + |c z|)) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      ‖sl Ω F s‖ ≤ C * (‖sl Ω a s‖ + ‖sl Ω b s‖ + ‖sl Ω c s‖) := by
  filter_upwards [slices_ae h, slice_memLp mF, slice_memLp ma, slice_memLp mb, slice_memLp mc]
    with s h1 h2 h3 h4 h5
  have e : ∀ {G : E 3 × ℝ → ℝ}, MemLp (fun x => G (x, s)) 2 (volume.restrict Ω) →
      ‖sl Ω G s‖ = nr (volume.restrict Ω) (fun x => ‖G (x, s)‖) := fun hG => by
    rw [← nr_coe, nr_congr (sl_coe hG)]; simp only [nr, norm_norm]
  rw [← nr_coe, nr_congr (sl_coe h2), e h3, e h4, e h5]
  have k1 : MemLp (fun x => ‖a (x, s)‖ + ‖b (x, s)‖) 2 (volume.restrict Ω) := h3.norm.add h4.norm
  have k2 : MemLp (fun x => ‖a (x, s)‖ + ‖b (x, s)‖ + ‖c (x, s)‖) 2 (volume.restrict Ω) :=
    k1.add h5.norm
  refine (nr_mono k2 hC ?_).trans (mul_le_mul_of_nonneg_left ?_ hC)
  · filter_upwards [h1] with x hx
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖a (x, s)‖ + ‖b (x, s)‖ + ‖c (x, s)‖)]
    exact hx
  · exact (nr_add_le k1 h5.norm).trans (add_le_add (nr_add_le h3.norm h4.norm) le_rfl)

/-- Slices of weak solutions with zero initial value are bounded. -/
private theorem ws0_bdd (S : NS Ω) (hT : 0 < T) {u ut Lu : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3}
    (h : WS Ω T u ut Lu g 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖sl Ω u t‖ ≤ R := by
  have := S.cκ
  have mut' := h.time.2.1
  have hi : Integrable (sl Ω ut) (volume.restrict (Ioo 0 T)) :=
    (memLp_sl S mut').integrable (by norm_num)
  refine ⟨∫ s in Ioo 0 T, ‖sl Ω ut s‖, integral_nonneg fun _ => norm_nonneg _, ?_⟩
  have h1 : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ⟪S.e k, sl Ω u t⟫ =
      0 + ∫ s in (0 : ℝ)..t, ⟪S.e k, sl Ω ut s⟫ := fun k => by
    refine ac_of_weak hT (integrable_inner_sl h.time.1 _) (integrable_inner_sl mut' _)
      fun η hη => ?_
    have := h.mode_time (S.Ek k) hη
    rw [S.ioE] at this
    simpa using this
  filter_upwards [ae_all_iff.2 h1, ae_restrict_mem measurableSet_Ioo] with t h2 h3
  have hit : Integrable (sl Ω ut) (volume.restrict (Ioo 0 t)) :=
    hi.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right h3.2.le) le_rfl)
  have h4 : sl Ω u t = ∫ s in Ioo 0 t, sl Ω ut s := by
    refine basis_ext (b := S.e) fun k => ?_
    rw [h2 k, zero_add, intervalIntegral.integral_of_le h3.1.le, integral_Ioc_eq_integral_Ioo,
      integral_inner hit]
  rw [h4]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_mono_set hi.norm (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun s hs => Ioo_subset_Ioo_right h3.2.le hs)

variable {α β χ : ℝ}

omit [CompactSpace (closure Ω)] in
private theorem LS.mem {f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ} (h : LS Ω T α β χ f₁ f₂ f₃ μ φ w) :
    MemLp μ 2 (volume.restrict (cylinder Ω T)) ∧ MemLp φ 2 (volume.restrict (cylinder Ω T)) ∧
      MemLp w 2 (volume.restrict (cylinder Ω T)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, -⟩ := h
  exact ⟨h1.time.1, h2.time.1, h3.time.1⟩

/-- **Uniqueness.** A solution of the linear system whose sources are dominated by the solution
vanishes. -/
private theorem LS_zero (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    {f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ} (h : LS Ω T α β χ f₁ f₂ f₃ μ φ w)
    (m1 : MemLp f₁ 2 (volume.restrict (cylinder Ω T)))
    (m2 : MemLp f₂ 2 (volume.restrict (cylinder Ω T)))
    (m3 : MemLp f₃ 2 (volume.restrict (cylinder Ω T))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |f₁ z| ≤ C * (|μ z| + |φ z| + |w z|) ∧
      |f₂ z| ≤ C * (|μ z| + |φ z| + |w z|) ∧ |f₃ z| ≤ C * (|μ z| + |φ z| + |w z|)) :
    μ =ᵐ[volume.restrict (cylinder Ω T)] (fun _ => 0) ∧
      φ =ᵐ[volume.restrict (cylinder Ω T)] (fun _ => 0) ∧
      w =ᵐ[volume.restrict (cylinder Ω T)] (fun _ => 0) := by
  obtain ⟨K, hK, hKb⟩ := LS_bdd hΩ S hT hα hβ χ
  obtain ⟨n1, n2, n3⟩ := h.mem
  obtain ⟨R, hR, hRb⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖sl Ω μ t‖ ≤ R ∧ ‖sl Ω φ t‖ ≤ R ∧ ‖sl Ω w t‖ ≤ R := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, -⟩ := h
    obtain ⟨R1, a1, b1⟩ := ws0_bdd S hT h1
    obtain ⟨R2, a2, b2⟩ := ws0_bdd S hT h2
    obtain ⟨R3, a3, b3⟩ := ws0_bdd S hT h3
    refine ⟨R1 + R2 + R3, by positivity, ?_⟩
    filter_upwards [b1, b2, b3] with t c1 c2 c3
    exact ⟨by linarith, by linarith, by linarith⟩
  set J := ‖jc Ω‖ with hJ
  have hJ0 : 0 ≤ J := norm_nonneg (jc Ω)
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ J * (K * (3 * C)) * Gw γ ≤ 1 / 2 := by
    have h1 := Gw_tendsto.const_mul (J * (K * (3 * C)))
    rw [mul_zero] at h1
    obtain ⟨γ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨γ, h3, h2.le⟩
  have s1 := sl_norm_le m1 n1 n2 n3 hC (hb.mono fun _ h => h.1)
  have s2 := sl_norm_le m2 n1 n2 n3 hC (hb.mono fun _ h => h.2.1)
  have s3 := sl_norm_le m3 n1 n2 n3 hC (hb.mono fun _ h => h.2.2)
  have hit : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖sl Ω μ t‖ ≤ (1 / 2) ^ n * R * Real.exp (γ * t) ∧
      ‖sl Ω φ t‖ ≤ (1 / 2) ^ n * R * Real.exp (γ * t) ∧
      ‖sl Ω w t‖ ≤ (1 / 2) ^ n * R * Real.exp (γ * t) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [hRb, ae_restrict_mem measurableSet_Ioo] with t h1 h2
      have h3 : 1 ≤ Real.exp (γ * t) := Real.one_le_exp (by have := h2.1; positivity)
      have h4 : R ≤ (1 / 2) ^ 0 * R * Real.exp (γ * t) := by
        rw [pow_zero, one_mul]; exact le_mul_of_one_le_right hR h3
      exact ⟨h1.1.trans h4, h1.2.1.trans h4, h1.2.2.trans h4⟩
    | succ n ih =>
      set D : ℝ := (1 / 2) ^ n * R with hD
      have hD0 : 0 ≤ D := by positivity
      have h1 := hKb _ _ _ _ _ _ h m1 m2 m3 (3 * C * D) γ (by positivity) hγ0 (by
        filter_upwards [s1, s2, s3, ih] with s a1 a2 a3 ⟨b1, b2, b3⟩
        have h2 : C * (‖sl Ω μ s‖ + ‖sl Ω φ s‖ + ‖sl Ω w s‖) ≤ 3 * C * D * Real.exp (γ * s) := by
          calc _ ≤ C * (D * Real.exp (γ * s) + D * Real.exp (γ * s) + D * Real.exp (γ * s)) :=
                mul_le_mul_of_nonneg_left (by linarith) hC
            _ = _ := by ring
        exact ⟨a1.trans h2, a2.trans h2, a3.trans h2⟩)
      have hstep : ∀ t : ℝ, ∀ q : C(closure Ω, ℝ),
          ‖q‖ ≤ K * (3 * C * D) * Real.exp (γ * t) * Gw γ →
          ‖jc Ω q‖ ≤ (1 / 2) ^ (n + 1) * R * Real.exp (γ * t) := by
        intro t q hq
        have hE := (Real.exp_pos (γ * t)).le
        calc ‖jc Ω q‖ ≤ J * ‖q‖ := (jc Ω).le_opNorm q
          _ ≤ J * (K * (3 * C * D) * Real.exp (γ * t) * Gw γ) := mul_le_mul_of_nonneg_left hq hJ0
          _ = J * (K * (3 * C)) * Gw γ * (D * Real.exp (γ * t)) := by ring
          _ ≤ 1 / 2 * (D * Real.exp (γ * t)) := mul_le_mul_of_nonneg_right hγ (by positivity)
          _ = _ := by rw [hD, pow_succ]; ring
      filter_upwards [h1] with t ⟨⟨q1, c1, d1⟩, ⟨q2, c2, d2⟩, ⟨q3, c3, d3⟩⟩
      exact ⟨c1 ▸ hstep t q1 d1, c2 ▸ hstep t q2 d2, c3 ▸ hstep t q3 d3⟩
  have hfin : ∀ {u : E 3 × ℝ → ℝ}, MemLp u 2 (volume.restrict (cylinder Ω T)) →
      (∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ‖sl Ω u t‖ ≤ (1 / 2) ^ n * R * Real.exp (γ * t)) →
      u =ᵐ[volume.restrict (cylinder Ω T)] fun _ => 0 := by
    intro u mu hu
    refine zero_of_slices mu ?_
    filter_upwards [ae_all_iff.2 hu, slice_memLp mu] with t h1 h2
    have h3 : ‖sl Ω u t‖ ≤ 0 := by
      have hl : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * R * Real.exp (γ * t)) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_const R).mul_const (Real.exp (γ * t))
        simpa using this
      exact ge_of_tendsto' hl h1
    have h4 : sl Ω u t = 0 := norm_le_zero_iff.1 h3
    filter_upwards [(sl_eq_iff h2 0).1 h4, Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x a1 a2
    rw [a1, a2]; rfl
  exact ⟨hfin n1 fun n => (hit n).mono fun _ h => h.1,
    hfin n2 fun n => (hit n).mono fun _ h => h.2.1, hfin n3 fun n => (hit n).mono fun _ h => h.2.2⟩

/-- **Pointwise weighted bound for the linear system.** -/
private theorem LS_ptw (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    (χ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ), LS Ω T α β χ f₁ f₂ f₃ μ φ w →
      MemLp f₁ 2 (volume.restrict (cylinder Ω T)) → MemLp f₂ 2 (volume.restrict (cylinder Ω T)) →
      MemLp f₃ 2 (volume.restrict (cylinder Ω T)) → ∀ B γ : ℝ, 0 ≤ B → 0 < γ →
      (∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω f₁ s‖ ≤ B * Real.exp (γ * s) ∧
        ‖sl Ω f₂ s‖ ≤ B * Real.exp (γ * s) ∧ ‖sl Ω f₃ s‖ ≤ B * Real.exp (γ * s)) →
      ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |μ z| ≤ K * B * Real.exp (γ * z.2) * Gw γ ∧
        |φ z| ≤ K * B * Real.exp (γ * z.2) * Gw γ ∧ |w z| ≤ K * B * Real.exp (γ * z.2) * Gw γ := by
  obtain ⟨K, hK, hKb⟩ := LS_bdd hΩ S hT hα hβ χ
  refine ⟨K, hK, fun f₁ f₂ f₃ μ φ w h m1 m2 m3 B γ hB hγ hb => ?_⟩
  obtain ⟨n1, n2, n3⟩ := h.mem
  have h1 := hKb f₁ f₂ f₃ μ φ w h m1 m2 m3 B γ hB hγ hb
  have hGw : 0 ≤ Gw γ := by
    have g1 := Gs_nonneg (q := 25 / 28) (by norm_num) hγ
    have g2 := Gs_nonneg (q := 26 / 28) (by norm_num) hγ
    have g3 := Gs_nonneg (q := 27 / 28) (by norm_num) hγ
    rw [Gw]; positivity
  have hRc : Continuous fun t : ℝ => K * B * Real.exp (γ * t) * Gw γ := by fun_prop
  have hR0 : ∀ t : ℝ, 0 ≤ K * B * Real.exp (γ * t) * Gw γ := fun t => by positivity
  filter_upwards [bound_of_slices n1 hRc hR0 (h1.mono fun _ h => h.1),
    bound_of_slices n2 hRc hR0 (h1.mono fun _ h => h.2.1),
    bound_of_slices n3 hRc hR0 (h1.mono fun _ h => h.2.2)] with z a1 a2 a3
  exact ⟨a1, a2, a3⟩

end

end

/-! ### The solution operator of the linear system -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ} {α β χ : ℝ}

/-- Triples of bounded functions. -/
private abbrev X3 (Ω : Set (E 3)) (T : ℝ) : Type := XQ Ω T × XQ Ω T × XQ Ω T

/-- The linear system for triples of bounded functions. -/
private def LX (Ω : Set (E 3)) (T α β χ : ℝ) (f Y : X3 Ω T) : Prop :=
  LS Ω T α β χ f.1 f.2.1 f.2.2 Y.1 Y.2.1 Y.2.2

/-- Sum of the absolute values of the components. -/
private noncomputable def Sm (y : X3 Ω T) (z : E 3 × ℝ) : ℝ := |y.1 z| + |y.2.1 z| + |y.2.2 z|

/-- Componentwise pointwise bound. -/
private def Bd (y : X3 Ω T) (R : E 3 × ℝ → ℝ) : Prop :=
  ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |y.1 z| ≤ R z ∧ |y.2.1 z| ≤ R z ∧ |y.2.2 z| ≤ R z

private theorem Bd.norm_le {y : X3 Ω T} {C : ℝ} (hC : 0 ≤ C) (h : Bd y fun _ => C) : ‖y‖ ≤ C :=
  max_le (linf_norm_le hC (h.mono fun _ h => h.1))
    (max_le (linf_norm_le hC (h.mono fun _ h => h.2.1)) (linf_norm_le hC (h.mono fun _ h => h.2.2)))

private theorem bd_norm (y : X3 Ω T) : Bd y fun _ => ‖y‖ := by
  have h1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have h2 : ‖y.2.1‖ ≤ ‖y‖ := (norm_fst_le y.2).trans (norm_snd_le y)
  have h3 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le y.2).trans (norm_snd_le y)
  filter_upwards [linf_ae_le y.1, linf_ae_le y.2.1, linf_ae_le y.2.2] with z a1 a2 a3
  exact ⟨a1.trans h1, a2.trans h2, a3.trans h3⟩

private theorem x3_ext {y y' : X3 Ω T} (h : Bd (y - y') fun _ => 0) : y = y' := by
  have := h.norm_le le_rfl
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

private theorem LS.congr {f₁ f₂ f₃ μ φ w f₁' f₂' f₃' μ' φ' w' : E 3 × ℝ → ℝ}
    (h : LS Ω T α β χ f₁ f₂ f₃ μ φ w) (h1 : f₁ =ᵐ[volume.restrict (cylinder Ω T)] f₁')
    (h2 : f₂ =ᵐ[volume.restrict (cylinder Ω T)] f₂')
    (h3 : f₃ =ᵐ[volume.restrict (cylinder Ω T)] f₃')
    (h4 : μ =ᵐ[volume.restrict (cylinder Ω T)] μ')
    (h5 : φ =ᵐ[volume.restrict (cylinder Ω T)] φ')
    (h6 : w =ᵐ[volume.restrict (cylinder Ω T)] w') : LS Ω T α β χ f₁' f₂' f₃' μ' φ' w' := by
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, a1, a2, a3, a4⟩ := h
  refine ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, a1.congr h4 EventuallyEq.rfl,
    a2.congr h5 EventuallyEq.rfl, a3.congr h6 EventuallyEq.rfl, ?_⟩
  filter_upwards [a4, h1, h2, h3] with z b1 b2 b3 b4
  rwa [← b2, ← b3, ← b4]

section
variable [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
private theorem LX.comb {f f' Y Y' : X3 Ω T} (h : LX Ω T α β χ f Y) (h' : LX Ω T α β χ f' Y')
    (r s : ℝ) :
    LX Ω T α β χ (r • f + s • f') (r • Y + s • Y') := by
  have e : ∀ a b : XQ Ω T, (fun z => r * a z + s * b z)
      =ᵐ[volume.restrict (cylinder Ω T)] ⇑(r • a + s • b) := fun a b => by
    filter_upwards [Lp.coeFn_add (r • a) (s • b), Lp.coeFn_smul r a, Lp.coeFn_smul s b]
      with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl
  exact (LS.comb h h' r s).congr (e _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _)

omit [CompactSpace (closure Ω)] in
private theorem LX.sub {f f' Y Y' : X3 Ω T} (h : LX Ω T α β χ f Y) (h' : LX Ω T α β χ f' Y') :
    LX Ω T α β χ (f - f') (Y - Y') := by
  have := h.comb h' 1 (-1)
  simpa [sub_eq_add_neg] using this

omit [CompactSpace (closure Ω)] in
/-- Slice norms under a bound depending on time only. -/
private theorem sl_le_time {F : E 3 × ℝ → ℝ} (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (hfin : volume Ω ≠ ⊤) {R : ℝ → ℝ} (hR : ∀ t, 0 ≤ R t)
    (h : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |F z| ≤ R z.2) :
    ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
      ‖sl Ω F s‖ ≤ nr (volume.restrict Ω) (fun _ => (1 : ℝ)) * R s := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hfin
  filter_upwards [slices_ae h, slice_memLp mF] with s h1 h2
  rw [← nr_coe, nr_congr (sl_coe h2), mul_comm]
  refine nr_mono (memLp_const _) (hR s) ?_
  filter_upwards [h1] with x hx
  rw [norm_one, mul_one]; exact hx

/-- **Weighted bound for the solution operator.** -/
private theorem LX_wt (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    (χ : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ f Y : X3 Ω T, LX Ω T α β χ f Y → ∀ B γ : ℝ, 0 ≤ B → 0 < γ →
      Bd f (fun z => B * Real.exp (γ * z.2)) →
      Bd Y (fun z => K * B * Real.exp (γ * z.2) * Gw γ) := by
  obtain ⟨K, hK, hKb⟩ := LS_ptw hΩ S hT hα hβ χ
  have hfin : volume Ω ≠ ⊤ := volume_domain_lt_top.ne
  set J := nr (volume.restrict Ω) (fun _ => (1 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := nr_nonneg _
  refine ⟨K * J, by positivity, fun f Y h B γ hB hγ hf => ?_⟩
  have hR : ∀ t : ℝ, 0 ≤ B * Real.exp (γ * t) := fun t => by positivity
  have a1 := sl_le_time (linf_memLp f.1) hfin hR (hf.mono fun _ h => h.1)
  have a2 := sl_le_time (linf_memLp f.2.1) hfin hR (hf.mono fun _ h => h.2.1)
  have a3 := sl_le_time (linf_memLp f.2.2) hfin hR (hf.mono fun _ h => h.2.2)
  have := hKb _ _ _ _ _ _ h (linf_memLp f.1) (linf_memLp f.2.1) (linf_memLp f.2.2) (J * B) γ
    (by positivity) hγ (by
      filter_upwards [a1, a2, a3] with s b1 b2 b3
      rw [mul_assoc]; exact ⟨b1, b2, b3⟩)
  refine this.mono fun z hz => ?_
  have e : K * (J * B) * Real.exp (γ * z.2) * Gw γ =
    K * J * B * Real.exp (γ * z.2) * Gw γ := by ring
  rwa [e] at hz

/-- Uniqueness for the linear system in bounded functions. -/
private theorem LX_unique (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    {f Y Y' : X3 Ω T} (h : LX Ω T α β χ f Y) (h' : LX Ω T α β χ f Y') : Y = Y' := by
  have h1 := h.sub h'
  rw [sub_self] at h1
  have hz : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), (0 : XQ Ω T) z = 0 := Lp.coeFn_zero ℝ ⊤ _
  obtain ⟨a1, a2, a3⟩ := LS_zero hΩ S hT hα hβ h1 (linf_memLp _) (linf_memLp _)
    (linf_memLp _) le_rfl
    (by
      filter_upwards [hz] with z hz
      have e : ∀ x : ℝ, x = 0 → |x| ≤ 0 * (|(Y - Y').1 z| + |(Y - Y').2.1 z| + |(Y - Y').2.2 z|) :=
        fun x hx => by rw [hx]; simp
      exact ⟨e _ hz, e _ hz, e _ hz⟩)
  refine x3_ext ?_
  filter_upwards [a1, a2, a3] with z b1 b2 b3
  exact ⟨by rw [b1]; simp, by rw [b2]; simp, by rw [b3]; simp⟩

private theorem Gw_nonneg {γ : ℝ} (hγ : 0 < γ) : 0 ≤ Gw γ := by
  have g1 := Gs_nonneg (q := 25 / 28) (by norm_num) hγ
  have g2 := Gs_nonneg (q := 26 / 28) (by norm_num) hγ
  have g3 := Gs_nonneg (q := 27 / 28) (by norm_num) hγ
  rw [Gw]; positivity

/-- **The solution operator of the linear system** on triples of bounded functions. -/
private theorem exists_KK (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    (χ : ℝ) : ∃ 𝒦 : X3 Ω T →L[ℝ] X3 Ω T, ∀ f, LX Ω T α β χ f (𝒦 f) := by
  have hopen := isOpen_smoothDomain hΩ
  obtain ⟨K, hK, hKb⟩ := LX_wt hΩ S hT hα hβ χ
  obtain ⟨K', hK', hKb'⟩ := LS_ptw hΩ S hT hα hβ χ
  have hfin : volume Ω ≠ ⊤ := volume_domain_lt_top.ne
  have ex1 : ∀ f : X3 Ω T, ∃ Y : X3 Ω T, LX Ω T α β χ f Y := by
    intro f
    obtain ⟨μ, φ, w, h⟩ := LS_exists (χ := χ) hopen S hT hα hβ (linf_memLp f.1) (linf_memLp f.2.1)
      (linf_memLp f.2.2)
    obtain ⟨n1, n2, n3⟩ := h.mem
    have hf := bd_norm f
    have hR : ∀ t : ℝ, (0 : ℝ) ≤ ‖f‖ := fun _ => norm_nonneg _
    have a1 := sl_le_time (R := fun _ => ‖f‖) (linf_memLp f.1) hfin hR (hf.mono fun _ h => h.1)
    have a2 := sl_le_time (R := fun _ => ‖f‖) (linf_memLp f.2.1) hfin hR (hf.mono fun _ h => h.2.1)
    have a3 := sl_le_time (R := fun _ => ‖f‖) (linf_memLp f.2.2) hfin hR (hf.mono fun _ h => h.2.2)
    set J := nr (volume.restrict Ω) (fun _ => (1 : ℝ)) with hJ
    have hJ0 : 0 ≤ J := nr_nonneg _
    have hb := hKb' _ _ _ _ _ _ h (linf_memLp f.1) (linf_memLp f.2.1) (linf_memLp f.2.2) (J * ‖f‖) 1
      (by positivity) one_pos (by
        filter_upwards [a1, a2, a3, ae_restrict_mem measurableSet_Ioo] with s b1 b2 b3 b4
        have h1 : J * ‖f‖ ≤ J * ‖f‖ * Real.exp (1 * s) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by have := b4.1; linarith))
        exact ⟨b1.trans h1, b2.trans h1, b3.trans h1⟩)
    have hmem : ∀ {u : E 3 × ℝ → ℝ}, MemLp u 2 (volume.restrict (cylinder Ω T)) →
        (∀ᵐ z ∂(volume.restrict (cylinder Ω T)),
          |u z| ≤ K' * (J * ‖f‖) * Real.exp (1 * z.2) * Gw 1) →
        MemLp u ⊤ (volume.restrict (cylinder Ω T)) := fun mu hu =>
      MemLp.of_bound mu.aestronglyMeasurable (K' * (J * ‖f‖) * Real.exp T * Gw 1) (by
        filter_upwards [hu, time_pos_ae] with z h1 h2
        refine h1.trans ?_
        have hg := Gw_nonneg one_pos
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (by positivity)) hg
        linarith [h2.2])
    have p1 := hmem n1 (hb.mono fun _ h => h.1)
    have p2 := hmem n2 (hb.mono fun _ h => h.2.1)
    have p3 := hmem n3 (hb.mono fun _ h => h.2.2)
    exact ⟨(p1.toLp μ, p2.toLp φ, p3.toLp w), h.congr EventuallyEq.rfl EventuallyEq.rfl
      EventuallyEq.rfl p1.coeFn_toLp.symm p2.coeFn_toLp.symm p3.coeFn_toLp.symm⟩
  choose F hF using ex1
  let L : X3 Ω T →ₗ[ℝ] X3 Ω T :=
    { toFun := F
      map_add' := fun f g => LX_unique hΩ S hT hα hβ (hF _) (by
        simpa using (hF f).comb (hF g) 1 1)
      map_smul' := fun r f => LX_unique hΩ S hT hα hβ (hF _) (by
        simpa using (hF f).comb (hF f) r 0) }
  refine ⟨L.mkContinuous (K * Real.exp T * Gw 1) fun f => ?_, hF⟩
  have hg := Gw_nonneg one_pos
  have h1 := hKb f (F f) (hF f) ‖f‖ 1 (norm_nonneg _) one_pos (by
    filter_upwards [bd_norm f, time_pos_ae] with z h1 h2
    have h3 : ‖f‖ ≤ ‖f‖ * Real.exp (1 * z.2) :=
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by have := h2.1; linarith))
    exact ⟨h1.1.trans h3, h1.2.1.trans h3, h1.2.2.trans h3⟩)
  have h2 : Bd (F f) fun _ => K * Real.exp T * Gw 1 * ‖f‖ := by
    filter_upwards [h1, time_pos_ae] with z h1 h2
    have h3 : K * ‖f‖ * Real.exp (1 * z.2) * Gw 1 ≤ K * Real.exp T * Gw 1 * ‖f‖ := by
      calc _ ≤ K * ‖f‖ * Real.exp T * Gw 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (by linarith [h2.2])) (by positivity)) hg
        _ = _ := by ring
    exact ⟨h1.1.trans h3, h1.2.1.trans h3, h1.2.2.trans h3⟩
  exact h2.norm_le (by positivity)

/-- **Unique solvability of fixed-point equations** through the solution operator, for pointwise
Lipschitz maps. -/
private theorem fix_exists_unique (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T)
    (hα : 0 < α)
    (hβ : 0 < β) {𝒦 : X3 Ω T →L[ℝ] X3 Ω T} (h𝒦 : ∀ f, LX Ω T α β χ f (𝒦 f))
    (N : X3 Ω T → X3 Ω T) {C : ℝ} (hC : 0 ≤ C) (hN : ∀ y y', Bd (N y - N y')
      fun z => C * Sm (y - y') z) (b : X3 Ω T) : ∃! y, y = 𝒦 (N y) + b := by
  obtain ⟨K, hK, hKb⟩ := LX_wt hΩ S hT hα hβ χ
  obtain ⟨γ, hγ0, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ K * (3 * C) * Gw γ ≤ 1 / 2 := by
    have h1 := Gw_tendsto.const_mul (K * (3 * C))
    rw [mul_zero] at h1
    obtain ⟨γ, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨γ, h3, h2.le⟩
  set F : X3 Ω T → X3 Ω T := fun y => 𝒦 (N y) + b with hF
  have hit : ∀ (n : ℕ) (y y' : X3 Ω T), Bd (F^[n] y - F^[n] y')
      fun z => (1 / 2) ^ n * ‖y - y'‖ * Real.exp (γ * z.2) := by
    intro n y y'
    induction n with
    | zero =>
      filter_upwards [bd_norm (y - y'), time_pos_ae] with z h1 h2
      have h3 : ‖y - y'‖ ≤ (1 / 2) ^ 0 * ‖y - y'‖ * Real.exp (γ * z.2) := by
        rw [pow_zero, one_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by have := h2.1; positivity))
      exact ⟨h1.1.trans h3, h1.2.1.trans h3, h1.2.2.trans h3⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set a := F^[n] y
      set a' := F^[n] y'
      set D := (1 / 2) ^ n * ‖y - y'‖ with hD
      have hD0 : 0 ≤ D := by positivity
      have e : F a - F a' = 𝒦 (N a) - 𝒦 (N a') := by simp only [hF]; abel
      rw [e]
      have h1 := hKb _ _ ((h𝒦 (N a)).sub (h𝒦 (N a'))) (3 * C * D) γ (by positivity) hγ0 (by
        filter_upwards [hN a a', ih] with z h1 h2
        have h3 : C * Sm (a - a') z ≤ 3 * C * D * Real.exp (γ * z.2) := by
          have : Sm (a - a') z ≤ 3 * (D * Real.exp (γ * z.2)) := by
            rw [Sm]; linarith [h2.1, h2.2.1, h2.2.2]
          calc _ ≤ C * (3 * (D * Real.exp (γ * z.2))) := mul_le_mul_of_nonneg_left this hC
            _ = _ := by ring
        exact ⟨h1.1.trans h3, h1.2.1.trans h3, h1.2.2.trans h3⟩)
      refine h1.mono fun z hz => ?_
      have h3 : K * (3 * C * D) * Real.exp (γ * z.2) * Gw γ ≤
          (1 / 2) ^ (n + 1) * ‖y - y'‖ * Real.exp (γ * z.2) := by
        have hE := (Real.exp_pos (γ * z.2)).le
        calc _ = K * (3 * C) * Gw γ * (D * Real.exp (γ * z.2)) := by ring
          _ ≤ 1 / 2 * (D * Real.exp (γ * z.2)) := mul_le_mul_of_nonneg_right hγ (by positivity)
          _ = _ := by rw [hD, pow_succ]; ring
      exact ⟨hz.1.trans h3, hz.2.1.trans h3, hz.2.2.trans h3⟩
  have hnorm : ∀ (n : ℕ) (y y' : X3 Ω T), ‖F^[n] y - F^[n] y'‖ ≤
      (1 / 2) ^ n * Real.exp (γ * T) * ‖y - y'‖ := by
    intro n y y'
    refine Bd.norm_le (by positivity) ?_
    filter_upwards [hit n y y', time_pos_ae] with z h1 h2
    have h3 : (1 / 2) ^ n * ‖y - y'‖ * Real.exp (γ * z.2) ≤
        (1 / 2) ^ n * Real.exp (γ * T) * ‖y - y'‖ := by
      have : Real.exp (γ * z.2) ≤ Real.exp (γ * T) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2.2.le hγ0.le)
      calc _ ≤ (1 / 2) ^ n * ‖y - y'‖ * Real.exp (γ * T) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    exact ⟨h1.1.trans h3, h1.2.1.trans h3, h1.2.2.trans h3⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n * Real.exp (γ * T) ≤ 1 / 2 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (Real.exp (γ * T))
    rw [zero_mul] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨n, hn.le⟩
  have hct : ContractingWith (1 / 2 : ℝ≥0) F^[n] := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (hnorm n y y').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa using hn
  have hfp := hct.isFixedPt_fixedPoint_iterate
  refine ⟨hct.fixedPoint F^[n], hfp.symm, fun y hy => ?_⟩
  have h1 : Function.IsFixedPt F y := hy.symm
  exact hct.fixedPoint_unique (h1.iterate n)

end

end

/-! ### The reference solution carrying the initial values -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

variable {Ω : Set (E 3)} {T : ℝ} {α β χ : ℝ}

/-- Weak solutions may be changed on null sets, in all scalar entries. -/
private theorem WS.congr4 {u u' ut ut' Lu Lu' : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a a' : E 3 → ℝ}
    (h : WS Ω T u ut Lu g a) (hu : u =ᵐ[volume.restrict (cylinder Ω T)] u')
    (hut : ut =ᵐ[volume.restrict (cylinder Ω T)] ut')
    (hLu : Lu =ᵐ[volume.restrict (cylinder Ω T)] Lu')
    (ha : a =ᵐ[volume.restrict Ω] a') : WS Ω T u' ut' Lu' g a' := by
  obtain ⟨⟨m1, m2, m3, m4⟩, m5, ⟨⟨-, k2, k3⟩, k4, k5⟩⟩ := h.congr hu ha
  have e : ∀ {F F' : E 3 × ℝ → ℝ}, F =ᵐ[volume.restrict (cylinder Ω T)] F' → ∀ φ : E 3 × ℝ → ℝ,
      ∫ z in cylinder Ω T, F' z * φ z = ∫ z in cylinder Ω T, F z * φ z := fun hF φ =>
    integral_congr_ae (by filter_upwards [hF] with z hz; rw [hz])
  refine ⟨⟨m1, m2.ae_eq hut, m3, fun ψ hψ => ?_⟩, m5, ⟨⟨m1, k2, k3⟩, k4.ae_eq hLu, fun v hv => ?_⟩⟩
  · rw [e hut]; exact m4 ψ hψ
  · rw [e hLu]; exact k5 v hv

section
variable [CompactSpace (closure Ω)]

/-- The constant function one, as an element of the energy space. -/
private theorem exists_one (hΩ : IsOpen Ω) :
    ∃ V : VV Ω, io Ω V =ᵐ[volume.restrict Ω] (fun _ => 1) ∧ gd Ω V = 0 := by
  obtain ⟨R, hR⟩ :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace (closure Ω)›).isBounded.subset_ball 0
  obtain ⟨χ, hχ, -, h1⟩ := exists_cutoff isClosed_closure hR
  refine ⟨tV χ hχ, ?_, ?_⟩
  · filter_upwards [(hχ.memLp 2 (volume.restrict Ω)).coeFn_toLp, ae_restrict_mem hΩ.measurableSet]
      with x a1 a2
    rw [io_tV, a1]; exact (h1 x (subset_closure a2)).self_of_nhds
  · rw [gd_tV]
    apply Lp.ext
    filter_upwards [(hχ.grad_memLp 2 (volume.restrict Ω)).coeFn_toLp,
      ae_restrict_mem hΩ.measurableSet, Lp.coeFn_zero (E 3) 2 (volume.restrict Ω)] with x a1 a2 a3
    rw [a1, a3, gradient, (h1 x (subset_closure a2)).fderiv_eq]
    simp

omit [CompactSpace (closure Ω)] in
private theorem fst_ae {P : E 3 → Prop} (h : ∀ᵐ x ∂(volume.restrict Ω), P x) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)), P z.1 := by
  rw [muQ]
  exact (Measure.quasiMeasurePreserving_fst (μ := volume.restrict Ω)
    (ν := volume.restrict (Ioo 0 T))).ae h

/-- Functions of time are weak solutions. -/
private theorem WS_time (hΩ : IsOpen Ω) (hT : 0 < T) {y y' : ℝ → ℝ} (cy : Continuous y)
    (cy' : Continuous y') (hyd : ∀ t, HasDerivAt y (y' t) t) :
    ∃ g, WS Ω T (fun z => y z.2) (fun z => y' z.2) (fun _ => 0) g (fun _ => y 0) := by
  obtain ⟨V, hV1, hV2⟩ := exists_one hΩ
  have h := (Good.tensor (c := 1) hT V 0 (fun W => by rw [hV2]; simp) cy cy' hyd).ws
  have e1 := fst_ae (T := T) hV1
  refine ⟨_, h.congr4 ?_ ?_ ?_ ?_⟩
  · filter_upwards [tL_coe (T := T) cy (io Ω V), e1] with z a1 a2
    rw [a1, a2]; simp
  · filter_upwards [tL_coe (T := T) cy' (io Ω V), e1] with z a1 a2
    rw [a1, a2]; simp
  · filter_upwards [tL_coe (T := T) cy (0 : HO Ω),
      fst_ae (T := T) (Lp.coeFn_zero ℝ 2 (volume.restrict Ω))] with z a1 a2
    rw [a1, a2]; simp
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul (y 0) (io Ω V), hV1] with x a1 a2
    rw [a1, Pi.smul_apply, a2]; simp

/-- Two-sided maximum principle for the homogeneous equation. -/
private theorem heat_bdd (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    {u ut Lu : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu g a)
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = 0) {k : ℝ}
    (ha : ∀ᵐ x ∂(volume.restrict Ω), |a x| ≤ k) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |u z| ≤ k := by
  obtain ⟨g0, h0⟩ := WS_time (T := T) (isOpen_smoothDomain hΩ) hT (y := fun _ => k)
    (y' := fun _ => 0) continuous_const continuous_const (fun t => hasDerivAt_const t k)
  have one : ∀ r : ℝ, (∀ᵐ x ∂(volume.restrict Ω), r * a x + -1 * k ≤ 0) →
      ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), r * u z + -1 * k ≤ 0 := by
    intro r hr
    have h1 := h.comb h0 r (-1)
    have h2 := max_principle hΩ S hT hc h1 (F := fun _ => 0) (Λ := 0) (t₁ := T) le_rfl MemLp.zero
      (by filter_upwards [heq] with z hz; linear_combination r * hz) hr le_rfl
      (ae_of_all _ fun z _ => by simp)
    filter_upwards [h2, time_pos_ae] with z a1 a2 using a1 a2.2
  filter_upwards [one 1 (ha.mono fun x hx => by linarith [le_abs_self (a x)]),
    one (-1) (ha.mono fun x hx => by linarith [neg_abs_le (a x)])] with z a1 a2
  rw [abs_le]; constructor <;> linarith

omit [CompactSpace (closure Ω)] in
/-- `H¹(Ω)` functions as elements of the energy space. -/
private theorem exists_VV_of_H1 (hΩ : IsSmoothBoundedDomain Ω) {u : E 3 → ℝ} {D : Fin 3 → E 3 → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u (D i)) :
    ∃ V : VV Ω, io Ω V =ᵐ[volume.restrict Ω] u ∧
      gd Ω V =ᵐ[volume.restrict Ω] fun x => ∑ i, D i x • (bv i : E 3) := by
  have hg : MemLp (fun x => ∑ i, D i x • (bv i : E 3)) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun i _ => MemLp.of_le_mul (c := 1) (hD i)
      ((hD i).aestronglyMeasurable.smul_const _) (ae_of_all _ fun x => by
        rw [norm_smul]; simp [bv])
  have hcoord : ∀ x i, ⟪∑ j, D j x • (bv j : E 3), bv i⟫ = D i x := fun x i => by
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp [bv]
    · intro j _ hj
      rw [real_inner_smul_left, EuclideanSpace.inner_single_right]; simp [bv, hj.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨V, h1, h2⟩ := exists_VV_of_WD (isBoundedLipschitzDomain hΩ) hu hg (fun i η hη => by
    simp_rw [inner_grad_bv, hcoord]
    exact hw i η ⟨hη.1.1, hη.1.2, hη.2⟩)
  exact ⟨V, h1 ▸ hu.coeFn_toLp, h2 ▸ hg.coeFn_toLp⟩

omit [CompactSpace (closure Ω)] in
/-- Functions satisfying the Neumann `H²` condition, as elements of the energy space with their
Laplacian. -/
private theorem exists_VV_of_H2 (hΩ : IsSmoothBoundedDomain Ω) {u : E 3 → ℝ}
    (hu : MemNeumannH2 Ω u) :
    ∃ (V : VV Ω) (L : HO Ω), io Ω V =ᵐ[volume.restrict Ω] u ∧
      ∀ W : VV Ω, ⟪gd Ω V, gd Ω W⟫ = -⟪L, io Ω W⟫ := by
  obtain ⟨mu, D, L, hD, mL, hL⟩ := hu
  obtain ⟨V, h1, h2⟩ := exists_VV_of_H1 hΩ mu (fun i => (hD i).1) (fun i => (hD i).2)
  refine ⟨V, mL.toLp L, h1, fun W => ?_⟩
  have key : ∀ v (hv : IsTest v), ⟪gd Ω V, gd Ω (tV v hv)⟫ = -⟪mL.toLp L, io Ω (tV v hv)⟫ := by
    intro v hv
    have h3 := hL v ⟨hv.1, hv.2, subset_univ _⟩
    rw [io_tV, gd_tV, inner_test, L2.inner_def]
    have e1 : ∫ x in Ω, (mL.toLp L) x * v x = ∫ x in Ω, L x * v x :=
      integral_congr_ae (by filter_upwards [mL.coeFn_toLp] with x hx; rw [hx])
    rw [e1, h3, neg_neg]
    refine integral_congr_ae ?_
    filter_upwards [h2, (hv.grad_memLp 2 (volume.restrict Ω)).coeFn_toLp] with x a1 a2
    rw [a1, a2, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm, inner_grad_bv]
  obtain ⟨v, hv, hl⟩ := VV_seq W
  have l1 : Tendsto (fun k => ⟪gd Ω V, gd Ω (tV (v k) (hv k))⟫) atTop (𝓝 ⟪gd Ω V, gd Ω W⟫) :=
    tendsto_const_nhds.inner (((gd Ω).continuous.tendsto W).comp hl)
  have l2 : Tendsto (fun k => -⟪mL.toLp L, io Ω (tV (v k) (hv k))⟫) atTop
      (𝓝 (-⟪mL.toLp L, io Ω W⟫)) :=
    (tendsto_const_nhds.inner (((io Ω).continuous.tendsto W).comp hl)).neg
  exact tendsto_nhds_unique (l1.congr fun k => key _ _) l2

end

/-- The linear system with initial values. -/
private def FS (Ω : Set (E 3)) (T α β χ : ℝ) (a₁ a₂ a₃ : E 3 → ℝ) (f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ) :
    Prop :=
  ∃ μt φt wt Lμ Lφ Lw : E 3 × ℝ → ℝ, ∃ gμ gφ gw : E 3 × ℝ → E 3,
    WS Ω T μ μt Lμ gμ a₁ ∧ WS Ω T φ φt Lφ gφ a₂ ∧ WS Ω T w wt Lw gw a₃ ∧
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), α * μt z + φt z - Lμ z = f₁ z ∧
      β * φt z - Lφ z = f₂ z ∧ wt z + χ * φt z - Lw z = f₃ z

private theorem FS.comb {a₁ a₂ a₃ a₁' a₂' a₃' : E 3 → ℝ}
    {f₁ f₂ f₃ μ φ w f₁' f₂' f₃' μ' φ' w' : E 3 × ℝ → ℝ}
    (h : FS Ω T α β χ a₁ a₂ a₃ f₁ f₂ f₃ μ φ w)
    (h' : FS Ω T α β χ a₁' a₂' a₃' f₁' f₂' f₃' μ' φ' w') (r s : ℝ) :
    FS Ω T α β χ (fun x => r * a₁ x + s * a₁' x) (fun x => r * a₂ x + s * a₂' x)
      (fun x => r * a₃ x + s * a₃' x) (fun z => r * f₁ z + s * f₁' z)
      (fun z => r * f₂ z + s * f₂' z) (fun z => r * f₃ z + s * f₃' z)
      (fun z => r * μ z + s * μ' z) (fun z => r * φ z + s * φ' z)
      (fun z => r * w z + s * w' z) := by
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, h1, h2, h3, h4⟩ := h
  obtain ⟨μt', φt', wt', Lμ', Lφ', Lw', gμ', gφ', gw', h1', h2', h3', h4'⟩ := h'
  refine ⟨_, _, _, _, _, _, _, _, _, h1.comb h1' r s, h2.comb h2' r s, h3.comb h3' r s, ?_⟩
  filter_upwards [h4, h4'] with z ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  exact ⟨by linear_combination r * a1 + s * b1, by linear_combination r * a2 + s * b2,
    by linear_combination r * a3 + s * b3⟩

private theorem FS.congr {a₁ a₂ a₃ a₁' a₂' a₃' : E 3 → ℝ}
    {f₁ f₂ f₃ μ φ w f₁' f₂' f₃' μ' φ' w' : E 3 × ℝ → ℝ}
    (h : FS Ω T α β χ a₁ a₂ a₃ f₁ f₂ f₃ μ φ w) (i1 : a₁ =ᵐ[volume.restrict Ω] a₁')
    (i2 : a₂ =ᵐ[volume.restrict Ω] a₂') (i3 : a₃ =ᵐ[volume.restrict Ω] a₃')
    (h1 : f₁ =ᵐ[volume.restrict (cylinder Ω T)] f₁')
    (h2 : f₂ =ᵐ[volume.restrict (cylinder Ω T)] f₂')
    (h3 : f₃ =ᵐ[volume.restrict (cylinder Ω T)] f₃')
    (h4 : μ =ᵐ[volume.restrict (cylinder Ω T)] μ')
    (h5 : φ =ᵐ[volume.restrict (cylinder Ω T)] φ')
    (h6 : w =ᵐ[volume.restrict (cylinder Ω T)] w') :
    FS Ω T α β χ a₁' a₂' a₃' f₁' f₂' f₃' μ' φ' w' := by
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, b1, b2, b3, b4⟩ := h
  refine ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, b1.congr h4 i1, b2.congr h5 i2, b3.congr h6 i3, ?_⟩
  filter_upwards [b4, h1, h2, h3] with z c1 c2 c3 c4
  rwa [← c2, ← c3, ← c4]

/-- Initial data with the regularity needed for bounded solutions. -/
private structure Ini (Ω : Set (E 3)) (a₁ a₂ a₃ : E 3 → ℝ) : Prop where
  h1 : ∃ V : VV Ω, io Ω V =ᵐ[volume.restrict Ω] a₁
  h3 : ∃ V : VV Ω, io Ω V =ᵐ[volume.restrict Ω] a₃
  h2 : ∃ (V : VV Ω) (L : HO Ω), io Ω V =ᵐ[volume.restrict Ω] a₂ ∧
    ∀ W : VV Ω, ⟪gd Ω V, gd Ω W⟫ = -⟪L, io Ω W⟫
  b : ∃ k : ℝ, ∀ᵐ x ∂(volume.restrict Ω), |a₁ x| ≤ k ∧ |a₂ x| ≤ k ∧ |a₃ x| ≤ k

section
variable [CompactSpace (closure Ω)]

/-- The stationary extension of the second initial value. -/
private theorem stationary (hT : 0 < T) (V : VV Ω) (L : HO Ω)
    (hV : ∀ W : VV Ω, ⟪gd Ω V, gd Ω W⟫ = -⟪L, io Ω W⟫) :
    ∃ g, WS Ω T (fun z => io Ω V z.1) (fun _ => 0) (fun z => L z.1) g (io Ω V) := by
  have h := (Good.tensor (c := 1) hT V L hV (y := fun _ => 1) (y' := fun _ => 0) continuous_const
    continuous_const (fun t => hasDerivAt_const t 1)).ws
  refine ⟨_, h.congr4 ?_ ?_ ?_ ?_⟩
  · filter_upwards [tL_coe (T := T) (continuous_const (y := (1 : ℝ))) (io Ω V)] with z a1
    rw [a1]; simp
  · filter_upwards [tL_coe (T := T) (continuous_const (y := (0 : ℝ))) (io Ω V)] with z a1
    rw [a1]; simp
  · filter_upwards [tL_coe (T := T) (continuous_const (y := (1 : ℝ))) L] with z a1
    rw [a1]; simp
  · rw [one_smul]

/-- **A bounded reference solution** carrying the initial values. -/
private theorem exists_base (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β) {a₁ a₂ a₃ : E 3 → ℝ} (hI : Ini Ω a₁ a₂ a₃) :
    ∃ b : X3 Ω T, FS Ω T α β χ a₁ a₂ a₃ 0 0 0 b.1 b.2.1 b.2.2 := by
  have hopen := isOpen_smoothDomain hΩ
  obtain ⟨V₁, hV₁⟩ := hI.h1
  obtain ⟨V₃, hV₃⟩ := hI.h3
  obtain ⟨V₂, L, hV₂, hL⟩ := hI.h2
  obtain ⟨k, hk⟩ := hI.b
  obtain ⟨μh, μht, Lμh, gμh, h1⟩ := heat_exists S hopen hT hα 0 V₁
  obtain ⟨wh, wht, Lwh, gwh, h3⟩ := heat_exists S hopen hT one_pos 0 V₃
  obtain ⟨gs, h2⟩ := stationary (T := T) hT V₂ L hL
  have z0 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), (0 : HQ Ω T) z = 0 := Lp.coeFn_zero ℝ 2 _
  have e1 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), α * μht z - Lμh z = 0 := by
    filter_upwards [h1.eq_ae, z0] with z a1 a2; rw [a1, a2]
  have e3 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), 1 * wht z - Lwh z = 0 := by
    filter_upwards [h3.eq_ae, z0] with z a1 a2; rw [a1, a2]
  -- the correction carrying the Laplacian of the second initial value
  have mL : MemLp (fun z : E 3 × ℝ => L z.1) 2 (volume.restrict (cylinder Ω T)) := memLp_space T L
  obtain ⟨m, p, q, hc⟩ := LS_exists (χ := χ) hopen S hT hα hβ (f₁ := fun _ => 0)
    (f₂ := fun z => L z.1) (f₃ := fun _ => 0) MemLp.zero mL MemLp.zero
  have hc' := hc
  obtain ⟨mt, pt, qt, Lm, Lp', Lq, gm, gp, gq, c1, c2, c3, c4⟩ := hc
  obtain ⟨n1, n2, n3⟩ := hc'.mem
  -- the assembled solution
  have hFS : FS Ω T α β χ a₁ a₂ a₃ 0 0 0 (fun z => 1 * μh z + 1 * m z)
      (fun z => 1 * io Ω V₂ z.1 + 1 * p z) (fun z => 1 * wh z + 1 * q z) := by
    refine ⟨_, _, _, _, _, _, _, _, _, (h1.ws.comb c1 1 1).congr EventuallyEq.rfl ?_,
      (h2.comb c2 1 1).congr EventuallyEq.rfl ?_, (h3.ws.comb c3 1 1).congr EventuallyEq.rfl ?_, ?_⟩
    · filter_upwards [hV₁] with x hx; rw [hx]; simp
    · filter_upwards [hV₂] with x hx; rw [hx]; simp
    · filter_upwards [hV₃] with x hx; rw [hx]; simp
    · filter_upwards [e1, e3, c4] with z b1 b3 ⟨d1, d2, d3⟩
      exact ⟨by simp only [Pi.zero_apply]; linear_combination b1 + d1,
        by simp only [Pi.zero_apply]; linear_combination d2,
        by simp only [Pi.zero_apply]; linear_combination b3 + d3⟩
  -- boundedness
  obtain ⟨K, hK, hKb⟩ := LS_ptw hΩ S hT hα hβ χ
  have hslL : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), sl Ω (fun z : E 3 × ℝ => L z.1) s = L := by
    filter_upwards [slice_memLp mL] with s hs
    exact (sl_eq_iff (F := fun z : E 3 × ℝ => L z.1) hs L).2 EventuallyEq.rfl
  have hsl0 : ∀ s, sl Ω (fun _ : E 3 × ℝ => (0 : ℝ)) s = 0 := fun s => by
    have hz' : MemLp (fun _ : E 3 => (0 : ℝ)) 2 (volume.restrict Ω) := MemLp.zero
    refine (sl_eq_iff (F := fun _ => (0 : ℝ)) hz' 0).2 ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx]; rfl
  have hb := hKb _ _ _ _ _ _ hc' MemLp.zero mL MemLp.zero ‖L‖ 1 (norm_nonneg _) one_pos (by
    filter_upwards [hslL, ae_restrict_mem measurableSet_Ioo] with s b1 b2
    have h1 : ‖L‖ ≤ ‖L‖ * Real.exp (1 * s) :=
      le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by have := b2.1; linarith))
    have h2 : (0 : ℝ) ≤ ‖L‖ * Real.exp (1 * s) := by positivity
    rw [hsl0, b1, norm_zero]
    exact ⟨h2, h1, h2⟩)
  have hg := Gw_nonneg one_pos
  set R : ℝ := K * ‖L‖ * Real.exp T * Gw 1 with hR
  have hb' : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |m z| ≤ R ∧ |p z| ≤ R ∧ |q z| ≤ R := by
    filter_upwards [hb, time_pos_ae] with z b1 b2
    have h3 : K * ‖L‖ * Real.exp (1 * z.2) * Gw 1 ≤ R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [b2.2])) (by positivity)) hg
    exact ⟨b1.1.trans h3, b1.2.1.trans h3, b1.2.2.trans h3⟩
  have k1 := heat_bdd hΩ S hT hα h1.ws e1 (k := k) (by
    filter_upwards [hV₁, hk] with x a1 a2; rw [a1]; exact a2.1)
  have k3 := heat_bdd hΩ S hT one_pos h3.ws e3 (k := k) (by
    filter_upwards [hV₃, hk] with x a1 a2; rw [a1]; exact a2.2.2)
  have k2 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T) : Measure (E 3 × ℝ)), |io Ω V₂ z.1| ≤ k :=
    fst_ae (P := fun x => |io Ω V₂ x| ≤ k) (by
      filter_upwards [hV₂, hk] with x a1 a2; rw [a1]; exact a2.2.1)
  have fin : ∀ {u v : E 3 × ℝ → ℝ}, MemLp u 2 (volume.restrict (cylinder Ω T)) →
      MemLp v 2 (volume.restrict (cylinder Ω T)) →
      (∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |u z| ≤ k) →
      (∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |v z| ≤ R) →
      MemLp (fun z => 1 * u z + 1 * v z) ⊤ (volume.restrict (cylinder Ω T)) := by
    intro u v mu mv hu hv
    refine MemLp.of_bound ((mu.const_mul 1).add (mv.const_mul 1)).aestronglyMeasurable (k + R) ?_
    filter_upwards [hu, hv] with z a1 a2
    rw [Real.norm_eq_abs, one_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add a1 a2)
  have p1 := fin h1.ws.time.1 n1 k1 (hb'.mono fun _ h => h.1)
  have p2 := fin h2.time.1 n2 k2 (hb'.mono fun _ h => h.2.1)
  have p3 := fin h3.ws.time.1 n3 k3 (hb'.mono fun _ h => h.2.2)
  exact ⟨(p1.toLp _, p2.toLp _, p3.toLp _), hFS.congr EventuallyEq.rfl
    EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl
    p1.coeFn_toLp.symm
    p2.coeFn_toLp.symm p3.coeFn_toLp.symm⟩

end

end

/-! ### The fixed point formulation -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal Gradient
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T : ℝ} {α β χ : ℝ} [CompactSpace (closure Ω)]

omit [CompactSpace (closure Ω)] in
private theorem ceq (r s : ℝ) (a b : XQ Ω T) : (fun z => r * a z + s * b z)
    =ᵐ[volume.restrict (cylinder Ω T)] ⇑(r • a + s • b) := by
  filter_upwards [Lp.coeFn_add (r • a) (s • b), Lp.coeFn_smul r a, Lp.coeFn_smul s b]
    with z h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; rfl

/-- **Solutions with initial values are fixed points.** -/
private theorem FS_iff (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hα : 0 < α)
    (hβ : 0 < β)
    {𝒦 : X3 Ω T →L[ℝ] X3 Ω T} (h𝒦 : ∀ f, LX Ω T α β χ f (𝒦 f)) {a₁ a₂ a₃ : E 3 → ℝ} {b : X3 Ω T}
    (hb : FS Ω T α β χ a₁ a₂ a₃ 0 0 0 b.1 b.2.1 b.2.2) (f Y : X3 Ω T) :
    FS Ω T α β χ a₁ a₂ a₃ f.1 f.2.1 f.2.2 Y.1 Y.2.1 Y.2.2 ↔ Y = 𝒦 f + b := by
  have z0 : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), (0 : XQ Ω T) z = 0 := Lp.coeFn_zero ℝ ⊤ _
  constructor
  · intro h
    have h1 := h.comb hb 1 (-1)
    have h2 : LX Ω T α β χ f (Y - b) := by
      have e : ∀ u v : XQ Ω T, (fun z => 1 * u z + -1 * v z)
          =ᵐ[volume.restrict (cylinder Ω T)] ⇑(u - v) := fun u v => by
        have := ceq (Ω := Ω) (T := T) 1 (-1) u v
        rwa [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
      have ez : ∀ a : E 3 → ℝ, (fun x => 1 * a x + -1 * a x) =ᵐ[volume.restrict Ω] 0 :=
        fun a => ae_of_all _ fun x => by simp
      have ef : ∀ u : XQ Ω T, (fun z => 1 * u z + -1 * (0 : E 3 × ℝ → ℝ) z)
          =ᵐ[volume.restrict (cylinder Ω T)] u := fun u => ae_of_all _ fun z => by simp
      exact h1.congr (ez _) (ez _) (ez _) (ef _) (ef _) (ef _) (e _ _) (e _ _) (e _ _)
    have h3 := LX_unique hΩ S hT hα hβ h2 (h𝒦 f)
    rw [← h3]; abel
  · intro h
    have h0 : FS Ω T α β χ 0 0 0 f.1 f.2.1 f.2.2 (𝒦 f).1 (𝒦 f).2.1 (𝒦 f).2.2 := h𝒦 f
    have h1 := h0.comb hb 1 1
    have e : ∀ u v : XQ Ω T, (fun z => 1 * u z + 1 * v z)
        =ᵐ[volume.restrict (cylinder Ω T)] ⇑(u + v) := fun u v => by
      have := ceq (Ω := Ω) (T := T) 1 1 u v
      rwa [one_smul, one_smul] at this
    have ez : ∀ a : E 3 → ℝ, (fun x => 1 * (0 : E 3 → ℝ) x + 1 * a x) =ᵐ[volume.restrict Ω] a :=
      fun a => ae_of_all _ fun x => by simp
    have ef : ∀ u : XQ Ω T, (fun z => 1 * u z + 1 * (0 : E 3 × ℝ → ℝ) z)
        =ᵐ[volume.restrict (cylinder Ω T)] u := fun u => ae_of_all _ fun z => by simp
    subst h
    exact h1.congr (ez _) (ez _) (ez _) (ef _) (ef _) (ef _) (e _ _) (e _ _) (e _ _)

/-- **Continuity up to the closed cylinder.** A solution of a heat equation with zero initial value
and bounded slices of the source has a continuous representative on the closed cylinder. -/
private theorem cont_rep (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) {c : ℝ} (hc : 0 < c)
    {u ut Lu F : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} (h : WS Ω T u ut Lu g 0)
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = F z) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖sl Ω F s‖ ≤ B) :
    ∃ Ψ : E 3 × ℝ → ℝ, ContinuousOn Ψ (closure (cylinder Ω T)) ∧
      Ψ =ᵐ[volume.restrict (cylinder Ω T)] u := by
  have hopen := isOpen_smoothDomain hΩ
  obtain ⟨Φ, K, hK, hΦ0, hΦ, hH⟩ := holder_rep hopen S hT hc (h := fun s => c⁻¹ • sl Ω F s)
    ((aesm_sl S mF).const_smul c⁻¹) (B := c⁻¹ * B) (by positivity) (by
      filter_upwards [hb] with s hs
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
      exact mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le))
  have hcl : closure (cylinder Ω T) = closure Ω ×ˢ Icc 0 T := by
    rw [cylinder, closure_prod_eq, closure_Ioo hT.ne]
  have hΦc : ContinuousOn Φ (Icc 0 T) := by
    have hsym : ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ‖Φ t' - Φ t‖ ≤ K * |t' - t| ^ (1 / 28 : ℝ) := by
      intro t ht t' ht'
      rcases le_total t t' with hle | hle
      · rw [abs_of_nonneg (by linarith)]; exact hH t ht t' ht' hle
      · rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]; exact hH t' ht' t ht hle
    intro t ht
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hl : Tendsto (fun t' : ℝ => K * |t' - t| ^ (1 / 28 : ℝ)) (𝓝[Icc 0 T] t) (𝓝 0) := by
      have hcont : Continuous fun t' : ℝ => K * |t' - t| ^ (1 / 28 : ℝ) :=
        continuous_const.mul ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
          fun _ => Or.inr (by norm_num))
      have := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Icc 0 T))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
    filter_upwards [self_mem_nhdsWithin] with t' ht' using hsym t ht t' ht'
  set Ψ : E 3 × ℝ → ℝ := fun z => ex (Φ z.2) z.1 with hΨ
  have hΨc : ContinuousOn Ψ (closure (cylinder Ω T)) := by
    rw [hcl, continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : (closure Ω ×ˢ Icc 0 T : Set (E 3 × ℝ)) => Φ z.1.2 :=
      hΦc.comp_continuous (continuous_snd.comp continuous_subtype_val) fun z => z.2.2
    have h2 : Continuous fun z : (closure Ω ×ˢ Icc 0 T : Set (E 3 × ℝ)) =>
        (⟨z.1.1, z.2.1⟩ : closure Ω) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have e : (closure Ω ×ˢ Icc 0 T).domRestrict Ψ = fun z => Φ z.1.2 ⟨z.1.1, z.2.1⟩ := by
      ext z; exact ex_apply _ z.2.1
    rw [e]
    exact ContinuousEval.continuous_eval.comp (h1.prodMk h2)
  refine ⟨Ψ, hΨc, ?_⟩
  have hcomp : IsCompact (closure (cylinder Ω T)) := by
    rw [hcl]; exact (isCompact_iff_compactSpace.2 ‹_›).prod isCompact_Icc
  have hmeas : MeasurableSet (cylinder Ω T) := (hopen.prod isOpen_Ioo).measurableSet
  have mΨ : MemLp Ψ 2 (volume.restrict (cylinder Ω T)) := by
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hΨc
    refine MemLp.of_bound ((hΨc.mono subset_closure).aestronglyMeasurable hmeas) C ?_
    filter_upwards [ae_restrict_mem hmeas] with z hz using hC z (subset_closure hz)
  refine ae_eq_of_sl mΨ h.time.1 ?_
  filter_upwards [h.voc0 hΩ S hT hc mF heq, slice_memLp mΨ, ae_restrict_mem measurableSet_Ioo]
    with t h1 h2 h3
  have h4 : jc Ω (Φ t) = sl Ω u t := basis_ext (b := S.e) fun k => by
    rw [hΦ t ⟨h3.1.le, h3.2.le⟩ k, h1 k]
  rw [← h4]
  exact (sl_eq_iff h2 _).2 (jc_coe (Φ t)).symm

/-- The second component of a solution with initial values has a continuous representative. -/
private theorem FS_cont (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hβ : 0 < β)
    {a₁ a₂ a₃ : E 3 → ℝ} (hI : Ini Ω a₁ a₂ a₃) (hac : ContinuousOn a₂ (closure Ω)) {f Y : X3 Ω T}
    (h : FS Ω T α β χ a₁ a₂ a₃ f.1 f.2.1 f.2.2 Y.1 Y.2.1 Y.2.2) :
    ∃ Ψ : E 3 × ℝ → ℝ, ContinuousOn Ψ (closure (cylinder Ω T)) ∧
      Ψ =ᵐ[volume.restrict (cylinder Ω T)] Y.2.1 := by
  obtain ⟨V₂, L, hV₂, hL⟩ := hI.h2
  obtain ⟨gs, h2⟩ := stationary (T := T) hT V₂ L hL
  obtain ⟨_, φt, _, _, Lφ, _, _, gφ, _, _, k2, _, k4⟩ := h
  have c1 := (k2.comb h2 1 (-1)).congr EventuallyEq.rfl (a' := 0) (by
    filter_upwards [hV₂] with x hx; rw [hx]; simp)
  have mL : MemLp (fun z : E 3 × ℝ => L z.1) 2 (volume.restrict (cylinder Ω T)) := memLp_space T L
  have mF : MemLp (fun z => 1 * f.2.1 z + 1 * L z.1) 2 (volume.restrict (cylinder Ω T)) :=
    ((linf_memLp f.2.1).const_mul 1).add (mL.const_mul 1)
  set J := nr (volume.restrict Ω) (fun _ => (1 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := nr_nonneg _
  have hs1 := sl_le_time (R := fun _ => ‖f‖) (linf_memLp f.2.1) volume_domain_lt_top.ne
    (fun _ => norm_nonneg _) ((bd_norm f).mono fun _ h => h.2.1)
  have hslL : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), sl Ω (fun z : E 3 × ℝ => L z.1) s = L := by
    filter_upwards [slice_memLp mL] with s hs
    exact (sl_eq_iff (F := fun z : E 3 × ℝ => L z.1) hs L).2 EventuallyEq.rfl
  obtain ⟨Ψ, hΨ, hΨe⟩ := cont_rep hΩ S hT hβ c1 mF (by
    filter_upwards [k4] with z hz
    linear_combination hz.2.1) (B := J * ‖f‖ + ‖L‖) (by positivity) (by
    filter_upwards [sl_comb (linf_memLp f.2.1) mL 1 1, hs1, hslL] with s b1 b2 b3
    rw [b1, one_smul, one_smul, b3]
    exact (norm_add_le _ _).trans (add_le_add b2 le_rfl))
  refine ⟨fun z => Ψ z + a₂ z.1, hΨ.add ?_, ?_⟩
  · refine hac.comp continuousOn_fst fun z hz => ?_
    rw [cylinder, closure_prod_eq] at hz
    exact hz.1
  · filter_upwards [hΨe, fst_ae (P := fun x => io Ω V₂ x = a₂ x) hV₂] with z a1 a2
    rw [a1, ← a2]; ring

end

/-! ### Superposition operators on bounded functions -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Pointwise multiplication of bounded functions. -/
private noncomputable def mX (ν : Measure α) : Lp ℝ ⊤ ν →L[ℝ] Lp ℝ ⊤ ν →L[ℝ] Lp ℝ ⊤ ν :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL ν ⊤ ⊤ ⊤

private theorem mX_coe (f g : Lp ℝ ⊤ ν) : mX ν f g =ᵐ[ν] fun x => f x * g x :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := ⊤) f g

private theorem comp_memLp_top (p : C(ℝ, ℝ)) (f : Lp ℝ ⊤ ν) : MemLp (fun x => p (f x)) ⊤ ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -‖f‖) (b := ‖f‖)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  refine memLp_top_of_bound (p.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    C ?_
  filter_upwards [linf_ae_le f] with x hx
  exact hC _ (abs_le.1 hx)

/-- Superposition operator. -/
private noncomputable def so (p : C(ℝ, ℝ)) (f : Lp ℝ ⊤ ν) : Lp ℝ ⊤ ν := (comp_memLp_top p f).toLp _

private theorem so_coe (p : C(ℝ, ℝ)) (f : Lp ℝ ⊤ ν) : so p f =ᵐ[ν] fun x => p (f x) :=
  (comp_memLp_top p f).coeFn_toLp

/-- Uniform continuity on a neighbourhood of the range. -/
private theorem unif_near (p : C(ℝ, ℝ)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ a b : ℝ, |a| ≤ R →
    |b - a| ≤ δ → |p b - p a| ≤ ε := by
  have hu := (isCompact_Icc (a := -(R + 1)) (b := R + 1)).uniformContinuousOn_of_continuous
    p.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun a b ha hab => ?_⟩
  have h1 : |b - a| ≤ 1 := hab.trans (min_le_right _ _)
  have h2 : |b - a| < δ := (hab.trans (min_le_left _ _)).trans_lt (by linarith)
  have ha' := abs_le.1 ha
  have h1' := abs_le.1 h1
  have := h b ⟨by linarith, by linarith⟩ a ⟨by linarith, by linarith⟩ (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at this
  exact this.le

private theorem so_continuous (p : C(ℝ, ℝ)) : Continuous (so p : Lp ℝ ⊤ ν → Lp ℝ ⊤ ν) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  obtain ⟨δ, hδ, -, h⟩ := unif_near p ‖f‖ (half_pos hε)
  refine ⟨δ, hδ, fun g hg => ?_⟩
  rw [dist_eq_norm] at hg ⊢
  refine (linf_norm_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (so p g) (so p f), so_coe p g, so_coe p f, linf_ae_le f,
    linf_ae_le (g - f), Lp.coeFn_sub g f] with x a1 a2 a3 a4 a5 a6
  rw [a1, Pi.sub_apply, a2, a3]
  rw [a6, Pi.sub_apply] at a5
  exact h _ _ a4 (a5.trans hg.le)

/-- **Differentiability of superposition operators** on bounded functions. -/
private theorem so_hasFDerivAt (p p' : C(ℝ, ℝ)) (hp : ∀ x, HasDerivAt p (p' x) x) (f : Lp ℝ ⊤ ν) :
    HasFDerivAt (so p) (mX ν (so p' f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, -, h⟩ := unif_near p' ‖f‖ hε
  filter_upwards [Metric.ball_mem_nhds (0 : Lp ℝ ⊤ ν) hδ] with k hk
  rw [mem_ball_zero_iff] at hk
  refine linf_norm_le (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (so p (f + k) - so p f) (mX ν (so p' f) k),
    Lp.coeFn_sub (so p (f + k)) (so p f), so_coe p (f + k), so_coe p f, so_coe p' f,
    mX_coe (so p' f) k, Lp.coeFn_add f k, linf_ae_le f, linf_ae_le k]
    with x a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, a4, a6, a5, a7, Pi.add_apply]
  -- mean value inequality for `y ↦ p y - p' (f x) y`
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun y => p y - p' (f x) * y) (f' := fun y => p' y - p' (f x))
    (s := uIcc (f x) (f x + k x)) (C := ε) (x := f x) (y := f x + k x)
    (fun y _ => ((hp y).sub
      (by simpa using (hasDerivAt_id y).const_mul (p' (f x)))).hasDerivWithinAt)
    (fun y hy => by
      refine h _ _ a8 ?_
      have h1 := abs_sub_left_of_mem_uIcc hy
      rw [add_sub_cancel_left] at h1
      exact h1.trans (a9.trans hk.le))
    (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have e : p (f x + k x) - p (f x) - p' (f x) * k x =
      p (f x + k x) - p' (f x) * (f x + k x) - (p (f x) - p' (f x) * f x) := by ring
  rw [e]
  exact hmv.trans (mul_le_mul_of_nonneg_left a9 hε.le)

/-- **Smoothness of superposition operators** on bounded functions. -/
private theorem so_contDiff : ∀ (n : ℕ) (p : C(ℝ, ℝ)), ContDiff ℝ n p →
    ContDiff ℝ n (so p : Lp ℝ ⊤ ν → Lp ℝ ⊤ ν) := by
  intro n
  induction n with
  | zero =>
    intro p _
    exact contDiff_zero.2 (so_continuous p)
  | succ n ih =>
    intro p hp
    have h1 : ContDiff ℝ ((n : ℕ∞ω) + 1) p := by exact_mod_cast hp
    rw [contDiff_succ_iff_deriv] at h1
    let p' : C(ℝ, ℝ) := ⟨deriv p, h1.2.2.continuous⟩
    have hd : ∀ f : Lp ℝ ⊤ ν, HasFDerivAt (so p) (mX ν (so p' f)) f :=
      so_hasFDerivAt p p' fun x => (h1.1 x).hasDerivAt
    have h2 : ContDiff ℝ ((n : ℕ∞ω) + 1) (so p : Lp ℝ ⊤ ν → Lp ℝ ⊤ ν) := by
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun f => (hd f).differentiableAt, fun h => by simp at h, ?_⟩
      rw [show fderiv ℝ (so p : Lp ℝ ⊤ ν → Lp ℝ ⊤ ν) = fun f => mX ν (so p' f) from
        funext fun f => (hd f).fderiv]
      exact (mX ν).contDiff.comp (ih p' h1.2.2)
    exact_mod_cast h2

end

/-! ### The potential and its truncations -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

private theorem int_isOpen (M : Model) : IsOpen M.interval := by
  have h1 : Continuous fun r : ℝ => (r : EReal) := continuous_coe_real_ereal
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)

private theorem int_ordConnected (M : Model) : OrdConnected M.interval :=
  ⟨fun _ hx _ hy _ hz => ⟨hx.1.trans_le (EReal.coe_le_coe_iff.2 hz.1),
    (EReal.coe_le_coe_iff.2 hz.2).trans_lt hy.2⟩⟩

private theorem int_convex (M : Model) : Convex ℝ M.interval := (int_ordConnected M).convex

private theorem int_zero (hM : M.Assumptions) : (0 : ℝ) ∈ M.interval := by
  refine ⟨?_, ?_⟩
  · simpa using hM.rMinus_neg
  · simpa using hM.rPlus_pos

/-- The real-valued convex part of the potential. -/
private noncomputable def f1 (M : Model) (r : ℝ) : ℝ := (M.F₁ r).toReal

private theorem F_contDiffOn (hM : M.Assumptions) : ContDiffOn ℝ 5 M.F M.interval :=
  hM.F₁_contDiffOn.add hM.F₂_contDiff.contDiffOn

private theorem dF_contDiffOn (hM : M.Assumptions) : ContDiffOn ℝ 4 (deriv M.F) M.interval :=
  ((F_contDiffOn hM).deriv_of_isOpen (int_isOpen M) (by norm_num))

private theorem f1_diff (hM : M.Assumptions) {r : ℝ} (hr : r ∈ M.interval) :
    DifferentiableAt ℝ (f1 M) r :=
  (hM.F₁_contDiffOn.contDiffAt ((int_isOpen M).mem_nhds hr)).differentiableAt (by norm_num)

private theorem dF_eq (hM : M.Assumptions) {r : ℝ} (hr : r ∈ M.interval) :
    deriv M.F r = deriv (f1 M) r + deriv M.F₂ r := by
  have h2 : DifferentiableAt ℝ M.F₂ r := (hM.F₂_contDiff.differentiable (by norm_num)) r
  exact ((f1_diff hM hr).hasDerivAt.add h2.hasDerivAt).deriv

private theorem f1_convexOn (hM : M.Assumptions) : ConvexOn ℝ M.interval (f1 M) := by
  refine ⟨int_convex M, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hM.F₁_convex x y a b ha hb hab
  have hxt := hM.F₁_ne_top x hx
  have hyt := hM.F₁_ne_top y hy
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h2
  simpa [f1, smul_eq_mul] using h2

/-- The derivative of the convex part is monotone and vanishes at zero. -/
private theorem df1_mono (hM : M.Assumptions) : MonotoneOn (deriv (f1 M)) M.interval :=
  (f1_convexOn hM).monotoneOn_deriv fun _ hx => f1_diff hM hx

private theorem df1_zero (hM : M.Assumptions) : deriv (f1 M) 0 = 0 := by
  have : IsLocalMin (f1 M) 0 := Eventually.of_forall fun x => by
    simp only [f1, hM.F₁_zero, ENNReal.toReal_zero]; exact ENNReal.toReal_nonneg
  exact this.deriv_eq_zero

/-- Linear growth of the derivative of the regular part. -/
private theorem dF2_growth (hM : M.Assumptions) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ r, |deriv M.F₂ r| ≤ L * (1 + |r|)) := by
  obtain ⟨K, hK⟩ := hM.F₂_deriv_lipschitz
  refine ⟨K + |deriv M.F₂ 0|, by positivity, fun r => ?_⟩
  have h1 := hK.dist_le_mul r 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
  have h2 : |deriv M.F₂ r| ≤ |deriv M.F₂ r - deriv M.F₂ 0| + |deriv M.F₂ 0| := by
    simpa using abs_add_le (deriv M.F₂ r - deriv M.F₂ 0) (deriv M.F₂ 0)
  have h3 := abs_nonneg r
  have h4 := abs_nonneg (deriv M.F₂ 0)
  have h5 : (0 : ℝ) ≤ K := K.2
  nlinarith [mul_nonneg h4 h3]

/-- Projection onto an interval. -/
private noncomputable def pj (a b r : ℝ) : ℝ := max a (min b r)

private theorem pj_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : pj a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private theorem pj_eq {a b r : ℝ} (h : r ∈ Icc a b) : pj a b r = r := by
  rw [pj, min_eq_right h.2, max_eq_right h.1]

private theorem pj_lip (a b r s : ℝ) : |pj a b r - pj a b s| ≤ |r - s| := by
  rw [pj, pj]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

private theorem icc_sub {a b : ℝ} (ha : a ∈ M.interval) (hb : b ∈ M.interval) :
    Icc a b ⊆ M.interval :=
  (int_ordConnected M).out ha hb

/-- `F'` is Lipschitz on compact subintervals. -/
private theorem dF_lip (hM : M.Assumptions) {a b : ℝ} (ha : a ∈ M.interval) (hb : b ∈ M.interval) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, |deriv M.F r - deriv M.F s| ≤ L * |r - s| := by
  have h1 : ContDiffOn ℝ 3 (deriv (deriv M.F)) M.interval :=
    (dF_contDiffOn hM).deriv_of_isOpen (int_isOpen M) (by norm_num)
  have hsub := icc_sub ha hb
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (h1.continuousOn.mono hsub)
  refine ⟨|C|, abs_nonneg _, fun r hr s hs => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := deriv M.F)
    (f' := deriv (deriv M.F)) (s := Icc a b) (C := |C|) (x := s) (y := r)
    (fun x hx => ((((dF_contDiffOn hM).contDiffAt ((int_isOpen M).mem_nhds
      (hsub hx))).differentiableAt (by norm_num)).hasDerivAt).hasDerivWithinAt)
    (fun x hx => (hC x hx).trans (le_abs_self C)) (convex_Icc a b) hs hr
  simpa using this

/-- A smooth function on the line that agrees with `F'` on a compact subinterval. -/
private theorem exists_smooth_ext (hM : M.Assumptions) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ M.interval)
    (hb : b ∈ M.interval) : ∃ G : ℝ → ℝ, ContDiff ℝ 3 G ∧ ∀ r ∈ Icc a b, G r = deriv M.F r := by
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ > 0, a - δ ∈ M.interval ∧ b + δ ∈ M.interval := by
    obtain ⟨d1, h1, k1⟩ := Metric.isOpen_iff.1 (int_isOpen M) a ha
    obtain ⟨d2, h2, k2⟩ := Metric.isOpen_iff.1 (int_isOpen M) b hb
    refine ⟨min (d1 / 2) (d2 / 2), by positivity, k1 ?_, k2 ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact (min_le_right _ _).trans_lt (by linarith)
  let η : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2 + δ / 3, (b - a) / 2 + δ / 2, by linarith,
    by linarith⟩
  have hsub := icc_sub h1 h2
  refine ⟨fun r => η r * deriv M.F r, ?_, fun r hr => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : r ∈ M.interval
    · exact η.contDiff.contDiffAt.mul (((dF_contDiffOn hM).contDiffAt
        ((int_isOpen M).mem_nhds hr)).of_le (by norm_num))
    · have hr' : r ∈ (Icc (a - δ / 2) (b + δ / 2))ᶜ := fun h => hr (hsub
        ⟨by linarith [h.1], by linarith [h.2]⟩)
      have : (fun r => η r * deriv M.F r) =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr'] with s hs
        have : η s = 0 := η.zero_of_le_dist (by
          change (b - a) / 2 + δ / 2 ≤ _
          rw [Real.dist_eq]
          by_contra hlt
          rw [not_le, abs_lt] at hlt
          exact hs ⟨by linarith [hlt.1], by linarith [hlt.2]⟩)
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · have : η r = 1 := η.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change _ ≤ (b - a) / 2 + δ / 3
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2])
    simp only [this, one_mul]

private theorem F_iter2 (M : Model) : iteratedDeriv 2 M.F = deriv (deriv M.F) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem F_iter3 (M : Model) : iteratedDeriv 3 M.F = deriv (deriv (deriv M.F)) := by
  rw [iteratedDeriv_succ, F_iter2]

end

/-! ### Barriers -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder

variable {Ω : Set (E 3)} {T c : ℝ} [CompactSpace (closure Ω)]

/-- **Barrier lemma.** A time-dependent supersolution stays above the solution. -/
private theorem barrier (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu F : E 3 × ℝ → ℝ} {g : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu g a)
    (mF : MemLp F 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = F z) {k k' : ℝ → ℝ}
    (ck : Continuous k) (ck' : Continuous k') (hk : ∀ t, HasDerivAt k (k' t) t)
    (ha : ∀ᵐ x ∂(volume.restrict Ω), a x ≤ k 0) {Λ t₁ : ℝ} (hΛ : 0 ≤ Λ) (ht₁ : t₁ ≤ T)
    (hF : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ →
      F z ≤ Λ * |u z - k z.2| + c * k' z.2) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ → u z ≤ k z.2 := by
  obtain ⟨gk, hw⟩ := WS_time (T := T) (isOpen_smoothDomain hΩ) hT ck ck' hk
  have h1 := h.comb hw 1 (-1)
  have mF' : MemLp (fun z => 1 * F z + -c * k' z.2) 2 (volume.restrict (cylinder Ω T)) :=
    (mF.const_mul 1).add (hw.time.2.1.const_mul (-c))
  have h2 := max_principle hΩ S hT hc h1 hΛ mF'
    (by filter_upwards [heq] with z hz; linear_combination hz)
    (by filter_upwards [ha] with x hx; linarith) ht₁ (by
      filter_upwards [hF] with z hz hzt
      have := hz hzt
      rw [show 1 * u z + -1 * k z.2 = u z - k z.2 by ring]; linarith)
  filter_upwards [h2] with z hz hzt
  linarith [hz hzt]

/-- **One-sided bound for a monotone nonlinearity.** -/
private theorem one_side (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu r : E 3 × ℝ → ℝ} {gr : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu gr a)
    {g : ℝ → ℝ} (hgm : Monotone g) {L : ℝ} (hL : 0 ≤ L) (hgL : ∀ x y, |g x - g y| ≤ L * |x - y|)
    (mF : MemLp (fun z => r z - g (u z)) 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = r z - g (u z)) {k₁ G t₁ : ℝ}
    (ha : ∀ᵐ x ∂(volume.restrict Ω), a x ≤ k₁) (ht₁ : t₁ ≤ T)
    (hr : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ → r z ≤ G) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ → g (u z) ≤ max G (g k₁) := by
  have hgc : Continuous g := by
    have : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact hgL x y
    exact this.continuous
  -- a constant barrier `k ≥ k₁` with `g k ≥ G`
  have bar : ∀ k, k₁ ≤ k → G ≤ g k →
      ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < t₁ → u z ≤ k := by
    intro k hk hGk
    refine barrier hΩ S hT hc h mF heq (k := fun _ => k) (k' := fun _ => 0) continuous_const
      continuous_const (fun t => hasDerivAt_const t k) (ha.mono fun x hx => hx.trans hk) hL ht₁ ?_
    filter_upwards [hr] with z hz hzt
    have h1 := hz hzt
    have h2 := (le_abs_self _).trans (hgL k (u z))
    rw [abs_sub_comm] at h2
    linarith
  rcases le_or_gt G (g k₁) with h1 | h1
  · filter_upwards [bar k₁ le_rfl h1] with z hz hzt
    exact (hgm (hz hzt)).trans (le_max_right _ _)
  · by_cases h2 : ∀ x, g x ≤ G
    · exact ae_of_all _ fun z _ => (h2 _).trans (le_max_left _ _)
    · push Not at h2
      obtain ⟨x₂, hx₂⟩ := h2
      have h3 : k₁ ≤ x₂ := by
        by_contra hlt
        exact absurd (hgm (not_le.1 hlt).le) (not_le.2 (h1.trans hx₂))
      obtain ⟨k, hk, hgk⟩ := intermediate_value_Icc h3 hgc.continuousOn ⟨h1.le, hx₂.le⟩
      filter_upwards [bar k hk.1 hgk.ge] with z hz hzt
      exact ((hgm (hz hzt)).trans hgk.le).trans (le_max_left _ _)

/-- The one-sided bound with an exponentially growing right-hand side. -/
private theorem one_side_exp (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu r : E 3 × ℝ → ℝ} {gr : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu gr a)
    {g : ℝ → ℝ} (hgm : Monotone g) {L : ℝ} (hL : 0 ≤ L) (hgL : ∀ x y, |g x - g y| ≤ L * |x - y|)
    (mF : MemLp (fun z => r z - g (u z)) 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = r z - g (u z)) {k₁ G γ : ℝ}
    (hG : 0 ≤ G) (hγ : 0 < γ) (ha : ∀ᵐ x ∂(volume.restrict Ω), a x ≤ k₁)
    (hr : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), r z ≤ G * Real.exp (γ * z.2)) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)),
      g (u z) ≤ (Real.exp 1 * G + |g k₁|) * Real.exp (γ * z.2) := by
  have h1 : ∀ n : ℕ, ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), z.2 < min (((n : ℝ) + 1) / γ) T →
      g (u z) ≤ max (G * Real.exp (γ * min (((n : ℝ) + 1) / γ) T)) (g k₁) := fun n => by
    refine one_side hΩ S hT hc h hgm hL hgL mF heq ha (min_le_right _ _) ?_
    filter_upwards [hr] with z hz hzt
    exact hz.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hzt.le hγ.le)) hG)
  filter_upwards [ae_all_iff.2 h1, time_pos_ae] with z hz hzT
  have hγz : 0 ≤ γ * z.2 := mul_nonneg hγ.le hzT.1.le
  set n := ⌊γ * z.2⌋₊ with hn
  have a1 : γ * z.2 < n + 1 := Nat.lt_floor_add_one _
  have a2 : (n : ℝ) ≤ γ * z.2 := Nat.floor_le hγz
  have a3 : z.2 < min (((n : ℝ) + 1) / γ) T := lt_min ((lt_div_iff₀ hγ).2 (by linarith)) hzT.2
  have a4 := hz n a3
  have a5 : γ * min (((n : ℝ) + 1) / γ) T ≤ 1 + γ * z.2 := by
    calc _ ≤ γ * (((n : ℝ) + 1) / γ) := mul_le_mul_of_nonneg_left (min_le_left _ _) hγ.le
      _ = (n : ℝ) + 1 := by field_simp
      _ ≤ _ := by linarith
  have a6 : 1 ≤ Real.exp (γ * z.2) := Real.one_le_exp hγz
  refine a4.trans (max_le ?_ ?_)
  · calc _ ≤ G * (Real.exp 1 * Real.exp (γ * z.2)) := by
          rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 a5) hG
      _ ≤ _ := by
          have : 0 ≤ |g k₁| * Real.exp (γ * z.2) := by positivity
          linarith
  · have h2 : |g k₁| ≤ |g k₁| * Real.exp (γ * z.2) := le_mul_of_one_le_right (abs_nonneg _) a6
    have h3 : 0 ≤ Real.exp 1 * G * Real.exp (γ * z.2) := by positivity
    linarith [le_abs_self (g k₁)]

/-- Two-sided version. -/
private theorem two_side_exp (hΩ : IsSmoothBoundedDomain Ω) (S : NS Ω) (hT : 0 < T) (hc : 0 < c)
    {u ut Lu r : E 3 × ℝ → ℝ} {gr : E 3 × ℝ → E 3} {a : E 3 → ℝ} (h : WS Ω T u ut Lu gr a)
    {g : ℝ → ℝ} (hgm : Monotone g) {L : ℝ} (hL : 0 ≤ L) (hgL : ∀ x y, |g x - g y| ≤ L * |x - y|)
    (mF : MemLp (fun z => r z - g (u z)) 2 (volume.restrict (cylinder Ω T)))
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), c * ut z - Lu z = r z - g (u z))
    {k₁ k₂ G γ : ℝ} (hG : 0 ≤ G) (hγ : 0 < γ)
    (ha : ∀ᵐ x ∂(volume.restrict Ω), k₂ ≤ a x ∧ a x ≤ k₁)
    (hr : ∀ᵐ z ∂(volume.restrict (cylinder Ω T)), |r z| ≤ G * Real.exp (γ * z.2)) :
    ∀ᵐ z ∂(volume.restrict (cylinder Ω T)),
      |g (u z)| ≤ (Real.exp 1 * G + (|g k₁| + |g k₂|)) * Real.exp (γ * z.2) := by
  have h1 := one_side_exp hΩ S hT hc h hgm hL hgL mF heq hG hγ (ha.mono fun _ h => h.2)
    (hr.mono fun z h => (le_abs_self _).trans h)
  have h0 := h.comb h (-1) 0
  have h2 := one_side_exp hΩ S hT hc h0 (g := fun x => -g (-x)) (r := fun z => -r z)
    (fun x y hxy => neg_le_neg (hgm (neg_le_neg hxy))) hL
    (fun x y => by
      have := hgL (-x) (-y)
      rw [show -g (-x) - -g (-y) = -(g (-x) - g (-y)) by ring, abs_neg]
      rwa [show -x - -y = -(x - y) by ring, abs_neg] at this)
    (by
      have := mF.const_mul (-1)
      refine this.ae_eq (ae_of_all _ fun z => ?_)
      simp only
      rw [show -(-1 * u z + 0 * u z) = u z by ring]; ring)
    (by
      filter_upwards [heq] with z hz
      rw [show -(-1 * u z + 0 * u z) = u z by ring]; linear_combination -hz)
    (k₁ := -k₂) hG hγ (by filter_upwards [ha] with x hx; linarith [hx.1])
    (hr.mono fun z h => (neg_le_abs _).trans h)
  filter_upwards [h1, h2] with z a1 a2
  rw [show -(-1 * u z + 0 * u z) = u z by ring] at a2
  rw [neg_neg, abs_neg] at a2
  have hE := (Real.exp_pos (γ * z.2)).le
  have b1 : 0 ≤ |g k₁| * Real.exp (γ * z.2) := by positivity
  have b2 : 0 ≤ |g k₂| * Real.exp (γ * z.2) := by positivity
  rw [abs_le]; constructor <;> linarith

end

/-! ### Reduced form of the state system -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

/-- Analytic data attached to a model. -/
private structure Cx (M : Model) [CompactSpace (closure M.Ω)] where
  hM : M.Assumptions
  S : NS M.Ω
  𝒦 : X3 M.Ω M.T →L[ℝ] X3 M.Ω M.T
  h𝒦 : ∀ f, LX M.Ω M.T M.α M.β M.χ f (𝒦 f)
  b : X3 M.Ω M.T
  hb : FS M.Ω M.T M.α M.β M.χ M.μ₀ M.φ₀ (fun x => M.σ₀ x - M.χ * M.φ₀ x) 0 0 0 b.1 b.2.1 b.2.2
  ini : Ini M.Ω M.μ₀ M.φ₀ (fun x => M.σ₀ x - M.χ * M.φ₀ x)

/-- First reaction term. -/
private noncomputable def n1 (M : Model) (τ : ℝ → ℝ) (y : X3 M.Ω M.T) (u : E 3 × ℝ → ℝ)
    (z : E 3 × ℝ) : ℝ :=
  M.P (y.2.1 z) * τ (y.2.2 z + M.χ - y.1 z) - M.h (y.2.1 z) * u z

/-- Second reaction term, with `g` in place of `F'`. -/
private noncomputable def n2 (M : Model) (g : ℝ → ℝ) (y : X3 M.Ω M.T) (z : E 3 × ℝ) : ℝ :=
  y.1 z + M.χ * y.2.2 z + M.χ ^ 2 * y.2.1 z - g (y.2.1 z)

/-- Third reaction term. -/
private noncomputable def n3 (M : Model) (τ : ℝ → ℝ) (y : X3 M.Ω M.T) (u : E 3 × ℝ → ℝ)
    (z : E 3 × ℝ) : ℝ :=
  -(M.P (y.2.1 z) * τ (y.2.2 z + M.χ - y.1 z)) + u z

private theorem P_bdd (hM : M.Assumptions) : ∃ C, 0 ≤ C ∧ ∀ r, |M.P r| ≤ C := by
  obtain ⟨C, hC⟩ := hM.P_bounded 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hC
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

private theorem h_bdd (hM : M.Assumptions) : ∃ C, 0 ≤ C ∧ ∀ r, |M.h r| ≤ C := by
  obtain ⟨C, hC⟩ := hM.h_bounded 0 (by norm_num)
  simp only [iteratedDeriv_zero] at hC
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

private theorem lip_abs {f : ℝ → ℝ} (h : ∃ K, LipschitzWith K f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * |x - y| := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, K.2, fun x y => by have := hK.dist_le_mul x y; rwa [Real.dist_eq, Real.dist_eq] at this⟩

/-- Scalar Lipschitz estimate for the product terms. -/
private theorem prod_lip {p p' c c' φ φ' Cp LP R : ℝ} (h1 : |p| ≤ Cp)
    (h2 : |p - p'| ≤ LP * |φ - φ'|)
    (h3 : |c'| ≤ R) : |p * c - p' * c'| ≤ Cp * |c - c'| + LP * R * |φ - φ'| := by
  have e : p * c - p' * c' = p * (c - c') + (p - p') * c' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h4 := (abs_nonneg _).trans h2
  have a1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (c - c'))
  have a2 : |p - p'| * |c'| ≤ LP * |φ - φ'| * R := mul_le_mul h2 h3 (abs_nonneg _) h4
  linarith

section
variable {Cp LP Ch Lh Lg R U : ℝ} {τ g : ℝ → ℝ}

/-- Pointwise Lipschitz estimate for the reaction terms. -/
private theorem react_lip (hCp : 0 ≤ Cp) (hLp : 0 ≤ LP) (hLh : 0 ≤ Lh) (hLg : 0 ≤ Lg)
    (hR : 0 ≤ R) (hU : 0 ≤ U) (hP : ∀ r, |M.P r| ≤ Cp) (hPL : ∀ r s, |M.P r - M.P s| ≤ LP * |r - s|)
    (hhL : ∀ r s, |M.h r - M.h s| ≤ Lh * |r - s|) (hχ : 0 ≤ M.χ)
    {μ φ w μ' φ' w' u v : ℝ} (hτ : |τ (w + M.χ - μ) - τ (w' + M.χ - μ')| ≤
      |(w + M.χ - μ) - (w' + M.χ - μ')|) (hτR : |τ (w' + M.χ - μ')| ≤ R)
    (hg : |g φ - g φ'| ≤ Lg * |φ - φ'|) (hu : |u| ≤ U) :
    |(M.P φ * τ (w + M.χ - μ) - M.h φ * u) - (M.P φ' * τ (w' + M.χ - μ') - M.h φ' * u)| ≤
        (Cp + LP * R + Lh * U + (1 + M.χ + M.χ ^ 2 + Lg)) * (|μ - μ'| + |φ - φ'| + |w - w'|) ∧
      |(μ + M.χ * w + M.χ ^ 2 * φ - g φ) - (μ' + M.χ * w' + M.χ ^ 2 * φ' - g φ')| ≤
        (Cp + LP * R + Lh * U + (1 + M.χ + M.χ ^ 2 + Lg)) * (|μ - μ'| + |φ - φ'| + |w - w'|) ∧
      |(-(M.P φ * τ (w + M.χ - μ)) + v) - (-(M.P φ' * τ (w' + M.χ - μ')) + v)| ≤
        (Cp + LP * R + Lh * U + (1 + M.χ + M.χ ^ 2 + Lg)) * (|μ - μ'| + |φ - φ'| + |w - w'|) := by
  have c1 : |(w + M.χ - μ) - (w' + M.χ - μ')| ≤ |μ - μ'| + |w - w'| := by
    rw [show (w + M.χ - μ) - (w' + M.χ - μ') = (w - w') - (μ - μ') by ring]
    exact (abs_sub _ _).trans (by linarith)
  have p1 := prod_lip (c := τ (w + M.χ - μ)) (hP φ) (hPL φ φ') hτR
  have p2 : |(M.h φ - M.h φ') * u| ≤ Lh * U * |φ - φ'| := by
    rw [abs_mul]
    calc _ ≤ Lh * |φ - φ'| * U := mul_le_mul (hhL φ φ') hu (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have x1 := abs_nonneg (μ - μ')
  have x2 := abs_nonneg (φ - φ')
  have x3 := abs_nonneg (w - w')
  set W₀ := |μ - μ'| + |φ - φ'| + |w - w'| with hW₀
  have s0 : 0 ≤ W₀ := by positivity
  have q1 : Cp * |τ (w + M.χ - μ) - τ (w' + M.χ - μ')| ≤ Cp * W₀ :=
    mul_le_mul_of_nonneg_left (by linarith) hCp
  have q2 : LP * R * |φ - φ'| ≤ LP * R * W₀ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q3 : Lh * U * |φ - φ'| ≤ Lh * U * W₀ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q4 : 0 ≤ (1 + M.χ + M.χ ^ 2 + Lg) * W₀ := by positivity
  have q5 : 0 ≤ Lh * U * W₀ := by positivity
  have q6 : 0 ≤ (Cp + LP * R + Lh * U) * W₀ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [show (M.P φ * τ (w + M.χ - μ) - M.h φ * u) - (M.P φ' * τ (w' + M.χ - μ') - M.h φ' * u) =
      (M.P φ * τ (w + M.χ - μ) - M.P φ' * τ (w' + M.χ - μ')) - (M.h φ - M.h φ') * u by ring]
    refine (abs_sub _ _).trans ?_
    linarith
  · rw [show (μ + M.χ * w + M.χ ^ 2 * φ - g φ) - (μ' + M.χ * w' + M.χ ^ 2 * φ' - g φ') =
      (μ - μ') + M.χ * (w - w') + M.χ ^ 2 * (φ - φ') - (g φ - g φ') by ring]
    refine (abs_sub _ _).trans ?_
    have e1 := abs_add_le ((μ - μ') + M.χ * (w - w')) (M.χ ^ 2 * (φ - φ'))
    have e2 := abs_add_le (μ - μ') (M.χ * (w - w'))
    rw [abs_mul, abs_of_nonneg hχ] at e2
    rw [abs_mul, abs_of_nonneg (sq_nonneg M.χ)] at e1
    have r1 : |μ - μ'| ≤ 1 * W₀ := by linarith
    have r2 : M.χ * |w - w'| ≤ M.χ * W₀ := mul_le_mul_of_nonneg_left (by linarith) hχ
    have r3 : M.χ ^ 2 * |φ - φ'| ≤ M.χ ^ 2 * W₀ :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have r4 : Lg * |φ - φ'| ≤ Lg * W₀ := mul_le_mul_of_nonneg_left (by linarith) hLg
    linarith
  · rw [show (-(M.P φ * τ (w + M.χ - μ)) + v) - (-(M.P φ' * τ (w' + M.χ - μ')) + v) =
      -(M.P φ * τ (w + M.χ - μ) - M.P φ' * τ (w' + M.χ - μ')) by ring, abs_neg]
    linarith

end

/-- Solutions of the state system in the reduced variables, with separated phase. -/
private def SolF (M : Model) (u₁ u₂ : XQ M.Ω M.T) (Y : X3 M.Ω M.T) : Prop :=
  (∃ a ∈ M.interval, ∃ b ∈ M.interval,
    ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)), a ≤ Y.2.1 z ∧ Y.2.1 z ≤ b) ∧
  FS M.Ω M.T M.α M.β M.χ M.μ₀ M.φ₀ (fun x => M.σ₀ x - M.χ * M.φ₀ x) (n1 M id Y u₁)
    (n2 M (deriv M.F) Y) (n3 M id Y u₂) Y.1 Y.2.1 Y.2.2

private theorem FS.mem {Ω : Set (E 3)} {T α β χ : ℝ} {a₁ a₂ a₃ : E 3 → ℝ}
    {f₁ f₂ f₃ μ φ w : E 3 × ℝ → ℝ}
    (h : FS Ω T α β χ a₁ a₂ a₃ f₁ f₂ f₃ μ φ w) :
    MemLp f₁ 2 (volume.restrict (cylinder Ω T)) ∧ MemLp f₂ 2 (volume.restrict (cylinder Ω T)) ∧
      MemLp f₃ 2 (volume.restrict (cylinder Ω T)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · refine (((h1.time.2.1.const_mul α).add h2.time.2.1).sub h1.lap.2.1).ae_eq ?_
    filter_upwards [h4] with z hz using hz.1
  · refine ((h2.time.2.1.const_mul β).sub h2.lap.2.1).ae_eq ?_
    filter_upwards [h4] with z hz using hz.2.1
  · refine ((h3.time.2.1.add (h2.time.2.1.const_mul χ)).sub h3.lap.2.1).ae_eq ?_
    filter_upwards [h4] with z hz using hz.2.2

variable [CompactSpace (closure M.Ω)]

/-- **Uniqueness of separated states.** -/
private theorem SolF_unique (C : Cx M) {u₁ u₂ : XQ M.Ω M.T} {Y Y' : X3 M.Ω M.T} (h : SolF M u₁ u₂ Y)
    (h' : SolF M u₁ u₂ Y') : Y = Y' := by
  have hM := C.hM
  obtain ⟨⟨a, ha, b, hb, hab⟩, h1⟩ := h
  obtain ⟨⟨a', ha', b', hb', hab'⟩, h1'⟩ := h'
  obtain ⟨Cp, hCp, hP⟩ := P_bdd hM
  obtain ⟨LP, hLp, hPL⟩ := lip_abs hM.P_lipschitz
  obtain ⟨Lh, hLh, hhL⟩ := lip_abs hM.h_lipschitz
  have hA : min a a' ∈ M.interval := by rcases min_choice a a' with e | e <;> rw [e] <;> assumption
  have hB : max b b' ∈ M.interval := by rcases max_choice b b' with e | e <;> rw [e] <;> assumption
  obtain ⟨Lg, hLg, hgL⟩ := dF_lip hM hA hB
  have hχ := hM.χ_pos.le
  set R := 2 * ‖Y'‖ + M.χ with hR
  have hR0 : 0 ≤ R := by positivity
  have h2 := h1.comb h1' 1 (-1)
  have e0 : ∀ f : E 3 → ℝ, (fun x => 1 * f x + -1 * f x) =ᵐ[volume.restrict M.Ω] 0 := fun f =>
    ae_of_all _ fun x => by simp
  have h3 : LS M.Ω M.T M.α M.β M.χ _ _ _ _ _ _ := h2.congr (e0 _) (e0 _) (e0 _) EventuallyEq.rfl
    EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨m1, m2, m3⟩ := h2.mem
  have hb1 : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)), |u₁ z| ≤ ‖u₁‖ := linf_ae_le u₁
  obtain ⟨z1, z2, z3⟩ := LS_zero hM.domain C.S hM.T_pos hM.α_pos hM.β_pos h3 m1 m2 m3
    (C := Cp + LP * R + Lh * ‖u₁‖ + (1 + M.χ + M.χ ^ 2 + Lg)) (by positivity) (by
      filter_upwards [hab, hab', bd_norm Y', hb1] with z c1 c2 c3 c4
      have hg : |deriv M.F (Y.2.1 z) - deriv M.F (Y'.2.1 z)| ≤ Lg * |Y.2.1 z - Y'.2.1 z| :=
        hgL _ ⟨(min_le_left _ _).trans c1.1, c1.2.trans (le_max_left _ _)⟩ _
          ⟨(min_le_right _ _).trans c2.1, c2.2.trans (le_max_right _ _)⟩
      have hτR : |id (Y'.2.2 z + M.χ - Y'.1 z)| ≤ R := by
        have e1 := abs_le.1 c3.1
        have e2 := abs_le.1 c3.2.2
        rw [id, abs_le, hR]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
      have key := react_lip (τ := id) (v := u₂ z) hCp hLp hLh hLg hR0 (norm_nonneg u₁) hP hPL hhL hχ
        (μ := Y.1 z) (φ := Y.2.1 z) (w := Y.2.2 z) (μ' := Y'.1 z) (φ' := Y'.2.1 z) (w' := Y'.2.2 z)
        le_rfl hτR hg c4
      have e : ∀ x y : ℝ, 1 * x + -1 * y = x - y := fun x y => by ring
      simp only [e]
      exact key)
  refine x3_ext ?_
  filter_upwards [z1, z2, z3, Lp.coeFn_sub Y.1 Y'.1, Lp.coeFn_sub Y.2.1 Y'.2.1,
    Lp.coeFn_sub Y.2.2 Y'.2.2] with z a1 a2 a3 b1 b2 b3
  have e : ∀ x y : ℝ, 1 * x + -1 * y = 0 → |x - y| ≤ 0 := fun x y h => by
    rw [show x - y = 1 * x + -1 * y by ring, h, abs_zero]
  refine ⟨?_, ?_, ?_⟩
  · change |(Y.1 - Y'.1 : XQ M.Ω M.T) z| ≤ 0
    rw [b1]; exact e _ _ a1
  · change |(Y.2.1 - Y'.2.1 : XQ M.Ω M.T) z| ≤ 0
    rw [b2]; exact e _ _ a2
  · change |(Y.2.2 - Y'.2.2 : XQ M.Ω M.T) z| ≤ 0
    rw [b3]; exact e _ _ a3

end

/-! ### The truncated state system -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model} [CompactSpace (closure M.Ω)]

/-- The truncated potential derivative. -/
private noncomputable def Fe (M : Model) (a b r : ℝ) : ℝ := deriv M.F (pj a b r)

/-- The truncated monotone part. -/
private noncomputable def Ge (M : Model) (a b r : ℝ) : ℝ := deriv (f1 M) (pj a b r)

private theorem pj_mono (a b : ℝ) : Monotone (pj a b) := fun _ _ h => by
  unfold pj; exact max_le_max le_rfl (min_le_min le_rfl h)

omit [CompactSpace (closure M.Ω)] in
private theorem Fe_split (hM : M.Assumptions) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ M.interval)
    (hb : b ∈ M.interval) (r : ℝ) : Fe M a b r = Ge M a b r + deriv M.F₂ (pj a b r) :=
  dF_eq hM (icc_sub ha hb (pj_mem hab r))

omit [CompactSpace (closure M.Ω)] in
private theorem Ge_mono (hM : M.Assumptions) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ M.interval)
    (hb : b ∈ M.interval) : Monotone (Ge M a b) := fun _ _ h =>
  df1_mono hM (icc_sub ha hb (pj_mem hab _)) (icc_sub ha hb (pj_mem hab _)) (pj_mono a b h)

omit [CompactSpace (closure M.Ω)] in
private theorem Fe_lip (hM : M.Assumptions) {a b : ℝ} (hab : a ≤ b) (ha : a ∈ M.interval)
    (hb : b ∈ M.interval) : ∃ L : ℝ, 0 ≤ L ∧ (∀ r s, |Fe M a b r - Fe M a b s| ≤ L * |r - s|) ∧
      ∀ r s, |Ge M a b r - Ge M a b s| ≤ L * |r - s| := by
  obtain ⟨L, hL, h1⟩ := dF_lip hM ha hb
  obtain ⟨K, hK, h2⟩ := lip_abs hM.F₂_deriv_lipschitz
  have e1 : ∀ r s, |Fe M a b r - Fe M a b s| ≤ L * |r - s| := fun r s =>
    (h1 _ (pj_mem hab r) _ (pj_mem hab s)).trans (mul_le_mul_of_nonneg_left (pj_lip a b r s) hL)
  refine ⟨L + K, by positivity, fun r s => (e1 r s).trans (by nlinarith [abs_nonneg (r - s)]),
    fun r s => ?_⟩
  have e2 : |deriv M.F₂ (pj a b r) - deriv M.F₂ (pj a b s)| ≤ K * |r - s| :=
    (h2 _ _).trans (mul_le_mul_of_nonneg_left (pj_lip a b r s) hK)
  have e3 : Ge M a b r - Ge M a b s = (Fe M a b r - Fe M a b s) -
      (deriv M.F₂ (pj a b r) - deriv M.F₂ (pj a b s)) := by
    rw [Fe_split hM hab ha hb, Fe_split hM hab ha hb]; ring
  rw [e3]
  refine (abs_sub _ _).trans ?_
  linarith [e1 r s]

/-- **The truncated problem** has a bounded solution. -/
private theorem exists_trunc (C : Cx M) (u₁ u₂ : XQ M.Ω M.T) {a b R : ℝ} (hab : a ≤ b)
    (ha : a ∈ M.interval) (hb : b ∈ M.interval) (hR : 0 ≤ R) :
    ∃ Y f : X3 M.Ω M.T, Y = C.𝒦 f + C.b ∧
      f.1 =ᵐ[volume.restrict (cylinder M.Ω M.T)] n1 M (pj (-R) R) Y u₁ ∧
      f.2.1 =ᵐ[volume.restrict (cylinder M.Ω M.T)] n2 M (Fe M a b) Y ∧
      f.2.2 =ᵐ[volume.restrict (cylinder M.Ω M.T)] n3 M (pj (-R) R) Y u₂ := by
  have hM := C.hM
  obtain ⟨Cp, hCp, hP⟩ := P_bdd hM
  obtain ⟨Ch, hCh, hh⟩ := h_bdd hM
  obtain ⟨LP, hLP, hPL⟩ := lip_abs hM.P_lipschitz
  obtain ⟨Lh, hLh, hhL⟩ := lip_abs hM.h_lipschitz
  obtain ⟨Lg, hLg, hgL, -⟩ := Fe_lip hM hab ha hb
  have hχ := hM.χ_pos.le
  have hRR : -R ≤ R := by linarith
  have cont : ∀ {f : ℝ → ℝ} {L : ℝ}, 0 ≤ L → (∀ r s, |f r - f s| ≤ L * |r - s|) → Continuous f :=
    fun {f L} hL h => by
    have : LipschitzWith L.toNNReal f := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact h x y
    exact this.continuous
  have cP := cont hLP hPL
  have ch := cont hLh hhL
  have cg := cont hLg hgL
  have cτ : Continuous (pj (-R) R) := by unfold pj; fun_prop
  have hτb : ∀ s, |pj (-R) R s| ≤ R := fun s => abs_le.2 (pj_mem hRR s)
  have ms : ∀ x : XQ M.Ω M.T, AEStronglyMeasurable x (volume.restrict (cylinder M.Ω M.T)) :=
    fun x => Lp.aestronglyMeasurable x
  have mco : ∀ y : X3 M.Ω M.T, AEStronglyMeasurable
      (fun z => M.P (y.2.1 z) * pj (-R) R (y.2.2 z + M.χ - y.1 z))
      (volume.restrict (cylinder M.Ω M.T)) := fun y =>
    (cP.comp_aestronglyMeasurable (ms _)).mul (cτ.comp_aestronglyMeasurable
      (((ms _).add aestronglyMeasurable_const).sub (ms _)))
  have hPτ : ∀ (y : X3 M.Ω M.T) z, |M.P (y.2.1 z) * pj (-R) R (y.2.2 z + M.χ - y.1 z)| ≤ Cp * R :=
    fun y z => by rw [abs_mul]; exact mul_le_mul (hP _) (hτb _) (abs_nonneg _) hCp
  have m1 : ∀ y : X3 M.Ω M.T, MemLp (n1 M (pj (-R) R) y u₁) ⊤
      (volume.restrict (cylinder M.Ω M.T)) := fun y => by
    refine memLp_top_of_bound ((mco y).sub ((ch.comp_aestronglyMeasurable (ms _)).mul (ms u₁)))
      (Cp * R + Ch * ‖u₁‖) ?_
    filter_upwards [linf_ae_le u₁] with z hz
    refine (abs_sub _ _).trans (add_le_add (hPτ y z) ?_)
    rw [abs_mul]; exact mul_le_mul (hh _) hz (abs_nonneg _) hCh
  have m3 : ∀ y : X3 M.Ω M.T, MemLp (n3 M (pj (-R) R) y u₂) ⊤
      (volume.restrict (cylinder M.Ω M.T)) := fun y => by
    refine memLp_top_of_bound ((mco y).neg.add (ms u₂)) (Cp * R + ‖u₂‖) ?_
    filter_upwards [linf_ae_le u₂] with z hz
    refine (abs_add_le _ _).trans (add_le_add ?_ hz)
    rw [abs_neg]; exact hPτ y z
  have m2 : ∀ y : X3 M.Ω M.T, MemLp (n2 M (Fe M a b) y) ⊤
      (volume.restrict (cylinder M.Ω M.T)) := fun y => by
    refine memLp_top_of_bound ((((ms _).add ((ms _).const_mul M.χ)).add
      ((ms _).const_mul (M.χ ^ 2))).sub (cg.comp_aestronglyMeasurable (ms _)))
      (‖y‖ + M.χ * ‖y‖ + M.χ ^ 2 * ‖y‖ + (|Fe M a b 0| + Lg * ‖y‖)) ?_
    filter_upwards [bd_norm y] with z hz
    have e1 : |Fe M a b (y.2.1 z)| ≤ |Fe M a b 0| + Lg * ‖y‖ := by
      have h1 := hgL (y.2.1 z) 0
      rw [sub_zero] at h1
      have h2 := abs_add_le (Fe M a b (y.2.1 z) - Fe M a b 0) (Fe M a b 0)
      rw [sub_add_cancel] at h2
      have h3 := mul_le_mul_of_nonneg_left hz.2.1 hLg
      linarith
    have e2 : |M.χ * y.2.2 z| ≤ M.χ * ‖y‖ := by
      rw [abs_mul, abs_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left hz.2.2 hχ
    have e3 : |M.χ ^ 2 * y.2.1 z| ≤ M.χ ^ 2 * ‖y‖ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hz.2.1 (sq_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hz.1 e2)) e3)) e1)
  set N : X3 M.Ω M.T → X3 M.Ω M.T := fun y => ((m1 y).toLp _, (m2 y).toLp _, (m3 y).toLp _) with hN
  obtain ⟨Y, hY, -⟩ := fix_exists_unique hM.domain C.S hM.T_pos hM.α_pos hM.β_pos C.h𝒦 N
    (C := Cp + LP * R + Lh * ‖u₁‖ + (1 + M.χ + M.χ ^ 2 + Lg)) (by positivity) (fun y y' => by
      filter_upwards [Lp.coeFn_sub (N y).1 (N y').1, Lp.coeFn_sub (N y).2.1 (N y').2.1,
        Lp.coeFn_sub (N y).2.2 (N y').2.2, (m1 y).coeFn_toLp, (m1 y').coeFn_toLp,
        (m2 y).coeFn_toLp, (m2 y').coeFn_toLp, (m3 y).coeFn_toLp, (m3 y').coeFn_toLp,
        Lp.coeFn_sub y.1 y'.1, Lp.coeFn_sub y.2.1 y'.2.1, Lp.coeFn_sub y.2.2 y'.2.2, linf_ae_le u₁]
        with z a1 a2 a3 b1 b1' b2 b2' b3 b3' c1 c2 c3 d
      have key := react_lip (τ := pj (-R) R) (v := u₂ z) hCp hLP hLh hLg hR (norm_nonneg u₁) hP hPL
        hhL hχ (μ := y.1 z) (φ := y.2.1 z) (w := y.2.2 z) (μ' := y'.1 z) (φ' := y'.2.1 z)
        (w' := y'.2.2 z) (pj_lip _ _ _ _) (hτb _) (hgL _ _) d
      have eS : Sm (y - y') z = |y.1 z - y'.1 z| + |y.2.1 z - y'.2.1 z| + |y.2.2 z - y'.2.2 z| := by
        rw [← Pi.sub_apply (y.1 : E 3 × ℝ → ℝ), ← Pi.sub_apply (y.2.1 : E 3 × ℝ → ℝ),
          ← Pi.sub_apply (y.2.2 : E 3 × ℝ → ℝ), ← c1, ← c2, ← c3]; rfl
      rw [eS]
      refine ⟨?_, ?_, ?_⟩
      · change |((N y).1 - (N y').1 : XQ M.Ω M.T) z| ≤ _
        rw [a1, Pi.sub_apply, b1, b1']; exact key.1
      · change |((N y).2.1 - (N y').2.1 : XQ M.Ω M.T) z| ≤ _
        rw [a2, Pi.sub_apply, b2, b2']; exact key.2.1
      · change |((N y).2.2 - (N y').2.2 : XQ M.Ω M.T) z| ≤ _
        rw [a3, Pi.sub_apply, b3, b3']; exact key.2.2) C.b
  exact ⟨Y, N Y, hY, (m1 Y).coeFn_toLp, (m2 Y).coeFn_toLp, (m3 Y).coeFn_toLp⟩

end

/-! ### The a priori estimate -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

private theorem Fe_growth (hM : M.Assumptions) {a b L₀ : ℝ}
    (hL₀ : ∀ r, |deriv M.F₂ r| ≤ L₀ * (1 + |r|))
    (hL₀0 : 0 ≤ L₀) (ha : a ∈ M.interval) (hb : b ∈ M.interval) (ha0 : a ≤ 0) (hb0 : 0 ≤ b)
    (r : ℝ) :
    |deriv M.F₂ (pj a b r)| ≤ L₀ * (1 + |r|) ∧ (0 ≤ r → -(L₀ * (1 + r)) ≤ Fe M a b r) ∧
      (r ≤ 0 → Fe M a b r ≤ L₀ * (1 - r)) := by
  have hab := ha0.trans hb0
  have h0 : pj a b 0 = 0 := pj_eq ⟨ha0, hb0⟩
  have h1 : |pj a b r| ≤ |r| := by
    have := pj_lip a b r 0
    rwa [h0, sub_zero, sub_zero] at this
  have h2 : |deriv M.F₂ (pj a b r)| ≤ L₀ * (1 + |r|) :=
    (hL₀ _).trans (mul_le_mul_of_nonneg_left (by linarith) hL₀0)
  have hG0 : Ge M a b 0 = 0 := by rw [Ge, h0]; exact df1_zero hM
  refine ⟨h2, fun hr => ?_, fun hr => ?_⟩
  · have h3 := Ge_mono hM hab ha hb hr
    rw [hG0] at h3
    rw [Fe_split hM hab ha hb]
    rw [abs_of_nonneg hr] at h2
    linarith [(abs_le.1 h2).1]
  · have h3 := Ge_mono hM hab ha hb hr
    rw [hG0] at h3
    rw [Fe_split hM hab ha hb]
    rw [abs_of_nonpos hr] at h2
    linarith [(abs_le.1 h2).2]

/-- Scalar inequality behind the exponential barrier. -/
private theorem bar_arith {χ L₀ Lg β γ κ B E₀ k₀ μ w φ : ℝ} {g : ℝ → ℝ} (hχ : 0 ≤ χ) (hL₀ : 0 ≤ L₀)
    (hγ : χ ^ 2 + 2 * L₀ + 1 ≤ β * γ) (hB : 0 ≤ B) (hk₀ : 0 ≤ k₀)
    (hκ : κ = 1 + k₀ + (1 + χ) * B) (hE : 1 ≤ E₀) (hμ : |μ| ≤ B * E₀) (hw : |w| ≤ B * E₀)
    (hg : ∀ r s, |g r - g s| ≤ Lg * |r - s|) (hg1 : ∀ r, 0 ≤ r → -(L₀ * (1 + r)) ≤ g r)
    (hg2 : ∀ r, r ≤ 0 → g r ≤ L₀ * (1 - r)) :
    μ + χ * w + χ ^ 2 * φ - g φ ≤ (χ ^ 2 + Lg) * |φ - κ * E₀| + β * (κ * γ * E₀) ∧
      -(μ + χ * w + χ ^ 2 * φ - g φ) ≤ (χ ^ 2 + Lg) * |-φ - κ * E₀| + β * (κ * γ * E₀) := by
  have hκ1 : 1 ≤ κ := by rw [hκ]; nlinarith
  have hk1 : 1 ≤ κ * E₀ := by nlinarith
  have hk0 : 0 ≤ κ * E₀ := by linarith
  have s1 : (1 + χ) * (B * E₀) ≤ κ * E₀ := by
    rw [hκ]; nlinarith [mul_nonneg hk₀ (by linarith : 0 ≤ E₀)]
  have s2 : (χ ^ 2 + 2 * L₀ + 1) * (κ * E₀) ≤ β * γ * (κ * E₀) := mul_le_mul_of_nonneg_right hγ hk0
  have m1 := abs_le.1 hμ
  have w1 : |χ * w| ≤ χ * (B * E₀) := by
    rw [abs_mul, abs_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left hw hχ
  have w2 := abs_le.1 w1
  constructor
  · have g1 := (abs_le.1 (hg φ (κ * E₀))).1
    have g2 := hg1 _ hk0
    have g3 : χ ^ 2 * (φ - κ * E₀) ≤ χ ^ 2 * |φ - κ * E₀| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    nlinarith
  · have g1 := (abs_le.1 (hg φ (-(κ * E₀)))).2
    have g2 := hg2 _ (by linarith : -(κ * E₀) ≤ 0)
    have g3 : χ ^ 2 * (-φ - κ * E₀) ≤ χ ^ 2 * |-φ - κ * E₀| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    have g4 : |φ - -(κ * E₀)| = |-φ - κ * E₀| := by
      rw [← abs_neg]; congr 1; ring
    rw [g4] at g1
    nlinarith

variable [CompactSpace (closure M.Ω)]

/-- **A priori step.** Weighted bounds of the first and third components control the phase and the
monotone part of the potential, with constants independent of the truncation. -/
private theorem apriori_step (C : Cx M) {a b k₁ k₂ L₀ γ B : ℝ}
    (hL₀ : ∀ r, |deriv M.F₂ r| ≤ L₀ * (1 + |r|)) (hL₀0 : 0 ≤ L₀) (ha : a ∈ M.interval)
    (hb : b ∈ M.interval) (hk1 : 0 ≤ k₁) (hk2 : k₂ ≤ 0) (hak : a ≤ k₂) (hbk : k₁ ≤ b)
    (hφ₀ : ∀ᵐ x ∂(volume.restrict M.Ω), k₂ ≤ M.φ₀ x ∧ M.φ₀ x ≤ k₁) (hγ0 : 0 < γ)
    (hγ : M.χ ^ 2 + 2 * L₀ + 1 ≤ M.β * γ) (hB : 0 ≤ B) {φ φt Lφ μ w : E 3 × ℝ → ℝ}
    {gφ : E 3 × ℝ → E 3} (hW : WS M.Ω M.T φ φt Lφ gφ M.φ₀)
    (heq : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)), M.β * φt z - Lφ z =
      μ z + M.χ * w z + M.χ ^ 2 * φ z - Fe M a b (φ z))
    (hbd : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      |μ z| ≤ B * Real.exp (γ * z.2) ∧ |w z| ≤ B * Real.exp (γ * z.2)) :
    ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      |φ z| ≤ (1 + (k₁ - k₂) + (1 + M.χ) * B) * Real.exp (γ * z.2) ∧
      |Ge M a b (φ z)| ≤ (Real.exp 1 * ((1 + M.χ) * B + M.χ ^ 2 * (1 + (k₁ - k₂) + (1 + M.χ) * B) +
        L₀ * (2 + (k₁ - k₂) + (1 + M.χ) * B)) + (|deriv (f1 M) k₁| + |deriv (f1 M) k₂|)) *
          Real.exp (γ * z.2) := by
  have hM := C.hM
  have hχ := hM.χ_pos.le
  have ha0 : a ≤ 0 := hak.trans hk2
  have hb0 : 0 ≤ b := hk1.trans hbk
  have hab := ha0.trans hb0
  obtain ⟨Lg, hLg, hgL, hGL⟩ := Fe_lip hM hab ha hb
  have hgr := Fe_growth hM hL₀ hL₀0 ha hb ha0 hb0
  set κ := 1 + (k₁ - k₂) + (1 + M.χ) * B with hκ
  have hκ0 : 0 ≤ κ := by rw [hκ]; have : 0 ≤ (1 + M.χ) * B := by positivity
                         linarith
  have mF : MemLp (fun z => μ z + M.χ * w z + M.χ ^ 2 * φ z - Fe M a b (φ z)) 2
      (volume.restrict (cylinder M.Ω M.T)) := by
    refine ((hW.time.2.1.const_mul M.β).sub hW.lap.2.1).ae_eq ?_
    filter_upwards [heq] with z hz using hz
  have ck : Continuous fun t : ℝ => κ * Real.exp (γ * t) := by fun_prop
  have ck' : Continuous fun t : ℝ => κ * γ * Real.exp (γ * t) := by fun_prop
  have hkd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => κ * Real.exp (γ * t)) (κ * γ * Real.exp (γ * t)) t :=
    fun t => by
      have := (((hasDerivAt_id t).const_mul γ).exp).const_mul κ
      refine this.congr_deriv ?_
      simp; ring
  have hE : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T) : Measure (E 3 × ℝ)),
      1 ≤ Real.exp (γ * z.2) := by
    filter_upwards [time_pos_ae] with z hz
    exact Real.one_le_exp (mul_nonneg hγ0.le hz.1.le)
  have hκB : 0 ≤ (1 + M.χ) * B := by positivity
  -- upper and lower barriers
  have up := barrier hM.domain C.S hM.T_pos hM.β_pos hW mF heq ck ck' hkd (by
      filter_upwards [hφ₀] with x hx
      rw [mul_zero, Real.exp_zero, mul_one, hκ]; linarith [hx.2])
    (Λ := M.χ ^ 2 + Lg) (by positivity) le_rfl (by
      filter_upwards [hbd, hE] with z h1 h2 _
      exact (bar_arith (φ := φ z) hχ hL₀0 hγ hB (by linarith : 0 ≤ k₁ - k₂) hκ h2 h1.1 h1.2 hgL
        (fun r => (hgr r).2.1) (fun r => (hgr r).2.2)).1)
  have lo := barrier hM.domain C.S hM.T_pos hM.β_pos (hW.comb hW (-1) 0) (F := fun z =>
      -(μ z + M.χ * w z + M.χ ^ 2 * φ z - Fe M a b (φ z))) mF.neg (by
      filter_upwards [heq] with z hz; linear_combination -hz) ck ck' hkd (by
      filter_upwards [hφ₀] with x hx
      rw [mul_zero, Real.exp_zero, mul_one, hκ]; linarith [hx.1])
    (Λ := M.χ ^ 2 + Lg) (by positivity) le_rfl (by
      filter_upwards [hbd, hE] with z h1 h2 _
      have := (bar_arith (φ := φ z) hχ hL₀0 hγ hB (by linarith : 0 ≤ k₁ - k₂) hκ h2 h1.1 h1.2 hgL
        (fun r => (hgr r).2.1) (fun r => (hgr r).2.2)).2
      rwa [show -1 * φ z + 0 * φ z = -φ z by ring])
  have hφb : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)), |φ z| ≤ κ * Real.exp (γ * z.2) := by
    filter_upwards [up, lo, time_pos_ae] with z h1 h2 h3
    have h4 := h2 h3.2
    rw [abs_le]; exact ⟨by linarith, h1 h3.2⟩
  -- the monotone part
  have key := two_side_exp hM.domain C.S hM.T_pos hM.β_pos hW (g := Ge M a b)
    (r := fun z => μ z + M.χ * w z + M.χ ^ 2 * φ z - deriv M.F₂ (pj a b (φ z)))
    (Ge_mono hM hab ha hb) hLg hGL (by
      refine mF.ae_eq (ae_of_all _ fun z => ?_)
      simp only; rw [Fe_split hM hab ha hb]; ring)
    (by filter_upwards [heq] with z hz; rw [hz, Fe_split hM hab ha hb]; ring) (k₁ := k₁) (k₂ := k₂)
    (G := (1 + M.χ) * B + M.χ ^ 2 * κ + L₀ * (1 + κ)) (by positivity) hγ0 hφ₀ (by
      filter_upwards [hbd, hφb, hE] with z h1 h2 h3
      have e1 := (hgr (φ z)).1
      have e2 : L₀ * (1 + |φ z|) ≤ L₀ * (1 + κ) * Real.exp (γ * z.2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) hL₀0
      have e3 : |M.χ * w z| ≤ M.χ * (B * Real.exp (γ * z.2)) := by
        rw [abs_mul, abs_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left h1.2 hχ
      have e4 : |M.χ ^ 2 * φ z| ≤ M.χ ^ 2 * (κ * Real.exp (γ * z.2)) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have t1 := abs_sub (μ z + M.χ * w z + M.χ ^ 2 * φ z) (deriv M.F₂ (pj a b (φ z)))
      have t2 := abs_add_le (μ z + M.χ * w z) (M.χ ^ 2 * φ z)
      have t3 := abs_add_le (μ z) (M.χ * w z)
      linarith [h1.1])
  have g1 : Ge M a b k₁ = deriv (f1 M) k₁ := by rw [Ge, pj_eq ⟨ha0.trans hk1, hbk⟩]
  have g2 : Ge M a b k₂ = deriv (f1 M) k₂ := by rw [Ge, pj_eq ⟨hak, hk2.trans hb0⟩]
  rw [g1, g2] at key
  filter_upwards [hφb, key] with z h1 h2
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [hκ]; ring

end

/-! ### Existence of separated states -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

/-- Choice of the upper truncation level. -/
private theorem choose_b (hM : M.Assumptions) {L₀ : ℝ} (hL₀ : ∀ r, |deriv M.F₂ r| ≤ L₀ * (1 + |r|))
    (hL₀0 : 0 ≤ L₀) {k₁ C₁ C₂ : ℝ} (hk : k₁ ∈ M.interval) (hk1 : 0 ≤ k₁) (hC₁ : 0 ≤ C₁) :
    ∃ b ∈ M.interval, k₁ ≤ b ∧ (C₁ ≤ b ∨ C₂ < deriv (f1 M) b) := by
  obtain ⟨b₀, hb₀, h⟩ := hM.deriv_F_upper (C₂ + L₀ * (1 + C₁) + 1)
  have hm : max b₀ k₁ ∈ M.interval := by
    rcases max_choice b₀ k₁ with e | e <;> rw [e] <;> assumption
  by_cases hC : C₁ ∈ M.interval
  · refine ⟨max (max b₀ k₁) C₁, ?_, (le_max_right _ _).trans (le_max_left _ _),
      Or.inl (le_max_right _ _)⟩
    rcases max_choice (max b₀ k₁) C₁ with e | e <;> rw [e] <;> assumption
  · refine ⟨max b₀ k₁, hm, le_max_right _ _, Or.inr ?_⟩
    have hlt : max b₀ k₁ < C₁ := by
      by_contra hge
      exact hC (icc_sub (int_zero hM) hm ⟨hC₁, not_lt.1 hge⟩)
    have h1 := h _ hm (le_max_left _ _)
    rw [dF_eq hM hm] at h1
    have h2 := hL₀ (max b₀ k₁)
    have h3 : 0 ≤ max b₀ k₁ := hk1.trans (le_max_right _ _)
    rw [abs_of_nonneg h3] at h2
    have h4 : L₀ * (1 + max b₀ k₁) ≤ L₀ * (1 + C₁) := mul_le_mul_of_nonneg_left (by linarith) hL₀0
    linarith [(abs_le.1 h2).2]

/-- Choice of the lower truncation level. -/
private theorem choose_a (hM : M.Assumptions) {L₀ : ℝ} (hL₀ : ∀ r, |deriv M.F₂ r| ≤ L₀ * (1 + |r|))
    (hL₀0 : 0 ≤ L₀) {k₂ C₁ C₂ : ℝ} (hk : k₂ ∈ M.interval) (hk2 : k₂ ≤ 0) (hC₁ : 0 ≤ C₁) :
    ∃ a ∈ M.interval, a ≤ k₂ ∧ (a ≤ -C₁ ∨ deriv (f1 M) a < -C₂) := by
  obtain ⟨a₀, ha₀, h⟩ := hM.deriv_F_lower (-(C₂ + L₀ * (1 + C₁) + 1))
  have hm : min a₀ k₂ ∈ M.interval := by
    rcases min_choice a₀ k₂ with e | e <;> rw [e] <;> assumption
  by_cases hC : -C₁ ∈ M.interval
  · refine ⟨min (min a₀ k₂) (-C₁), ?_, (min_le_left _ _).trans (min_le_right _ _),
      Or.inl (min_le_right _ _)⟩
    rcases min_choice (min a₀ k₂) (-C₁) with e | e <;> rw [e] <;> assumption
  · refine ⟨min a₀ k₂, hm, min_le_right _ _, Or.inr ?_⟩
    have hlt : -C₁ < min a₀ k₂ := by
      by_contra hge
      exact hC (icc_sub hm (int_zero hM) ⟨not_lt.1 hge, by linarith⟩)
    have h1 := h _ hm (min_le_left _ _)
    rw [dF_eq hM hm] at h1
    have h2 := hL₀ (min a₀ k₂)
    have h3 : min a₀ k₂ ≤ 0 := (min_le_right _ _).trans hk2
    rw [abs_of_nonpos h3] at h2
    have h4 : L₀ * (1 + -min a₀ k₂) ≤ L₀ * (1 + C₁) := mul_le_mul_of_nonneg_left (by linarith) hL₀0
    linarith [(abs_le.1 h2).1]

variable [CompactSpace (closure M.Ω)]

omit [CompactSpace (closure M.Ω)] in
/-- Bounds of the initial phase inside the interval. -/
private theorem phase_range
    (hM : M.Assumptions) : ∃ k₂ ∈ M.interval, ∃ k₁ ∈ M.interval, k₂ ≤ 0 ∧ 0 ≤ k₁ ∧
    ∀ x ∈ closure M.Ω, k₂ ≤ M.φ₀ x ∧ M.φ₀ x ≤ k₁ := by
  have hc : IsCompact (closure M.Ω) := hM.domain.isBounded.isCompact_closure
  have hne : (closure M.Ω).Nonempty := hM.domain.isConnected.nonempty.closure
  obtain ⟨x₁, h1, m1⟩ := hc.exists_isMaxOn hne hM.φ₀_continuousOn
  obtain ⟨x₂, h2, m2⟩ := hc.exists_isMinOn hne hM.φ₀_continuousOn
  have h0 := int_zero hM
  refine ⟨min 0 (M.φ₀ x₂), ?_, max 0 (M.φ₀ x₁), ?_, min_le_left _ _, le_max_left _ _, fun x hx =>
    ⟨(min_le_right _ _).trans (m2 hx), (m1 hx).trans (le_max_right _ _)⟩⟩
  · rcases min_choice 0 (M.φ₀ x₂) with e | e <;> rw [e]
    · exact h0
    · exact hM.φ₀_mem _ h2
  · rcases max_choice 0 (M.φ₀ x₁) with e | e <;> rw [e]
    · exact h0
    · exact hM.φ₀_mem _ h1

/-- The affine growth of the weighted source bound. -/
private theorem src_arith {Cp Ch U U₂ χ D L₀ Γ₀ e B : ℝ} :
    Cp * (2 * B + χ) + Ch * U + U₂ + (1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) +
      (e * ((1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) + L₀ * (2 + D + (1 + χ) * B)) + Γ₀) +
      L₀ * (1 + (1 + D + (1 + χ) * B)) =
    (Cp * χ + Ch * U + U₂ + χ ^ 2 * (1 + D) + e * (χ ^ 2 * (1 + D) + L₀ * (2 + D)) + Γ₀ +
      L₀ * (2 + D)) +
    (2 * Cp + (1 + χ) + χ ^ 2 * (1 + χ) + e * ((1 + χ) + χ ^ 2 * (1 + χ) + L₀ * (1 + χ)) +
      L₀ * (1 + χ)) * B := by ring

/-- Scalar bounds of the reaction terms. -/
private theorem src_scalar {Cp Ch U U₂ χ D L₀ Γ₀ e B E₀ : ℝ} (hCp : 0 ≤ Cp) (hCh : 0 ≤ Ch)
    (hU : 0 ≤ U)
    (hU₂ : 0 ≤ U₂) (hχ : 0 ≤ χ) (hD : 0 ≤ D) (hL₀ : 0 ≤ L₀) (hB : 0 ≤ B)
    (hE : 1 ≤ E₀) {p t hh u v μ φ w Gv pv : ℝ} (hp : |p| ≤ Cp) (ht : |t| ≤ |w + χ - μ|)
    (hhh : |hh| ≤ Ch) (hu : |u| ≤ U) (hv : |v| ≤ U₂) (hμ : |μ| ≤ B * E₀) (hw : |w| ≤ B * E₀)
    (hφ : |φ| ≤ (1 + D + (1 + χ) * B) * E₀)
    (hG : |Gv| ≤ (e * ((1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) +
      L₀ * (2 + D + (1 + χ) * B)) + Γ₀) * E₀) (hpv : |pv| ≤ L₀ * (1 + |φ|)) :
    |p * t - hh * u| ≤ (Cp * (2 * B + χ) + Ch * U + U₂ + (1 + χ) * B +
      χ ^ 2 * (1 + D + (1 + χ) * B) + (e * ((1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) +
        L₀ * (2 + D + (1 + χ) * B)) + Γ₀) + L₀ * (1 + (1 + D + (1 + χ) * B))) * E₀ ∧
    |μ + χ * w + χ ^ 2 * φ - (Gv + pv)| ≤ (Cp * (2 * B + χ) + Ch * U + U₂ + (1 + χ) * B +
      χ ^ 2 * (1 + D + (1 + χ) * B) + (e * ((1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) +
        L₀ * (2 + D + (1 + χ) * B)) + Γ₀) + L₀ * (1 + (1 + D + (1 + χ) * B))) * E₀ ∧
    |-(p * t) + v| ≤ (Cp * (2 * B + χ) + Ch * U + U₂ + (1 + χ) * B +
      χ ^ 2 * (1 + D + (1 + χ) * B) + (e * ((1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) +
        L₀ * (2 + D + (1 + χ) * B)) + Γ₀) + L₀ * (1 + (1 + D + (1 + χ) * B))) * E₀ := by
  have hE0 : 0 ≤ E₀ := by linarith
  have p7 := (abs_nonneg _).trans hG
  generalize e * ((1 + χ) * B + χ ^ 2 * (1 + D + (1 + χ) * B) +
    L₀ * (2 + D + (1 + χ) * B)) + Γ₀ = Γ at hG p7 ⊢
  have hκ0 : 0 ≤ 1 + D + (1 + χ) * B := by positivity
  generalize 1 + D + (1 + χ) * B = κ at hφ hκ0 ⊢
  have hco : |p * t| ≤ Cp * (2 * B + χ) * E₀ := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul hp (ht.trans ?_) (abs_nonneg _) hCp
    have t1 := abs_sub (w + χ) μ
    have t2 := abs_add_le w χ
    rw [abs_of_nonneg hχ] at t2
    have t3 : χ ≤ χ * E₀ := le_mul_of_one_le_right hχ hE
    linarith
  have p1 : 0 ≤ Cp * (2 * B + χ) * E₀ := by positivity
  have p2 : 0 ≤ Ch * U * E₀ := by positivity
  have p3 : 0 ≤ U₂ * E₀ := by positivity
  have q1 : Ch * U ≤ Ch * U * E₀ := le_mul_of_one_le_right (by positivity) hE
  have q2 : U₂ ≤ U₂ * E₀ := le_mul_of_one_le_right hU₂ hE
  have hk : |pv| ≤ L₀ * (1 + κ) * E₀ := by
    refine hpv.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hL₀
  have r1 : |χ * w| ≤ χ * (B * E₀) := by
    rw [abs_mul, abs_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left hw hχ
  have r2 : |χ ^ 2 * φ| ≤ χ ^ 2 * (κ * E₀) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hφ (sq_nonneg _)
  have p4 : 0 ≤ (1 + χ) * B * E₀ := by positivity
  have p5 : 0 ≤ χ ^ 2 * κ * E₀ := by positivity
  have p6 : 0 ≤ L₀ * (1 + κ) * E₀ := by positivity
  have r3 : |hh * u| ≤ Ch * U := by
    rw [abs_mul]; exact mul_le_mul hhh hu (abs_nonneg _) hCh
  have t1 := abs_sub (p * t) (hh * u)
  have t2 := abs_sub (μ + χ * w + χ ^ 2 * φ) (Gv + pv)
  have t3 := abs_add_le (μ + χ * w) (χ ^ 2 * φ)
  have t4 := abs_add_le μ (χ * w)
  have t5 := abs_add_le Gv pv
  have t6 := abs_add_le (-(p * t)) v
  rw [abs_neg] at t6
  have ex : (Cp * (2 * B + χ) + Ch * U + U₂ + (1 + χ) * B + χ ^ 2 * κ + Γ + L₀ * (1 + κ)) * E₀ =
      Cp * (2 * B + χ) * E₀ + Ch * U * E₀ + U₂ * E₀ + (1 + χ) * B * E₀ + χ ^ 2 * κ * E₀ + Γ * E₀ +
        L₀ * (1 + κ) * E₀ := by ring
  rw [ex]
  refine ⟨by linarith, ?_, by linarith⟩
  have ex2 : (1 + χ) * B * E₀ = B * E₀ + χ * (B * E₀) := by ring
  have ex3 : χ ^ 2 * κ * E₀ = χ ^ 2 * (κ * E₀) := by ring
  rw [ex2, ex3]
  rw [ex2] at p4
  linarith

set_option maxHeartbeats 1000000 in
-- the choice of all constants and the bootstrap are carried out in one proof
/-- **Existence of separated states** for every bounded control. -/
private theorem exists_Sol (C : Cx M) (u₁ u₂ : XQ M.Ω M.T) : ∃ Y, SolF M u₁ u₂ Y := by
  have hM := C.hM
  have hχ := hM.χ_pos.le
  have hopen := isOpen_smoothDomain hM.domain
  obtain ⟨Cp, hCp, hP⟩ := P_bdd hM
  obtain ⟨Ch, hCh, hh⟩ := h_bdd hM
  obtain ⟨L₀, hL₀0, hL₀⟩ := dF2_growth hM
  obtain ⟨k₂, hk₂, k₁, hk₁, hk20, hk10, hφr⟩ := phase_range hM
  obtain ⟨K, hK, hKb⟩ := LX_wt hM.domain C.S hM.T_pos hM.α_pos hM.β_pos M.χ
  set D := k₁ - k₂ with hD
  have hD0 : 0 ≤ D := by linarith
  set Γ₀ := |deriv (f1 M) k₁| + |deriv (f1 M) k₂| with hΓ₀
  have hΓ₀0 : 0 ≤ Γ₀ := by positivity
  have he := (Real.exp_pos 1).le
  set A₀ := Cp * M.χ + Ch * ‖u₁‖ + ‖u₂‖ + M.χ ^ 2 * (1 + D) + Real.exp 1 * (M.χ ^ 2 * (1 + D) +
    L₀ * (2 + D)) + Γ₀ + L₀ * (2 + D) with hA₀
  set A₁ := 2 * Cp + (1 + M.χ) + M.χ ^ 2 * (1 + M.χ) + Real.exp 1 * ((1 + M.χ) +
    M.χ ^ 2 * (1 + M.χ) + L₀ * (1 + M.χ)) + L₀ * (1 + M.χ) with hA₁
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  -- choice of the weight
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ : ∃ γ : ℝ, 0 < γ ∧ M.χ ^ 2 + 2 * L₀ + 1 ≤ M.β * γ ∧
      K * (A₀ + A₁) * Gw γ ≤ 1 / 2 := by
    have h1 := Gw_tendsto.const_mul (K * (A₀ + A₁))
    rw [mul_zero] at h1
    obtain ⟨γ, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      ((eventually_gt_atTop 0).and
        (eventually_ge_atTop ((M.χ ^ 2 + 2 * L₀ + 1) / M.β)))).exists
    refine ⟨γ, h3, ?_, h2.le⟩
    rw [div_le_iff₀ hM.β_pos] at h4
    linarith
  have hGw := Gw_nonneg hγ0
  set B' := 2 * (‖C.b‖ + 1) with hB'
  have hB'0 : 0 ≤ B' := by positivity
  set ET := Real.exp (γ * M.T) with hET
  have hET0 : 0 ≤ ET := (Real.exp_pos _).le
  set C₁ := (1 + D + (1 + M.χ) * B') * ET with hC₁
  set C₂ := (Real.exp 1 * ((1 + M.χ) * B' + M.χ ^ 2 * (1 + D + (1 + M.χ) * B') +
    L₀ * (2 + D + (1 + M.χ) * B')) + Γ₀) * ET with hC₂
  have hC₁0 : 0 ≤ C₁ := by positivity
  set R := 2 * (B' * ET) + M.χ with hR
  have hR0 : 0 ≤ R := by positivity
  -- choice of the truncation levels
  obtain ⟨b, hbI, hkb, hb⟩ := choose_b (C₁ := C₁) (C₂ := C₂) hM hL₀ hL₀0 hk₁ hk10 hC₁0
  obtain ⟨a, haI, hka, ha⟩ := choose_a (C₁ := C₁) (C₂ := C₂) hM hL₀ hL₀0 hk₂ hk20 hC₁0
  have hab : a ≤ b := by linarith
  obtain ⟨Y, f, hY, f1e, f2e, f3e⟩ := exists_trunc C u₁ u₂ hab haI hbI hR0
  have hFS := (FS_iff hM.domain C.S hM.T_pos hM.α_pos hM.β_pos C.h𝒦 C.hb f Y).2 hY
  have hFS' := hFS
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, w1, w2, w3, w4⟩ := hFS
  have hφ₀ : ∀ᵐ x ∂(volume.restrict M.Ω), k₂ ≤ M.φ₀ x ∧ M.φ₀ x ≤ k₁ := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx using hφr x (subset_closure hx)
  have step := fun (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      |Y.1 z| ≤ B * Real.exp (γ * z.2) ∧ |Y.2.2 z| ≤ B * Real.exp (γ * z.2)) =>
    apriori_step C hL₀ hL₀0 haI hbI hk10 hk20 hka hkb hφ₀ hγ0 hγ1 hB w2 (by
      filter_upwards [w4, f2e] with z h1 h2; rw [h1.2.1, h2]; rfl) hbd
  have hEz : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T) : Measure (E 3 × ℝ)),
      1 ≤ Real.exp (γ * z.2) ∧ Real.exp (γ * z.2) ≤ ET := by
    filter_upwards [time_pos_ae] with z hz
    exact ⟨Real.one_le_exp (mul_nonneg hγ0.le hz.1.le),
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz.2.le hγ0.le)⟩
  have hτle : ∀ s, |pj (-R) R s| ≤ |s| := fun s => by
    have := pj_lip (-R) R s 0
    rwa [pj_eq (⟨by linarith, hR0⟩ : (0 : ℝ) ∈ Icc (-R) R), sub_zero, sub_zero] at this
  -- improvement of the weighted bound
  have improve : ∀ B : ℝ, 0 ≤ B → (∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      |Y.1 z| ≤ B * Real.exp (γ * z.2) ∧ |Y.2.2 z| ≤ B * Real.exp (γ * z.2)) →
      ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
        |Y.1 z| ≤ (‖C.b‖ + 1 / 2 + 1 / 2 * B) * Real.exp (γ * z.2) ∧
        |Y.2.2 z| ≤ (‖C.b‖ + 1 / 2 + 1 / 2 * B) * Real.exp (γ * z.2) := by
    intro B hB hbd
    have hs := step B hB hbd
    have hsrc : Bd f fun z => (A₀ + A₁ * B) * Real.exp (γ * z.2) := by
      filter_upwards [hbd, hs, hEz, f1e, f2e, f3e, linf_ae_le u₁, linf_ae_le u₂]
        with z h1 h2 h3 e1 e2 e3 d1 d2
      have key := src_scalar hCp hCh (norm_nonneg u₁) (norm_nonneg u₂) hχ hD0 hL₀0 hB h3.1
        (hP (Y.2.1 z)) (hτle (Y.2.2 z + M.χ - Y.1 z)) (hh (Y.2.1 z)) d1 d2 h1.1 h1.2 h2.1 h2.2
        (Fe_growth hM hL₀ hL₀0 haI hbI (hka.trans hk20) (hk10.trans hkb) (Y.2.1 z)).1
      rw [src_arith (B := B)] at key
      rw [e1, e2, e3, n1, n2, n3, Fe_split hM hab haI hbI]
      exact key
    have h1 := hKb f (C.𝒦 f) (C.h𝒦 f) (A₀ + A₁ * B) γ (by positivity) hγ0 hsrc
    have hcoef : K * (A₀ + A₁ * B) * Gw γ ≤ 1 / 2 + 1 / 2 * B := by
      have a1 : K * A₀ * Gw γ ≤ 1 / 2 := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hK) hGw) hγ2
      have a2 : K * A₁ * Gw γ ≤ 1 / 2 := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hK) hGw) hγ2
      have a3 := mul_le_mul_of_nonneg_right a2 hB
      calc _ = K * A₀ * Gw γ + K * A₁ * Gw γ * B := by ring
        _ ≤ _ := add_le_add a1 a3
    filter_upwards [h1, bd_norm C.b, hEz, Lp.coeFn_add (C.𝒦 f).1 C.b.1,
      Lp.coeFn_add (C.𝒦 f).2.2 C.b.2.2] with z e1 e2 e3 e4 e5
    have hE0 : 0 ≤ Real.exp (γ * z.2) := (Real.exp_pos _).le
    have g1 : K * (A₀ + A₁ * B) * Real.exp (γ * z.2) * Gw γ ≤
        (1 / 2 + 1 / 2 * B) * Real.exp (γ * z.2) := by
      calc _ = K * (A₀ + A₁ * B) * Gw γ * Real.exp (γ * z.2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hE0
    have g2 : ‖C.b‖ ≤ ‖C.b‖ * Real.exp (γ * z.2) := le_mul_of_one_le_right (norm_nonneg _) e3.1
    have y1 : Y.1 z = (C.𝒦 f).1 z + C.b.1 z := by rw [hY]; exact e4
    have y3 : Y.2.2 z = (C.𝒦 f).2.2 z + C.b.2.2 z := by rw [hY]; exact e5
    rw [y1, y3]
    exact ⟨(abs_add_le _ _).trans (by linarith [e1.1, e2.1]),
      (abs_add_le _ _).trans (by linarith [e1.2.2, e2.2.2])⟩
  -- iteration and limit
  have hit : ∀ n : ℕ, ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      |Y.1 z| ≤ (B' + (1 / 2) ^ n * ‖Y‖) * Real.exp (γ * z.2) ∧
      |Y.2.2 z| ≤ (B' + (1 / 2) ^ n * ‖Y‖) * Real.exp (γ * z.2) := by
    intro n
    induction n with
    | zero =>
      filter_upwards [bd_norm Y, hEz] with z h1 h2
      have : ‖Y‖ ≤ (B' + (1 / 2) ^ 0 * ‖Y‖) * Real.exp (γ * z.2) := by
        rw [pow_zero, one_mul]
        exact (le_add_of_nonneg_left hB'0).trans (le_mul_of_one_le_right (by positivity) h2.1)
      exact ⟨h1.1.trans this, h1.2.2.trans this⟩
    | succ n ih =>
      refine (improve _ (by positivity) ih).mono fun z hz => ?_
      have hE0 : 0 ≤ Real.exp (γ * z.2) := (Real.exp_pos _).le
      have : (‖C.b‖ + 1 / 2 + 1 / 2 * (B' + (1 / 2) ^ n * ‖Y‖)) * Real.exp (γ * z.2) ≤
          (B' + (1 / 2) ^ (n + 1) * ‖Y‖) * Real.exp (γ * z.2) := by
        refine mul_le_mul_of_nonneg_right ?_ hE0
        rw [hB', pow_succ]; linarith
      exact ⟨hz.1.trans this, hz.2.trans this⟩
  have hfin : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      |Y.1 z| ≤ B' * Real.exp (γ * z.2) ∧ |Y.2.2 z| ≤ B' * Real.exp (γ * z.2) := by
    filter_upwards [ae_all_iff.2 hit] with z hz
    have hl : Tendsto (fun n : ℕ => (B' + (1 / 2) ^ n * ‖Y‖) * Real.exp (γ * z.2)) atTop
        (𝓝 (B' * Real.exp (γ * z.2))) := by
      have h1 := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).mul_const ‖Y‖).const_add B').mul_const (Real.exp (γ * z.2))
      simpa using h1
    exact ⟨ge_of_tendsto' hl fun n => (hz n).1, ge_of_tendsto' hl fun n => (hz n).2⟩
  have hs := step B' hB'0 hfin
  -- the truncation is inactive
  have hrange : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)), a ≤ Y.2.1 z ∧ Y.2.1 z ≤ b := by
    filter_upwards [hs, hEz] with z h1 h2
    have g1 : |Y.2.1 z| ≤ C₁ := h1.1.trans (mul_le_mul_of_nonneg_left h2.2 (by positivity))
    have g2 : |Ge M a b (Y.2.1 z)| ≤ C₂ :=
      h1.2.trans (mul_le_mul_of_nonneg_left h2.2 (by positivity))
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      rcases ha with h3 | h3
      · linarith [(abs_le.1 g1).1]
      · have : pj a b (Y.2.1 z) = a := by
          rw [pj, min_eq_right (hlt.le.trans hab), max_eq_left hlt.le]
        rw [Ge, this] at g2
        linarith [(abs_le.1 g2).1]
    · by_contra hlt
      rw [not_le] at hlt
      rcases hb with h3 | h3
      · linarith [(abs_le.1 g1).2]
      · have : pj a b (Y.2.1 z) = b := by rw [pj, min_eq_left hlt.le, max_eq_right hab]
        rw [Ge, this] at g2
        linarith [(abs_le.1 g2).2]
  have hτ : ∀ᵐ z ∂(volume.restrict (cylinder M.Ω M.T)),
      pj (-R) R (Y.2.2 z + M.χ - Y.1 z) = Y.2.2 z + M.χ - Y.1 z := by
    filter_upwards [hfin, hEz] with z h1 h2
    have g1 := abs_le.1 (h1.1.trans (mul_le_mul_of_nonneg_left h2.2 hB'0))
    have g2 := abs_le.1 (h1.2.trans (mul_le_mul_of_nonneg_left h2.2 hB'0))
    exact pj_eq ⟨by rw [hR]; linarith [g1.2, g2.1], by rw [hR]; linarith [g1.1, g2.2]⟩
  refine ⟨Y, ⟨a, haI, b, hbI, hrange⟩, hFS'.congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl
    ?_ ?_ ?_ EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl⟩
  · filter_upwards [f1e, hτ] with z h1 h2
    rw [h1, n1, n1, h2]; rfl
  · filter_upwards [f2e, hrange] with z h1 h2
    rw [h1, n2, n2, Fe, pj_eq h2]
  · filter_upwards [f3e, hτ] with z h1 h2
    rw [h1, n3, n3, h2]; rfl

end

/-! ### The reaction map and its derivative -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

section general
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Constant functions. -/
private noncomputable def cst (ν : Measure α) (c : ℝ) : Lp ℝ ⊤ ν :=
  (memLp_top_of_bound aestronglyMeasurable_const |c| (ae_of_all _ fun _ => le_rfl) :
    MemLp (fun _ => c) ⊤ ν).toLp _

private theorem cst_coe (c : ℝ) : cst ν c =ᵐ[ν] fun _ => c := MemLp.coeFn_toLp _

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Derivative of a product of bounded functions. -/
private theorem mX_deriv {f g : H → Lp ℝ ⊤ ν} {f' g' : H →L[ℝ] Lp ℝ ⊤ ν} {x : H}
    (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) : ∃ L : H →L[ℝ] Lp ℝ ⊤ ν,
      HasFDerivAt (fun y => mX ν (f y) (g y)) L x ∧
        ∀ k, L k = mX ν (f' k) (g x) + mX ν (f x) (g' k) := by
  refine ⟨_, (mX ν).hasFDerivAt_of_bilinear hf hg, fun k => ?_⟩
  simp [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply, add_comm]

/-- Derivative of a superposition. -/
private theorem so_deriv (p p' : C(ℝ, ℝ)) (hp : ∀ x, HasDerivAt p (p' x) x) {f : H → Lp ℝ ⊤ ν}
    {f' : H →L[ℝ] Lp ℝ ⊤ ν} {x : H} (hf : HasFDerivAt f f' x) : ∃ L : H →L[ℝ] Lp ℝ ⊤ ν,
      HasFDerivAt (fun y => so p (f y)) L x ∧ ∀ k, L k = mX ν (so p' (f x)) (f' k) :=
  ⟨_, (so_hasFDerivAt p p' hp (f x)).comp x hf, fun _ => rfl⟩

private theorem mX_contDiff {n : ℕ∞ω} {f g : H → Lp ℝ ⊤ ν} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun y => mX ν (f y) (g y) :=
  ((mX ν).contDiff.comp hf).clm_apply hg

end general

variable {M : Model}

/-- The measure on the cylinder of the model. -/
private noncomputable abbrev νQ (M : Model) : Measure (E 3 × ℝ) :=
  volume.restrict (cylinder M.Ω M.T)

/-- Smooth coefficient functions: `P`, `𝕙` and a smooth extension `G` of `F'`, with derivatives. -/
private structure Co (M : Model) where
  P : C(ℝ, ℝ)
  P1 : C(ℝ, ℝ)
  P2 : C(ℝ, ℝ)
  h : C(ℝ, ℝ)
  h1 : C(ℝ, ℝ)
  h2 : C(ℝ, ℝ)
  G : C(ℝ, ℝ)
  G1 : C(ℝ, ℝ)
  G2 : C(ℝ, ℝ)
  eP : ⇑P = M.P
  eh : ⇑h = M.h
  dP : ∀ x, HasDerivAt P (P1 x) x
  dP1 : ∀ x, HasDerivAt P1 (P2 x) x
  dh : ∀ x, HasDerivAt h (h1 x) x
  dh1 : ∀ x, HasDerivAt h1 (h2 x) x
  dG : ∀ x, HasDerivAt G (G1 x) x
  dG1 : ∀ x, HasDerivAt G1 (G2 x) x
  sP : ContDiff ℝ 2 P
  sh : ContDiff ℝ 2 h
  sG : ContDiff ℝ 2 G

/-- Derivatives of a `C³` function as continuous functions. -/
private theorem exists_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) : ∃ p p1 p2 : C(ℝ, ℝ), ⇑p = f ∧
    ⇑p1 = deriv f ∧ ⇑p2 = deriv (deriv f) ∧ (∀ x, HasDerivAt p (p1 x) x) ∧
    (∀ x, HasDerivAt p1 (p2 x) x) ∧ ContDiff ℝ 2 p := by
  have h1 : ContDiff ℝ 2 (deriv f) := by
    have : ContDiff ℝ (2 + 1) f := by norm_num; exact hf
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := by
    have : ContDiff ℝ (1 + 1) (deriv f) := by norm_num; exact h1
    exact (contDiff_succ_iff_deriv.1 this).2.2
  exact ⟨⟨f, hf.continuous⟩, ⟨deriv f, h1.continuous⟩, ⟨deriv (deriv f), h2.continuous⟩, rfl, rfl,
    rfl, fun x => ((hf.differentiable (by norm_num)) x).hasDerivAt,
    fun x => ((h1.differentiable (by norm_num)) x).hasDerivAt, hf.of_le (by norm_num)⟩

/-- `w + χ - μ` as a bounded function. -/
private noncomputable def cop (M : Model) (Y : X3 M.Ω M.T) : XQ M.Ω M.T :=
  Y.2.2 + cst (νQ M) M.χ - Y.1

/-- The smooth reaction map. -/
private noncomputable def NG (c : Co M) (p : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T)) : X3 M.Ω M.T :=
  (mX (νQ M) (so c.P p.1.2.1) (cop M p.1) - mX (νQ M) (so c.h p.1.2.1) p.2.1,
    p.1.1 + M.χ • p.1.2.2 + M.χ ^ 2 • p.1.2.1 - so c.G p.1.2.1,
    -mX (νQ M) (so c.P p.1.2.1) (cop M p.1) + p.2.2)

/-- The derivative of the reaction map at `p` in the direction `q`. -/
private noncomputable def dN (c : Co M) (p q : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T)) :
    X3 M.Ω M.T :=
  let A := mX (νQ M) (mX (νQ M) (so c.P1 p.1.2.1) q.1.2.1) (cop M p.1) +
    mX (νQ M) (so c.P p.1.2.1) (q.1.2.2 - q.1.1)
  (A - (mX (νQ M) (mX (νQ M) (so c.h1 p.1.2.1) q.1.2.1) p.2.1 + mX (νQ M) (so c.h p.1.2.1) q.2.1),
    q.1.1 + M.χ • q.1.2.2 + M.χ ^ 2 • q.1.2.1 - mX (νQ M) (so c.G1 p.1.2.1) q.1.2.1, -A + q.2.2)

private theorem NG_contDiff (c : Co M) : ContDiff ℝ 2 (NG c) := by
  have hφ : ContDiff ℝ 2 fun p : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T) => p.1.2.1 := by fun_prop
  have hc : ContDiff ℝ 2 fun p : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T) => cop M p.1 := by
    unfold cop; fun_prop
  have hu : ContDiff ℝ 2 fun p : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T) => p.2.1 := by fun_prop
  have h1 := mX_contDiff ((so_contDiff (ν := νQ M) 2 c.P c.sP).comp hφ) hc
  have h2 := mX_contDiff ((so_contDiff (ν := νQ M) 2 c.h c.sh).comp hφ) hu
  have h3 := (so_contDiff (ν := νQ M) 2 c.G c.sG).comp hφ
  have h4 : ContDiff ℝ 2 fun p : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T) =>
      p.1.1 + M.χ • p.1.2.2 + M.χ ^ 2 • p.1.2.1 := by fun_prop
  have h5 : ContDiff ℝ 2 fun p : X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T) => p.2.2 := by fun_prop
  exact (h1.sub h2).prodMk ((h4.sub h3).prodMk (h1.neg.add h5))

/-- **The derivative of the reaction map along a differentiable family.** -/
private theorem NG_deriv (c : Co M) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : H → X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T)}
    {p' : H →L[ℝ] X3 M.Ω M.T × (XQ M.Ω M.T × XQ M.Ω M.T)} {x : H} (hp : HasFDerivAt p p' x) :
    ∃ L : H →L[ℝ] X3 M.Ω M.T, HasFDerivAt (fun y => NG c (p y)) L x ∧
      ∀ k, L k = dN c (p x) (p' k) := by
  have hμ : HasFDerivAt (fun y => (p y).1.1) _ x := hp.fst.fst
  have hφ : HasFDerivAt (fun y => (p y).1.2.1) _ x := hp.fst.snd.fst
  have hw : HasFDerivAt (fun y => (p y).1.2.2) _ x := hp.fst.snd.snd
  have hu : HasFDerivAt (fun y => (p y).2.1) _ x := hp.snd.fst
  have hv : HasFDerivAt (fun y => (p y).2.2) _ x := hp.snd.snd
  have hc : HasFDerivAt (fun y => cop M (p y).1) _ x := (hw.add_const (cst (νQ M) M.χ)).sub hμ
  obtain ⟨P', dP, eP⟩ := so_deriv c.P c.P1 c.dP hφ
  obtain ⟨h', dh, eh⟩ := so_deriv c.h c.h1 c.dh hφ
  obtain ⟨G', dG, eG⟩ := so_deriv c.G c.G1 c.dG hφ
  obtain ⟨A, dA, eA⟩ := mX_deriv dP hc
  obtain ⟨B, dB, eB⟩ := mX_deriv dh hu
  have h4 := ((hμ.add (hw.const_smul M.χ)).add (hφ.const_smul (M.χ ^ 2))).sub dG
  refine ⟨_, (dA.sub dB).prodMk (h4.prodMk (dA.neg.add hv)), fun k => ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change A k - B k = _
    rw [eA, eB, eP, eh]; rfl
  · change _ - G' k = _
    rw [eG]; rfl
  · change -A k + _ = _
    rw [eA, eP]; rfl

end

/-! ### A branch of states twice continuously differentiable at the reference control -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

/-- Pairs of bounded controls. -/
private abbrev U2 (M : Model) : Type := XQ M.Ω M.T × XQ M.Ω M.T

private theorem dN_linear (c : Co M) (p : X3 M.Ω M.T × U2 M) :
    ∃ L : X3 M.Ω M.T × U2 M →L[ℝ] X3 M.Ω M.T, HasFDerivAt (NG c) L p ∧ ∀ q, L q = dN c p q := by
  obtain ⟨L, h1, h2⟩ := NG_deriv c (p := id)
    (p' := ContinuousLinearMap.id ℝ (X3 M.Ω M.T × U2 M)) (x := p) (hasFDerivAt_id p)
  refine ⟨L, h1, fun q => ?_⟩
  have h3 := h2 q
  rw [ContinuousLinearMap.id_apply] at h3
  exact h3

private theorem dN_formula (c : Co M) (p q : X3 M.Ω M.T × U2 M) :
    ∀ᵐ z ∂(νQ M), (dN c p q).1 z = c.P1 (p.1.2.1 z) * q.1.2.1 z * (p.1.2.2 z + M.χ - p.1.1 z) +
        c.P (p.1.2.1 z) * (q.1.2.2 z - q.1.1 z) -
        (c.h1 (p.1.2.1 z) * q.1.2.1 z * p.2.1 z + c.h (p.1.2.1 z) * q.2.1 z) ∧
      (dN c p q).2.1 z = q.1.1 z + M.χ * q.1.2.2 z + M.χ ^ 2 * q.1.2.1 z -
        c.G1 (p.1.2.1 z) * q.1.2.1 z ∧
      (dN c p q).2.2 z = -(c.P1 (p.1.2.1 z) * q.1.2.1 z * (p.1.2.2 z + M.χ - p.1.1 z) +
        c.P (p.1.2.1 z) * (q.1.2.2 z - q.1.1 z)) + q.2.2 z := by
  set A₁ := mX (νQ M) (mX (νQ M) (so c.P1 p.1.2.1) q.1.2.1) (cop M p.1) with hA₁
  set A₂ := mX (νQ M) (so c.P p.1.2.1) (q.1.2.2 - q.1.1) with hA₂
  set B₁ := mX (νQ M) (mX (νQ M) (so c.h1 p.1.2.1) q.1.2.1) p.2.1 with hB₁
  set B₂ := mX (νQ M) (so c.h p.1.2.1) q.2.1 with hB₂
  have hco : ∀ᵐ z ∂(νQ M), cop M p.1 z = p.1.2.2 z + M.χ - p.1.1 z := by
    filter_upwards [Lp.coeFn_sub (p.1.2.2 + cst (νQ M) M.χ) p.1.1,
      Lp.coeFn_add p.1.2.2 (cst (νQ M) M.χ), cst_coe (ν := νQ M) M.χ] with z a1 a2 a3
    rw [cop, a1, Pi.sub_apply, a2, Pi.add_apply, a3]
  have hA : ∀ᵐ z ∂(νQ M), (A₁ + A₂) z = c.P1 (p.1.2.1 z) * q.1.2.1 z *
      (p.1.2.2 z + M.χ - p.1.1 z) + c.P (p.1.2.1 z) * (q.1.2.2 z - q.1.1 z) := by
    filter_upwards [Lp.coeFn_add A₁ A₂, mX_coe (mX (νQ M) (so c.P1 p.1.2.1) q.1.2.1) (cop M p.1),
      mX_coe (so c.P1 p.1.2.1) q.1.2.1, so_coe c.P1 p.1.2.1, hco,
      mX_coe (so c.P p.1.2.1) (q.1.2.2 - q.1.1), so_coe c.P p.1.2.1, Lp.coeFn_sub q.1.2.2 q.1.1]
      with z a1 a2 a3 a4 a5 a6 a7 a8
    rw [a1, Pi.add_apply, hA₁, hA₂, a2, a3, a4, a5, a6, a7, a8, Pi.sub_apply]
  have hB : ∀ᵐ z ∂(νQ M), (B₁ + B₂) z = c.h1 (p.1.2.1 z) * q.1.2.1 z * p.2.1 z +
      c.h (p.1.2.1 z) * q.2.1 z := by
    filter_upwards [Lp.coeFn_add B₁ B₂, mX_coe (mX (νQ M) (so c.h1 p.1.2.1) q.1.2.1) p.2.1,
      mX_coe (so c.h1 p.1.2.1) q.1.2.1, so_coe c.h1 p.1.2.1, mX_coe (so c.h p.1.2.1) q.2.1,
      so_coe c.h p.1.2.1] with z a1 a2 a3 a4 a6 a7
    rw [a1, Pi.add_apply, hB₁, hB₂, a2, a3, a4, a6, a7]
  filter_upwards [hA, hB, Lp.coeFn_sub (A₁ + A₂) (B₁ + B₂),
    Lp.coeFn_sub (q.1.1 + M.χ • q.1.2.2 + M.χ ^ 2 • q.1.2.1) (mX (νQ M) (so c.G1 p.1.2.1) q.1.2.1),
    Lp.coeFn_add (q.1.1 + M.χ • q.1.2.2) (M.χ ^ 2 • q.1.2.1), Lp.coeFn_add q.1.1 (M.χ • q.1.2.2),
    Lp.coeFn_smul M.χ q.1.2.2, Lp.coeFn_smul (M.χ ^ 2) q.1.2.1, mX_coe (so c.G1 p.1.2.1) q.1.2.1,
    so_coe c.G1 p.1.2.1, Lp.coeFn_add (-(A₁ + A₂)) q.2.2, Lp.coeFn_neg (A₁ + A₂)]
    with z a b c1 d1 d2 d3 d4 d5 d6 d7 e1 e2
  refine ⟨?_, ?_, ?_⟩
  · change (A₁ + A₂ - (B₁ + B₂)) z = _
    rw [c1, Pi.sub_apply, a, b]
  · change (q.1.1 + M.χ • q.1.2.2 + M.χ ^ 2 • q.1.2.1 -
      mX (νQ M) (so c.G1 p.1.2.1) q.1.2.1) z = _
    rw [d1, Pi.sub_apply, d2, Pi.add_apply, d3, Pi.add_apply, d4, d5, d6, d7]; rfl
  · change (-(A₁ + A₂) + q.2.2) z = _
    rw [e1, Pi.add_apply, e2, Pi.neg_apply, a]

private theorem NG_formula (c : Co M) (p : X3 M.Ω M.T × U2 M) :
    ((NG c p).1 =ᵐ[νQ M] n1 M id p.1 p.2.1) ∧ ((NG c p).2.1 =ᵐ[νQ M] n2 M c.G p.1) ∧
      ((NG c p).2.2 =ᵐ[νQ M] n3 M id p.1 p.2.2) := by
  set A := mX (νQ M) (so c.P p.1.2.1) (cop M p.1) with hA
  set B := mX (νQ M) (so c.h p.1.2.1) p.2.1 with hB
  have hco : ∀ᵐ z ∂(νQ M), cop M p.1 z = p.1.2.2 z + M.χ - p.1.1 z := by
    filter_upwards [Lp.coeFn_sub (p.1.2.2 + cst (νQ M) M.χ) p.1.1,
      Lp.coeFn_add p.1.2.2 (cst (νQ M) M.χ), cst_coe (ν := νQ M) M.χ] with z a1 a2 a3
    rw [cop, a1, Pi.sub_apply, a2, Pi.add_apply, a3]
  have hA' : ∀ᵐ z ∂(νQ M), A z = M.P (p.1.2.1 z) * (p.1.2.2 z + M.χ - p.1.1 z) := by
    filter_upwards [mX_coe (so c.P p.1.2.1) (cop M p.1), so_coe c.P p.1.2.1, hco] with z a1 a2 a3
    rw [hA, a1, a2, a3, c.eP]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hA', Lp.coeFn_sub A B, mX_coe (so c.h p.1.2.1) p.2.1, so_coe c.h p.1.2.1]
      with z a1 a2 a3 a4
    change (A - B) z = _
    rw [a2, Pi.sub_apply, a1, hB, a3, a4, c.eh]; rfl
  · filter_upwards [Lp.coeFn_sub (p.1.1 + M.χ • p.1.2.2 + M.χ ^ 2 • p.1.2.1) (so c.G p.1.2.1),
      Lp.coeFn_add (p.1.1 + M.χ • p.1.2.2) (M.χ ^ 2 • p.1.2.1), Lp.coeFn_add p.1.1 (M.χ • p.1.2.2),
      Lp.coeFn_smul M.χ p.1.2.2, Lp.coeFn_smul (M.χ ^ 2) p.1.2.1, so_coe c.G p.1.2.1]
      with z d1 d2 d3 d4 d5 d6
    change (p.1.1 + M.χ • p.1.2.2 + M.χ ^ 2 • p.1.2.1 - so c.G p.1.2.1) z = _
    rw [d1, Pi.sub_apply, d2, Pi.add_apply, d3, Pi.add_apply, d4, d5, d6]; rfl
  · filter_upwards [hA', Lp.coeFn_add (-A) p.2.2, Lp.coeFn_neg A] with z a1 a2 a3
    change (-A + p.2.2) z = _
    rw [a2, Pi.add_apply, a3, Pi.neg_apply, a1]; rfl

variable [CompactSpace (closure M.Ω)]

/-- Unique solvability of the linearized fixed-point equation. -/
private theorem solve_lin (C : Cx M) (c : Co M) (p : X3 M.Ω M.T × U2 M) (r : X3 M.Ω M.T) :
    ∃! y, y = C.𝒦 (dN c p (y, 0)) + r := by
  have hM := C.hM
  obtain ⟨L, -, hL⟩ := dN_linear c p
  have hχ := hM.χ_pos.le
  set K := ‖so (ν := νQ M) c.P1 p.1.2.1‖ * ‖cop M p.1‖ + ‖so (ν := νQ M) c.P p.1.2.1‖ +
    ‖so (ν := νQ M) c.h1 p.1.2.1‖ * ‖p.2.1‖ +
      (1 + M.χ + M.χ ^ 2 + ‖so (ν := νQ M) c.G1 p.1.2.1‖) with hK
  refine fix_exists_unique hM.domain C.S hM.T_pos hM.α_pos hM.β_pos C.h𝒦 (fun y => dN c p (y, 0))
    (C := K) (by positivity) (fun y y' => ?_) r
  have e : dN c p (y, 0) - dN c p (y', 0) = dN c p (y - y', 0) := by
    rw [← hL, ← hL, ← hL, ← map_sub]; congr 1; simp
  rw [e]
  have h0 : ∀ᵐ z ∂(νQ M), (0 : XQ M.Ω M.T) z = 0 := Lp.coeFn_zero ℝ ⊤ _
  have hco : ∀ᵐ z ∂(νQ M), cop M p.1 z = p.1.2.2 z + M.χ - p.1.1 z := by
    filter_upwards [Lp.coeFn_sub (p.1.2.2 + cst (νQ M) M.χ) p.1.1,
      Lp.coeFn_add p.1.2.2 (cst (νQ M) M.χ), cst_coe (ν := νQ M) M.χ] with z a1 a2 a3
    rw [cop, a1, Pi.sub_apply, a2, Pi.add_apply, a3]
  filter_upwards [dN_formula c p (y - y', 0), h0, hco, linf_ae_le (cop M p.1),
    linf_ae_le (so (ν := νQ M) c.P1 p.1.2.1), so_coe (ν := νQ M) c.P1 p.1.2.1,
    linf_ae_le (so (ν := νQ M) c.P p.1.2.1), so_coe (ν := νQ M) c.P p.1.2.1,
    linf_ae_le (so (ν := νQ M) c.h1 p.1.2.1), so_coe (ν := νQ M) c.h1 p.1.2.1,
    linf_ae_le (so (ν := νQ M) c.G1 p.1.2.1), so_coe (ν := νQ M) c.G1 p.1.2.1, linf_ae_le p.2.1]
    with z ⟨f1, f2, f3⟩ a0 a1 a2 b1 b2 b3 b4 b5 b6 b7 b8 b9
  rw [b2] at b1
  rw [b4] at b3
  rw [b6] at b5
  rw [b8] at b7
  rw [a1] at a2
  rw [f1, f2, f3]
  simp only [Prod.fst_zero, Prod.snd_zero, a0, mul_zero, add_zero]
  have hS : Sm (y - y') z = |(y - y').1 z| + |(y - y').2.1 z| + |(y - y').2.2 z| := rfl
  rw [hS]
  generalize (y - y').1 z = q1
  generalize (y - y').2.1 z = q2
  generalize (y - y').2.2 z = q3
  generalize p.1.2.2 z + M.χ - p.1.1 z = co at *
  generalize c.P1 (p.1.2.1 z) = P1 at *
  generalize c.P (p.1.2.1 z) = P0 at *
  generalize c.h1 (p.1.2.1 z) = H1 at *
  generalize c.G1 (p.1.2.1 z) = Γ1 at *
  have x1 := abs_nonneg q1
  have x2 := abs_nonneg q2
  have x3 := abs_nonneg q3
  have s0 : 0 ≤ |q1| + |q2| + |q3| := by positivity
  have t1 : |P1 * q2 * co| ≤ ‖so (ν := νQ M) c.P1 p.1.2.1‖ * ‖cop M p.1‖ *
      (|q1| + |q2| + |q3|) := by
    rw [abs_mul, abs_mul]
    calc |P1| * |q2| * |co| = |P1| * |co| * |q2| := by ring
      _ ≤ ‖so (ν := νQ M) c.P1 p.1.2.1‖ * ‖cop M p.1‖ * (|q1| + |q2| + |q3|) :=
        mul_le_mul (mul_le_mul b1 a2 (abs_nonneg _) (norm_nonneg _)) (by linarith) x2
          (by positivity)
  have t2 : |P0 * (q3 - q1)| ≤ ‖so (ν := νQ M) c.P p.1.2.1‖ * (|q1| + |q2| + |q3|) := by
    rw [abs_mul]
    exact mul_le_mul b3 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (norm_nonneg _)
  have t3 : |H1 * q2 * p.2.1 z| ≤ ‖so (ν := νQ M) c.h1 p.1.2.1‖ * ‖p.2.1‖ *
      (|q1| + |q2| + |q3|) := by
    rw [abs_mul, abs_mul]
    calc |H1| * |q2| * |p.2.1 z| = |H1| * |p.2.1 z| * |q2| := by ring
      _ ≤ ‖so (ν := νQ M) c.h1 p.1.2.1‖ * ‖p.2.1‖ * (|q1| + |q2| + |q3|) :=
        mul_le_mul (mul_le_mul b5 b9 (abs_nonneg _) (norm_nonneg _)) (by linarith) x2
          (by positivity)
  have t4 : |Γ1 * q2| ≤ ‖so (ν := νQ M) c.G1 p.1.2.1‖ * (|q1| + |q2| + |q3|) := by
    rw [abs_mul]; exact mul_le_mul b7 (by linarith) x2 (norm_nonneg _)
  have t5 : |M.χ * q3| ≤ M.χ * (|q1| + |q2| + |q3|) := by
    rw [abs_mul, abs_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left (by linarith) hχ
  have t6 : |M.χ ^ 2 * q2| ≤ M.χ ^ 2 * (|q1| + |q2| + |q3|) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have w1 := abs_add_le (P1 * q2 * co) (P0 * (q3 - q1))
  have w2 := abs_sub (P1 * q2 * co + P0 * (q3 - q1)) (H1 * q2 * p.2.1 z)
  have w3 := abs_sub (q1 + M.χ * q3 + M.χ ^ 2 * q2) (Γ1 * q2)
  have w4 := abs_add_le (q1 + M.χ * q3) (M.χ ^ 2 * q2)
  have w5 := abs_add_le q1 (M.χ * q3)
  rw [abs_neg]
  have u1 := (abs_nonneg _).trans t1
  have u2 := (abs_nonneg _).trans t2
  have u3 := (abs_nonneg _).trans t3
  have u4 := (abs_nonneg _).trans t4
  have u5 := (abs_nonneg _).trans t5
  have u6 := (abs_nonneg _).trans t6
  rw [hK]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **A branch of fixed points** that is twice continuously differentiable at the reference
control. -/
private theorem branch (C : Cx M) (c : Co M) {ū : U2 M} {Y₀ : X3 M.Ω M.T}
    (h₀ : Y₀ = C.𝒦 (NG c (Y₀, ū)) + C.b) : ∃ Y : U2 M → X3 M.Ω M.T, ContDiffAt ℝ 2 Y ū ∧
      Y ū = Y₀ ∧ ∀ᶠ u in 𝓝 ū, Y u = C.𝒦 (NG c (Y u, u)) + C.b := by
  set Ψ : X3 M.Ω M.T × U2 M → X3 M.Ω M.T × U2 M := fun p => (p.1 - C.𝒦 (NG c p) - C.b, p.2) with hΨ
  have hΨs : ContDiff ℝ 2 Ψ :=
    ((contDiff_fst.sub (C.𝒦.contDiff.comp (NG_contDiff c))).sub contDiff_const).prodMk contDiff_snd
  obtain ⟨L, hLd, hL⟩ := dN_linear c (Y₀, ū)
  set A : X3 M.Ω M.T × U2 M →L[ℝ] X3 M.Ω M.T × U2 M :=
    (ContinuousLinearMap.fst ℝ _ _ - C.𝒦.comp L).prod (ContinuousLinearMap.snd ℝ _ _) with hA
  have hΨd : HasFDerivAt Ψ A (Y₀, ū) :=
    ((hasFDerivAt_fst.sub (C.𝒦.hasFDerivAt.comp _ hLd)).sub_const C.b).prodMk hasFDerivAt_snd
  have hAa : ∀ q, A q = (q.1 - C.𝒦 (L q), q.2) := fun q => rfl
  have hsplit : ∀ y k, L (y, k) = L (y, 0) + L (0, k) := fun y k => by
    rw [← map_add]; congr 1; simp
  have hinj : LinearMap.ker (A : X3 M.Ω M.T × U2 M →ₗ[ℝ] X3 M.Ω M.T × U2 M) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    have h1 : (q.1 - C.𝒦 (L q), q.2) = 0 := hq
    have h2 : q.2 = 0 := congrArg Prod.snd h1
    have h3 : q.1 - C.𝒦 (L q) = 0 := congrArg Prod.fst h1
    have h4 : q = (q.1, 0) := Prod.ext rfl h2
    rw [h4, hL] at h3
    have h5 := (solve_lin C c (Y₀, ū) 0).unique (y₁ := q.1) (y₂ := 0)
      (by rw [add_zero]; exact sub_eq_zero.1 h3) (by
        have : dN c (Y₀, ū) ((0 : X3 M.Ω M.T), (0 : U2 M)) = 0 := by
          rw [← hL]; exact map_zero L
        rw [this, map_zero, add_zero])
    exact Prod.ext h5 h2
  have hsurj : LinearMap.range (A : X3 M.Ω M.T × U2 M →ₗ[ℝ] X3 M.Ω M.T × U2 M) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    obtain ⟨y, hy, -⟩ := solve_lin C c (Y₀, ū) (C.𝒦 (L (0, r.2)) + r.1)
    refine ⟨(y, r.2), ?_⟩
    change (y - C.𝒦 (L (y, r.2)), r.2) = r
    refine Prod.ext ?_ rfl
    have h1 : y = C.𝒦 (L (y, 0)) + (C.𝒦 (L (0, r.2)) + r.1) := by rw [hL]; exact hy
    change y - C.𝒦 (L (y, r.2)) = r.1
    rw [hsplit, map_add]
    nth_rewrite 1 [h1]
    abel
  let e : (X3 M.Ω M.T × U2 M) ≃L[ℝ] (X3 M.Ω M.T × U2 M) :=
    ContinuousLinearEquiv.ofBijective A hinj hsurj
  have hΨe : HasFDerivAt Ψ (e : X3 M.Ω M.T × U2 M →L[ℝ] X3 M.Ω M.T × U2 M) (Y₀, ū) := by
    have : (e : X3 M.Ω M.T × U2 M →L[ℝ] X3 M.Ω M.T × U2 M) = A :=
      ContinuousLinearEquiv.coe_ofBijective A hinj hsurj
    rw [this]; exact hΨd
  have hct : ContDiffAt ℝ 2 Ψ (Y₀, ū) := hΨs.contDiffAt
  have h2 : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hΨ0 : Ψ (Y₀, ū) = (0, ū) := by
    refine Prod.ext ?_ rfl
    change Y₀ - C.𝒦 (NG c (Y₀, ū)) - C.b = 0
    nth_rewrite 1 [h₀]; abel
  set inv := hct.localInverse hΨe h2 with hinv
  have hinvs : ContDiffAt ℝ 2 inv (0, ū) := by rw [← hΨ0]; exact hct.to_localInverse hΨe h2
  have hinv0 : inv (0, ū) = (Y₀, ū) := by rw [← hΨ0]; exact hct.localInverse_apply_image hΨe h2
  have hright : ∀ᶠ q in 𝓝 ((0 : X3 M.Ω M.T), ū), Ψ (inv q) = q := by
    rw [← hΨ0]
    exact (hct.hasStrictFDerivAt hΨe h2).eventually_right_inverse
  have hemb : Continuous fun u : U2 M => ((0 : X3 M.Ω M.T), u) := by fun_prop
  refine ⟨fun u => (inv (0, u)).1, ?_, congrArg Prod.fst hinv0, ?_⟩
  · exact contDiff_fst.contDiffAt.comp ū
      (hinvs.comp ū (contDiff_const.prodMk contDiff_id).contDiffAt)
  · filter_upwards [hemb.continuousAt.eventually hright] with u hu
    have h3 : (inv (0, u)).2 = u := congrArg Prod.snd hu
    have h4 : (inv (0, u)).1 - C.𝒦 (NG c (inv (0, u))) - C.b = 0 := congrArg Prod.fst hu
    have h5 : inv (0, u) = ((inv (0, u)).1, u) := Prod.ext rfl h3
    rw [h5] at h4
    simp only at h4 ⊢
    have h6 := sub_eq_zero.1 h4
    rw [← h6]; abel

end

/-! ### The reduced control-to-state map and its derivatives -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

/-- Second derivative data of the reaction map: the derivative of `dN c p q` when `p` and `q` move
with velocities `p'` and `q'`. -/
private noncomputable def d2N (c : Co M) (p q p' q' : X3 M.Ω M.T × U2 M) : X3 M.Ω M.T :=
  let A := (mX (νQ M) (mX (νQ M) (mX (νQ M) (so c.P2 p.1.2.1) p'.1.2.1) q.1.2.1 +
      mX (νQ M) (so c.P1 p.1.2.1) q'.1.2.1) (cop M p.1) +
      mX (νQ M) (mX (νQ M) (so c.P1 p.1.2.1) q.1.2.1) (p'.1.2.2 - p'.1.1)) +
    (mX (νQ M) (mX (νQ M) (so c.P1 p.1.2.1) p'.1.2.1) (q.1.2.2 - q.1.1) +
      mX (νQ M) (so c.P p.1.2.1) (q'.1.2.2 - q'.1.1))
  (A - ((mX (νQ M) (mX (νQ M) (mX (νQ M) (so c.h2 p.1.2.1) p'.1.2.1) q.1.2.1 +
      mX (νQ M) (so c.h1 p.1.2.1) q'.1.2.1) p.2.1 +
      mX (νQ M) (mX (νQ M) (so c.h1 p.1.2.1) q.1.2.1) p'.2.1) +
    (mX (νQ M) (mX (νQ M) (so c.h1 p.1.2.1) p'.1.2.1) q.2.1 + mX (νQ M) (so c.h p.1.2.1) q'.2.1)),
    q'.1.1 + M.χ • q'.1.2.2 + M.χ ^ 2 • q'.1.2.1 -
      (mX (νQ M) (mX (νQ M) (so c.G2 p.1.2.1) p'.1.2.1) q.1.2.1 +
        mX (νQ M) (so c.G1 p.1.2.1) q'.1.2.1), -A + q'.2.2)

/-- Derivative of the two-term expressions occurring in the linearized reaction map. -/
private theorem lin_part {α : Type*} [MeasurableSpace α] {ν : Measure α} {H : Type*}
    [NormedAddCommGroup H]
    [NormedSpace ℝ H] (p p1 p2 : C(ℝ, ℝ)) (hp : ∀ x, HasDerivAt p (p1 x) x)
    (hp1 : ∀ x, HasDerivAt p1 (p2 x) x) {f g k r : H → Lp ℝ ⊤ ν} {f' g' k' r' : H →L[ℝ] Lp ℝ ⊤ ν}
    {x : H} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hk : HasFDerivAt k k' x)
    (hr : HasFDerivAt r r' x) : ∃ L : H →L[ℝ] Lp ℝ ⊤ ν,
      HasFDerivAt (fun y => mX ν (mX ν (so p1 (f y)) (g y)) (k y) + mX ν (so p (f y)) (r y)) L x ∧
      ∀ h, L h = (mX ν (mX ν (mX ν (so p2 (f x)) (f' h)) (g x) + mX ν (so p1 (f x)) (g' h)) (k x) +
          mX ν (mX ν (so p1 (f x)) (g x)) (k' h)) +
        (mX ν (mX ν (so p1 (f x)) (f' h)) (r x) + mX ν (so p (f x)) (r' h)) := by
  obtain ⟨_, dp, ep⟩ := so_deriv p p1 hp hf
  obtain ⟨_, dp1, ep1⟩ := so_deriv p1 p2 hp1 hf
  obtain ⟨_, d1, e1⟩ := mX_deriv dp1 hg
  obtain ⟨A, d2, e2⟩ := mX_deriv d1 hk
  obtain ⟨B, d3, e3⟩ := mX_deriv dp hr
  refine ⟨A + B, d2.add d3, fun h => ?_⟩
  rw [add_apply, e2, e3, e1, ep1, ep]

/-- **Derivative of the linearized reaction map** along differentiable families. -/
private theorem dN_deriv (c : Co M) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p q : H → X3 M.Ω M.T × U2 M} {p' q' : H →L[ℝ] X3 M.Ω M.T × U2 M} {x : H}
    (hp : HasFDerivAt p p' x) (hq : HasFDerivAt q q' x) :
    ∃ L : H →L[ℝ] X3 M.Ω M.T, HasFDerivAt (fun y => dN c (p y) (q y)) L x ∧
      ∀ k, L k = d2N c (p x) (q x) (p' k) (q' k) := by
  have hμ : HasFDerivAt (fun y => (p y).1.1) _ x := hp.fst.fst
  have hφ : HasFDerivAt (fun y => (p y).1.2.1) _ x := hp.fst.snd.fst
  have hw : HasFDerivAt (fun y => (p y).1.2.2) _ x := hp.fst.snd.snd
  have hu : HasFDerivAt (fun y => (p y).2.1) _ x := hp.snd.fst
  have hc : HasFDerivAt (fun y => cop M (p y).1) _ x := (hw.add_const (cst (νQ M) M.χ)).sub hμ
  have gμ : HasFDerivAt (fun y => (q y).1.1) _ x := hq.fst.fst
  have gφ : HasFDerivAt (fun y => (q y).1.2.1) _ x := hq.fst.snd.fst
  have gw : HasFDerivAt (fun y => (q y).1.2.2) _ x := hq.fst.snd.snd
  have gu : HasFDerivAt (fun y => (q y).2.1) _ x := hq.snd.fst
  have gv : HasFDerivAt (fun y => (q y).2.2) _ x := hq.snd.snd
  obtain ⟨A, dA, eA⟩ := lin_part c.P c.P1 c.P2 c.dP c.dP1 hφ gφ hc (gw.sub gμ)
  obtain ⟨B, dB, eB⟩ := lin_part c.h c.h1 c.h2 c.dh c.dh1 hφ gφ hu gu
  obtain ⟨_, dG1, eG1⟩ := so_deriv c.G1 c.G2 c.dG1 hφ
  obtain ⟨C2, dC2, eC2⟩ := mX_deriv dG1 gφ
  have h4 := ((gμ.add (gw.const_smul M.χ)).add (gφ.const_smul (M.χ ^ 2))).sub dC2
  refine ⟨_, (dA.sub dB).prodMk (h4.prodMk (dA.neg.add gv)), fun k => ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg₂ (· - ·) (eA k) (eB k)
  · exact congrArg (_ - ·) ((eC2 k).trans (by rw [eG1]))
  · exact congrArg (-· + _) (eA k)

variable [CompactSpace (closure M.Ω)]

/-- The state map in the reduced variables. -/
private noncomputable def Ysol (C : Cx M) (u : U2 M) : X3 M.Ω M.T := (exists_Sol C u.1 u.2).choose

private theorem Ysol_spec (C : Cx M) (u : U2 M) : SolF M u.1 u.2 (Ysol C u) :=
  (exists_Sol C u.1 u.2).choose_spec

omit [CompactSpace (closure M.Ω)] in
private theorem exists_Co (hM : M.Assumptions) {G : ℝ → ℝ} (hG : ContDiff ℝ 3 G) :
    ∃ c : Co M, ⇑c.G = G ∧ ⇑c.P1 = deriv M.P ∧ ⇑c.P2 = deriv (deriv M.P) ∧ ⇑c.h1 = deriv M.h ∧
      ⇑c.h2 = deriv (deriv M.h) ∧ ⇑c.G1 = deriv G ∧ ⇑c.G2 = deriv (deriv G) := by
  obtain ⟨p, p1, p2, a1, a2, a3, a4, a5, a6⟩ := exists_derivs hM.P_contDiff
  obtain ⟨h, h1, h2, b1, b2, b3, b4, b5, b6⟩ := exists_derivs hM.h_contDiff
  obtain ⟨g, g1, g2, c1, c2, c3, c4, c5, c6⟩ := exists_derivs hG
  exact ⟨⟨p, p1, p2, h, h1, h2, g, g1, g2, a1, b1, a4, a5, b4, b5, c4, c5, a6, b6, c6⟩, c1, a2, a3,
    b2, b3, c2, c3⟩

/-- **Local description of the state map.** -/
private theorem local_data (C : Cx M) (ū : U2 M) : ∃ c : Co M, ∃ a ∈ M.interval, ∃ b ∈ M.interval,
    (∀ r ∈ Icc a b, c.G r = deriv M.F r) ∧ ⇑c.P1 = deriv M.P ∧ ⇑c.P2 = deriv (deriv M.P) ∧
    ⇑c.h1 = deriv M.h ∧ ⇑c.h2 = deriv (deriv M.h) ∧ ⇑c.G1 = deriv c.G ∧
    ⇑c.G2 = deriv (deriv c.G) ∧ ContDiffAt ℝ 2 (Ysol C) ū ∧
    ∀ᶠ u in 𝓝 ū, Ysol C u = C.𝒦 (NG c (Ysol C u, u)) + C.b ∧
      ∀ᵐ z ∂(νQ M), a < (Ysol C u).2.1 z ∧ (Ysol C u).2.1 z < b := by
  have hM := C.hM
  obtain ⟨⟨a₀, ha₀, b₀, hb₀, hr⟩, hFS⟩ := Ysol_spec C ū
  obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ > 0, a₀ - 2 * δ ∈ M.interval ∧ b₀ + 2 * δ ∈ M.interval := by
    obtain ⟨d1, h1, k1⟩ := Metric.isOpen_iff.1 (int_isOpen M) a₀ ha₀
    obtain ⟨d2, h2, k2⟩ := Metric.isOpen_iff.1 (int_isOpen M) b₀ hb₀
    refine ⟨min (d1 / 4) (d2 / 4), by positivity, k1 ?_, k2 ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith [min_le_left (d1 / 4) (d2 / 4)]
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith [min_le_right (d1 / 4) (d2 / 4)]
  set a := a₀ - 2 * δ with ha
  set b := b₀ + 2 * δ with hb
  have hab : a ≤ b := by
    have hne : (νQ M) ≠ 0 := by
      have hopen := isOpen_smoothDomain hM.domain
      have hq : IsOpen (cylinder M.Ω M.T) := hopen.prod isOpen_Ioo
      have hqn : (cylinder M.Ω M.T).Nonempty :=
        hM.domain.isConnected.nonempty.prod (nonempty_Ioo.2 hM.T_pos)
      intro h0
      have := hq.measure_pos volume hqn
      rw [Measure.restrict_eq_zero] at h0
      exact this.ne' h0
    have := ae_neBot.2 hne
    obtain ⟨z, hz⟩ := hr.exists
    rw [ha, hb]; linarith [hz.1, hz.2]
  obtain ⟨G, hG, hGe⟩ := exists_smooth_ext hM hab h1 h2
  obtain ⟨c, c1, c2, c3, c4, c5, c6, c7⟩ := exists_Co hM hG
  have hGe' : ∀ r ∈ Icc a b, c.G r = deriv M.F r := fun r hr => by rw [c1]; exact hGe r hr
  -- separated states are fixed points of the smooth map
  have toFix : ∀ (u : U2 M) (Y : X3 M.Ω M.T), SolF M u.1 u.2 Y →
      (∀ᵐ z ∂(νQ M), a ≤ Y.2.1 z ∧ Y.2.1 z ≤ b) → Y = C.𝒦 (NG c (Y, u)) + C.b := by
    intro u Y hY hrY
    obtain ⟨f1, f2, f3⟩ := NG_formula c (Y, u)
    refine (FS_iff hM.domain C.S hM.T_pos hM.α_pos hM.β_pos C.h𝒦 C.hb _ _).1 ?_
    refine hY.2.congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl f1.symm ?_ f3.symm
      EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl
    filter_upwards [f2, hrY] with z e1 e2
    rw [e1, n2, n2, hGe' _ e2]
  have ofFix : ∀ (u : U2 M) (Y : X3 M.Ω M.T), Y = C.𝒦 (NG c (Y, u)) + C.b →
      (∀ᵐ z ∂(νQ M), a ≤ Y.2.1 z ∧ Y.2.1 z ≤ b) → SolF M u.1 u.2 Y := by
    intro u Y hY hrY
    obtain ⟨f1, f2, f3⟩ := NG_formula c (Y, u)
    refine ⟨⟨a, h1, b, h2, hrY⟩, ?_⟩
    refine ((FS_iff hM.domain C.S hM.T_pos hM.α_pos hM.β_pos C.h𝒦 C.hb _ _).2 hY).congr
      EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl f1 ?_ f3 EventuallyEq.rfl EventuallyEq.rfl
      EventuallyEq.rfl
    filter_upwards [f2, hrY] with z e1 e2
    rw [e1, n2, n2, hGe' _ e2]
  have h₀ := toFix ū (Ysol C ū) (Ysol_spec C ū) (hr.mono fun z hz =>
    ⟨by rw [ha]; linarith [hz.1], by rw [hb]; linarith [hz.2]⟩)
  obtain ⟨Y, hYs, hY0, hYe⟩ := branch C c h₀
  have hYc : ∀ᶠ u in 𝓝 ū, ‖Y u - Y ū‖ < δ := by
    have := hYs.continuousAt.eventually (Metric.ball_mem_nhds (Y ū) hδ)
    filter_upwards [this] with u hu
    rw [← dist_eq_norm]; exact hu
  have hrange : ∀ u, ‖Y u - Y ū‖ < δ → ∀ᵐ z ∂(νQ M), a < (Y u).2.1 z ∧ (Y u).2.1 z < b := by
    intro u hu
    filter_upwards [bd_norm (Y u - Y ū), hr, Lp.coeFn_sub (Y u).2.1 (Y ū).2.1] with z e1 e2 e3
    have e4 : |(Y u).2.1 z - (Y ū).2.1 z| ≤ ‖Y u - Y ū‖ := by
      rw [← Pi.sub_apply (f := ⇑(Y u).2.1), ← e3]; exact e1.2.1
    rw [hY0] at e4 hu
    have e5 := abs_le.1 (e4.trans hu.le)
    rw [ha, hb]; constructor <;> linarith [e2.1, e2.2, e5.1, e5.2]
  have heq : ∀ᶠ u in 𝓝 ū, Ysol C u = Y u ∧ ∀ᵐ z ∂(νQ M), a < (Y u).2.1 z ∧ (Y u).2.1 z < b := by
    filter_upwards [hYe, hYc] with u e1 e2
    have e3 := hrange u e2
    exact ⟨SolF_unique C (Ysol_spec C u) (ofFix u (Y u) e1 (e3.mono fun z h => ⟨h.1.le, h.2.le⟩)),
      e3⟩
  refine ⟨c, a, h1, b, h2, hGe', c2, c3, c4, c5, by rw [c6, c1], by rw [c7, c1],
    hYs.congr_of_eventuallyEq (heq.mono fun _ h => h.1), ?_⟩
  filter_upwards [heq, hYe] with u e1 e2
  rw [e1.1]; exact ⟨e2, e1.2⟩
/-- **The state map is twice continuously differentiable.** -/
private theorem Ysol_contDiff (C : Cx M) : ContDiff ℝ 2 (Ysol C) := by
  rw [contDiff_iff_contDiffAt]
  intro ū
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := local_data C ū
  exact h

/-- Equation for the first derivative. -/
private theorem first_deriv (C : Cx M) (c : Co M) {ū : U2 M}
    (h : ∀ᶠ u in 𝓝 ū, Ysol C u = C.𝒦 (NG c (Ysol C u, u)) + C.b) (k : U2 M) :
    fderiv ℝ (Ysol C) ū k = C.𝒦 (dN c (Ysol C ū, ū) (fderiv ℝ (Ysol C) ū k, k)) := by
  have hd : HasFDerivAt (Ysol C) (fderiv ℝ (Ysol C) ū) ū :=
    ((Ysol_contDiff C).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  obtain ⟨L, hL, hLe⟩ := NG_deriv c (hd.prodMk (hasFDerivAt_id ū))
  have h1 : HasFDerivAt (fun u => C.𝒦 (NG c (Ysol C u, u)) + C.b) (C.𝒦.comp L) ū :=
    (C.𝒦.hasFDerivAt.comp ū hL).add_const C.b
  have h2 := (h1.congr_of_eventuallyEq h).unique hd
  have h3 := congrArg (fun A : U2 M →L[ℝ] X3 M.Ω M.T => A k) h2
  exact h3.symm.trans (congrArg C.𝒦 (hLe k))

/-- Equation for the second derivative. -/
private theorem second_deriv (C : Cx M) (c : Co M) {ū : U2 M}
    (h : ∀ᶠ u in 𝓝 ū, Ysol C u = C.𝒦 (NG c (Ysol C u, u)) + C.b) (h₁ k : U2 M) :
    fderiv ℝ (fderiv ℝ (Ysol C)) ū k h₁ = C.𝒦 (d2N c (Ysol C ū, ū) (fderiv ℝ (Ysol C) ū h₁, h₁)
      (fderiv ℝ (Ysol C) ū k, k) (fderiv ℝ (fderiv ℝ (Ysol C)) ū k h₁, 0)) := by
  have hd : HasFDerivAt (Ysol C) (fderiv ℝ (Ysol C) ū) ū :=
    ((Ysol_contDiff C).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ (Ysol C)) (fderiv ℝ (fderiv ℝ (Ysol C)) ū) ū := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (Ysol C)) := (Ysol_contDiff C).fderiv_right (by norm_num)
    exact (h1.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hZ : HasFDerivAt (fun u => fderiv ℝ (Ysol C) u h₁)
      ((fderiv ℝ (fderiv ℝ (Ysol C)) ū).flip h₁) ū := by
    have := hd2.clm_apply (hasFDerivAt_const h₁ ū)
    refine this.congr_fderiv ?_
    ext k <;> simp
  obtain ⟨L, hL, hLe⟩ := dN_deriv c (hd.prodMk (hasFDerivAt_id ū))
    (hZ.prodMk (hasFDerivAt_const h₁ ū))
  have h1 : HasFDerivAt (fun u => C.𝒦 (dN c (Ysol C u, u) (fderiv ℝ (Ysol C) u h₁, h₁)))
      (C.𝒦.comp L) ū := C.𝒦.hasFDerivAt.comp ū hL
  have h2 : (fun u => fderiv ℝ (Ysol C) u h₁) =ᶠ[𝓝 ū]
      fun u => C.𝒦 (dN c (Ysol C u, u) (fderiv ℝ (Ysol C) u h₁, h₁)) := by
    filter_upwards [eventually_eventually_nhds.2 h] with u hu using first_deriv C c hu h₁
  have h3 := (h1.congr_of_eventuallyEq h2).unique hZ
  have h4 := congrArg (fun A : U2 M →L[ℝ] X3 M.Ω M.T => A k) h3
  exact Eq.trans (Eq.symm h4) (congrArg C.𝒦 (hLe k))

end

/-! ### Formulas for the second derivative and analytic data of a model -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

/-- Vector field with prescribed components. -/
private noncomputable def vec (D : Fin 3 → E 3 × ℝ → ℝ) (z : E 3 × ℝ) : E 3 :=
  WithLp.toLp 2 fun i => D i z

private theorem vec_memLp {Ω : Set (E 3)} {T : ℝ} {D : Fin 3 → E 3 × ℝ → ℝ}
    (h : ∀ i, MemLp (D i) 2 (volume.restrict (cylinder Ω T))) :
    MemLp (vec D) 2 (volume.restrict (cylinder Ω T)) := by
  have e : vec D = fun z => ∑ i, D i z • (bv i : E 3) := by
    ext z j
    simp only [vec, bv]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [e]
  exact memLp_finsetSum _ fun i _ => MemLp.of_le_mul (c := 1) (h i)
    ((h i).aestronglyMeasurable.smul_const _) (ae_of_all _ fun x => by
      rw [norm_smul]; simp [bv])

/-- Weak solutions from their defining data with componentwise gradients. -/
private theorem WS_of_parts {Ω : Set (E 3)} {T : ℝ} {u ut Lu : E 3 × ℝ → ℝ}
    {D : Fin 3 → E 3 × ℝ → ℝ}
    {a : E 3 → ℝ} (h1 : HasWeakTimeDerivInitial Ω T u ut a) (h2 : HasNeumannLaplacian Ω T u D Lu) :
    WS Ω T u ut Lu (vec D) a := ⟨h1, vec_memLp h2.1.2.1, h2⟩

section general
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- Pointwise form of the generic two-term expression. -/
private theorem gen_coe (p0 p1 p2 : C(ℝ, ℝ)) (f f' g g' k k' r r' : Lp ℝ ⊤ ν) : ∀ᵐ z ∂ν,
    ((mX ν (mX ν (mX ν (so p2 f) f') g + mX ν (so p1 f) g') k + mX ν (mX ν (so p1 f) g) k') +
        (mX ν (mX ν (so p1 f) f') r + mX ν (so p0 f) r')) z =
      ((p2 (f z) * f' z * g z + p1 (f z) * g' z) * k z + p1 (f z) * g z * k' z) +
        (p1 (f z) * f' z * r z + p0 (f z) * r' z) := by
  set A := mX ν (mX ν (so p2 f) f') g
  set B := mX ν (so p1 f) g'
  set A₁ := mX ν (A + B) k
  set A₂ := mX ν (mX ν (so p1 f) g) k'
  set A₃ := mX ν (mX ν (so p1 f) f') r
  set A₄ := mX ν (so p0 f) r'
  filter_upwards [Lp.coeFn_add (A₁ + A₂) (A₃ + A₄), Lp.coeFn_add A₁ A₂, Lp.coeFn_add A₃ A₄,
    mX_coe (A + B) k, Lp.coeFn_add A B, mX_coe (mX ν (so p2 f) f') g, mX_coe (so p2 f) f',
    so_coe p2 f, mX_coe (so p1 f) g', so_coe p1 f, mX_coe (mX ν (so p1 f) g) k',
    mX_coe (so p1 f) g, mX_coe (mX ν (so p1 f) f') r, mX_coe (so p1 f) f',
    mX_coe (so p0 f) r', so_coe p0 f]
    with z a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7
  rw [a1, Pi.add_apply, a2, a3, Pi.add_apply, Pi.add_apply, a4, a5, Pi.add_apply, a6, a7, a8, a9,
    b1, b2, b3, b1, b4, b5, b1, b6, b7]

private theorem gen_coe2 (g1 g2 : C(ℝ, ℝ)) (f f' g a b c : Lp ℝ ⊤ ν) (χ : ℝ) : ∀ᵐ z ∂ν,
    (a + χ • b + χ ^ 2 • c - (mX ν (mX ν (so g2 f) f') g + mX ν (so g1 f) c)) z =
      a z + χ * b z + χ ^ 2 * c z - (g2 (f z) * f' z * g z + g1 (f z) * c z) := by
  set D₁ := mX ν (mX ν (so g2 f) f') g
  set D₂ := mX ν (so g1 f) c
  filter_upwards [Lp.coeFn_sub (a + χ • b + χ ^ 2 • c) (D₁ + D₂), Lp.coeFn_add D₁ D₂,
    mX_coe (mX ν (so g2 f) f') g, mX_coe (so g2 f) f', so_coe g2 f, mX_coe (so g1 f) c,
    so_coe g1 f, Lp.coeFn_add (a + χ • b) (χ ^ 2 • c), Lp.coeFn_add a (χ • b), Lp.coeFn_smul χ b,
    Lp.coeFn_smul (χ ^ 2) c] with z e1 e2 e3 e4 e5 e6 e7 e8 e9 f1 f2
  rw [e1, Pi.sub_apply, e2, Pi.add_apply, e3, e4, e5, e6, e7, e8, Pi.add_apply, e9,
    Pi.add_apply, f1, f2]; rfl

private theorem gen_coe3
    (A B v : Lp ℝ ⊤ ν) : ∀ᵐ z ∂ν, (A - B) z = A z - B z ∧ (-A + v) z = -A z + v z := by
  filter_upwards [Lp.coeFn_sub A B, Lp.coeFn_add (-A) v, Lp.coeFn_neg A] with z e1 e2 e3
  rw [e1, e2, Pi.add_apply, e3]; exact ⟨rfl, rfl⟩

/-- Pointwise form of all components, for free variables. -/
private theorem gen_all (P P1 P2 h h1 h2 G1 G2 : C(ℝ, ℝ))
    (μ φ w u μk φk wk uk μh φh wh uh μ' φ' w' u' v'
    co : Lp ℝ ⊤ ν) (χ : ℝ) (hco : ∀ᵐ z ∂ν, co z = w z + χ - μ z) : ∀ᵐ z ∂ν,
    (((mX ν (mX ν (mX ν (so P2 φ) φk) φh + mX ν (so P1 φ) φ') co +
          mX ν (mX ν (so P1 φ) φh) (wk - μk)) +
        (mX ν (mX ν (so P1 φ) φk) (wh - μh) + mX ν (so P φ) (w' - μ'))) -
      ((mX ν (mX ν (mX ν (so h2 φ) φk) φh + mX ν (so h1 φ) φ') u + mX ν (mX ν (so h1 φ) φh)
        uk) + (mX ν (mX ν (so h1 φ) φk) uh + mX ν (so h φ) u'))) z =
      (((P2 (φ z) * φk z * φh z + P1 (φ z) * φ' z) * (w z + χ - μ z) +
          P1 (φ z) * φh z * (wk z - μk z)) +
        (P1 (φ z) * φk z * (wh z - μh z) + P (φ z) * (w' z - μ' z))) -
      (((h2 (φ z) * φk z * φh z + h1 (φ z) * φ' z) * u z + h1 (φ z) * φh z * uk z) +
        (h1 (φ z) * φk z * uh z + h (φ z) * u' z)) ∧
    (μ' + χ • w' + χ ^ 2 • φ' - (mX ν (mX ν (so G2 φ) φk) φh + mX ν (so G1 φ) φ')) z =
      μ' z + χ * w' z + χ ^ 2 * φ' z - (G2 (φ z) * φk z * φh z + G1 (φ z) * φ' z) ∧
    (-((mX ν (mX ν (mX ν (so P2 φ) φk) φh + mX ν (so P1 φ) φ') co +
          mX ν (mX ν (so P1 φ) φh) (wk - μk)) +
        (mX ν (mX ν (so P1 φ) φk) (wh - μh) + mX ν (so P φ) (w' - μ'))) + v') z =
      -(((P2 (φ z) * φk z * φh z + P1 (φ z) * φ' z) * (w z + χ - μ z) +
          P1 (φ z) * φh z * (wk z - μk z)) +
        (P1 (φ z) * φk z * (wh z - μh z) + P (φ z) * (w' z - μ' z))) + v' z := by
  have a := gen_coe P P1 P2 φ φk φh φ' co (wk - μk) (wh - μh) (w' - μ')
  have b := gen_coe h h1 h2 φ φk φh φ' u uk uh u'
  have d := gen_coe2 G1 G2 φ φk φh μ' w' φ' χ
  set A := (mX ν (mX ν (mX ν (so P2 φ) φk) φh + mX ν (so P1 φ) φ') co +
          mX ν (mX ν (so P1 φ) φh) (wk - μk)) +
        (mX ν (mX ν (so P1 φ) φk) (wh - μh) + mX ν (so P φ) (w' - μ'))
  set B := (mX ν (mX ν (mX ν (so h2 φ) φk) φh + mX ν (so h1 φ) φ') u + mX ν (mX ν (so h1 φ) φh)
        uk) + (mX ν (mX ν (so h1 φ) φk) uh + mX ν (so h φ) u')
  filter_upwards [a, b, d, gen_coe3 A B v', hco, Lp.coeFn_sub wk μk, Lp.coeFn_sub wh μh,
    Lp.coeFn_sub w' μ'] with z a b d e g1 g2 g3 g4
  rw [g1, g2, g3, g4] at a
  simp only [Pi.sub_apply] at a
  exact ⟨e.1.trans (by rw [a, b]), d, e.2.trans (by rw [a])⟩

end general

/-- Pointwise form of the second derivative data. -/
private theorem d2N_formula (c : Co M) (p q p' q' : X3 M.Ω M.T × U2 M) :
    ∀ᵐ z ∂(νQ M), (d2N c p q p' q').1 z =
        (((c.P2 (p.1.2.1 z) * p'.1.2.1 z * q.1.2.1 z + c.P1 (p.1.2.1 z) * q'.1.2.1 z) *
          (p.1.2.2 z + M.χ - p.1.1 z) +
          c.P1 (p.1.2.1 z) * q.1.2.1 z * (p'.1.2.2 z - p'.1.1 z)) +
          (c.P1 (p.1.2.1 z) * p'.1.2.1 z * (q.1.2.2 z - q.1.1 z) +
            c.P (p.1.2.1 z) * (q'.1.2.2 z - q'.1.1 z))) -
        (((c.h2 (p.1.2.1 z) * p'.1.2.1 z * q.1.2.1 z + c.h1 (p.1.2.1 z) * q'.1.2.1 z) * p.2.1 z +
          c.h1 (p.1.2.1 z) * q.1.2.1 z * p'.2.1 z) +
          (c.h1 (p.1.2.1 z) * p'.1.2.1 z * q.2.1 z + c.h (p.1.2.1 z) * q'.2.1 z)) ∧
      (d2N c p q p' q').2.1 z = q'.1.1 z + M.χ * q'.1.2.2 z + M.χ ^ 2 * q'.1.2.1 z -
        (c.G2 (p.1.2.1 z) * p'.1.2.1 z * q.1.2.1 z + c.G1 (p.1.2.1 z) * q'.1.2.1 z) ∧
      (d2N c p q p' q').2.2 z =
        -(((c.P2 (p.1.2.1 z) * p'.1.2.1 z * q.1.2.1 z + c.P1 (p.1.2.1 z) * q'.1.2.1 z) *
          (p.1.2.2 z + M.χ - p.1.1 z) +
          c.P1 (p.1.2.1 z) * q.1.2.1 z * (p'.1.2.2 z - p'.1.1 z)) +
          (c.P1 (p.1.2.1 z) * p'.1.2.1 z * (q.1.2.2 z - q.1.1 z) +
            c.P (p.1.2.1 z) * (q'.1.2.2 z - q'.1.1 z))) + q'.2.2 z := by
  have hco : ∀ᵐ z ∂(νQ M), cop M p.1 z = p.1.2.2 z + M.χ - p.1.1 z := by
    filter_upwards [Lp.coeFn_sub (p.1.2.2 + cst (νQ M) M.χ) p.1.1,
      Lp.coeFn_add p.1.2.2 (cst (νQ M) M.χ), cst_coe (ν := νQ M) M.χ] with z a1 a2 a3
    rw [cop, a1, Pi.sub_apply, a2, Pi.add_apply, a3]
  exact gen_all c.P c.P1 c.P2 c.h c.h1 c.h2 c.G1 c.G2 p.1.1 p.1.2.1 p.1.2.2 p.2.1 p'.1.1 p'.1.2.1
    p'.1.2.2 p'.2.1 q.1.1 q.1.2.1 q.1.2.2 q.2.1 q'.1.1 q'.1.2.1 q'.1.2.2 q'.2.1 q'.2.2 (cop M p.1)
    M.χ hco

/-- The compactness instance for the closure of the domain. -/
private theorem compact_closure (hM : M.Assumptions) : CompactSpace (closure M.Ω) :=
  isCompact_iff_compactSpace.1 hM.domain.isBounded.isCompact_closure

private theorem top_bound {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : MemLp f ⊤ ν) :
    ∀ᵐ x ∂ν, |f x| ≤ ‖hf.toLp f‖ := by
  filter_upwards [linf_ae_le (hf.toLp f), hf.coeFn_toLp] with x h1 h2
  rwa [h2] at h1

/-- **The analytic data of a model exist.** -/
private theorem exists_Cx [CompactSpace (closure M.Ω)] (hM : M.Assumptions) : Nonempty (Cx M) := by
  have hopen := isOpen_smoothDomain hM.domain
  obtain ⟨S⟩ := exists_NS hM.domain
  obtain ⟨𝒦, h𝒦⟩ := exists_KK hM.domain S hM.T_pos hM.α_pos hM.β_pos M.χ
  have hini : Ini M.Ω M.μ₀ M.φ₀ (fun x => M.σ₀ x - M.χ * M.φ₀ x) := by
    obtain ⟨V₂, L, hV₂, hL⟩ := exists_VV_of_H2 hM.domain hM.φ₀_memW0
    have h1 : ∀ {f : E 3 → ℝ}, MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On M.Ω f →
        ∃ V : VV M.Ω, io M.Ω V =ᵐ[volume.restrict M.Ω] f := fun hf => by
      choose D hD hw using hf.2
      obtain ⟨V, hV, -⟩ := exists_VV_of_H1 hM.domain hf.1 hD hw
      exact ⟨V, hV⟩
    obtain ⟨V₁, hV₁⟩ := h1 hM.μ₀_memH1
    obtain ⟨V₃, hV₃⟩ := h1 hM.σ₀_memH1
    refine ⟨⟨V₁, hV₁⟩, ⟨V₃ - M.χ • V₂, ?_⟩, ⟨V₂, L, hV₂, hL⟩, ?_⟩
    · rw [map_sub, map_smul]
      filter_upwards [Lp.coeFn_sub (io M.Ω V₃) (M.χ • io M.Ω V₂), Lp.coeFn_smul M.χ (io M.Ω V₂),
        hV₂, hV₃] with x a1 a2 a3 a4
      rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, a4]; rfl
    · obtain ⟨k₂, -, k₁, -, h20, h10, hr⟩ := phase_range hM
      have b1 := top_bound hM.μ₀_bdd
      have b3 := top_bound hM.σ₀_bdd
      set n₁ := ‖hM.μ₀_bdd.toLp M.μ₀‖
      set n₃ := ‖hM.σ₀_bdd.toLp M.σ₀‖
      have hn₁ : 0 ≤ n₁ := norm_nonneg _
      have hn₃ : 0 ≤ n₃ := norm_nonneg _
      have hχ := hM.χ_pos.le
      refine ⟨n₁ + n₃ + (1 + M.χ) * (k₁ - k₂), ?_⟩
      filter_upwards [b1, b3, ae_restrict_mem hopen.measurableSet] with x c1 c3 hx
      have hφ : |M.φ₀ x| ≤ k₁ - k₂ := by
        have := hr x (subset_closure hx)
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      have hD : 0 ≤ k₁ - k₂ := by linarith
      have hχD : 0 ≤ M.χ * (k₁ - k₂) := by positivity
      refine ⟨by linarith, by linarith, ?_⟩
      have t1 := abs_sub (M.σ₀ x) (M.χ * M.φ₀ x)
      rw [abs_mul, abs_of_nonneg hχ] at t1
      have t2 := mul_le_mul_of_nonneg_left hφ hχ
      linarith
  obtain ⟨b, hb⟩ := exists_base (χ := M.χ) hM.domain S hM.T_pos hM.α_pos hM.β_pos hini
  exact ⟨⟨hM, S, 𝒦, h𝒦, b, hb, hini⟩⟩

end

/-! ### States in the original variables -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

private theorem cyl_closure (hM : M.Assumptions) :
    closure (cylinder M.Ω M.T) = closure M.Ω ×ˢ Icc 0 M.T := by
  rw [cylinder, closure_prod_eq, closure_Ioo hM.T_pos.ne]

private theorem cyl_compact (hM : M.Assumptions) : IsCompact (closure (cylinder M.Ω M.T)) := by
  rw [cyl_closure hM]; exact hM.domain.isBounded.isCompact_closure.prod isCompact_Icc

private theorem cyl_open (hM : M.Assumptions) : IsOpen (cylinder M.Ω M.T) :=
  (isOpen_smoothDomain hM.domain).prod isOpen_Ioo

private theorem cyl_nonempty (hM : M.Assumptions) : (cylinder M.Ω M.T).Nonempty :=
  hM.domain.isConnected.nonempty.prod (nonempty_Ioo.2 hM.T_pos)

/-- The phase of a state takes values in a compact subinterval. -/
private theorem state_range (hM : M.Assumptions) {φ : E 3 × ℝ → ℝ}
    (h1 : ContinuousOn φ (closure (cylinder M.Ω M.T)))
    (h2 : ∀ z ∈ closure (cylinder M.Ω M.T), φ z ∈ M.interval) :
    ∃ a ∈ M.interval, ∃ b ∈ M.interval, ∀ z ∈ closure (cylinder M.Ω M.T), a ≤ φ z ∧ φ z ≤ b := by
  obtain ⟨x₁, k1, m1⟩ := (cyl_compact hM).exists_isMaxOn (cyl_nonempty hM).closure h1
  obtain ⟨x₂, k2, m2⟩ := (cyl_compact hM).exists_isMinOn (cyl_nonempty hM).closure h1
  exact ⟨φ x₂, h2 _ k2, φ x₁, h2 _ k1, fun z hz => ⟨m2 hz, m1 hz⟩⟩

private theorem ae_Q {P : E 3 × ℝ → Prop} (hM : M.Assumptions)
    (h : ∀ z ∈ closure (cylinder M.Ω M.T), P z) :
    ∀ᵐ z ∂(νQ M), P z := by
  filter_upwards [ae_restrict_mem (cyl_open hM).measurableSet] with z hz
    using h z (subset_closure hz)

variable [CompactSpace (closure M.Ω)]

/-- **States of the original system are the states in the reduced variables.** -/
private theorem state_ae (C : Cx M) (u : U2 M) {μ φ σ : SpaceTime → ℝ}
    (h : M.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ) : μ =ᵐ[νQ M] (Ysol C u).1 ∧
      φ =ᵐ[νQ M] (Ysol C u).2.1 ∧ (fun z => 1 * σ z + -M.χ * φ z) =ᵐ[νQ M] (Ysol C u).2.2 := by
  have hM := C.hM
  obtain ⟨⟨μt, φt, σt, Lμ, Lφ, Lσ, Dμ, Dφ, Dσ, t1, t2, t3, l1, l2, l3, eqs⟩, b1, b3, hc, hr⟩ := h
  obtain ⟨a, ha, b, hb, hab⟩ := state_range hM hc hr
  have w1 := WS_of_parts t1 l1
  have w2 := WS_of_parts t2 l2
  have w3 := (WS_of_parts t3 l3).comb w2 1 (-M.χ)
  have b2 : MemLp φ ⊤ (νQ M) := by
    refine memLp_top_of_bound ((hc.mono subset_closure).aestronglyMeasurable
      (cyl_open hM).measurableSet) (|a| + |b|) ?_
    filter_upwards [ae_Q hM hab] with z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  have b3' : MemLp (fun z => 1 * σ z + -M.χ * φ z) ⊤ (νQ M) :=
    (b3.const_mul 1).add (b2.const_mul (-M.χ))
  set Y : X3 M.Ω M.T := (b1.toLp μ, b2.toLp φ, b3'.toLp _) with hY
  have e1 : (Y.1 : E 3 × ℝ → ℝ) =ᵐ[νQ M] μ := b1.coeFn_toLp
  have e2 : (Y.2.1 : E 3 × ℝ → ℝ) =ᵐ[νQ M] φ := b2.coeFn_toLp
  have e3 : (Y.2.2 : E 3 × ℝ → ℝ) =ᵐ[νQ M] fun z => 1 * σ z + -M.χ * φ z := b3'.coeFn_toLp
  have hS : SolF M u.1 u.2 Y := by
    refine ⟨⟨a, ha, b, hb, ?_⟩, ?_⟩
    · filter_upwards [e2, ae_Q hM hab] with z c1 c2; rw [c1]; exact c2
    · refine ⟨μt, φt, _, Lμ, Lφ, _, _, _, _, w1.congr e1.symm EventuallyEq.rfl,
        w2.congr e2.symm EventuallyEq.rfl, w3.congr e3.symm (ae_of_all _ fun x => ?_), ?_⟩
      · simp only; ring
      · have eqs' : ∀ᵐ z ∂(νQ M), _ := eqs
        filter_upwards [eqs', e1, e2, e3] with z ⟨q1, q2, q3⟩ c1 c2 c3
        simp only [Model.coupling] at q1 q2 q3
        simp only [n1, n2, n3, c1, c2, c3, id]
        refine ⟨by linear_combination q1, by linear_combination q2, by linear_combination q3⟩
  have hYs := SolF_unique C hS (Ysol_spec C u)
  rw [← hYs]
  exact ⟨e1.symm, e2.symm, e3.symm⟩

/-- **The reduced states give states of the original system.** -/
private theorem Y_state (C : Cx M) (u : U2 M) : ∃ μ φ σ : SpaceTime → ℝ,
    M.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ ∧ (Ysol C u).1 =ᵐ[νQ M] μ ∧ (Ysol C u).2.1 =ᵐ[νQ M] φ ∧
      (fun z => (Ysol C u).2.2 z + M.χ * (Ysol C u).2.1 z) =ᵐ[νQ M] σ := by
  have hM := C.hM
  set Y := Ysol C u with hY
  obtain ⟨⟨a, ha, b, hb, hab⟩, hFS⟩ := Ysol_spec C u
  rw [← hY] at hab hFS
  -- bounded sources, to apply the continuity theorem
  obtain ⟨c, _, _, _, _, _, _, _, _, _, _, _, _, hloc⟩ := local_data C u
  have hfix := hloc.self_of_nhds.1
  rw [← hY] at hfix
  have hFS' := (FS_iff hM.domain C.S hM.T_pos hM.α_pos hM.β_pos C.h𝒦 C.hb _ _).2 hfix
  obtain ⟨Ψ, hΨc, hΨe⟩ := FS_cont hM.domain C.S hM.T_pos hM.β_pos C.ini hM.φ₀_continuousOn hFS'
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, w1, w2, w3, eqs⟩ := hFS
  have w2' := w2.congr hΨe.symm EventuallyEq.rfl
  have w4 := w3.comb w2' 1 M.χ
  -- values of the continuous representative
  have hval : ∀ z ∈ closure (cylinder M.Ω M.T), Ψ z ∈ Icc a b := by
    have h1 : (fun z => max a (min b (Ψ z))) =ᵐ[νQ M] Ψ := by
      filter_upwards [hΨe, hab] with z c1 c2
      rw [c1]; exact pj_eq c2
    have hc1 : ContinuousOn (fun z => max a (min b (Ψ z))) (closure (cylinder M.Ω M.T)) := by
      fun_prop
    have h2 : EqOn (fun z => max a (min b (Ψ z))) Ψ (cylinder M.Ω M.T) :=
      Measure.eqOn_open_of_ae_eq h1 (cyl_open hM) (hc1.mono subset_closure)
        (hΨc.mono subset_closure)
    have h3 := h2.of_subset_closure hc1 hΨc subset_closure subset_rfl
    have hne : a ≤ b := by
      have hne' : (νQ M) ≠ 0 := by
        intro h0
        have := (cyl_open hM).measure_pos volume (cyl_nonempty hM)
        rw [Measure.restrict_eq_zero] at h0
        exact this.ne' h0
      have := ae_neBot.2 hne'
      obtain ⟨z, hz⟩ := hab.exists
      exact hz.1.trans hz.2
    intro z hz
    rw [← h3 hz]; exact pj_mem hne (Ψ z)
  have hsub := icc_sub ha hb
  refine ⟨Y.1, Ψ, fun z => 1 * Y.2.2 z + M.χ * Ψ z, ⟨⟨μt, φt, _, Lμ, Lφ, _, fun i z => gμ z i,
    fun i z => gφ z i, fun i z => ((1 : ℝ) • gw z + M.χ • gφ z) i, w1.time, w2'.time,
    (w4.congr EventuallyEq.rfl
      (ae_of_all _ fun x => ?_)).time, w1.lap, w2'.lap, w4.lap, ?_⟩, Lp.memLp _, ?_, hΨc,
      fun z hz => hsub (hval z hz)⟩, EventuallyEq.rfl, hΨe.symm, ?_⟩
  · simp only; ring
  · have eqs' : ∀ᵐ z ∂(νQ M), _ := eqs
    have : ∀ᵐ z ∂(νQ M), M.α * μt z + φt z - Lμ z = M.P (Ψ z) * M.coupling (Y.1 z) (Ψ z)
          (1 * Y.2.2 z + M.χ * Ψ z) - M.h (Ψ z) * u.1 z ∧
        M.β * φt z - Lφ z + deriv M.F (Ψ z) = Y.1 z + M.χ * (1 * Y.2.2 z + M.χ * Ψ z) ∧
        (1 * wt z + M.χ * φt z) - (1 * Lw z + M.χ * Lφ z) = -M.χ * Lφ z - M.P (Ψ z) *
          M.coupling (Y.1 z) (Ψ z) (1 * Y.2.2 z + M.χ * Ψ z) + u.2 z := by
      filter_upwards [eqs', hΨe] with z ⟨q1, q2, q3⟩ c2
      simp only [n1, n2, n3, id] at q1 q2 q3
      simp only [Model.coupling, c2]
      exact ⟨by linear_combination q1, by linear_combination q2, by linear_combination q3⟩
    exact this
  · have m1 : MemLp Ψ ⊤ (νQ M) := (Lp.memLp Y.2.1).ae_eq hΨe.symm
    exact ((Lp.memLp Y.2.2).const_mul 1).add (m1.const_mul M.χ)
  · filter_upwards [hΨe] with z c2
    rw [c2]; ring

end

/-! ### Linear systems around a state -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model}

/-- First source of the linear system around a state, in reduced variables. -/
private noncomputable def s1 (M : Model) (ū : Control) (μb φb σb f₁ μ φ w : SpaceTime → ℝ)
    (z : SpaceTime) : ℝ :=
  M.P (φb z) * (w z - μ z) + deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * φ z -
    deriv M.h (φb z) * ū.1 z * φ z + f₁ z

/-- Second source of the linear system around a state, in reduced variables. -/
private noncomputable def s2 (M : Model) (φb f₂ μ φ w : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  μ z + M.χ * w z + M.χ ^ 2 * φ z - iteratedDeriv 2 M.F (φb z) * φ z + f₂ z

/-- Third source of the linear system around a state, in reduced variables. -/
private noncomputable def s3 (M : Model) (μb φb σb f₃ μ φ w : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  -(M.P (φb z) * (w z - μ z)) - deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * φ z + f₃ z

/-- The linear system of the model in reduced variables. -/
private theorem aux_LS {ū : Control} {μb φb σb f₁ f₂ f₃ μ φ σ : SpaceTime → ℝ}
    (h : M.IsAuxLinearSolution ū μb φb σb f₁ f₂ f₃ μ φ σ) :
    LS M.Ω M.T M.α M.β M.χ (s1 M ū μb φb σb f₁ μ φ (fun z => 1 * σ z + -M.χ * φ z))
      (s2 M φb f₂ μ φ (fun z => 1 * σ z + -M.χ * φ z))
      (s3 M μb φb σb f₃ μ φ (fun z => 1 * σ z + -M.χ * φ z)) μ φ
      (fun z => 1 * σ z + -M.χ * φ z) := by
  obtain ⟨μt, φt, σt, Lμ, Lφ, Lσ, Dμ, Dφ, Dσ, t1, t2, t3, l1, l2, l3, eqs⟩ := h
  have w1 := WS_of_parts t1 l1
  have w2 := WS_of_parts t2 l2
  have w3 := (WS_of_parts t3 l3).comb w2 1 (-M.χ)
  have e0 : (fun x : E 3 => 1 * (0 : E 3 → ℝ) x + -M.χ * (0 : E 3 → ℝ) x) = 0 := by ext x; simp
  rw [e0] at w3
  refine ⟨μt, φt, _, Lμ, Lφ, _, _, _, _, w1, w2, w3, ?_⟩
  have eqs' : ∀ᵐ z ∂(νQ M), _ := eqs
  filter_upwards [eqs'] with z ⟨q1, q2, q3⟩
  simp only [s1, s2, s3]
  exact ⟨by linear_combination q1, by linear_combination q2, by linear_combination q3⟩

/-- The converse passage to the original variables. -/
private theorem LS_aux {ū : Control} {μb φb σb f₁ f₂ f₃ μ φ w g₁ g₂ g₃ : SpaceTime → ℝ}
    (h : LS M.Ω M.T M.α M.β M.χ g₁ g₂ g₃ μ φ w) (e1 : g₁ =ᵐ[νQ M] s1 M ū μb φb σb f₁ μ φ w)
    (e2 : g₂ =ᵐ[νQ M] s2 M φb f₂ μ φ w) (e3 : g₃ =ᵐ[νQ M] s3 M μb φb σb f₃ μ φ w) :
    M.IsAuxLinearSolution ū μb φb σb f₁ f₂ f₃ μ φ (fun z => 1 * w z + M.χ * φ z) := by
  obtain ⟨μt, φt, wt, Lμ, Lφ, Lw, gμ, gφ, gw, w1, w2, w3, eqs⟩ := h
  have w4 := w3.comb w2 1 M.χ
  have e0 : (fun x : E 3 => 1 * (0 : E 3 → ℝ) x + M.χ * (0 : E 3 → ℝ) x) = 0 := by ext x; simp
  rw [e0] at w4
  refine ⟨μt, φt, _, Lμ, Lφ, _, fun i z => gμ z i, fun i z => gφ z i,
    fun i z => ((1 : ℝ) • gw z + M.χ • gφ z) i, w1.time, w2.time, w4.time, w1.lap, w2.lap,
    w4.lap, ?_⟩
  have : ∀ᵐ z ∂(νQ M), M.α * μt z + φt z - Lμ z =
      M.P (φb z) * ((1 * w z + M.χ * φ z) - M.χ * φ z - μ z) +
          deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * φ z -
            deriv M.h (φb z) * ū.1 z * φ z + f₁ z ∧
        M.β * φt z - Lφ z - μ z = M.χ * (1 * w z + M.χ * φ z) -
          iteratedDeriv 2 M.F (φb z) * φ z + f₂ z ∧
        (1 * wt z + M.χ * φt z) - (1 * Lw z + M.χ * Lφ z) + M.χ * Lφ z =
          -(M.P (φb z) * ((1 * w z + M.χ * φ z) - M.χ * φ z - μ z)) -
          deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z) * φ z + f₃ z := by
    filter_upwards [eqs, e1, e2, e3] with z ⟨q1, q2, q3⟩ c1 c2 c3
    rw [c1] at q1
    rw [c2] at q2
    rw [c3] at q3
    simp only [s1, s2, s3] at q1 q2 q3
    exact ⟨by linear_combination q1, by linear_combination q2, by linear_combination q3⟩
  exact this

/-- Bounded coefficients around a state. -/
private def BC (M : Model) (ū : Control) (μb φb σb : SpaceTime → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ z ∂(νQ M), |M.P (φb z)| ≤ K ∧
    |deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z)| ≤ K ∧ |deriv M.h (φb z) * ū.1 z| ≤ K ∧
    |iteratedDeriv 2 M.F (φb z)| ≤ K

private theorem deriv_bdd {f : ℝ → ℝ} (h : ∀ k ≤ 3, ∃ C : ℝ, ∀ r, |iteratedDeriv k f r| ≤ C) :
    ∃ C, 0 ≤ C ∧ ∀ r, |deriv f r| ≤ C := by
  obtain ⟨C, hC⟩ := h 1 (by norm_num)
  simp only [iteratedDeriv_one] at hC
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

section
variable [CompactSpace (closure M.Ω)]

omit [CompactSpace (closure M.Ω)] in
private theorem state_BC (hM : M.Assumptions) (u : U2 M) {μb φb σb : SpaceTime → ℝ}
    (h : M.IsStateSolution (⇑u.1, ⇑u.2) μb φb σb) : BC M (⇑u.1, ⇑u.2) μb φb σb := by
  obtain ⟨-, b1, b3, hc, hr⟩ := h
  obtain ⟨a, ha, b, hb, hab⟩ := state_range hM hc hr
  obtain ⟨Cp, hCp, hP⟩ := P_bdd hM
  obtain ⟨C1, hC1, hP1⟩ := deriv_bdd hM.P_bounded
  obtain ⟨C2, hC2, hh1⟩ := deriv_bdd hM.h_bounded
  have hF : ContDiffOn ℝ 3 (deriv (deriv M.F)) M.interval :=
    (dF_contDiffOn hM).deriv_of_isOpen (int_isOpen M) (by norm_num)
  obtain ⟨C3, hC3⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hF.continuousOn.mono (icc_sub ha hb))
  have t1 := top_bound b1
  have t3 := top_bound b3
  set m1 := ‖b1.toLp μb‖
  set m3 := ‖b3.toLp σb‖
  have hm1 : 0 ≤ m1 := norm_nonneg _
  have hm3 : 0 ≤ m3 := norm_nonneg _
  have hχ := hM.χ_pos.le
  set D := |a| + |b| with hD
  have hD0 : 0 ≤ D := by positivity
  set Cc := m3 + M.χ * (1 + D) + m1 with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨Cp + C1 * Cc + C2 * ‖u.1‖ + |C3|, by positivity, ?_⟩
  have t1' : ∀ᵐ z ∂(νQ M), |μb z| ≤ m1 := t1
  have t3' : ∀ᵐ z ∂(νQ M), |σb z| ≤ m3 := t3
  filter_upwards [t1', t3', ae_Q hM hab, linf_ae_le u.1] with z c1 c3 c2 c4
  have hφ : |φb z| ≤ D := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b, c2.1, c2.2]
  have hco : |M.coupling (μb z) (φb z) (σb z)| ≤ Cc := by
    rw [Model.coupling]
    have e1 := abs_sub (σb z + M.χ * (1 - φb z)) (μb z)
    have e2 := abs_add_le (σb z) (M.χ * (1 - φb z))
    have e3 := abs_sub 1 (φb z)
    rw [abs_mul, abs_of_nonneg hχ] at e2
    rw [abs_one] at e3
    have e4 := mul_le_mul_of_nonneg_left (e3.trans (by linarith : 1 + |φb z| ≤ 1 + D)) hχ
    linarith
  have p1 : 0 ≤ C1 * Cc := by positivity
  have p2 : 0 ≤ C2 * ‖u.1‖ := by positivity
  have p3 := abs_nonneg C3
  refine ⟨by linarith [hP (φb z)], ?_, ?_, ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (hP1 (φb z)) hco (abs_nonneg _) hC1
    linarith
  · rw [abs_mul]
    have := mul_le_mul (hh1 (φb z)) c4 (abs_nonneg _) hC2
    linarith
  · rw [F_iter2]
    have : |deriv (deriv M.F) (φb z)| ≤ C3 := hC3 _ c2
    linarith [le_abs_self C3]

/-- **Uniqueness for the linear systems around a state.** -/
private theorem aux_unique (C : Cx M) {ū : Control}
    {μb φb σb f₁ f₂ f₃ μ φ σ μ' φ' σ' : SpaceTime → ℝ}
    (hB : BC M ū μb φb σb) (h : M.IsAuxLinearSolution ū μb φb σb f₁ f₂ f₃ μ φ σ)
    (h' : M.IsAuxLinearSolution ū μb φb σb f₁ f₂ f₃ μ' φ' σ') :
    μ =ᵐ[νQ M] μ' ∧ φ =ᵐ[νQ M] φ' ∧ σ =ᵐ[νQ M] σ' := by
  have hM := C.hM
  obtain ⟨K, hK, hKb⟩ := hB
  have h1 := aux_LS h
  have h2 := aux_LS h'
  have h3 := h1.comb h2 1 (-1)
  have hχ := hM.χ_pos.le
  -- the sources are square integrable
  have hmem : ∀ {g₁ g₂ g₃ a b c : E 3 × ℝ → ℝ}, LS M.Ω M.T M.α M.β M.χ g₁ g₂ g₃ a b c →
      MemLp g₁ 2 (νQ M) ∧ MemLp g₂ 2 (νQ M) ∧ MemLp g₃ 2 (νQ M) := fun h => FS.mem (h : FS _ _ _ _ _
        0 0 0 _ _ _ _ _ _)
  obtain ⟨m1, m2, m3⟩ := hmem h3
  obtain ⟨z1, z2, z3⟩ := LS_zero hM.domain C.S hM.T_pos hM.α_pos hM.β_pos h3 m1 m2 m3
    (C := 3 * K + (1 + M.χ + M.χ ^ 2)) (by positivity) (by
      filter_upwards [hKb] with z ⟨b1, b2, b3, b4⟩
      set P0 := M.P (φb z)
      set P1 := deriv M.P (φb z) * M.coupling (μb z) (φb z) (σb z)
      set H1 := deriv M.h (φb z) * ū.1 z
      set F2 := iteratedDeriv 2 M.F (φb z)
      set dμ := 1 * μ z + -1 * μ' z with hdμ
      set dφ := 1 * φ z + -1 * φ' z with hdφ
      set dw := 1 * (1 * σ z + -M.χ * φ z) + -1 * (1 * σ' z + -M.χ * φ' z) with hdw
      have x1 := abs_nonneg dμ
      have x2 := abs_nonneg dφ
      have x3 := abs_nonneg dw
      have s0 : 0 ≤ |dμ| + |dφ| + |dw| := by positivity
      have q1 : |P0 * (dw - dμ)| ≤ K * (|dμ| + |dφ| + |dw|) := by
        rw [abs_mul]
        exact mul_le_mul b1 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hK
      have q2 : |P1 * dφ| ≤ K * (|dμ| + |dφ| + |dw|) := by
        rw [abs_mul]; exact mul_le_mul b2 (by linarith) x2 hK
      have q3 : |H1 * dφ| ≤ K * (|dμ| + |dφ| + |dw|) := by
        rw [abs_mul]; exact mul_le_mul b3 (by linarith) x2 hK
      have q4 : |F2 * dφ| ≤ K * (|dμ| + |dφ| + |dw|) := by
        rw [abs_mul]; exact mul_le_mul b4 (by linarith) x2 hK
      have q5 : |M.χ * dw| ≤ M.χ * (|dμ| + |dφ| + |dw|) := by
        rw [abs_mul, abs_of_nonneg hχ]; exact mul_le_mul_of_nonneg_left (by linarith) hχ
      have q6 : |M.χ ^ 2 * dφ| ≤ M.χ ^ 2 * (|dμ| + |dφ| + |dw|) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have u1 : 0 ≤ K * (|dμ| + |dφ| + |dw|) := by positivity
      have u2 : 0 ≤ (1 + M.χ + M.χ ^ 2) * (|dμ| + |dφ| + |dw|) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · have e : 1 * s1 M ū μb φb σb f₁ μ φ (fun z => 1 * σ z + -M.χ * φ z) z +
            -1 * s1 M ū μb φb σb f₁ μ' φ' (fun z => 1 * σ' z + -M.χ * φ' z) z =
            P0 * (dw - dμ) + P1 * dφ - H1 * dφ := by
          simp only [s1, hdμ, hdφ, hdw]; ring
        rw [e]
        have w1 := abs_sub (P0 * (dw - dμ) + P1 * dφ) (H1 * dφ)
        have w2 := abs_add_le (P0 * (dw - dμ)) (P1 * dφ)
        linarith
      · have e : 1 * s2 M φb f₂ μ φ (fun z => 1 * σ z + -M.χ * φ z) z +
            -1 * s2 M φb f₂ μ' φ' (fun z => 1 * σ' z + -M.χ * φ' z) z =
            dμ + M.χ * dw + M.χ ^ 2 * dφ - F2 * dφ := by
          simp only [s2, hdμ, hdφ, hdw]; ring
        rw [e]
        have w1 := abs_sub (dμ + M.χ * dw + M.χ ^ 2 * dφ) (F2 * dφ)
        have w2 := abs_add_le (dμ + M.χ * dw) (M.χ ^ 2 * dφ)
        have w3 := abs_add_le dμ (M.χ * dw)
        linarith
      · have e : 1 * s3 M μb φb σb f₃ μ φ (fun z => 1 * σ z + -M.χ * φ z) z +
            -1 * s3 M μb φb σb f₃ μ' φ' (fun z => 1 * σ' z + -M.χ * φ' z) z =
            -(P0 * (dw - dμ)) - P1 * dφ := by
          simp only [s3, hdμ, hdφ, hdw]; ring
        rw [e]
        have w1 := abs_sub (-(P0 * (dw - dμ))) (P1 * dφ)
        rw [abs_neg] at w1
        linarith)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [z1] with z a1; linarith
  · filter_upwards [z2] with z a1; linarith
  · filter_upwards [z2, z3] with z a1 a2; linear_combination a2 + M.χ * a1

end

end

/-! ### The control-to-state map -/

section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

variable {M : Model} [CompactSpace (closure M.Ω)]

/-- Pointwise relations between a state, its reduced variables and the local coefficients. -/
private theorem coef_ae (C : Cx M) (c : Co M) (ū : U2 M) {a b : ℝ} {μb φb σb : SpaceTime → ℝ}
    (hs : M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb) (hG : ∀ r ∈ Icc a b, c.G r = deriv M.F r)
    (g1 : ⇑c.G1 = deriv c.G) (g2 : ⇑c.G2 = deriv (deriv c.G))
    (hab : ∀ᵐ z ∂(νQ M), a < (Ysol C ū).2.1 z ∧ (Ysol C ū).2.1 z < b) :
    ∀ᵐ z ∂(νQ M), (Ysol C ū).1 z = μb z ∧ (Ysol C ū).2.1 z = φb z ∧
      (Ysol C ū).2.2 z = σb z - M.χ * φb z ∧ c.G1 (φb z) = iteratedDeriv 2 M.F (φb z) ∧
      c.G2 (φb z) = iteratedDeriv 3 M.F (φb z) := by
  obtain ⟨s1, s2, s3⟩ := state_ae C ū hs
  filter_upwards [s1, s2, s3, hab] with z q1 q2 q3 q4
  rw [← q2] at q4
  have e : ∀ r ∈ Ioo a b, c.G =ᶠ[𝓝 r] deriv M.F := fun r hr => by
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with x hx using hG x hx
  refine ⟨q1.symm, q2.symm, ?_, ?_, ?_⟩
  · rw [← q3]; ring
  · rw [F_iter2, g1]; exact (e _ q4).deriv_eq
  · rw [F_iter3, g2]
    refine EventuallyEq.deriv_eq ?_
    exact (e _ q4).deriv

/-- The derivative of the reduced solution map solves the linearized system. -/
private theorem lin_first (C : Cx M) (ū k : U2 M) {μb φb σb : SpaceTime → ℝ}
    (hs : M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb) :
    M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) (fderiv ℝ (Ysol C) ū k).1
      (fderiv ℝ (Ysol C) ū k).2.1
      (fun z => 1 * (fderiv ℝ (Ysol C) ū k).2.2 z + M.χ * (fderiv ℝ (Ysol C) ū k).2.1 z) := by
  obtain ⟨c, a, -, b, -, hG, p1, -, h1, -, g1, g2, -, hloc⟩ := local_data C ū
  have hfix := hloc.mono fun u hu => hu.1
  have hae := coef_ae C c ū hs hG g1 g2 hloc.self_of_nhds.2
  have hD := first_deriv C c hfix k
  set D := fderiv ℝ (Ysol C) ū k
  set f := dN c (Ysol C ū, ū) (D, k) with hf
  have hL : LS M.Ω M.T M.α M.β M.χ f.1 f.2.1 f.2.2 D.1 D.2.1 D.2.2 := by
    have := C.h𝒦 f
    rw [← hD] at this
    exact this
  have hform := dN_formula c (Ysol C ū, ū) (D, k)
  rw [← hf] at hform
  refine LS_aux hL ?_ ?_ ?_
  · filter_upwards [hform, hae] with z ⟨t1, _, _⟩ ⟨r1, r2, r3, _, _⟩
    rw [t1]
    simp only [s1, r1, r2, r3, p1, h1, c.eP, c.eh, Model.coupling]
    ring
  · filter_upwards [hform, hae] with z ⟨_, t1, _⟩ ⟨_, r2, _, r4, _⟩
    rw [t1]
    simp only [s2, r2, r4, Pi.zero_apply]
    ring
  · filter_upwards [hform, hae] with z ⟨_, _, t1⟩ ⟨r1, r2, r3, _, _⟩
    rw [t1]
    simp only [s3, r1, r2, r3, p1, c.eP, Model.coupling]
    ring

/-- Solutions of the linearized system represent the derivative of the reduced solution map. -/
private theorem lin_unique (C : Cx M) (ū k : U2 M) {μb φb σb η ξ θ : SpaceTime → ℝ}
    (hs : M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb)
    (h : M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) η ξ θ) :
    (fderiv ℝ (Ysol C) ū k).1 =ᵐ[νQ M] η ∧ (fderiv ℝ (Ysol C) ū k).2.1 =ᵐ[νQ M] ξ ∧
      (fun z => 1 * (fderiv ℝ (Ysol C) ū k).2.2 z + M.χ * (fderiv ℝ (Ysol C) ū k).2.1 z)
        =ᵐ[νQ M] θ :=
  aux_unique C (state_BC C.hM ū hs) (lin_first C ū k hs) h

/-- The sources of the equation for the second derivative, first and third components. -/
private theorem second_src13 (C : Cx M) (c : Co M) (ū h k : U2 M) (W : X3 M.Ω M.T)
    {μb φb σb ηh ξh θh ηk ξk θk : SpaceTime → ℝ} (hae : ∀ᵐ z ∂(νQ M), (Ysol C ū).1 z = μb z ∧
      (Ysol C ū).2.1 z = φb z ∧ (Ysol C ū).2.2 z = σb z - M.χ * φb z ∧
      c.G1 (φb z) = iteratedDeriv 2 M.F (φb z) ∧ c.G2 (φb z) = iteratedDeriv 3 M.F (φb z))
    (p1 : ⇑c.P1 = deriv M.P) (p2 : ⇑c.P2 = deriv (deriv M.P)) (h1 : ⇑c.h1 = deriv M.h)
    (h2 : ⇑c.h2 = deriv (deriv M.h)) {Dh Dk : X3 M.Ω M.T}
    (hh : Dh.1 =ᵐ[νQ M] ηh ∧ Dh.2.1 =ᵐ[νQ M] ξh ∧
      (fun z => 1 * Dh.2.2 z + M.χ * Dh.2.1 z) =ᵐ[νQ M] θh)
    (hk : Dk.1 =ᵐ[νQ M] ηk ∧ Dk.2.1 =ᵐ[νQ M] ξk ∧
      (fun z => 1 * Dk.2.2 z + M.χ * Dk.2.1 z) =ᵐ[νQ M] θk) :
    (d2N c (Ysol C ū, ū) (Dh, h) (Dk, k) (W, 0)).1 =ᵐ[νQ M] s1 M (⇑ū.1, ⇑ū.2) μb φb σb
      (fun z => deriv M.P (φb z) * ξk z * (θh z - M.χ * ξh z - ηh z) +
        iteratedDeriv 2 M.P (φb z) * ξk z * ξh z * M.coupling (μb z) (φb z) (σb z) +
        deriv M.P (φb z) * ξh z * (θk z - M.χ * ξk z - ηk z) -
        iteratedDeriv 2 M.h (φb z) * ξk z * ξh z * ū.1 z - deriv M.h (φb z) * ξh z * k.1 z -
        deriv M.h (φb z) * ξk z * h.1 z) W.1 W.2.1 W.2.2 ∧
    (d2N c (Ysol C ū, ū) (Dh, h) (Dk, k) (W, 0)).2.2 =ᵐ[νQ M] s3 M μb φb σb
      (fun z => -(deriv M.P (φb z) * ξk z * (θh z - M.χ * ξh z - ηh z) +
        iteratedDeriv 2 M.P (φb z) * ξk z * ξh z * M.coupling (μb z) (φb z) (σb z) +
        deriv M.P (φb z) * ξh z * (θk z - M.χ * ξk z - ηk z))) W.1 W.2.1 W.2.2 := by
  have hform := d2N_formula c (Ysol C ū, ū) (Dh, h) (Dk, k) (W, 0)
  have h0 : ∀ᵐ z ∂(νQ M), ((0 : U2 M).1 : E 3 × ℝ → ℝ) z = 0 ∧
      ((0 : U2 M).2 : E 3 × ℝ → ℝ) z = 0 := by
    filter_upwards [Lp.coeFn_zero ℝ ⊤ (νQ M)] with z hz using ⟨hz, hz⟩
  have e2 : iteratedDeriv 2 M.P = deriv (deriv M.P) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have e2' : iteratedDeriv 2 M.h = deriv (deriv M.h) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨u1, u2, u3⟩ := hh
  obtain ⟨v1, v2, v3⟩ := hk
  constructor
  · filter_upwards [hform, hae, h0, u1, u2, u3, v1, v2, v3] with z ⟨t1, _, _⟩ ⟨r1, r2, r3, _, _⟩
      ⟨z1, _⟩ a1 a2 a3 b1 b2 b3
    rw [t1]
    simp only [s1, r1, r2, r3, p1, p2, h1, h2, c.eP, c.eh, Model.coupling, e2, e2', z1, ← a1, ← a2,
      ← a3, ← b1, ← b2, ← b3]
    ring
  · filter_upwards [hform, hae, h0, u1, u2, u3, v1, v2, v3] with z ⟨_, _, t1⟩ ⟨r1, r2, r3, _, _⟩
      ⟨_, z2⟩ a1 a2 a3 b1 b2 b3
    rw [t1]
    simp only [s3, r1, r2, r3, p1, p2, c.eP, Model.coupling, e2, z2, ← a1, ← a2,
      ← a3, ← b1, ← b2, ← b3]
    ring

/-- The sources of the equation for the second derivative, second component. -/
private theorem second_src2 (C : Cx M) (c : Co M) (ū h k : U2 M) (W : X3 M.Ω M.T)
    {μb φb σb ξh ξk : SpaceTime → ℝ} (hae : ∀ᵐ z ∂(νQ M), (Ysol C ū).1 z = μb z ∧
      (Ysol C ū).2.1 z = φb z ∧ (Ysol C ū).2.2 z = σb z - M.χ * φb z ∧
      c.G1 (φb z) = iteratedDeriv 2 M.F (φb z) ∧ c.G2 (φb z) = iteratedDeriv 3 M.F (φb z))
    {Dh Dk : X3 M.Ω M.T} (hh : Dh.2.1 =ᵐ[νQ M] ξh) (hk : Dk.2.1 =ᵐ[νQ M] ξk) :
    (d2N c (Ysol C ū, ū) (Dh, h) (Dk, k) (W, 0)).2.1 =ᵐ[νQ M] s2 M φb
      (fun z => -(iteratedDeriv 3 M.F (φb z) * ξh z * ξk z)) W.1 W.2.1 W.2.2 := by
  filter_upwards [d2N_formula c (Ysol C ū, ū) (Dh, h) (Dk, k) (W, 0), hae, hh, hk] with
    z ⟨_, t1, _⟩ ⟨_, r2, _, r4, r5⟩ a2 b2
  rw [t1]
  simp only [s2, r2, r4, r5, ← a2, ← b2]
  ring

/-- The second derivative of the reduced solution map solves the bilinearized system. -/
private theorem lin_second (C : Cx M) (ū h k : U2 M) {μb φb σb ηh ξh θh ηk ξk θk : SpaceTime → ℝ}
    (hs : M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb)
    (hh : M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑h.1, ⇑h.2) ηh ξh θh)
    (hk : M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) ηk ξk θk) :
    M.IsBilinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑h.1, ⇑h.2) (⇑k.1, ⇑k.2) ηh ξh θh ηk ξk θk
      (fderiv ℝ (fderiv ℝ (Ysol C)) ū k h).1 (fderiv ℝ (fderiv ℝ (Ysol C)) ū k h).2.1
      (fun z => 1 * (fderiv ℝ (fderiv ℝ (Ysol C)) ū k h).2.2 z +
        M.χ * (fderiv ℝ (fderiv ℝ (Ysol C)) ū k h).2.1 z) := by
  obtain ⟨c, a, -, b, -, hG, p1, p2, h1, h2, g1, g2, -, hloc⟩ := local_data C ū
  have hfix := hloc.mono fun u hu => hu.1
  have hae := coef_ae C c ū hs hG g1 g2 hloc.self_of_nhds.2
  have hD := second_deriv C c hfix h k
  have hu := lin_unique C ū h hs hh
  have hv := lin_unique C ū k hs hk
  generalize fderiv ℝ (fderiv ℝ (Ysol C)) ū k h = W at hD ⊢
  generalize fderiv ℝ (Ysol C) ū h = Dh at hD hu
  generalize fderiv ℝ (Ysol C) ū k = Dk at hD hv
  have hL := C.h𝒦 (d2N c (Ysol C ū, ū) (Dh, h) (Dk, k) (W, 0))
  rw [← hD] at hL
  have h13 := second_src13 C c ū h k W hae p1 p2 h1 h2 hu hv
  exact LS_aux hL h13.1 (second_src2 C c ū h k W hae hu.2.1 hv.2.1) h13.2

/-- The passage from the reduced variables to the original ones. -/
private noncomputable def Lret (M : Model) : X3 M.Ω M.T →L[ℝ] X3 M.Ω M.T :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) +
        M.χ • (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

omit [CompactSpace (closure M.Ω)] in
private theorem Lret_ae (Y : X3 M.Ω M.T) :
    ((Lret M Y).2.2 : E 3 × ℝ → ℝ) =ᵐ[νQ M] fun z => 1 * Y.2.2 z + M.χ * Y.2.1 z := by
  have e : (Lret M Y).2.2 = Y.2.2 + M.χ • Y.2.1 := rfl
  rw [e]
  filter_upwards [Lp.coeFn_add Y.2.2 (M.χ • Y.2.1), Lp.coeFn_smul M.χ Y.2.1] with z q1 q2
  rw [q1, Pi.add_apply, q2, Pi.smul_apply, smul_eq_mul, one_mul]

private theorem fderiv_S (C : Cx M) (ū k : U2 M) :
    fderiv ℝ (fun u => Lret M (Ysol C u)) ū k = Lret M (fderiv ℝ (Ysol C) ū k) := by
  have hd : DifferentiableAt ℝ (Ysol C) ū :=
    ((Ysol_contDiff C).differentiable (by norm_num)).differentiableAt
  have := ((Lret M).hasFDerivAt.comp ū hd.hasFDerivAt).fderiv
  exact congrArg (fun A : U2 M →L[ℝ] X3 M.Ω M.T => A k) this

private theorem fderiv2_S (C : Cx M) (ū h k : U2 M) :
    fderiv ℝ (fderiv ℝ (fun u => Lret M (Ysol C u))) ū k h =
      Lret M (fderiv ℝ (fderiv ℝ (Ysol C)) ū k h) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (Ysol C)) ū := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (Ysol C)) := (Ysol_contDiff C).fderiv_right (by norm_num)
    exact (h1.differentiable (by norm_num)).differentiableAt
  have e : fderiv ℝ (fun u => Lret M (Ysol C u)) =
      fun u => (Lret M).comp (fderiv ℝ (Ysol C) u) := by
    funext u
    exact ContinuousLinearMap.ext fun k => fderiv_S C u k
  rw [e]
  have h2 := ((ContinuousLinearMap.compL ℝ (U2 M) (X3 M.Ω M.T) (X3 M.Ω M.T)
    (Lret M)).hasFDerivAt.comp ū hd.hasFDerivAt).fderiv
  exact congrArg (fun A : U2 M →L[ℝ] U2 M →L[ℝ] X3 M.Ω M.T => A k h) h2

/-- The first derivative of the control-to-state map. -/
private theorem fst_repr (C : Cx M) (ū k : U2 M) {μb φb σb η ξ θ : SpaceTime → ℝ}
    (hs : M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb)
    (h : M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) η ξ θ) :
    (fderiv ℝ (fun u => Lret M (Ysol C u)) ū k).1 =ᵐ[νQ M] η ∧
      (fderiv ℝ (fun u => Lret M (Ysol C u)) ū k).2.1 =ᵐ[νQ M] ξ ∧
      (fderiv ℝ (fun u => Lret M (Ysol C u)) ū k).2.2 =ᵐ[νQ M] θ := by
  obtain ⟨e1, e2, e3⟩ := lin_unique C ū k hs h
  rw [fderiv_S C ū k]
  exact ⟨e1, e2, (Lret_ae _).trans e3⟩

/-- The second derivative of the control-to-state map. -/
private theorem snd_repr (C : Cx M) (ū h k : U2 M)
    {μb φb σb ηh ξh θh ηk ξk θk ν ψ ρ : SpaceTime → ℝ}
    (hs : M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb)
    (hh : M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑h.1, ⇑h.2) ηh ξh θh)
    (hk : M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) ηk ξk θk)
    (hl : M.IsBilinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑h.1, ⇑h.2) (⇑k.1, ⇑k.2) ηh ξh θh
      ηk ξk θk ν ψ ρ) :
    (fderiv ℝ (fderiv ℝ (fun u => Lret M (Ysol C u))) ū k h).1 =ᵐ[νQ M] ν ∧
      (fderiv ℝ (fderiv ℝ (fun u => Lret M (Ysol C u))) ū k h).2.1 =ᵐ[νQ M] ψ ∧
      (fderiv ℝ (fderiv ℝ (fun u => Lret M (Ysol C u))) ū k h).2.2 =ᵐ[νQ M] ρ := by
  have h2 := lin_second C ū h k hs hh hk
  rw [fderiv2_S C ū h k]
  generalize fderiv ℝ (fderiv ℝ (Ysol C)) ū k h = W at h2 ⊢
  obtain ⟨e1, e2, e3⟩ := aux_unique C (state_BC C.hM ū hs) h2 hl
  exact ⟨e1, e2, (Lret_ae _).trans e3⟩

/-- The values of the control-to-state map are states. -/
private theorem val_repr (C : Cx M) (u : U2 M) : ∃ μ φ σ : SpaceTime → ℝ,
    M.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ ∧ (Lret M (Ysol C u)).1 =ᵐ[νQ M] μ ∧
      (Lret M (Ysol C u)).2.1 =ᵐ[νQ M] φ ∧ (Lret M (Ysol C u)).2.2 =ᵐ[νQ M] σ := by
  obtain ⟨μ, φ, σ, hs, e1, e2, e3⟩ := Y_state C u
  refine ⟨μ, φ, σ, hs, e1, e2, (Lret_ae _).trans (EventuallyEq.trans ?_ e3)⟩
  exact ae_of_all _ fun z => by simp only [one_mul]

end

open MeasureTheory Set
open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Twice continuously differentiable control-to-state map of the tumour model.** Under
`Model.Assumptions` there is a map `S : L^∞(Q)² → L^∞(Q)³` such that, for every control `u`, `S u`
is (the class of) a strong solution for `u`; `S` is twice continuously Fréchet differentiable;
for every `ū`, every direction `k` and every strong solution `(μ̄, φ̄, σ̄)` for `ū`, the linearized
system in the direction `k` has a solution and every solution of it represents `DS(ū)[k]`; and
for all directions `h, k` with linearized solutions, the bilinearized system has a solution and
every solution of it represents `D²S(ū)[k][h]`.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Lemma 4.1, Theorems 4.4, 4.7
and 4.8 (stated there with values in the space `𝒴` of (4.2), which embeds continuously into
`L^∞(Q)³`). -/
public theorem exists_controlToState_contDiff (M : Model) (hM : M.Assumptions) :
    ∃ S : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q) →
        Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q) ×
          Lp ℝ ⊤ (volume.restrict M.Q),
      (∀ u : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q),
        ∃ μ φ σ : SpaceTime → ℝ, M.IsStateSolution (⇑u.1, ⇑u.2) μ φ σ ∧
        ⇑(S u).1 =ᵐ[volume.restrict M.Q] μ ∧ ⇑(S u).2.1 =ᵐ[volume.restrict M.Q] φ ∧
        ⇑(S u).2.2 =ᵐ[volume.restrict M.Q] σ) ∧
      ContDiff ℝ 2 S ∧
      (∀ ū k : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q),
        ∀ μb φb σb : SpaceTime → ℝ, M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb →
        (∃ η ξ θ : SpaceTime → ℝ,
          M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) η ξ θ) ∧
        ∀ η ξ θ : SpaceTime → ℝ,
          M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) η ξ θ →
            ⇑(fderiv ℝ S ū k).1 =ᵐ[volume.restrict M.Q] η ∧
            ⇑(fderiv ℝ S ū k).2.1 =ᵐ[volume.restrict M.Q] ξ ∧
            ⇑(fderiv ℝ S ū k).2.2 =ᵐ[volume.restrict M.Q] θ) ∧
      ∀ ū h k : Lp ℝ ⊤ (volume.restrict M.Q) × Lp ℝ ⊤ (volume.restrict M.Q),
        ∀ μb φb σb ηh ξh θh ηk ξk θk : SpaceTime → ℝ,
        M.IsStateSolution (⇑ū.1, ⇑ū.2) μb φb σb →
        M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑h.1, ⇑h.2) ηh ξh θh →
        M.IsLinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb (⇑k.1, ⇑k.2) ηk ξk θk →
        (∃ ν ψ ρ : SpaceTime → ℝ, M.IsBilinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb
          (⇑h.1, ⇑h.2) (⇑k.1, ⇑k.2) ηh ξh θh ηk ξk θk ν ψ ρ) ∧
        ∀ ν ψ ρ : SpaceTime → ℝ, M.IsBilinearizedSolution (⇑ū.1, ⇑ū.2) μb φb σb
          (⇑h.1, ⇑h.2) (⇑k.1, ⇑k.2) ηh ξh θh ηk ξk θk ν ψ ρ →
            ⇑(fderiv ℝ (fderiv ℝ S) ū k h).1 =ᵐ[volume.restrict M.Q] ν ∧
            ⇑(fderiv ℝ (fderiv ℝ S) ū k h).2.1 =ᵐ[volume.restrict M.Q] ψ ∧
            ⇑(fderiv ℝ (fderiv ℝ S) ū k h).2.2 =ᵐ[volume.restrict M.Q] ρ := by
  have := compact_closure hM
  let C : Cx M := (exists_Cx hM).some
  exact ⟨fun u => Lret M (Ysol C u), val_repr C, (Lret M).contDiff.comp (Ysol_contDiff C),
    fun ū k _ _ _ hs => ⟨⟨_, _, _, lin_first C ū k hs⟩, fun _ _ _ hl => fst_repr C ū k hs hl⟩,
    fun ū h k _ _ _ _ _ _ _ _ _ hs hh hk => ⟨⟨_, _, _, lin_second C ū h k hs hh hk⟩,
      fun _ _ _ hl => snd_repr C ū h k hs hh hk hl⟩⟩

end WantedExt.Biology.CancerGenomics.ChemotacticTumourControlWanted
