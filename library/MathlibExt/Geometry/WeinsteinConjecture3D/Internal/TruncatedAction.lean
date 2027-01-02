/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.BallEnvelope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathlibExt.Analysis.Calculus.LineHessian
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# A truncated action in finite dimensions

Let `W` be a complex and `U`, `V₁`, `V₂` real inner product spaces of finite dimension, with real
linear maps from the latter into the symmetric operators on `W`, and positive definite symmetric
operators `S₁`, `S₂` on `V₁`, `V₂`. The action of `(u, φ)` is the quadratic form of `-(A + σ u)` at
`φ`, plus the maximum over `‖b₁‖ ≤ R` of the coupling of `b₁` to `φ` minus `⟪b₁, S₁ b₁⟫ / 2`, minus
the same maximum for `V₂`, minus a function of `u`. We compute its derivatives.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff RealInnerProductSpace

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U V V₁ V₂ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/- The real part of the inner product of `W`. -/
noncomputable def reInner (φ ψ : W) : ℝ := (inner ℂ φ ψ).re

/- The vector `j` of `V` with `⟪b, j⟫ = -Re ⟪φ, σ b ψ⟫` for all `b`. -/
noncomputable def current (σ : V →ₗ[ℝ] W →L[ℂ] W) (φ ψ : W) : V :=
  ∑ i, -reInner φ (σ (stdOrthonormalBasis ℝ V i) ψ) • stdOrthonormalBasis ℝ V i

omit [FiniteDimensional ℂ W] in
/- The real part of the complex inner product is symmetric. -/
theorem reInner_comm (φ ψ : W) : reInner φ ψ = reInner ψ φ := inner_re_symm (𝕜 := ℂ) φ ψ

variable (W) in
/- The real part of the inner product as a continuous bilinear map over the reals. -/
private noncomputable def reB : W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (reInner (W := W))
    (fun a b c ↦ by simp [reInner, inner_add_left])
    (fun r a b ↦ by
      rw [reInner, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
        Complex.re_ofReal_mul]
      rfl)
    (fun a b c ↦ by simp [reInner, inner_add_right])
    (fun r a b ↦ by
      rw [reInner, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
      rfl))

private theorem reB_apply (φ ψ : W) : reB W φ ψ = reInner φ ψ := rfl

/- The action of `V` on `W` as a continuous bilinear map over the reals. -/
private noncomputable def opB (σ : V →ₗ[ℝ] W →L[ℂ] W) : V →L[ℝ] W →L[ℝ] W :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (fun b φ ↦ σ b φ)
    (fun a b c ↦ by simp) (fun r a b ↦ by simp) (fun a b c ↦ by simp) (fun r a b ↦ by simp))

private theorem opB_apply (σ : V →ₗ[ℝ] W →L[ℂ] W) (b : V) (φ : W) : opB σ b φ = σ b φ := rfl

/- The defining property of `current`. -/
theorem inner_current (σ : V →ₗ[ℝ] W →L[ℂ] W) (φ ψ : W) (b : V) :
    ⟪b, current σ φ ψ⟫ = -reInner φ (σ b ψ) := by
  let L : V →L[ℝ] ℝ := (reB W φ).comp ((opB σ).flip ψ)
  have hL : ∀ b, L b = reInner φ (σ b ψ) := fun b ↦ rfl
  have h1 : L b = ∑ i, ⟪stdOrthonormalBasis ℝ V i, b⟫ * L (stdOrthonormalBasis ℝ V i) := by
    conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' b]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [← hL, h1, current, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, hL, real_inner_comm]
  ring

/- The current as a continuous bilinear map. -/
private noncomputable def curB (σ : V →ₗ[ℝ] W →L[ℂ] W) : W →L[ℝ] W →L[ℝ] V :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (current σ)
    (fun a b c ↦ ext_inner_left ℝ fun v ↦ by
      simp only [inner_add_right, inner_current, ← reB_apply, map_add, add_apply]
      ring)
    (fun r a b ↦ ext_inner_left ℝ fun v ↦ by
      simp only [real_inner_smul_right, inner_current, ← reB_apply, map_smul, smul_apply,
        smul_eq_mul]
      ring)
    (fun a b c ↦ ext_inner_left ℝ fun v ↦ by
      simp only [inner_add_right, inner_current, ← reB_apply, map_add]
      ring)
    (fun r a b ↦ ext_inner_left ℝ fun v ↦ by
      have h1 : σ v (r • b) = r • σ v b := (opB σ v).map_smul r b
      simp only [real_inner_smul_right, inner_current, ← reB_apply, h1, map_smul, smul_eq_mul]
      ring))

private theorem curB_apply (σ : V →ₗ[ℝ] W →L[ℂ] W) (φ ψ : W) :
    curB σ φ ψ = current σ φ ψ := rfl

/- For a coupling by symmetric operators the current is symmetric. -/
private theorem current_comm {σ : V →ₗ[ℝ] W →L[ℂ] W}
    (hσ : ∀ b φ ψ, reInner (σ b φ) ψ = reInner φ (σ b ψ)) (φ ψ : W) :
    current σ φ ψ = current σ ψ φ :=
  ext_inner_left ℝ fun b ↦ by rw [inner_current, inner_current, ← hσ, reInner_comm]

omit [FiniteDimensional ℂ W] in
private theorem reInner_smul_smul (T : W →L[ℂ] W) {z : ℂ} (hz : ‖z‖ = 1) (φ : W) :
    reInner (z • φ) (T (z • φ)) = reInner φ (T φ) := by
  have h2 : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  rw [reInner, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, h2, one_mul, reInner]

omit [FiniteDimensional ℂ W] in
private theorem current_smul_smul (σ : V →ₗ[ℝ] W →L[ℂ] W) {z : ℂ} (hz : ‖z‖ = 1) (φ : W) :
    current σ (z • φ) (z • φ) = current σ φ φ := by
  simp only [current, reInner_smul_smul _ hz]

/- The second derivative of a function along a line on which it is a polynomial. -/
private theorem fderiv_fderiv_apply_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x w : X} (hf : ContDiffAt ℝ 2 f x) {a₀ a₁ a₂ a₃ a₄ : ℝ}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), f (x + s • w) =
      a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) :
    fderiv ℝ (fderiv ℝ f) x w w = 2 * a₂ := by
  have h0 : x + (0 : ℝ) • w = x := by rw [zero_smul, add_zero]
  let p : Polynomial ℝ := .C a₀ + .C a₁ * .X + .C a₂ * .X ^ 2 + .C a₃ * .X ^ 3 + .C a₄ * .X ^ 4
  have h1 : (fun s : ℝ ↦ f (x + s • w)) =ᶠ[𝓝 0] fun s ↦ p.eval s :=
    h.mono fun s hs ↦ hs.trans (by simp [p])
  have h2 := LineHessian.deriv_deriv_line f x w (t := 0) (h0.symm ▸ hf)
  have h3 : (deriv fun s ↦ p.eval s) = fun s ↦ p.derivative.eval s := funext fun s ↦
    Polynomial.deriv p
  rw [h0, h1.deriv.deriv_eq, h3, Polynomial.deriv] at h2
  rw [← h2]
  simp [p]
  ring

/- The envelope along a quadratic curve through a point where the maximizer is an interior
point. -/
private theorem ballEnvelope_along {S : V →L[ℝ] V} (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) {μ : ℝ}
    (hμ : 0 < μ) (hpos : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S x⟫) {R : ℝ} {b c : V} (hb : ‖b‖ < R) (k : V) :
    ∃ e₀ e₁ e₃ e₄ : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ),
      ballEnvelope S R (S b + (2 * s) • S c + s ^ 2 • k) =
        e₀ + e₁ * s + (⟪b, k⟫ + 2 * ⟪c, S c⟫) * s ^ 2 + e₃ * s ^ 3 + e₄ * s ^ 4 := by
  have hi : Function.Injective S.toLinearMap := by
    refine (injective_iff_map_eq_zero S.toLinearMap).2 fun x hx ↦ ?_
    have h1 := hpos x
    rw [show S x = 0 from hx, inner_zero_right] at h1
    have h2 : ‖x‖ ^ 2 ≤ 0 := by
      by_contra! h3
      exact absurd (mul_pos hμ h3) (not_lt.2 h1)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _)))
  obtain ⟨d, rfl⟩ := LinearMap.injective_iff_surjective.1 hi k
  change ∃ e₀ e₁ e₃ e₄ : ℝ, ∀ᶠ s in 𝓝 (0 : ℝ),
    ballEnvelope S R (S b + (2 * s) • S c + s ^ 2 • S d) = _ + _ + (⟪b, S d⟫ + _) * _ + _ + _
  refine ⟨⟪b, S b⟫ / 2, 2 * ⟪b, S c⟫, 2 * ⟪c, S d⟫, ⟪d, S d⟫ / 2, ?_⟩
  have hc : Continuous fun s : ℝ ↦ ‖b + (2 * s) • c + s ^ 2 • d‖ := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖b + (2 * s) • c + s ^ 2 • d‖ < R :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hb)
  filter_upwards [h1] with s hs
  have h2 : S (b + (2 * s) • c + s ^ 2 • d) = S b + (2 * s) • S c + s ^ 2 • S d := by
    simp only [map_add, map_smul]
  rw [(ballEnvelope_of_norm_lt S hS hμ hpos h2 hs).1, h2]
  have h3 : ⟪c, S b⟫ = ⟪b, S c⟫ := by rw [← hS, real_inner_comm]
  have h4 : ⟪d, S b⟫ = ⟪b, S d⟫ := by rw [← hS, real_inner_comm]
  have h5 : ⟪d, S c⟫ = ⟪c, S d⟫ := by rw [← hS, real_inner_comm]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h3, h4,
    h5]
  ring

/- The current along a line. -/
private theorem current_add_smul {σ : V →ₗ[ℝ] W →L[ℂ] W}
    (hσ : ∀ b φ ψ, reInner (σ b φ) ψ = reInner φ (σ b ψ)) (φ η : W) (s : ℝ) :
    current σ (φ + s • η) (φ + s • η) =
      current σ φ φ + (2 * s) • current σ φ η + s ^ 2 • current σ η η := by
  have h1 : curB σ η φ = curB σ φ η := current_comm hσ η φ
  simp only [← curB_apply, map_add, map_smul, add_apply, smul_apply, h1]
  module

omit [FiniteDimensional ℝ U] in
/- The current of `φ` depends smoothly, even analytically, on `φ`. -/
theorem contDiff_current {n : ℕ∞ω} (σ : V →ₗ[ℝ] W →L[ℂ] W) :
    ContDiff ℝ n fun x : U × W ↦ current σ x.2 x.2 :=
  ((curB σ).contDiff.comp contDiff_snd).clm_apply contDiff_snd

/- The quadratic form of `A + σ u` depends smoothly, even analytically, on `u` and `φ`. -/
theorem contDiff_quadratic {n : ℕ∞ω} (A : W →L[ℂ] W) (σ : U →ₗ[ℝ] W →L[ℂ] W) :
    ContDiff ℝ n fun x : U × W ↦ reInner x.2 ((A + σ x.1) x.2) :=
  ((reB W).contDiff.comp contDiff_snd).clm_apply
    (((A.restrictScalars ℝ).contDiff.comp contDiff_snd).add
      (((opB σ).contDiff.comp contDiff_fst).clm_apply contDiff_snd))

omit [FiniteDimensional ℝ U] in
private theorem contDiffAt_ballEnvelope_current {S : V →L[ℝ] V}
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S x⟫)
    {R : ℝ} {b : V} {σ : V →ₗ[ℝ] W →L[ℂ] W} {φ : W} (hb : S b = current σ φ φ) (hR : ‖b‖ < R)
    (u : U) : ContDiffAt ℝ ∞ (fun x : U × W ↦ ballEnvelope S R (current σ x.2 x.2)) (u, φ) := by
  have h1 : ContDiffAt ℝ ∞ (fun x : U × W ↦ (R, current σ x.2 x.2)) (u, φ) :=
    contDiffAt_const.prodMk (contDiff_current σ).contDiffAt
  exact ContDiffAt.comp (g := fun q : ℝ × V ↦ ballEnvelope S q.1 q.2) (u, φ)
    (ballEnvelope_of_norm_lt S hS hμ hpos hb hR).2 h1

omit [FiniteDimensional ℝ U] in
/- The derivative of the envelope of the current of `φ`. -/
private theorem hasFDerivAt_ballEnvelope_current {S : V →L[ℝ] V} {R a : ℝ}
    {σ : V →ₗ[ℝ] W →L[ℂ] W} (hσ : ∀ b φ ψ, reInner (σ b φ) ψ = reInner φ (σ b ψ)) {b : V} {φ : W}
    (hb : HasFDerivAt (fun q : ℝ × V ↦ ballEnvelope S q.1 q.2)
      (a • ContinuousLinearMap.fst ℝ ℝ V + (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ ℝ V))
      (R, current σ φ φ)) (u : U) :
    HasFDerivAt (fun x : U × W ↦ ballEnvelope S R (current σ x.2 x.2))
      ((-2 : ℝ) • (reB W (opB σ b φ)).comp (ContinuousLinearMap.snd ℝ U W)) (u, φ) := by
  have h1 : HasFDerivAt (fun x : U × W ↦ curB σ x.2 x.2) _ (u, φ) :=
    ((curB σ).hasFDerivAt.comp (u, φ) hasFDerivAt_snd).clm_apply hasFDerivAt_snd
  have h2 : HasFDerivAt (fun x : U × W ↦ (R, curB σ x.2 x.2)) _ (u, φ) :=
    (hasFDerivAt_const R (u, φ)).prodMk h1
  refine (HasFDerivAt.comp (g := fun q : ℝ × V ↦ ballEnvelope S q.1 q.2) (u, φ)
    hb h2).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  have h3 : ⟪b, curB σ φ w.2⟫ = -reInner (σ b φ) w.2 := by
    rw [curB_apply, inner_current, hσ]
  have h4 : ⟪b, curB σ w.2 φ⟫ = -reInner (σ b φ) w.2 := by
    rw [curB_apply, inner_current, reInner_comm]
  change a * 0 + ⟪b, curB σ φ w.2 + curB σ w.2 φ⟫ = -2 * reInner (σ b φ) w.2
  rw [inner_add_right, h3, h4]
  ring

/- The derivative of the quadratic form of a symmetric family of operators. -/
private theorem hasFDerivAt_quadratic {A : W →L[ℂ] W}
    (hA : ∀ φ ψ, reInner (A φ) ψ = reInner φ (A ψ)) {σ : U →ₗ[ℝ] W →L[ℂ] W}
    (hσ : ∀ b φ ψ, reInner (σ b φ) ψ = reInner φ (σ b ψ)) (u : U) (φ : W) :
    HasFDerivAt (fun x : U × W ↦ reInner x.2 ((A + σ x.1) x.2))
      ((2 : ℝ) • (reB W (A φ + opB σ u φ)).comp (ContinuousLinearMap.snd ℝ U W) +
        (reB W φ).comp (((opB σ).flip φ).comp (ContinuousLinearMap.fst ℝ U W))) (u, φ) := by
  have h1 : HasFDerivAt (fun x : U × W ↦ A.restrictScalars ℝ x.2 + opB σ x.1 x.2) _ (u, φ) :=
    ((A.restrictScalars ℝ).hasFDerivAt.comp (u, φ) hasFDerivAt_snd).fun_add
      (((opB σ).hasFDerivAt.comp (u, φ) hasFDerivAt_fst).clm_apply hasFDerivAt_snd)
  refine (((reB W).hasFDerivAt.comp (u, φ) hasFDerivAt_snd).clm_apply h1).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  change reB W φ (A w.2 + (opB σ u w.2 + opB σ w.1 φ)) + reB W w.2 (A φ + opB σ u φ) =
    2 * reB W (A φ + opB σ u φ) w.2 + reB W φ (opB σ w.1 φ)
  have h2 : reB W φ (A w.2) = reB W (A φ) w.2 := (hA φ w.2).symm
  have h3 : reB W φ (opB σ u w.2) = reB W (opB σ u φ) w.2 := (hσ u φ w.2).symm
  have h4 : reB W w.2 (A φ + opB σ u φ) = reB W (A φ + opB σ u φ) w.2 := reInner_comm _ _
  rw [h4]
  simp only [map_add, add_apply, h2, h3]
  ring

omit [FiniteDimensional ℝ U] in
/- The maximizer for the current of `φ` depends on `φ` in a locally Lipschitz way. -/
private theorem locallyLipschitz_maximizer_current {β : ℝ × V → V}
    (hβ : LocallyLipschitzOn (Ioi 0 ×ˢ univ) β) {R : ℝ} (hR : 0 < R) (σ : V →ₗ[ℝ] W →L[ℂ] W) :
    LocallyLipschitz fun x : U × W ↦ β (R, current σ x.2 x.2) := by
  intro x
  have hmem : (R, current σ x.2 x.2) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set V) := ⟨hR, mem_univ _⟩
  obtain ⟨K, t, ht, hK⟩ := hβ hmem
  rw [nhdsWithin_eq_nhds.2 ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)] at ht
  have hj : ContDiff ℝ 1 fun x : U × W ↦ (R, current σ x.2 x.2) :=
    contDiff_const.prodMk (contDiff_current σ)
  obtain ⟨K', t', ht', hK'⟩ := hj.locallyLipschitz x
  exact ⟨K * K', _, inter_mem ht' (hj.continuous.continuousAt.preimage_mem_nhds ht),
    hK.comp (hK'.mono inter_subset_left) fun y hy ↦ hy.2⟩

/- The data of a truncated action. -/
structure ActionData (U V₁ V₂ W : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℝ V₂] [NormedAddCommGroup W] [InnerProductSpace ℂ W] where
  /- The coupling of the free parameters. -/
  σ : U →ₗ[ℝ] W →L[ℂ] W
  /- The coupling of the first field. -/
  σ₁ : V₁ →ₗ[ℝ] W →L[ℂ] W
  /- The coupling of the second field. -/
  σ₂ : V₂ →ₗ[ℝ] W →L[ℂ] W
  /- The operator that defines the quadratic form of the first field. -/
  S₁ : V₁ →L[ℝ] V₁
  /- The operator that defines the quadratic form of the second field. -/
  S₂ : V₂ →L[ℝ] V₂
  /- Each free-parameter coupling is symmetric for the real inner product. -/
  symm : ∀ u φ ψ, reInner (σ u φ) ψ = reInner φ (σ u ψ)
  /- The first field coupling is symmetric for the real inner product. -/
  symm₁ : ∀ b φ ψ, reInner (σ₁ b φ) ψ = reInner φ (σ₁ b ψ)
  /- The second field coupling is symmetric for the real inner product. -/
  symm₂ : ∀ b φ ψ, reInner (σ₂ b φ) ψ = reInner φ (σ₂ b ψ)
  /- The operator defining the first quadratic term is symmetric. -/
  symmS₁ : ∀ x y, ⟪S₁ x, y⟫ = ⟪x, S₁ y⟫
  /- The operator defining the second quadratic term is symmetric. -/
  symmS₂ : ∀ x y, ⟪S₂ x, y⟫ = ⟪x, S₂ y⟫
  /- A common lower bound of the quadratic forms. -/
  μ : ℝ
  /- The common coercivity constant is positive. -/
  pos : 0 < μ
  /- The first quadratic form dominates `μ` times the squared norm. -/
  le₁ : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S₁ x⟫
  /- The second quadratic form dominates `μ` times the squared norm. -/
  le₂ : ∀ x, μ * ‖x‖ ^ 2 ≤ ⟪x, S₂ x⟫

namespace ActionData

variable (𝒟 : ActionData U V₁ V₂ W)

/- The truncated action, for an operator `A`, a radius `R` and a function `G` of `u`. -/
noncomputable def action (A : W →L[ℂ] W) (R : ℝ) (G : U → ℝ) (x : U × W) : ℝ :=
  -reInner x.2 ((A + 𝒟.σ x.1) x.2) + ballEnvelope 𝒟.S₁ R (current 𝒟.σ₁ x.2 x.2) -
    ballEnvelope 𝒟.S₂ R (current 𝒟.σ₂ x.2 x.2) - G x.1

/- The operator on `W` for given values of the fields. -/
noncomputable def total (A : W →L[ℂ] W) (u : U) (b₁ : V₁) (b₂ : V₂) : W →L[ℂ] W :=
  A + 𝒟.σ u + 𝒟.σ₁ b₁ - 𝒟.σ₂ b₂

/- `b₁`, `b₂` are the fields of `φ`, with multipliers `ν₁`, `ν₂`. -/
structure IsFields (R : ℝ) (φ : W) (b₁ : V₁) (b₂ : V₂) (ν₁ ν₂ : ℝ) : Prop where
  /- The first field has norm at most `R`. -/
  norm₁ : ‖b₁‖ ≤ R
  /- The second field has norm at most `R`. -/
  norm₂ : ‖b₂‖ ≤ R
  /- The first constraint multiplier is nonnegative. -/
  nonneg₁ : 0 ≤ ν₁
  /- The second constraint multiplier is nonnegative. -/
  nonneg₂ : 0 ≤ ν₂
  /- The first quadratic operator shifted by its multiplier takes the field to the first
  current. -/
  eq₁ : 𝒟.S₁ b₁ + ν₁ • b₁ = current 𝒟.σ₁ φ φ
  /- The second quadratic operator shifted by its multiplier takes the field to the second
  current. -/
  eq₂ : 𝒟.S₂ b₂ + ν₂ • b₂ = current 𝒟.σ₂ φ φ
  /- The first multiplier vanishes if the first field is strictly inside the ball. -/
  free₁ : ‖b₁‖ < R → ν₁ = 0
  /- The second multiplier vanishes if the second field is strictly inside the ball. -/
  free₂ : ‖b₂‖ < R → ν₂ = 0

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] in
/- The action is preserved by multiplication of `φ` by unit complex numbers. -/
theorem action_smul (A : W →L[ℂ] W) (R : ℝ) (G : U → ℝ) (u : U) (φ : W) (z : ℂ) (hz : ‖z‖ = 1) :
    𝒟.action A R G (u, z • φ) = 𝒟.action A R G (u, φ) := by
  simp only [action, reInner_smul_smul _ hz, current_smul_smul _ hz]

/- **First derivative.** For a symmetric `A` and a twice continuously differentiable `G` the action
is differentiable with locally Lipschitz derivative. Every `φ` has fields, and the derivative of the
action is that of the quadratic form of `-(A + σ u + σ₁ b₁ - σ₂ b₂)` minus `G`, with the fields held
fixed. -/
theorem hasFDerivAt_action (A : W →L[ℂ] W) (hA : ∀ φ ψ, reInner (A φ) ψ = reInner φ (A ψ)) {R : ℝ}
    (hR : 0 < R) {G : U → ℝ} (hG : ContDiff ℝ 2 G) :
    LocallyLipschitz (fderiv ℝ (𝒟.action A R G)) ∧ ∀ (u : U) (φ : W), ∃ b₁ b₂ ν₁ ν₂,
      𝒟.IsFields R φ b₁ b₂ ν₁ ν₂ ∧
      𝒟.action A R G (u, φ) = -reInner φ (𝒟.total A u b₁ b₂ φ) - ⟪b₁, 𝒟.S₁ b₁⟫ / 2 +
        ⟪b₂, 𝒟.S₂ b₂⟫ / 2 - G u ∧
      DifferentiableAt ℝ (𝒟.action A R G) (u, φ) ∧ ∀ (v : U) (η : W),
        fderiv ℝ (𝒟.action A R G) (u, φ) (v, η) =
          -2 * reInner (𝒟.total A u b₁ b₂ φ) η - reInner φ (𝒟.σ v φ) - fderiv ℝ G u v := by
  obtain ⟨β₁, n₁, hβ₁, -, hL₁, -, hD₁⟩ :=
    exists_ballEnvelope_maximizer 𝒟.S₁ 𝒟.symmS₁ 𝒟.pos 𝒟.le₁
  obtain ⟨β₂, n₂, hβ₂, -, hL₂, -, hD₂⟩ :=
    exists_ballEnvelope_maximizer 𝒟.S₂ 𝒟.symmS₂ 𝒟.pos 𝒟.le₂
  -- the derivative as a function of the point and the fields
  let Φ : (U × W) × V₁ × V₂ → U × W →L[ℝ] ℝ := fun p ↦
    -((2 : ℝ) • (reB W (A p.1.2 + opB 𝒟.σ p.1.1 p.1.2)).comp (ContinuousLinearMap.snd ℝ U W) +
      (reB W p.1.2).comp (((opB 𝒟.σ).flip p.1.2).comp (ContinuousLinearMap.fst ℝ U W))) +
    (-2 : ℝ) • (reB W (opB 𝒟.σ₁ p.2.1 p.1.2)).comp (ContinuousLinearMap.snd ℝ U W) -
    (-2 : ℝ) • (reB W (opB 𝒟.σ₂ p.2.2 p.1.2)).comp (ContinuousLinearMap.snd ℝ U W)
  have hder : ∀ x : U × W, HasFDerivAt (𝒟.action A R G)
      (Φ (x, β₁ (R, current 𝒟.σ₁ x.2 x.2), β₂ (R, current 𝒟.σ₂ x.2 x.2)) -
        (fderiv ℝ G x.1).comp (ContinuousLinearMap.fst ℝ U W)) x := by
    rintro ⟨u, φ⟩
    have hG' : HasFDerivAt (fun x : U × W ↦ G x.1)
        ((fderiv ℝ G u).comp (ContinuousLinearMap.fst ℝ U W)) (u, φ) :=
      ((hG.differentiable (by simp)) u).hasFDerivAt.comp (u, φ) hasFDerivAt_fst
    exact (((hasFDerivAt_quadratic hA 𝒟.symm u φ).fun_neg.fun_add
      (hasFDerivAt_ballEnvelope_current 𝒟.symm₁ (hD₁ R hR _) u)).fun_sub
      (hasFDerivAt_ballEnvelope_current 𝒟.symm₂ (hD₂ R hR _) u)).fun_sub hG'
  refine ⟨?_, fun u φ ↦ ⟨β₁ (R, current 𝒟.σ₁ φ φ), β₂ (R, current 𝒟.σ₂ φ φ),
    n₁ (R, current 𝒟.σ₁ φ φ), n₂ (R, current 𝒟.σ₂ φ φ), ?_, ?_, (hder (u, φ)).differentiableAt,
    fun v η ↦ ?_⟩⟩
  · -- the derivative is locally Lipschitz
    have h1 : ContDiff ℝ 1 Φ := by
      have k1 : ContDiff ℝ 1 fun p : (U × W) × V₁ × V₂ ↦ p.1.2 := contDiff_snd.comp contDiff_fst
      have k2 : ContDiff ℝ 1 fun p : (U × W) × V₁ × V₂ ↦ p.1.1 := contDiff_fst.comp contDiff_fst
      have k3 : ContDiff ℝ 1 fun p : (U × W) × V₁ × V₂ ↦ p.2.1 := contDiff_fst.comp contDiff_snd
      have k4 : ContDiff ℝ 1 fun p : (U × W) × V₁ × V₂ ↦ p.2.2 := contDiff_snd.comp contDiff_snd
      have k5 : ∀ {g : (U × W) × V₁ × V₂ → W}, ContDiff ℝ 1 g → ContDiff ℝ 1 fun p ↦
          (reB W (g p)).comp (ContinuousLinearMap.snd ℝ U W) := fun hg ↦
        ((reB W).contDiff.comp hg).clm_comp contDiff_const
      refine (((k5 (((A.restrictScalars ℝ).contDiff.comp k1).add
        (((opB 𝒟.σ).contDiff.comp k2).clm_apply k1))).const_smul (2 : ℝ)).add
        (((reB W).contDiff.comp k1).clm_comp
          (((opB 𝒟.σ).flip.contDiff.comp k1).clm_comp contDiff_const))).neg.add
        ((k5 (((opB 𝒟.σ₁).contDiff.comp k3).clm_apply k1)).const_smul (-2 : ℝ)) |>.sub
        ((k5 (((opB 𝒟.σ₂).contDiff.comp k4).clm_apply k1)).const_smul (-2 : ℝ))
    have h2 : ContDiff ℝ 1 fun x : U × W ↦
        (fderiv ℝ G x.1).comp (ContinuousLinearMap.fst ℝ U W) :=
      ((hG.fderiv_right (m := 1) (by norm_num)).comp contDiff_fst).clm_comp contDiff_const
    have h3 : fderiv ℝ (𝒟.action A R G) = fun x ↦
        Φ (x, β₁ (R, current 𝒟.σ₁ x.2 x.2), β₂ (R, current 𝒟.σ₂ x.2 x.2)) -
          (fderiv ℝ G x.1).comp (ContinuousLinearMap.fst ℝ U W) :=
      funext fun x ↦ (hder x).fderiv
    rw [h3]
    exact (h1.locallyLipschitz.comp (LocallyLipschitz.id.prodMk
      ((locallyLipschitz_maximizer_current hL₁ hR 𝒟.σ₁).prodMk
        (locallyLipschitz_maximizer_current hL₂ hR 𝒟.σ₂)))).sub h2.locallyLipschitz
  · obtain ⟨a₁, a₂, a₃, a₄, -⟩ := hβ₁ R hR (current 𝒟.σ₁ φ φ)
    obtain ⟨b₁, b₂, b₃, b₄, -⟩ := hβ₂ R hR (current 𝒟.σ₂ φ φ)
    exact ⟨a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄⟩
  · rw [action, (hβ₁ R hR _).2.2.2.2, (hβ₂ R hR _).2.2.2.2, inner_current, inner_current]
    simp only [total, sub_apply, add_apply, ← reB_apply, map_add, map_sub]
    ring
  · rw [(hder (u, φ)).fderiv]
    change -(2 * reB W (A φ + opB 𝒟.σ u φ) η + reB W φ (opB 𝒟.σ v φ)) +
      -2 * reB W (opB 𝒟.σ₁ _ φ) η - -2 * reB W (opB 𝒟.σ₂ _ φ) η - fderiv ℝ G u v = _
    simp only [total, sub_apply, add_apply, ← reB_apply, map_add, map_sub, opB_apply]
    ring

/- **Second derivative.** If the fields of `φ` have norm less than `R`, the action is smooth at
`(u, φ)`, and its second derivative in a direction `η` of `W` is that of the quadratic form plus the
terms from the variation of the fields. -/
theorem second_derivative_action (A : W →L[ℂ] W) {R : ℝ} {G : U → ℝ} (hG : ContDiff ℝ ∞ G)
    {u : U} {φ : W} {b₁ : V₁} {b₂ : V₂}
    (hb : 𝒟.IsFields R φ b₁ b₂ 0 0) (h₁ : ‖b₁‖ < R) (h₂ : ‖b₂‖ < R) :
    ContDiffAt ℝ ∞ (𝒟.action A R G) (u, φ) ∧ ∀ (η : W) (c₁ : V₁) (c₂ : V₂),
      𝒟.S₁ c₁ = current 𝒟.σ₁ φ η → 𝒟.S₂ c₂ = current 𝒟.σ₂ φ η →
        fderiv ℝ (fderiv ℝ (𝒟.action A R G)) (u, φ) (0, η) (0, η) =
          -2 * reInner η (𝒟.total A u b₁ b₂ η) + 4 * ⟪c₁, 𝒟.S₁ c₁⟫ - 4 * ⟪c₂, 𝒟.S₂ c₂⟫ := by
  obtain ⟨-, -, -, -, e₁, e₂, -, -⟩ := hb
  rw [zero_smul, add_zero] at e₁ e₂
  have hE₁ := contDiffAt_ballEnvelope_current 𝒟.symmS₁ 𝒟.pos 𝒟.le₁ e₁ h₁ u
  have hE₂ := contDiffAt_ballEnvelope_current 𝒟.symmS₂ 𝒟.pos 𝒟.le₂ e₂ h₂ u
  have hsm : ContDiffAt ℝ ∞ (𝒟.action A R G) (u, φ) :=
    (((contDiff_quadratic A 𝒟.σ).neg.contDiffAt.add hE₁).sub hE₂).sub
      (hG.comp contDiff_fst).contDiffAt
  refine ⟨hsm, fun η c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  obtain ⟨p₀, p₁, p₃, p₄, hp⟩ := ballEnvelope_along 𝒟.symmS₁ 𝒟.pos 𝒟.le₁ (c := c₁) h₁
    (current 𝒟.σ₁ η η)
  obtain ⟨q₀, q₁, q₃, q₄, hq⟩ := ballEnvelope_along 𝒟.symmS₂ 𝒟.pos 𝒟.le₂ (c := c₂) h₂
    (current 𝒟.σ₂ η η)
  rw [e₁, hc₁] at hp
  rw [e₂, hc₂] at hq
  set T := A + 𝒟.σ u with hT
  have hquad : ∀ s : ℝ, reInner (φ + s • η) (T (φ + s • η)) = reInner φ (T φ) +
      (reInner φ (T η) + reInner η (T φ)) * s + reInner η (T η) * s ^ 2 := fun s ↦ by
    have h1 : T (φ + s • η) = T φ + s • T η := by
      rw [map_add, T.map_smul_of_tower]
    simp only [h1, ← reB_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have h3 := fderiv_fderiv_apply_self (w := ((0 : U), η)) (hsm.of_le (by simp))
    (a₀ := -reInner φ (T φ) + p₀ - q₀ - G u)
    (a₁ := -(reInner φ (T η) + reInner η (T φ)) + p₁ - q₁)
    (a₂ := -reInner η (T η) + (⟪b₁, current 𝒟.σ₁ η η⟫ + 2 * ⟪c₁, current 𝒟.σ₁ φ η⟫) -
      (⟪b₂, current 𝒟.σ₂ η η⟫ + 2 * ⟪c₂, current 𝒟.σ₂ φ η⟫))
    (a₃ := p₃ - q₃) (a₄ := p₄ - q₄) (by
      filter_upwards [hp, hq] with s hs₁ hs₂
      have h4 : ((u, φ) : U × W) + s • ((0 : U), η) = (u, φ + s • η) := by simp
      rw [h4, action, current_add_smul 𝒟.symm₁, current_add_smul 𝒟.symm₂, hs₁, hs₂, ← hT, hquad]
      ring)
  have h5 : 𝒟.total A u b₁ b₂ η = T η + 𝒟.σ₁ b₁ η - 𝒟.σ₂ b₂ η := by
    simp only [total, hT, sub_apply, add_apply]
  rw [h3, h5, hc₁, hc₂, inner_current 𝒟.σ₁ η η b₁, inner_current 𝒟.σ₂ η η b₂]
  simp only [← reB_apply, map_add, map_sub]
  ring

end ActionData

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
