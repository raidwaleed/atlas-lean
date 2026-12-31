/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxDirection

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Pushing an equivariant family down along negative directions

Near a point where the second derivative of a function is negative definite on a space of dimension
larger than that of the parameter space, a small displacement of an equivariant family along this
space lowers the function by a fixed amount.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

section General

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/- A uniform negative quadratic bound on the Hessian of a twice continuously differentiable
function along a linear contraction persists with half its constant in a neighbourhood. -/
theorem exists_ball_second_derivative_le {f : Y → ℝ} {x : Y} (hx2 : ContDiffAt ℝ 2 f x)
    (B : F →L[ℝ] Y) (hBa : ∀ a, ‖B a‖ ≤ ‖a‖) {m : ℝ} (hm : 0 < m)
    (hquad : ∀ a, fderiv ℝ (fderiv ℝ f) x (B a) (B a) ≤ -m * ‖a‖ ^ 2) :
    ∃ ε > 0, ∀ y ∈ ball x ε, ContDiffAt ℝ 2 f y ∧
      ∀ a, fderiv ℝ (fderiv ℝ f) y (B a) (B a) ≤ -(m / 2) * ‖a‖ ^ 2 := by
  let _ : NormedAddCommGroup (Y →L[ℝ] Y →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ f)) x :=
    ((hx2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by simp)).continuousAt
  have hev := (hx2.eventually (by simp)).and
    (hcont2 (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ f) x) (half_pos hm)))
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ε, hε, fun y hy ↦ ⟨(hεb y hy).1, fun a ↦ ?_⟩⟩
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x‖ < m / 2 :=
    mem_ball_iff_norm.1 (hεb y hy).2
  have h2 : (fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) x) (B a) (B a) ≤
      m / 2 * ‖a‖ ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have h3 := hBa a
    calc _ ≤ m / 2 * ‖a‖ * ‖a‖ := by gcongr
      _ = m / 2 * ‖a‖ ^ 2 := by ring
  simp only [sub_apply] at h2
  linarith [hquad a]

/- For a differentiable function twice continuously differentiable along a segment, an upper
bound `-lam` on its second derivative there and an upper bound `η` on its initial rate of
change give a quadratic upper bound at any nonnegative terminal time `t`. -/
theorem le_of_second_derivative_le {f : Y → ℝ} (hf : Differentiable ℝ f) {y v : Y}
    {t lam η : ℝ} (ht0 : 0 ≤ t) (hsm : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 2 f (y - s • v))
    (hneg : ∀ s ∈ Icc 0 t, fderiv ℝ (fderiv ℝ f) (y - s • v) v v ≤ -lam)
    (hη : -η ≤ fderiv ℝ f y v) : f (y - t • v) ≤ f y + η * t - lam * t ^ 2 / 2 := by
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ y - s • v) (-v) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).smul_const v).const_sub y
  -- the derivative along the segment
  have hp : ∀ s ∈ Icc 0 t, HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (y - s • v) v)
      (-fderiv ℝ (fderiv ℝ f) (y - s • v) v v) s := by
    intro s hs
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (y - s • v) :=
      ((hsm s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (y - s • v))
        (fderiv ℝ (fderiv ℝ f) (y - s • v) (-v)) s := h1.hasFDerivAt.comp_hasDerivAt s (hγ s)
    have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (y - s • v) v) (ContinuousLinearMap.apply ℝ ℝ v
        (fderiv ℝ (fderiv ℝ f) (y - s • v) (-v))) s :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s h2
    convert h3 using 1
    simp
  have hp1 : ∀ s ∈ Icc 0 t, -η + lam * s ≤ fderiv ℝ f (y - s • v) v := by
    intro s hs
    have h1 : MonotoneOn (fun s : ℝ ↦ fderiv ℝ f (y - s • v) v - lam * s) (Icc 0 t) := by
      have h2 : ∀ s ∈ Icc 0 t, HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (y - s • v) v - lam * s)
          (-fderiv ℝ (fderiv ℝ f) (y - s • v) v v - lam) s := fun s hs ↦ by
        simpa using (hp s hs).fun_sub ((hasDerivAt_id s).const_mul lam)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s hs ↦ (h2 s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (h2 s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_
      rw [(h2 s (interior_subset hs)).deriv]
      linarith [hneg s (interior_subset hs)]
    have h4 := h1 (left_mem_Icc.2 ht0) hs hs.1
    simp only [zero_smul, sub_zero, mul_zero] at h4
    linarith
  have h1 : MonotoneOn (fun s : ℝ ↦ (f y + η * s - lam * s ^ 2 / 2) - f (y - s • v))
      (Icc 0 t) := by
    have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ (f y + η * s - lam * s ^ 2 / 2) - f (y - s • v))
        (η - lam * s + fderiv ℝ f (y - s • v) v) s := fun s ↦ by
      have h3 : HasDerivAt (fun s : ℝ ↦ f (y - s • v)) (fderiv ℝ f (y - s • v) (-v)) s :=
        (hf (y - s • v)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have h4 : HasDerivAt (fun s : ℝ ↦ f y + η * s - lam * s ^ 2 / 2) (η - lam * s) s := by
        have h5 := (((hasDerivAt_id s).const_mul η).const_add (f y)).fun_sub
          (((hasDerivAt_pow 2 s).const_mul lam).div_const 2)
        convert h5 using 1
        · simp
        · ring
      convert h4.fun_sub h3 using 1
      simp
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (h2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (h2 s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(h2 s).deriv]
    linarith [hp1 s (interior_subset hs)]
  have h2 := h1 (left_mem_Icc.2 ht0) (right_mem_Icc.2 ht0) ht0
  simp only [zero_smul, sub_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_self] at h2
  linarith

end General

/- A ball on which the second derivative of `f` is bounded above by a negative definite form on the
range of a linear map from `ℝⁿ`. -/
structure NegativeBall (f : U × W → ℝ) (n : ℕ) where
  /- The centre. -/
  x : U × W
  /- The negative directions. -/
  B : EuclideanSpace ℝ (Fin n) →L[ℝ] U × W
  /- A quarter of the radius. -/
  ρ : ℝ
  /- The bound for the second derivative. -/
  lam : ℝ
  /- The radius parameter is positive. -/
  ρ_pos : 0 < ρ
  /- The lower bound on the magnitude of the negative second derivative is positive. -/
  lam_pos : 0 < lam
  /- The map from the space of negative directions has operator norm at most one. -/
  norm_le : ‖B‖ ≤ 1
  /- The function is twice continuously differentiable throughout the ball of radius `4ρ`. -/
  smooth : ∀ y ∈ ball x (4 * ρ), ContDiffAt ℝ 2 f y
  /- In the ball of radius `4ρ` the Hessian on `B a` is at most `-lam` times the squared norm of
  `a`. -/
  neg : ∀ y ∈ ball x (4 * ρ), ∀ a, fderiv ℝ (fderiv ℝ f) y (B a) (B a) ≤ -lam * ‖a‖ ^ 2

/- A negative definite space of the second derivative gives a ball of negative directions. -/
theorem exists_negativeBall {n : ℕ} {f : U × W → ℝ} {x : U × W} (hx : ContDiffAt ℝ ∞ f x)
    {N : Submodule ℝ (U × W)} (hN : ∀ y ∈ N, y ≠ 0 → fderiv ℝ (fderiv ℝ f) x y y < 0)
    (hn : n ≤ finrank ℝ N) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ b : NegativeBall f n, b.x = x ∧ b.ρ ≤ ρ₀ := by
  -- an injective linear map from `ℝⁿ` into the negative space
  let v : Fin n → N := fun i ↦ Module.finBasis ℝ N (Fin.castLE hn i)
  have hv : LinearIndependent ℝ v :=
    (Module.finBasis ℝ N).linearIndependent.comp _ (Fin.castLE_injective hn)
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] N :=
    (Fintype.linearCombination ℝ v) ∘ₗ (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have hL : Function.Injective L :=
    hv.fintypeLinearCombination_injective.comp (EuclideanSpace.equiv (Fin n) ℝ).injective
  let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] U × W := (N.subtype ∘ₗ L).toContinuousLinearMap
  set B : EuclideanSpace ℝ (Fin n) →L[ℝ] U × W := (‖B₀‖ + 1)⁻¹ • B₀ with hB
  have hB1 : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    rw [hB, smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have h1 := B₀.le_opNorm a
    nlinarith [norm_nonneg a]
  have hBa : ∀ a, ‖B a‖ ≤ ‖a‖ := fun a ↦
    (B.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg a) hB1)
  have hneg : ∀ a, a ≠ 0 → fderiv ℝ (fderiv ℝ f) x (B a) (B a) < 0 := by
    intro a ha
    refine hN _ (N.smul_mem _ (L a).2) fun h ↦ ha (hL ?_)
    have h1 : (‖B₀‖ + 1)⁻¹ • ((L a : N) : U × W) = 0 := h
    rw [smul_eq_zero_iff_right (by positivity)] at h1
    rw [map_zero]
    exact Subtype.ext h1
  -- a uniform bound at the centre
  have hcont : Continuous fun a ↦ -fderiv ℝ (fderiv ℝ f) x (B a) (B a) :=
    (((fderiv ℝ (fderiv ℝ f) x).continuous.comp B.continuous).clm_apply B.continuous).neg
  obtain ⟨m, hm, hm'⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_forall_le'
    hcont.continuousOn (a := 0) fun a ha ↦ by
      have : a ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 ha]; exact one_ne_zero)
      linarith [hneg a this]
  have hquad : ∀ a, fderiv ℝ (fderiv ℝ f) x (B a) (B a) ≤ -m * ‖a‖ ^ 2 := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      have h1 := hm' (‖a‖⁻¹ • a) (by simp [norm_smul, ha'])
      simp only [map_smul, smul_apply, smul_eq_mul] at h1
      have h2 : m * ‖a‖ ^ 2 ≤ -(‖a‖⁻¹ * (‖a‖⁻¹ * fderiv ℝ (fderiv ℝ f) x (B a) (B a))) * ‖a‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : -(‖a‖⁻¹ * (‖a‖⁻¹ * fderiv ℝ (fderiv ℝ f) x (B a) (B a))) * ‖a‖ ^ 2 =
          -fderiv ℝ (fderiv ℝ f) x (B a) (B a) := by field_simp
      linarith
  obtain ⟨ε, hε, hεb⟩ :=
    exists_ball_second_derivative_le (hx.of_le (by simp)) B hBa hm hquad
  have h4 : 4 * min (ε / 4) ρ₀ ≤ ε := by linarith [min_le_left (ε / 4) ρ₀]
  exact ⟨⟨x, B, min (ε / 4) ρ₀, m / 2, lt_min (by positivity) hρ₀, half_pos hm, hB1,
    fun y hy ↦ (hεb y (ball_subset_ball h4 hy)).1,
    fun y hy a ↦ (hεb y (ball_subset_ball h4 hy)).2 a⟩, rfl, min_le_right _ _⟩

omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] in
/- **Displacement in a ball of negative directions.** -/
private theorem NegativeBall.le_of_displacement {n : ℕ} {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (b : NegativeBall f n) {y : U × W} (hy : y ∈ ball b.x (3 * b.ρ))
    {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1) {η : ℝ} (hη : -η ≤ fderiv ℝ f y (b.B a)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ b.ρ) :
    f (y - t • b.B a) ≤ f y + η * t - b.lam * t ^ 2 / 2 := by
  have hBa : ‖b.B a‖ ≤ 1 := (b.B.le_opNorm a).trans (by rw [ha, mul_one]; exact b.norm_le)
  have hmem : ∀ s ∈ Icc 0 t, y - s • b.B a ∈ ball b.x (4 * b.ρ) := by
    intro s hs
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have h1 : ‖s • b.B a‖ ≤ b.ρ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, norm_nonneg (b.B a)]
    calc ‖y - s • b.B a - b.x‖ = ‖(y - b.x) - s • b.B a‖ := by congr 1; abel
      _ ≤ ‖y - b.x‖ + ‖s • b.B a‖ := norm_sub_le _ _
      _ < 4 * b.ρ := by linarith
  refine le_of_second_derivative_le hf ht0 (fun s hs ↦ b.smooth _ (hmem s hs)) (fun s hs ↦ ?_) hη
  have h1 := b.neg _ (hmem s hs) a
  rwa [ha, one_pow, mul_one] at h1

variable {K : ℕ}

/- The value `g q`, rotated by the conjugate phase of the coordinate `j` of `q`. For an equivariant
`g` and a nonzero coordinate it is the value of `g` at the point in the orbit of `q` where this
coordinate is positive. -/
noncomputable def sliceVal (j : Fin K) (g : U × EuclideanSpace ℂ (Fin K) → U × W)
    (q : U × EuclideanSpace ℂ (Fin K)) : U × W :=
  phaseMul (conj (phase j q)) (g q)

omit [FiniteDimensional ℂ W] in
/- **One step.** Let the points of `P` with a real coordinate `j` form a set of Hausdorff dimension
less than `n`. A continuous equivariant family on `P` can be displaced by at most `r` so that `f`
increases by at most `η`, and by at most `η - lam * r ^ 2 / 2` where the coordinate `j` is not small
and the family lies in the orbit of the inner ball. -/
private theorem exists_push {n : ℕ} {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (hf' : Continuous (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) (b : NegativeBall f n)
    {P : Set (U × EuclideanSpace ℂ (Fin K))} (hP : IsCompact P)
    (hPinv : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ P) {j : Fin K}
    (hdim : dimH (P ∩ {q | (q.2 j).im = 0}) < n) {c₀ : ℝ} (hc₀ : 0 < c₀) {r : ℝ} (hr : 0 < r)
    (hrρ : r ≤ b.ρ) {η : ℝ} (hη : 0 < η) {g : U × EuclideanSpace ℂ (Fin K) → U × W}
    (hg : ContinuousOn g P)
    (hge : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g (phaseMul z q) = phaseMul z (g q)) :
    ∃ g' : U × EuclideanSpace ℂ (Fin K) → U × W, ContinuousOn g' P ∧
      (∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g' (phaseMul z q) = phaseMul z (g' q)) ∧
      (∀ q ∈ P, ‖g' q - g q‖ ≤ r) ∧ (∀ q ∈ P, f (g' q) ≤ f (g q) + η) ∧
      (∀ q ∈ P, sliceVal j g q ∉ closedBall b.x (3 * b.ρ) → g' q = g q) ∧
      ∀ q ∈ P, c₀ ≤ ‖q.2 j‖ → sliceVal j g q ∈ ball b.x (2 * b.ρ) →
        f (g' q) ≤ f (g q) + η - b.lam * r ^ 2 / 2 := by
  have hρ := b.ρ_pos
  have hlam := b.lam_pos
  have hcoord : Continuous fun q : U × EuclideanSpace ℂ (Fin K) ↦ ‖q.2 j‖ := by fun_prop
  set S := P ∩ {q : U × EuclideanSpace ℂ (Fin K) | c₀ / 2 ≤ ‖q.2 j‖} with hS
  have hS0 : ∀ q ∈ S, q.2 j ≠ 0 := fun q hq ↦ norm_pos_iff.1 ((half_pos hc₀).trans_le hq.2)
  have hph : ∀ q ∈ S, ‖phase j q‖ = 1 := fun q hq ↦ norm_phase (hS0 q hq)
  have hfinv : ∀ z : ℂ, ‖z‖ = 1 → ∀ y : U × W, f (phaseMul z y) = f y := fun z hz y ↦
    hinv y.1 y.2 z hz
  have hSinv : ∀ q ∈ S, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ S := fun q hq z hz ↦ by
    refine ⟨hPinv q hq.1 z hz, ?_⟩
    change c₀ / 2 ≤ ‖(z • q.2) j‖
    rw [PiLp.smul_apply, norm_smul, hz, one_mul]
    exact hq.2
  -- the family on the slice
  set G := sliceVal j g with hG
  have hGc : ContinuousOn G S := ContinuousOn.phaseMul
    (Complex.continuous_conj.comp_continuousOn (continuousOn_phase j hS0))
    (hg.mono inter_subset_left)
  have hGinv : ∀ q ∈ S, ∀ z : ℂ, ‖z‖ = 1 → G (phaseMul z q) = G q := fun q hq z hz ↦ by
    rw [hG, sliceVal, sliceVal, phase_phaseMul q hz, hge q hq.1 z hz, phaseMul_phaseMul, map_mul,
      mul_right_comm, conj_mul_self_of_norm hz, one_mul]
  have hgG : ∀ q ∈ S, phaseMul (phase j q) (G q) = g q := fun q hq ↦ by
    rw [hG, sliceVal, phaseMul_phaseMul, mul_conj_self_of_norm (hph q hq), phaseMul_one]
  -- the direction field
  set Φ : U × EuclideanSpace ℂ (Fin K) → EuclideanSpace ℝ (Fin n) := fun q ↦
    (InnerProductSpace.toDual ℝ _).symm ((fderiv ℝ f (G q)).comp b.B) with hΦ
  have hΦc : ContinuousOn Φ S := (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    ((hf'.comp_continuousOn hGc).clm_comp continuousOn_const)
  obtain ⟨ν, hν1, hν2, hν3, hν4⟩ := exists_unit_direction hP hPinv hdim (half_pos hc₀) hΦc
    (fun q hq z hz ↦ by simp only [hΦ, hGinv q hq z hz]) (show 0 < η / r by positivity)
  have hν5 : ∀ q ∈ S, -(η / r) ≤ fderiv ℝ f (G q) (b.B (ν q)) := fun q hq ↦ by
    have h1 := hν4 q hq
    rwa [hΦ, InnerProductSpace.toDual_symm_apply] at h1
  -- the cutoff
  set a₁ : U × EuclideanSpace ℂ (Fin K) → ℝ := fun q ↦
    max 0 (min 1 ((‖q.2 j‖ - c₀ / 2) / (c₀ / 2))) with ha₁
  set a₂ : U × EuclideanSpace ℂ (Fin K) → ℝ := fun q ↦
    max 0 (min 1 ((3 * b.ρ - ‖G q - b.x‖) / b.ρ)) with ha₂
  have ha₁0 : ∀ q, 0 ≤ a₁ q := fun q ↦ le_max_left _ _
  have ha₂0 : ∀ q, 0 ≤ a₂ q := fun q ↦ le_max_left _ _
  have ha₁1 : ∀ q, a₁ q ≤ 1 := fun q ↦ max_le zero_le_one (min_le_left _ _)
  have ha₂1 : ∀ q, a₂ q ≤ 1 := fun q ↦ max_le zero_le_one (min_le_left _ _)
  set t : U × EuclideanSpace ℂ (Fin K) → ℝ := fun q ↦ r * (a₁ q * a₂ q) with ht
  have ht0 : ∀ q, 0 ≤ t q := fun q ↦ mul_nonneg hr.le (mul_nonneg (ha₁0 q) (ha₂0 q))
  have htr : ∀ q, t q ≤ r := fun q ↦
    mul_le_of_le_one_right hr.le
      ((mul_le_of_le_one_left (ha₂0 q) (ha₁1 q)).trans (ha₂1 q))
  have htc : ContinuousOn t S := by
    have hcl : Continuous fun x : ℝ ↦ max 0 (min 1 x) := by fun_prop
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact (hcl.comp ((hcoord.sub continuous_const).div_const _)).continuousOn
    · exact hcl.comp_continuousOn
        ((continuousOn_const.sub (hGc.sub continuousOn_const).norm).div_const _)
  classical
  set g' : U × EuclideanSpace ℂ (Fin K) → U × W := fun q ↦
    if c₀ / 2 ≤ ‖q.2 j‖ then phaseMul (phase j q) (G q - t q • b.B (ν q)) else g q with hg'
  have hg'S : ∀ q ∈ S, g' q = phaseMul (phase j q) (G q - t q • b.B (ν q)) := fun q hq ↦
    ite_eq_left hq.2
  have hsub : ∀ q ∈ S, g' q - g q = phaseMul (phase j q) (-(t q • b.B (ν q))) := fun q hq ↦ by
    rw [hg'S q hq]
    conv_lhs => rw [← hgG q hq]
    rw [phaseMul_sub]
    congr 1
    abel
  have hzero : ∀ q ∈ P, (q ∈ S → t q = 0) → g' q = g q := fun q hq h ↦ by
    by_cases hqS : c₀ / 2 ≤ ‖q.2 j‖
    · rw [hg'S q ⟨hq, hqS⟩, h ⟨hq, hqS⟩, zero_smul, sub_zero, hgG q ⟨hq, hqS⟩]
    · exact ite_eq_right hqS
  have hB : ∀ q ∈ S, ‖b.B (ν q)‖ ≤ 1 := fun q hq ↦
    (b.B.le_opNorm _).trans (by rw [hν3 q hq, mul_one]; exact b.norm_le)
  have hlow : ∀ q ∈ S, f (g' q) ≤ f (g q) + η / r * t q - b.lam * t q ^ 2 / 2 := fun q hq ↦ by
    have e1 : f (g' q) = f (G q - t q • b.B (ν q)) := by rw [hg'S q hq, hfinv _ (hph q hq)]
    have e2 : f (g q) = f (G q) := by rw [← hgG q hq, hfinv _ (hph q hq)]
    rw [e1, e2]
    by_cases hball : G q ∈ ball b.x (3 * b.ρ)
    · exact b.le_of_displacement hf hball (hν3 q hq) (hν5 q hq) (ht0 q) ((htr q).trans hrρ)
    · have h1 : a₂ q = 0 := by
        rw [mem_ball, dist_eq_norm, not_lt] at hball
        exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
          (by linarith) hρ.le))
      have h2 : t q = 0 := by simp only [ht, h1, mul_zero]
      rw [h2]
      simp
  have hηt : ∀ q, η / r * t q ≤ η := fun q ↦ by
    calc η / r * t q ≤ η / r * r := by gcongr; exact htr q
      _ = η := by field_simp
  refine ⟨g', ?_, fun q hq z hz ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq h ↦ ?_,
    fun q hq hc hs ↦ ?_⟩
  · -- continuity
    set S' := P ∩ {q : U × EuclideanSpace ℂ (Fin K) | ‖q.2 j‖ ≤ c₀ / 2} with hS'
    have hSc : IsClosed S := hP.isClosed.inter (isClosed_le continuous_const hcoord)
    have hSc' : IsClosed S' := hP.isClosed.inter (isClosed_le hcoord continuous_const)
    have hun : P = S ∪ S' := by
      ext q
      constructor
      · intro hq
        rcases le_total (c₀ / 2) ‖q.2 j‖ with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have h1 : ContinuousOn g' S := (ContinuousOn.phaseMul (continuousOn_phase j hS0)
      (hGc.sub (htc.smul (b.B.continuous.comp_continuousOn hν1)))).congr hg'S
    have h2 : ContinuousOn g' S' := (hg.mono inter_subset_left).congr fun q hq ↦
      hzero q hq.1 fun _ ↦ by
        have h3 : a₁ q = 0 := max_eq_left ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (by have : ‖q.2 j‖ ≤ c₀ / 2 := hq.2; linarith)
            (half_pos hc₀).le))
        simp only [ht, h3, zero_mul, mul_zero]
    rw [hun]
    exact h1.union_of_isClosed h2 hSc hSc'
  · -- equivariance
    have hnorm : ‖(phaseMul z q).2 j‖ = ‖q.2 j‖ := by
      change ‖(z • q.2) j‖ = _
      rw [PiLp.smul_apply, norm_smul, hz, one_mul]
    by_cases hqS : c₀ / 2 ≤ ‖q.2 j‖
    · have hq' : q ∈ S := ⟨hq, hqS⟩
      have e1 : t (phaseMul z q) = t q := by
        simp only [ht, ha₁, ha₂, hnorm, hGinv q hq' z hz]
      rw [hg'S _ (hSinv q hq' z hz), hg'S q hq', phase_phaseMul q hz, hGinv q hq' z hz,
        hν2 q hq' z hz, e1, phaseMul_phaseMul]
    · rw [hg']
      simp only [hnorm, hqS, ite_false]
      exact hge q hq z hz
  · by_cases hqS : c₀ / 2 ≤ ‖q.2 j‖
    · have hq' : q ∈ S := ⟨hq, hqS⟩
      rw [hsub q hq', norm_phaseMul (hph q hq'), norm_neg, norm_smul, Real.norm_of_nonneg (ht0 q)]
      nlinarith [htr q, hB q hq', ht0 q, norm_nonneg (b.B (ν q))]
    · rw [hzero q hq fun h ↦ absurd h.2 hqS, sub_self, norm_zero]
      exact hr.le
  · by_cases hqS : c₀ / 2 ≤ ‖q.2 j‖
    · have e1 := hlow q ⟨hq, hqS⟩
      have e2 : 0 ≤ b.lam * t q ^ 2 / 2 := by positivity
      linarith [hηt q]
    · rw [hzero q hq fun h ↦ absurd h.2 hqS]
      linarith
  · refine hzero q hq fun _ ↦ ?_
    have h1 : a₂ q = 0 := by
      rw [mem_closedBall, dist_eq_norm, not_le] at h
      exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (by linarith) hρ.le))
    simp only [ht, h1, mul_zero]
  · have hq' : q ∈ S := ⟨hq, by change c₀ / 2 ≤ ‖q.2 j‖; linarith⟩
    have h1 : a₁ q = 1 := by
      have : 1 ≤ (‖q.2 j‖ - c₀ / 2) / (c₀ / 2) := by
        rw [le_div_iff₀ (half_pos hc₀)]
        linarith
      rw [ha₁]
      simp only [min_eq_left this]
      exact max_eq_right zero_le_one
    have h2 : a₂ q = 1 := by
      rw [mem_ball, dist_eq_norm] at hs
      have : 1 ≤ (3 * b.ρ - ‖G q - b.x‖) / b.ρ := by
        rw [le_div_iff₀ hρ]
        linarith
      rw [ha₂]
      simp only [min_eq_left this]
      exact max_eq_right zero_le_one
    have h3 : t q = r := by simp only [ht, h1, h2, mul_one]
    have e1 := hlow q hq'
    rw [h3] at e1
    have e3 : η / r * r = η := by field_simp
    linarith

omit [FiniteDimensional ℂ W] in
/- **Several steps.** Successive displacements in finitely many balls of negative directions. -/
theorem exists_push_list {n : ℕ} {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (hf' : Continuous (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    {P : Set (U × EuclideanSpace ℂ (Fin K))} (hP : IsCompact P)
    (hPinv : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ P)
    (hdim : ∀ j, dimH (P ∩ {q | (q.2 j).im = 0}) < n) {c₀ : ℝ} (hc₀ : 0 < c₀) {r : ℝ} (hr : 0 < r)
    {η : ℝ} (hη : 0 < η) {Δ : ℝ} (l : List (Fin K × NegativeBall f n))
    (hrρ : ∀ p ∈ l, r ≤ p.2.ρ) (hΔ : ∀ p ∈ l, Δ ≤ p.2.lam * r ^ 2 / 2)
    {g : U × EuclideanSpace ℂ (Fin K) → U × W} (hg : ContinuousOn g P)
    (hge : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g (phaseMul z q) = phaseMul z (g q)) :
    ∃ g' : U × EuclideanSpace ℂ (Fin K) → U × W, ContinuousOn g' P ∧
      (∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → g' (phaseMul z q) = phaseMul z (g' q)) ∧
      (∀ q ∈ P, ‖g' q - g q‖ ≤ l.length * r) ∧
      (∀ q ∈ P, f (g' q) ≤ f (g q) + l.length * η) ∧
      (∀ q ∈ P, (g q).2 = 0 → (∀ p ∈ l, g q ∉ closedBall p.2.x (3 * p.2.ρ)) → g' q = g q) ∧
      ∀ p ∈ l, ∀ q ∈ P, c₀ ≤ ‖q.2 p.1‖ →
        sliceVal p.1 g q ∈ ball p.2.x (2 * p.2.ρ - l.length * r) →
        f (g' q) ≤ f (g q) + l.length * η - Δ := by
  induction l generalizing g with
  | nil => exact ⟨g, hg, hge, by simp, by simp, by simp, by simp⟩
  | cons p l ih =>
    obtain ⟨g₁, h1, h2, h3, h4, h5, h6⟩ := exists_push hf hf' hinv p.2 hP hPinv (hdim p.1) hc₀ hr
      (hrρ p (by simp)) hη hg hge
    obtain ⟨g', i1, i2, i3, i4, i5, i6⟩ := ih (fun p' hp' ↦ hrρ p' (by simp [hp']))
      (fun p' hp' ↦ hΔ p' (by simp [hp'])) h1 h2
    have hl : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hlen : ((p :: l).length : ℝ) = l.length + 1 := by simp
    rw [hlen]
    refine ⟨g', i1, i2, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq h0 hb ↦ ?_,
      fun p' hp' q hq hc hs ↦ ?_⟩
    · have e1 := norm_sub_le_norm_sub_add_norm_sub (g' q) (g₁ q) (g q)
      linarith [i3 q hq, h3 q hq]
    · linarith [i4 q hq, h4 q hq]
    · have e1 : sliceVal p.1 g q = g q := by
        rw [sliceVal, phaseMul, h0, smul_zero, ← h0]
      have e2 : g₁ q = g q := h5 q hq (by rw [e1]; exact hb p (by simp))
      rw [i5 q hq (by rw [e2, h0]) fun p' hp' ↦ by rw [e2]; exact hb p' (by simp [hp']), e2]
    · rcases List.mem_cons.1 hp' with rfl | hp'
      · have e2 := h6 q hq hc (ball_subset_ball (by nlinarith) hs)
        linarith [i4 q hq, hΔ p' (by simp)]
      · have hq0 : q.2 p'.1 ≠ 0 := norm_pos_iff.1 (hc₀.trans_le hc)
        have e4 : ‖sliceVal p'.1 g₁ q - sliceVal p'.1 g q‖ ≤ r := by
          rw [sliceVal, sliceVal, phaseMul_sub, norm_phaseMul (by
            rw [RCLike.norm_conj, norm_phase hq0])]
          exact h3 q hq
        have e5 : sliceVal p'.1 g₁ q ∈ ball p'.2.x (2 * p'.2.ρ - l.length * r) := by
          rw [mem_ball, dist_eq_norm] at hs ⊢
          have e6 := norm_sub_le_norm_sub_add_norm_sub (sliceVal p'.1 g₁ q) (sliceVal p'.1 g q)
            p'.2.x
          linarith
        linarith [i6 p' hp' q hq hc e5, h4 q hq]

/- A unit vector of `ℂᵏ⁺¹` has a coordinate of modulus at least `1 / (k + 1)`. -/
theorem exists_large_coord {k : ℕ} {s : EuclideanSpace ℂ (Fin (k + 1))} (hs : ‖s‖ = 1) :
    ∃ j, 1 / ((k : ℝ) + 1) ≤ ‖s j‖ := by
  by_contra! h
  have h1 : ∑ i, ‖s i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hs, one_pow]
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h2 : ∑ i, ‖s i‖ ^ 2 < ∑ _i : Fin (k + 1), 1 / ((k : ℝ) + 1) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [h i, norm_nonneg (s i)]
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  rw [mul_one_div_cancel hk.ne'] at h2
  exact lt_irrefl _ h2

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
