/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and conditional uniqueness of continuous-time mirror descent

This module proves `continuous_time_mirror_descent_exists_unique`, establishing global
existence and conditional uniqueness for the continuous-time mirror descent differential
inclusion
$$-\bigl(\nabla^2 \Phi(x(t)) \dot{x}(t) + c(t)\bigr) \in N_K(x(t)) \quad \text{a.e. } t \ge 0$$
on a compact convex set $K \subseteq \mathbb{R}^N$ with an $\alpha$-strongly convex twice
differentiable regularizer $\Phi$, continuous inverse Hessian on $K$, and continuous cost
$c : [0, \infty) \to \mathbb{R}^N$ (Bubeck–Cohen–Lee–Lee–Mądry, STOC 2018 / SODA 2019 /
SICOMP 2021).

## Proof overview

1. **Gradient, Hessian symmetry, continuity, and coercivity**: Using the invertibility of
   $\nabla^2 \Phi(x)$ on $K$, $\Phi$ is differentiable in a neighborhood of each $x \in K$,
   so $\nabla^2 \Phi(x)$ is symmetric (`second_derivative_symmetric_of_eventually_of_real`),
   continuous on $K$ (as the inverse of the continuous map `Hinv`), and $\alpha$-coercive along
   directions in $K$.
2. **Existence via discrete proximal mirror descent**: For dyadic step sizes $h_k = 2^{-k}$,
   the discrete proximal iterates $x^{(k)}_{m+1} = \arg\min_{y \in K} \{h_k \langle c(m h_k), y
   \rangle + D_\Phi(y, x^{(k)}_m)\}$ satisfy the uniform Lipschitz bound
   $\|x^{(k)}_{m+1} - x^{(k)}_m\| \le (M_T / \alpha) h_k$ on $[0, T]$. Cantor diagonalization
   on dyadic rationals yields a locally Lipschitz (hence absolutely continuous and a.e.
   differentiable) limit $x : \mathbb{R} \to K$ satisfying the integral variational inequality
   $\langle \nabla \Phi(x(t)) - \nabla \Phi(x(s)) + \int_s^t c(\tau)\,d\tau, y - x(t) \rangle
   \ge -C_T (t - s)^2$, whose $s \uparrow t$ limit gives the normal-cone inclusion a.e.
3. **Uniqueness via Grönwall**: When $\nabla^2 \Phi$ is $L$-Lipschitz on $K$, every solution
   satisfies $\|\dot{x}(t)\| \le M_T / \alpha$ a.e. on $[0, T]$, and the absolutely continuous
   quadratic energy $E(t) = \frac{1}{2} \langle \nabla^2 \Phi(x(t))(x(t) - y(t)), x(t) - y(t)
   \rangle$ satisfies $\dot{E}(t) \le \frac{3 L M_T}{\alpha^2} E(t)$ a.e. with $E(0) = 0$,
   forcing $E \equiv 0$ and hence $x = y$ on $[0, \infty)$.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped NNReal RealInnerProductSpace

namespace MathlibExt.Analysis.Convex.MirrorDescent

/-- The second Fréchet derivative, identified with an operator by the Euclidean inner product. -/
noncomputable def hessian {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ Φ) x)

/-- The outward normal cone, with `⟪n, y - x⟫ ≤ 0` for every `y ∈ K`. -/
def normalCone {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {n | x ∈ K ∧ ∀ y ∈ K, inner ℝ n (y - x) ≤ 0}

/-- A trajectory on nonnegative time; absolute continuity is required on every finite horizon.
The normal vector is `-(∇²Φ(x) ẋ + c)`, so the inclusion has the outward-normal sign. -/
def IsContinuousTimeMirrorDescent {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ) (c x : ℝ → EuclideanSpace ℝ (Fin N))
    (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  x 0 = x₀ ∧
    (∀ t ≥ 0, x t ∈ K) ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval x 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
      ∃ v : EuclideanSpace ℝ (Fin N), HasDerivAt x v t ∧
        -(hessian Φ (x t) v + c t) ∈ normalCone K (x t)

/-! ### Section 1: Euclidean gradient, Hessian symmetry, continuity, and coercivity -/

private noncomputable def grad {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ Φ x)

private lemma inner_grad_eq_fderiv {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (grad Φ x) v = fderiv ℝ Φ x v := by
  simp [grad]

private lemma hasFDerivAt_grad {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (h2 : DifferentiableAt ℝ (fderiv ℝ Φ) x) :
    HasFDerivAt (grad Φ) (hessian Φ x) x := by
  let L : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  exact L.hasFDerivAt.comp x h2.hasFDerivAt

private lemma eventually_differentiableAt_of_invertible_hessian {N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)}
    (h1 : DifferentiableAt ℝ Φ x)
    (h2 : DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (Hinv_x : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinv : Hinv_x.comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y := by
  by_cases hfx : fderiv ℝ Φ x ≠ 0
  · have hcont : ContinuousAt (fderiv ℝ Φ) x := h2.continuousAt
    have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ Φ y ≠ 0 :=
      hcont.eventually (isOpen_ne.mem_nhds hfx)
    filter_upwards [hne] with y hy
    by_contra hnd
    exact hy (fderiv_zero_of_not_differentiableAt hnd)
  · push Not at hfx
    have hgd : HasFDerivAt (grad Φ) (hessian Φ x) x := hasFDerivAt_grad Φ h2
    have hlittle := hgd.isLittleO
    have hM : 0 < ‖Hinv_x‖ + 1 := by positivity
    have hev := (Asymptotics.isLittleO_iff.mp hlittle)
      (show (0 : ℝ) < (2 * (‖Hinv_x‖ + 1))⁻¹ by positivity)
    filter_upwards [hev] with y hy
    by_cases hyx : y = x
    · subst hyx; exact h1
    · by_contra hnd
      have hfy : fderiv ℝ Φ y = 0 := fderiv_zero_of_not_differentiableAt hnd
      have hgy : grad Φ y = 0 := by simp [grad, hfy]
      have hgx : grad Φ x = 0 := by simp [grad, hfx]
      rw [hgy, hgx, sub_zero, zero_sub, norm_neg] at hy
      have hlb : ‖y - x‖ ≤ ‖Hinv_x‖ * ‖hessian Φ x (y - x)‖ := by
        have hcomp : Hinv_x (hessian Φ x (y - x)) = y - x := by
          have := ContinuousLinearMap.ext_iff.mp hinv (y - x)
          simpa using this
        calc
          ‖y - x‖ = ‖Hinv_x (hessian Φ x (y - x))‖ := by rw [hcomp]
          _ ≤ ‖Hinv_x‖ * ‖hessian Φ x (y - x)‖ := Hinv_x.le_opNorm _
      have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hbound : ‖Hinv_x‖ * ‖hessian Φ x (y - x)‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ := by
        calc
          ‖Hinv_x‖ * ‖hessian Φ x (y - x)‖
            ≤ (‖Hinv_x‖ + 1) * ((2 * (‖Hinv_x‖ + 1))⁻¹ * ‖y - x‖) := by
                have h1' : ‖Hinv_x‖ * ‖hessian Φ x (y - x)‖ ≤
                    (‖Hinv_x‖ + 1) * ‖hessian Φ x (y - x)‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
                exact le_trans h1' (mul_le_mul_of_nonneg_left hy hM.le)
          _ = (1 / 2 : ℝ) * ‖y - x‖ := by field_simp [hM.ne']
      linarith

private lemma hessian_symmetric {N : ℕ} (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)}
    (h1 : DifferentiableAt ℝ Φ x)
    (h2 : DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (Hinv_x : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinv : Hinv_x.comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (hessian Φ x u) v = inner ℝ u (hessian Φ x v) := by
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt Φ (fderiv ℝ Φ y) y := by
    filter_upwards [eventually_differentiableAt_of_invertible_hessian Φ h1 h2 Hinv_x hinv] with y hy
    exact hy.hasFDerivAt
  have hsymm := second_derivative_symmetric_of_eventually_of_real hev h2.hasFDerivAt u v
  rw [hessian, InnerProductSpace.continuousLinearMapOfBilin_apply, real_inner_comm,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  exact hsymm

private lemma hessian_continuousOn {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (Hinv : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinverse : ∀ x ∈ K,
      (hessian Φ x).comp (Hinv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
      (Hinv x).comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (hHinv : ContinuousOn Hinv K) :
    ContinuousOn (hessian Φ) K := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hHx_pos : 0 < ‖hessian Φ x‖ + 1 := by positivity
  let δ_op : ℝ := min ((2 * (‖hessian Φ x‖ + 1))⁻¹)
    (ε / (2 * (‖hessian Φ x‖ + 1) ^ 2))
  have hδ_op : 0 < δ_op := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hHinv x hx) δ_op hδ_op
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have hHdiff : ‖Hinv y - Hinv x‖ < δ_op := by
    simpa [dist_eq_norm] using hball hy hdist
  have hdiff_id : hessian Φ y - hessian Φ x =
      -((hessian Φ x).comp ((Hinv y - Hinv x).comp (hessian Φ y))) := by
    apply ContinuousLinearMap.ext
    intro v
    have h2 : Hinv y (hessian Φ y v) = v := by
      have := ContinuousLinearMap.ext_iff.mp (hinverse y hy).2 v
      simpa using this
    have h3 : hessian Φ x (Hinv x (hessian Φ y v)) = hessian Φ y v := by
      have := ContinuousLinearMap.ext_iff.mp (hinverse x hx).1 (hessian Φ y v)
      simpa using this
    simp only [sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
    rw [map_sub, h2, h3]
    abel
  have hnorm_diff : ‖hessian Φ y - hessian Φ x‖ ≤
      ‖hessian Φ x‖ * ‖Hinv y - Hinv x‖ * ‖hessian Φ y‖ := by
    rw [hdiff_id, norm_neg]
    calc
      ‖(hessian Φ x).comp ((Hinv y - Hinv x).comp (hessian Φ y))‖
        ≤ ‖hessian Φ x‖ * ‖(Hinv y - Hinv x).comp (hessian Φ y)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖hessian Φ x‖ * (‖Hinv y - Hinv x‖ * ‖hessian Φ y‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖hessian Φ x‖ * ‖Hinv y - Hinv x‖ * ‖hessian Φ y‖ := by ring
  have hsmall : ‖hessian Φ x‖ * ‖Hinv y - Hinv x‖ ≤ 1 / 2 := by
    have h1 : ‖Hinv y - Hinv x‖ ≤ (2 * (‖hessian Φ x‖ + 1))⁻¹ :=
      le_trans hHdiff.le (min_le_left _ _)
    calc
      ‖hessian Φ x‖ * ‖Hinv y - Hinv x‖
        ≤ (‖hessian Φ x‖ + 1) * (2 * (‖hessian Φ x‖ + 1))⁻¹ :=
            mul_le_mul (by linarith) h1 (norm_nonneg _) hHx_pos.le
      _ = 1 / 2 := by field_simp [hHx_pos.ne']
  have hHy_le : ‖hessian Φ y‖ ≤ 2 * ‖hessian Φ x‖ := by
    have htri : ‖hessian Φ y‖ - ‖hessian Φ x‖ ≤ ‖hessian Φ y - hessian Φ x‖ :=
      norm_sub_norm_le _ _
    have h1 : ‖hessian Φ y - hessian Φ x‖ ≤ (1 / 2) * ‖hessian Φ y‖ :=
      le_trans hnorm_diff (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    linarith
  rw [dist_eq_norm]
  have h2 : ‖Hinv y - Hinv x‖ < ε / (2 * (‖hessian Φ x‖ + 1) ^ 2) :=
    lt_of_lt_of_le hHdiff (min_le_right _ _)
  calc
    ‖hessian Φ y - hessian Φ x‖
      ≤ ‖hessian Φ x‖ * ‖Hinv y - Hinv x‖ * (2 * ‖hessian Φ x‖) :=
          le_trans hnorm_diff (mul_le_mul_of_nonneg_left hHy_le (by positivity))
    _ = 2 * ‖hessian Φ x‖ ^ 2 * ‖Hinv y - Hinv x‖ := by ring
    _ ≤ 2 * (‖hessian Φ x‖ + 1) ^ 2 * ‖Hinv y - Hinv x‖ := by
          nlinarith [norm_nonneg (hessian Φ x), norm_nonneg (Hinv y - Hinv x)]
    _ < 2 * (‖hessian Φ x‖ + 1) ^ 2 * (ε / (2 * (‖hessian Φ x‖ + 1) ^ 2)) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
    _ = ε := by field_simp [hHx_pos.ne']

private lemma bregman_symm_ge {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ} {α : ℝ}
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ K) (hy : y ∈ K) :
    α * ‖y - x‖ ^ 2 ≤ inner ℝ (grad Φ y - grad Φ x) (y - x) := by
  have h1 := hstrong x hx y hy
  have h2 := hstrong y hy x hx
  rw [norm_sub_rev] at h2
  have hsum : bregman Φ (fderiv ℝ Φ) x y + bregman Φ (fderiv ℝ Φ) y x =
      inner ℝ (grad Φ y - grad Φ x) (y - x) := by
    simp only [bregman, inner_sub_left, inner_grad_eq_fderiv]
    have hneg : fderiv ℝ Φ y (x - y) = -fderiv ℝ Φ y (y - x) := by
      rw [← map_neg, neg_sub]
    rw [hneg]
    ring
  linarith

private lemma hessian_coercive_diff {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hKconvex : Convex ℝ K)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {x y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ K) (hy : y ∈ K) :
    α * ‖y - x‖ ^ 2 ≤ inner ℝ (hessian Φ x (y - x)) (y - x) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => x + s • (y - x)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ K := by
    intro s hs
    have : γ s = (1 - s) • x + s • y := by
      dsimp only [γ]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [this]
    exact hKconvex hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) ((1 : ℝ) • (y - x)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    simpa [γ, one_smul] using h1.const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hg_deriv : HasDerivAt (fun s => grad Φ (γ s)) (hessian Φ x (y - x)) 0 := by
    have hgrad : HasFDerivAt (grad Φ) (hessian Φ x) (γ 0) := by
      rw [hγ0]; exact hasFDerivAt_grad Φ (hΦ x hx).2
    exact hgrad.comp_hasDerivAt (0 : ℝ) hγ_deriv
  have hphi_deriv : HasDerivAt (fun s => inner ℝ (grad Φ (γ s) - grad Φ x) (y - x))
      (inner ℝ (hessian Φ x (y - x)) (y - x)) 0 := by
    have h1 := (hg_deriv.sub_const (grad Φ x)).inner ℝ (hasDerivAt_const (0 : ℝ) (y - x))
    simpa [γ] using h1
  have htend : Tendsto (fun s : ℝ => s⁻¹ * inner ℝ (grad Φ (γ s) - grad Φ x) (y - x))
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (hessian Φ x (y - x)) (y - x))) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hphi_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun s (hs : 0 < s) => hs.ne')
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [slope_def_field, γ, div_eq_inv_mul]
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      α * ‖y - x‖ ^ 2 ≤ s⁻¹ * inner ℝ (grad Φ (γ s) - grad Φ x) (y - x) := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with s hs
    have hsym := bregman_symm_ge hstrong hx (hγ_mem s ⟨hs.1.le, hs.2.le⟩)
    have hsub : γ s - x = s • (y - x) := by simp [γ]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, mul_pow, inner_smul_right] at hsym
    have hdiv : α * (s ^ 2 * ‖y - x‖ ^ 2) / s ^ 2 ≤
        (s * inner ℝ (grad Φ (γ s) - grad Φ x) (y - x)) / s ^ 2 :=
      div_le_div_of_nonneg_right hsym (sq_nonneg s)
    have hsne : s ≠ 0 := hs.1.ne'
    have h1 : α * (s ^ 2 * ‖y - x‖ ^ 2) / s ^ 2 = α * ‖y - x‖ ^ 2 := by field_simp [hsne]
    have h2 : s * inner ℝ (grad Φ (γ s) - grad Φ x) (y - x) / s ^ 2 =
        s⁻¹ * inner ℝ (grad Φ (γ s) - grad Φ x) (y - x) := by field_simp [hsne]
    linarith
  exact ge_of_tendsto htend hle

private lemma hessian_coercive_curve {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} {v : EuclideanSpace ℝ (Fin N)}
    (ht : 0 ≤ t) (hγK : ∀ s ≥ 0, γ s ∈ K) (hγd : HasDerivAt γ v t) :
    α * ‖v‖ ^ 2 ≤ inner ℝ (hessian Φ (γ t) v) v := by
  have hgt : HasDerivAt (fun s => grad Φ (γ s)) (hessian Φ (γ t) v) t :=
    (hasFDerivAt_grad Φ (hΦ (γ t) (hγK t ht)).2).comp_hasDerivAt t hγd
  have htend_v : Tendsto (fun s : ℝ => (s - t)⁻¹ • (γ s - γ t)) (𝓝[>] t) (𝓝 v) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hγd).mono_left
      (nhdsWithin_mono t (s := Set.Ioi t) fun s (hs : t < s) => hs.ne')
    exact h.congr fun s => slope_def_module γ t s
  have htend_g : Tendsto (fun s : ℝ => (s - t)⁻¹ • (grad Φ (γ s) - grad Φ (γ t)))
      (𝓝[>] t) (𝓝 (hessian Φ (γ t) v)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hgt).mono_left
      (nhdsWithin_mono t (s := Set.Ioi t) fun s (hs : t < s) => hs.ne')
    exact h.congr fun s => slope_def_module (fun r => grad Φ (γ r)) t s
  have htend_lhs : Tendsto (fun s : ℝ => α * ‖(s - t)⁻¹ • (γ s - γ t)‖ ^ 2)
      (𝓝[>] t) (𝓝 (α * ‖v‖ ^ 2)) :=
    ((htend_v.norm.pow 2).const_mul α)
  have htend_rhs : Tendsto (fun s : ℝ =>
      inner ℝ ((s - t)⁻¹ • (grad Φ (γ s) - grad Φ (γ t))) ((s - t)⁻¹ • (γ s - γ t)))
      (𝓝[>] t) (𝓝 (inner ℝ (hessian Φ (γ t) v) v)) :=
    htend_g.inner htend_v
  have hle : ∀ᶠ s in 𝓝[>] t,
      α * ‖(s - t)⁻¹ • (γ s - γ t)‖ ^ 2 ≤
        inner ℝ ((s - t)⁻¹ • (grad Φ (γ s) - grad Φ (γ t))) ((s - t)⁻¹ • (γ s - γ t)) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hst : 0 < s - t := sub_pos.mpr hs
    have hsym := bregman_symm_ge hstrong (hγK t ht) (hγK s (by linarith))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hst), mul_pow,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hmul := mul_le_mul_of_nonneg_left hsym (sq_nonneg (s - t)⁻¹)
    linarith [show (s - t)⁻¹ * ((s - t)⁻¹ * inner ℝ (grad Φ (γ s) - grad Φ (γ t)) (γ s - γ t)) =
      (s - t)⁻¹ ^ 2 * inner ℝ (grad Φ (γ s) - grad Φ (γ t)) (γ s - γ t) by ring,
      show α * ((s - t)⁻¹ ^ 2 * ‖γ s - γ t‖ ^ 2) =
        (s - t)⁻¹ ^ 2 * (α * ‖γ s - γ t‖ ^ 2) by ring]
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hle

/-! ### Section 2: Discrete proximal mirror descent and uniform Lipschitz interpolation -/

private lemma exists_proxStep {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ K)
    (g : EuclideanSpace ℝ (Fin N)) {h : ℝ} (hh : 0 ≤ h) :
    ∃ x' ∈ K,
      (∀ y ∈ K, 0 ≤ inner ℝ (grad Φ x' - grad Φ x + h • g) (y - x')) ∧
      ‖x' - x‖ ≤ (‖g‖ / α) * h := by
  let J : EuclideanSpace ℝ (Fin N) → ℝ := fun y =>
    Φ y - inner ℝ (grad Φ x) y + h * inner ℝ g y
  have hJcont : ContinuousOn J K := by
    have hΦcont : ContinuousOn Φ K := fun y hy => (hΦ y hy).1.continuousAt.continuousWithinAt
    have hlin1 : ContinuousOn (fun y => inner ℝ (grad Φ x) y) K :=
      (continuous_const.inner continuous_id).continuousOn
    have hlin2 : ContinuousOn (fun y => h * inner ℝ g y) K :=
      (continuous_const.mul (continuous_const.inner continuous_id)).continuousOn
    exact (hΦcont.sub hlin1).add hlin2
  obtain ⟨x', hx', hmin⟩ := hKcompact.exists_isMinOn ⟨x, hx⟩ hJcont
  have hopt : ∀ y ∈ K, 0 ≤ inner ℝ (grad Φ x' - grad Φ x + h • g) (y - x') := by
    intro y hy
    let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => x' + s • (y - x')
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ K := by
      intro s hs
      have : γ s = (1 - s) • x' + s • y := by
        dsimp only [γ]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hKconvex hx' hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hγ_d : HasDerivAt γ (y - x') 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s • (y - x')) ((1 : ℝ) • (y - x')) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (y - x')
      simpa [γ, one_smul] using h1.const_add x'
    have hJd : HasDerivAt (fun s => J (γ s))
        (inner ℝ (grad Φ x' - grad Φ x + h • g) (y - x')) 0 := by
      have h1 : HasDerivAt (fun s => Φ (γ s)) (inner ℝ (grad Φ x') (y - x')) 0 := by
        have hγ0 : γ 0 = x' := by simp [γ]
        have hf : HasFDerivAt Φ (fderiv ℝ Φ x') (γ 0) := by
          rw [hγ0]; exact (hΦ x' hx').1.hasFDerivAt
        rw [inner_grad_eq_fderiv]
        exact hf.comp_hasDerivAt (0 : ℝ) hγ_d
      have h2 : HasDerivAt (fun s => inner ℝ (grad Φ x) (γ s))
          (inner ℝ (grad Φ x) (y - x')) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (grad Φ x)).inner ℝ hγ_d
      have h3 : HasDerivAt (fun s => h * inner ℝ g (γ s))
          (h * inner ℝ g (y - x')) 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) g).inner ℝ hγ_d).const_mul h
      have htot := (h1.sub h2).add h3
      have hder : inner ℝ (grad Φ x') (y - x') - inner ℝ (grad Φ x) (y - x') +
          h * inner ℝ g (y - x') = inner ℝ (grad Φ x' - grad Φ x + h • g) (y - x') := by
        simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rwa [hder] at htot
    have htend := (hasDerivAt_iff_tendsto_slope.mp hJd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun s (hs : 0 < s) => hs.ne')
    have hnn : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun s => J (γ s)) 0 s := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [slope_def_field, sub_zero]
      have hle : J x' ≤ J (γ s) := hmin (hγ_mem s ⟨hs.1.le, hs.2.le⟩)
      have h0 : γ 0 = x' := by simp [γ]
      rw [h0]
      exact div_nonneg (sub_nonneg.mpr hle) hs.1.le
    exact ge_of_tendsto htend hnn
  have hdist : ‖x' - x‖ ≤ (‖g‖ / α) * h := by
    have hopt_x := hopt x hx
    have hsym := bregman_symm_ge hstrong hx hx'
    have hrew : inner ℝ (grad Φ x' - grad Φ x + h • g) (x - x') =
        -inner ℝ (grad Φ x' - grad Φ x) (x' - x) - h * inner ℝ g (x' - x) := by
      have h1 : x - x' = -(x' - x) := by abel
      rw [h1, inner_neg_right, inner_add_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      ring
    rw [hrew] at hopt_x
    have hcs : -inner ℝ g (x' - x) ≤ ‖g‖ * ‖x' - x‖ := by
      have h1 : |inner ℝ g (x' - x)| ≤ ‖g‖ * ‖x' - x‖ := abs_real_inner_le_norm g (x' - x)
      linarith [neg_le_abs (inner ℝ g (x' - x))]
    have hsq : α * ‖x' - x‖ ^ 2 ≤ (‖g‖ * h) * ‖x' - x‖ := by
      have h1 : inner ℝ (grad Φ x' - grad Φ x) (x' - x) ≤ h * (-inner ℝ g (x' - x)) := by linarith
      have h2 : h * (-inner ℝ g (x' - x)) ≤ h * (‖g‖ * ‖x' - x‖) :=
        mul_le_mul_of_nonneg_left hcs hh
      linarith
    by_cases h0 : ‖x' - x‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖x' - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 : α * ‖x' - x‖ ≤ ‖g‖ * h := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
  exact ⟨x', hx', hopt, hdist⟩

/-- Dyadic step size $h_k = 2^{-k}$. -/
private noncomputable def dyadicH (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

private lemma dyadicH_pos (k : ℕ) : 0 < dyadicH k := by
  unfold dyadicH; positivity

/-- Piecewise linear interpolation of a discrete sequence `seq : ℕ → E` with step size `h > 0`. -/
private noncomputable def pwLinear {N : ℕ} (seq : ℕ → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if t ≤ 0 then seq 0
  else
    let m : ℕ := Nat.floor (t / h)
    let θ : ℝ := t / h - (m : ℝ)
    (1 - θ) • seq m + θ • seq (m + 1)

private lemma pwLinear_grid {N : ℕ} (seq : ℕ → EuclideanSpace ℝ (Fin N)) {h : ℝ} (hh : 0 < h)
    (m : ℕ) : pwLinear seq h ((m : ℝ) * h) = seq m := by
  unfold pwLinear
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : 0 < (m : ℝ) * h := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hh
    simp only [not_le.mpr hpos, ↓reduceIte]
    have hdiv : (m : ℝ) * h / h = (m : ℝ) := mul_div_cancel_right₀ _ hh.ne'
    simp [hdiv]

private lemma pwLinear_mem {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} (hKconvex : Convex ℝ K)
    (seq : ℕ → EuclideanSpace ℝ (Fin N)) (hseq : ∀ m, seq m ∈ K) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    pwLinear seq h t ∈ K := by
  unfold pwLinear
  split_ifs with ht
  · exact hseq 0
  · push Not at ht
    have hdiv_nn : 0 ≤ t / h := div_nonneg ht.le hh.le
    set m : ℕ := Nat.floor (t / h)
    have hθ0 : 0 ≤ t / h - (m : ℝ) := sub_nonneg.mpr (Nat.floor_le hdiv_nn)
    have hθ1 : t / h - (m : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one (t / h)
      linarith
    exact hKconvex (hseq m) (hseq (m + 1)) (sub_nonneg.mpr hθ1) hθ0 (by ring)

private lemma pwLinear_lipschitzOn {N : ℕ} (seq : ℕ → EuclideanSpace ℝ (Fin N)) {h L : ℝ}
    (hh : 0 < h) (T : ℝ)
    (hstep : ∀ m : ℕ, (m : ℝ) * h ≤ T → ‖seq (m + 1) - seq m‖ ≤ L * h) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖pwLinear seq h t - pwLinear seq h s‖ ≤ L * |t - s| := by
  have hord : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      ‖pwLinear seq h t - pwLinear seq h s‖ ≤ L * (t - s) := by
    intro s t hs0 hst htT
    have hcell : ∀ (m : ℕ) (a b : ℝ), (m : ℝ) * h ≤ a → a ≤ b → b ≤ ((m + 1 : ℕ) : ℝ) * h →
        (m : ℝ) * h ≤ T → ‖pwLinear seq h b - pwLinear seq h a‖ ≤ L * (b - a) := by
      intro m a b hma hab hbm hmT
      have heval : ∀ u : ℝ, (m : ℝ) * h ≤ u → u ≤ ((m + 1 : ℕ) : ℝ) * h →
          pwLinear seq h u = seq m + ((u / h - (m : ℝ))) • (seq (m + 1) - seq m) := by
        intro u hmu hum
        by_cases hu0 : u = 0
        · subst hu0
          have hm0 : m = 0 := by
            by_contra hne
            have : (0 : ℝ) < (m : ℝ) * h :=
              mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hh
            linarith
          subst hm0; simp [pwLinear]
        · have hu_pos : 0 < u := lt_of_le_of_ne (le_trans (by positivity) hmu) (Ne.symm hu0)
          by_cases hu_eq : u = ((m + 1 : ℕ) : ℝ) * h
          · rw [hu_eq, pwLinear_grid seq hh (m + 1), mul_div_cancel_right₀ _ hh.ne']
            push_cast
            simp
          · have hu_lt : u < ((m + 1 : ℕ) : ℝ) * h := lt_of_le_of_ne hum hu_eq
            have hfl : Nat.floor (u / h) = m := by
              rw [Nat.floor_eq_iff (div_nonneg hu_pos.le hh.le)]
              exact ⟨(le_div_iff₀ hh).mpr hmu, by
                rw [div_lt_iff₀ hh]; simpa [Nat.cast_add, Nat.cast_one] using hu_lt⟩
            unfold pwLinear
            simp only [not_le.mpr hu_pos, ↓reduceIte]
            rw [hfl, sub_smul, one_smul, smul_sub]
            abel
      rw [heval b (le_trans hma hab) hbm, heval a hma (le_trans hab hbm)]
      have hsub : (seq m + (b / h - (m : ℝ)) • (seq (m + 1) - seq m)) -
          (seq m + (a / h - (m : ℝ)) • (seq (m + 1) - seq m)) =
          ((b - a) / h) • (seq (m + 1) - seq m) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hh.le)]
      calc
        (b - a) / h * ‖seq (m + 1) - seq m‖
          ≤ (b - a) / h * (L * h) :=
            mul_le_mul_of_nonneg_left (hstep m hmT) (div_nonneg (sub_nonneg.mpr hab) hh.le)
        _ = L * (b - a) := by field_simp [hh.ne']
    -- Induct on the number of grid cells between `⌊s/h⌋` and `⌊t/h⌋`.
    set ms : ℕ := Nat.floor (s / h)
    set mt : ℕ := Nat.floor (t / h)
    have hms_le : ms ≤ mt := Nat.floor_mono (div_le_div_of_nonneg_right hst hh.le)
    have hms_lo : (ms : ℝ) * h ≤ s := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hs0 hh.le))
    have hms_hi : s ≤ ((ms + 1 : ℕ) : ℝ) * h := by
      have := (Nat.lt_floor_add_one (s / h)).le
      have := (div_le_iff₀ hh).mp this
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hmt_lo : (mt : ℝ) * h ≤ t :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (le_trans hs0 hst) hh.le))
    have hmt_hi : t ≤ ((mt + 1 : ℕ) : ℝ) * h := by
      have := (Nat.lt_floor_add_one (t / h)).le
      have := (div_le_iff₀ hh).mp this
      simpa [Nat.cast_add, Nat.cast_one] using this
    by_cases hsame : ms = mt
    · rw [← hsame] at hmt_hi
      exact hcell ms s t hms_lo hst hmt_hi (le_trans hms_lo (le_trans hst htT))
    · have hlt : ms + 1 ≤ mt := Nat.succ_le_of_lt (lt_of_le_of_ne hms_le hsame)
      have hmid_le : ∀ k : ℕ, ms + 1 + k ≤ mt →
          ‖pwLinear seq h (((ms + 1 + k : ℕ) : ℝ) * h) -
            pwLinear seq h (((ms + 1 : ℕ) : ℝ) * h)‖ ≤ L * ((k : ℝ) * h) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            have hk' : ms + 1 + k ≤ mt := Nat.le_of_succ_le hk
            have htri := norm_sub_le_norm_sub_add_norm_sub
              (pwLinear seq h (((ms + 1 + (k + 1) : ℕ) : ℝ) * h))
              (pwLinear seq h (((ms + 1 + k : ℕ) : ℝ) * h))
              (pwLinear seq h (((ms + 1 : ℕ) : ℝ) * h))
            have h1 : ‖pwLinear seq h (((ms + 1 + (k + 1) : ℕ) : ℝ) * h) -
                pwLinear seq h (((ms + 1 + k : ℕ) : ℝ) * h)‖ ≤ L * h := by
              rw [pwLinear_grid seq hh, pwLinear_grid seq hh]
              have hleT : ((ms + 1 + k : ℕ) : ℝ) * h ≤ T := by
                have h1' : ((ms + 1 + k : ℕ) : ℝ) ≤ (mt : ℝ) := by exact_mod_cast hk'
                exact le_trans (mul_le_mul_of_nonneg_right h1' hh.le) (le_trans hmt_lo htT)
              simpa [Nat.add_assoc] using hstep (ms + 1 + k) hleT
            have h2 := ih hk'
            have hcast : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
            rw [hcast]
            linarith
      have h1 := hcell ms s (((ms + 1 : ℕ) : ℝ) * h) hms_lo hms_hi le_rfl
        (le_trans hms_lo (le_trans hst htT))
      have h2 := hmid_le (mt - (ms + 1)) (by omega)
      have h2' : ‖pwLinear seq h ((mt : ℝ) * h) -
          pwLinear seq h (((ms + 1 : ℕ) : ℝ) * h)‖ ≤
          L * ((mt : ℝ) * h - ((ms + 1 : ℕ) : ℝ) * h) := by
        have heq1 : ms + 1 + (mt - (ms + 1)) = mt := by omega
        have heq2 : ((mt - (ms + 1) : ℕ) : ℝ) * h =
            (mt : ℝ) * h - ((ms + 1 : ℕ) : ℝ) * h := by
          rw [Nat.cast_sub hlt]; ring
        rw [heq1, heq2] at h2
        exact h2
      have h3 := hcell mt ((mt : ℝ) * h) t le_rfl hmt_lo hmt_hi (le_trans hmt_lo htT)
      have htri1 := norm_sub_le_norm_sub_add_norm_sub (pwLinear seq h t)
        (pwLinear seq h ((mt : ℝ) * h)) (pwLinear seq h s)
      have htri2 := norm_sub_le_norm_sub_add_norm_sub (pwLinear seq h ((mt : ℝ) * h))
        (pwLinear seq h (((ms + 1 : ℕ) : ℝ) * h)) (pwLinear seq h s)
      linarith
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hord s t hs.1 hst ht.2
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hord t s ht.1 hts hs.2

/-! ### Section 3: Cantor diagonalization for locally uniformly Lipschitz sequences -/

/-- Enumerate dyadic rationals $a / 2^b \ge 0$ via `Nat.unpair`. -/
private noncomputable def dyadicRat (n : ℕ) : ℝ :=
  let p := Nat.unpair n
  (p.1 : ℝ) * dyadicH p.2

private lemma dyadicRat_nonneg (n : ℕ) : 0 ≤ dyadicRat n := by
  unfold dyadicRat
  exact mul_nonneg (Nat.cast_nonneg _) (dyadicH_pos _).le

private lemma dyadicRat_dense {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, |dyadicRat n - t| < ε ∧ dyadicRat n ≤ t := by
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have hhb : dyadicH b < ε := by
    unfold dyadicH
    simpa [one_div, inv_pow] using hb
  set a : ℕ := Nat.floor (t / dyadicH b)
  refine ⟨Nat.pair a b, ?_, ?_⟩
  · have hdiv_nn : 0 ≤ t / dyadicH b := div_nonneg ht (dyadicH_pos b).le
    have hlo : (a : ℝ) * dyadicH b ≤ t := (le_div_iff₀ (dyadicH_pos b)).mp (Nat.floor_le hdiv_nn)
    have hhi : t < ((a : ℝ) + 1) * dyadicH b := (div_lt_iff₀ (dyadicH_pos b)).mp
      (Nat.lt_floor_add_one (t / dyadicH b))
    have hval : dyadicRat (Nat.pair a b) = (a : ℝ) * dyadicH b := by
      simp [dyadicRat, Nat.unpair_pair]
    rw [hval, abs_of_nonpos (by linarith)]
    linarith
  · have hdiv_nn : 0 ≤ t / dyadicH b := div_nonneg ht (dyadicH_pos b).le
    have hval : dyadicRat (Nat.pair a b) = (a : ℝ) * dyadicH b := by
      simp [dyadicRat, Nat.unpair_pair]
    rw [hval]
    exact (le_div_iff₀ (dyadicH_pos b)).mp (Nat.floor_le hdiv_nn)

private lemma exists_subseq_uniform_limit {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hKcompact : IsCompact K)
    (F : ℕ → ℝ → EuclideanSpace ℝ (Fin N))
    (hFK : ∀ k t, F k t ∈ K)
    (M : ℕ → ℝ) (hM_nn : ∀ n, 0 ≤ M n)
    (hLip : ∀ (n k : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) n, ∀ t ∈ Set.Icc (0 : ℝ) n,
      ‖F k t - F k s‖ ≤ M n * |t - s|) :
    ∃ (φ : ℕ → ℕ) (x : ℝ → EuclideanSpace ℝ (Fin N)),
      StrictMono φ ∧
      (∀ t ≥ 0, x t ∈ K) ∧
      (∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) n, ∀ t ∈ Set.Icc (0 : ℝ) n,
        ‖x t - x s‖ ≤ M n * |t - s|) ∧
      (∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc (0 : ℝ) n,
        ‖F (φ j) t - x t‖ < ε) := by
  -- Step 1: Build nested strictly monotone subsequences converging at each `dyadicRat m`.
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), StrictMono ψ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        ∃ l ∈ K, Tendsto (fun j => F (ψ (ρ j)) (dyadicRat m)) atTop (𝓝 l) := by
    intro ψ m _
    obtain ⟨l, hlK, ρ, hρ, htend⟩ := hKcompact.isSeqCompact (fun j => hFK (ψ j) (dyadicRat m))
    exact ⟨ρ, hρ, l, hlK, htend⟩
  let buildSub : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec
      ⟨Classical.choose (hstep id 0 strictMono_id),
        (Classical.choose_spec (hstep id 0 strictMono_id)).1⟩
      (fun m prev =>
        ⟨prev.1 ∘ Classical.choose (hstep prev.1 (m + 1) prev.2),
          prev.2.comp (Classical.choose_spec (hstep prev.1 (m + 1) prev.2)).1⟩)
  have hbuild_conv : ∀ m : ℕ, ∃ l ∈ K,
      Tendsto (fun j => F ((buildSub m).1 j) (dyadicRat m)) atTop (𝓝 l) := by
    intro m
    cases m with
    | zero =>
        exact (Classical.choose_spec (hstep id 0 strictMono_id)).2
    | succ m =>
        exact (Classical.choose_spec (hstep (buildSub m).1 (m + 1) (buildSub m).2)).2
  have hbuild_sub : ∀ m k : ℕ, m ≤ k →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (buildSub k).1 = (buildSub m).1 ∘ ρ := by
    intro m k hmk
    induction hmk with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
        obtain ⟨ρ₁, hρ₁, heq⟩ := ih
        let ρ₂ := Classical.choose (hstep (buildSub k).1 (k + 1) (buildSub k).2)
        have hρ₂ : StrictMono ρ₂ :=
          (Classical.choose_spec (hstep (buildSub k).1 (k + 1) (buildSub k).2)).1
        refine ⟨ρ₁ ∘ ρ₂, hρ₁.comp hρ₂, ?_⟩
        change (buildSub k).1 ∘ ρ₂ = (buildSub m).1 ∘ (ρ₁ ∘ ρ₂)
        rw [heq]
        rfl
  let φ : ℕ → ℕ := fun j => (buildSub j).1 j
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    let ρ := Classical.choose (hstep (buildSub j).1 (j + 1) (buildSub j).2)
    have hρ : StrictMono ρ :=
      (Classical.choose_spec (hstep (buildSub j).1 (j + 1) (buildSub j).2)).1
    have hρ_ge : j + 1 ≤ ρ (j + 1) := hρ.id_le (j + 1)
    have hlt : j < ρ (j + 1) := by omega
    exact (buildSub j).2 hlt
  have hφ_conv_dyadic : ∀ m : ℕ, ∃ l ∈ K,
      Tendsto (fun j => F (φ j) (dyadicRat m)) atTop (𝓝 l) := by
    intro m
    obtain ⟨l, hlK, htend⟩ := hbuild_conv m
    refine ⟨l, hlK, ?_⟩
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := htend ε hε
    refine ⟨max J m, fun j hj => ?_⟩
    have hmj : m ≤ j := le_trans (le_max_right _ _) hj
    obtain ⟨ρ, hρ, heq⟩ := hbuild_sub m j hmj
    have hge : J ≤ ρ j := le_trans (le_trans (le_max_left _ _) hj) (hρ.id_le j)
    have hval : φ j = (buildSub m).1 (ρ j) := congrFun heq j
    rw [hval]
    exact hJ (ρ j) hge
  -- Step 2: Uniform Cauchy on every `[0, n]` using dyadic density + uniform Lipschitzness.
  have hunif_cauchy : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
      ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J, ∀ t ∈ Set.Icc (0 : ℝ) n,
        ‖F (φ i) t - F (φ j) t‖ < ε := by
    intro n ε hε
    let L : ℝ := M n + 1
    have hL : 0 < L := by linarith [hM_nn n]
    obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (3 * L) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hhb : dyadicH b < ε / (3 * L) := by
      unfold dyadicH; simpa [one_div, inv_pow] using hb
    let S : Finset ℕ := (Finset.range (n * 2 ^ b + 1)).image (fun a => Nat.pair a b)
    have hpoint : ∀ m ∈ S, ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
        ‖F (φ i) (dyadicRat m) - F (φ j) (dyadicRat m)‖ < ε / 3 := by
      intro m _
      obtain ⟨l, _, htend⟩ := hφ_conv_dyadic m
      obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htend (ε / 6) (by positivity)
      refine ⟨J, fun i hi j hj => ?_⟩
      have h1 : ‖F (φ i) (dyadicRat m) - l‖ < ε / 6 := by simpa [dist_eq_norm] using hJ i hi
      have h2 : ‖F (φ j) (dyadicRat m) - l‖ < ε / 6 := by simpa [dist_eq_norm] using hJ j hj
      have htri := norm_sub_le_norm_sub_add_norm_sub (F (φ i) (dyadicRat m)) l
        (F (φ j) (dyadicRat m))
      rw [norm_sub_rev l] at htri
      linarith
    choose Jfn hJfn using hpoint
    let J : ℕ := S.sup (fun m => if hm : m ∈ S then Jfn m hm else 0)
    refine ⟨J, fun i hi j hj t ht => ?_⟩
    set a : ℕ := Nat.floor (t / dyadicH b)
    have ha_le : a ≤ n * 2 ^ b := by
      have hdiv_le : t / dyadicH b ≤ ((n * 2 ^ b : ℕ) : ℝ) := by
        unfold dyadicH
        rw [div_inv_eq_mul]
        push_cast
        exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
      exact Nat.floor_le_of_le hdiv_le
    have hm_mem : Nat.pair a b ∈ S :=
      Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le), rfl⟩
    have hq_val : dyadicRat (Nat.pair a b) = (a : ℝ) * dyadicH b := by
      simp [dyadicRat, Nat.unpair_pair]
    have hq_mem : dyadicRat (Nat.pair a b) ∈ Set.Icc (0 : ℝ) n := by
      rw [hq_val]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (dyadicH_pos b).le, ?_⟩
      have h1 := (le_div_iff₀ (dyadicH_pos b)).mp
        (Nat.floor_le (div_nonneg ht.1 (dyadicH_pos b).le))
      linarith [ht.2]
    have hqt : |t - dyadicRat (Nat.pair a b)| < ε / (3 * L) := by
      rw [hq_val]
      have hlo := (le_div_iff₀ (dyadicH_pos b)).mp
        (Nat.floor_le (div_nonneg ht.1 (dyadicH_pos b).le))
      have hhi := (div_lt_iff₀ (dyadicH_pos b)).mp (Nat.lt_floor_add_one (t / dyadicH b))
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hJi : Jfn (Nat.pair a b) hm_mem ≤ i := by
      have hle : Jfn (Nat.pair a b) hm_mem ≤ J := by
        have := Finset.le_sup (f := fun m => if hm : m ∈ S then Jfn m hm else 0) hm_mem
        simpa [hm_mem] using this
      exact le_trans hle hi
    have hJj : Jfn (Nat.pair a b) hm_mem ≤ j := by
      have hle : Jfn (Nat.pair a b) hm_mem ≤ J := by
        have := Finset.le_sup (f := fun m => if hm : m ∈ S then Jfn m hm else 0) hm_mem
        simpa [hm_mem] using this
      exact le_trans hle hj
    have hmid := hJfn (Nat.pair a b) hm_mem i hJi j hJj
    have hLi : ‖F (φ i) t - F (φ i) (dyadicRat (Nat.pair a b))‖ < ε / 3 := by
      have h1 := hLip n (φ i) (dyadicRat (Nat.pair a b)) hq_mem t ht
      have h2 : M n * |t - dyadicRat (Nat.pair a b)| < L * (ε / (3 * L)) := by
        have : M n * |t - dyadicRat (Nat.pair a b)| ≤ L * |t - dyadicRat (Nat.pair a b)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        exact lt_of_le_of_lt this (mul_lt_mul_of_pos_left hqt hL)
      have h3 : L * (ε / (3 * L)) = ε / 3 := by field_simp [hL.ne']
      linarith
    have hLj : ‖F (φ j) t - F (φ j) (dyadicRat (Nat.pair a b))‖ < ε / 3 := by
      have h1 := hLip n (φ j) (dyadicRat (Nat.pair a b)) hq_mem t ht
      have h2 : M n * |t - dyadicRat (Nat.pair a b)| < L * (ε / (3 * L)) := by
        have : M n * |t - dyadicRat (Nat.pair a b)| ≤ L * |t - dyadicRat (Nat.pair a b)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        exact lt_of_le_of_lt this (mul_lt_mul_of_pos_left hqt hL)
      have h3 : L * (ε / (3 * L)) = ε / 3 := by field_simp [hL.ne']
      linarith
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (F (φ i) t)
      (F (φ i) (dyadicRat (Nat.pair a b))) (F (φ j) t)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (F (φ i) (dyadicRat (Nat.pair a b)))
      (F (φ j) (dyadicRat (Nat.pair a b))) (F (φ j) t)
    rw [norm_sub_rev (F (φ j) (dyadicRat (Nat.pair a b)))] at htri2
    linarith
  -- Step 3: Pointwise limit `x t` for `t ≥ 0` (and `F 0 0` for `t < 0`).
  have hpt_conv : ∀ t : ℝ, 0 ≤ t → ∃ l ∈ K, Tendsto (fun j => F (φ j) t) atTop (𝓝 l) := by
    intro t ht
    have hcauchy : CauchySeq (fun j => F (φ j) t) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨J, hJ⟩ := hunif_cauchy (Nat.ceil t) ε hε
      refine ⟨J, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      exact hJ i hi j hj t ⟨ht, Nat.le_ceil t⟩
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlK : l ∈ K :=
      hKcompact.isClosed.mem_of_tendsto hl (Eventually.of_forall fun j => hFK (φ j) t)
    exact ⟨l, hlK, hl⟩
  let x : ℝ → EuclideanSpace ℝ (Fin N) := fun t =>
    if ht : 0 ≤ t then Classical.choose (hpt_conv t ht) else F (φ 0) 0
  have hx_tend : ∀ t : ℝ, 0 ≤ t → Tendsto (fun j => F (φ j) t) atTop (𝓝 (x t)) := by
    intro t ht
    simp only [x, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hpt_conv t ht)).2
  have hxK : ∀ t ≥ 0, x t ∈ K := by
    intro t ht
    simp only [x, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hpt_conv t ht)).1
  have hx_lip : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) n, ∀ t ∈ Set.Icc (0 : ℝ) n,
      ‖x t - x s‖ ≤ M n * |t - s| := by
    intro n s hs t ht
    have h1 := ((hx_tend t ht.1).sub (hx_tend s hs.1)).norm
    exact le_of_tendsto h1 (Eventually.of_forall fun j => hLip n (φ j) s hs t ht)
  have hx_unif : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc (0 : ℝ) n,
      ‖F (φ j) t - x t‖ < ε := by
    intro n ε hε
    obtain ⟨J, hJ⟩ := hunif_cauchy n (ε / 2) (by positivity)
    refine ⟨J, fun j hj t ht => ?_⟩
    have htend : Tendsto (fun k => ‖F (φ j) t - F (φ k) t‖) atTop (𝓝 ‖F (φ j) t - x t‖) :=
      (tendsto_const_nhds.sub (hx_tend t ht.1)).norm
    have hle : ‖F (φ j) t - x t‖ ≤ ε / 2 :=
      le_of_tendsto htend (eventually_atTop.mpr ⟨J, fun k hk => (hJ j hj k hk t ht).le⟩)
    linarith
  exact ⟨φ, x, hφ_mono, hxK, hx_lip, hx_unif⟩

/-! ### Section 4: Absolute continuity helpers for `EuclideanSpace ℝ (Fin N)` -/

private lemma ae_differentiableAt_euclidean_of_ac {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval x 0 T) :
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), DifferentiableAt ℝ x t := by
  -- Express `Set.Ici 0 = ⋃ n : ℕ, Set.Icc 0 (n : ℝ)` and use coordinatewise `ae_differentiableAt`.
  have hcoord : ∀ (n : ℕ) (i : Fin N),
      ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) n → DifferentiableAt ℝ (fun s => x s i) t := by
    intro n i
    have hlip_proj : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin N) => v i) := by
      refine LipschitzWith.of_dist_le_mul fun u v => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      exact PiLp.norm_apply_le (u - v) i
    exact (hlip_proj.comp_absolutelyContinuousOnInterval
      (hac n (Nat.cast_nonneg n))).ae_differentiableAt
  have hall_n : ∀ n : ℕ, ∀ᵐ t, t ∈ Set.Icc (0 : ℝ) n → DifferentiableAt ℝ x t := by
    intro n
    have hfin : ∀ᵐ t, ∀ i : Fin N, t ∈ Set.uIcc (0 : ℝ) n → DifferentiableAt ℝ (fun s => x s i) t :=
      ae_all_iff.mpr fun i => hcoord n i
    filter_upwards [hfin] with t ht hmem
    have hu : t ∈ Set.uIcc (0 : ℝ) n := Set.Icc_subset_uIcc hmem
    have hpi : DifferentiableAt ℝ (fun s => (EuclideanSpace.equiv (Fin N) ℝ) (x s)) t :=
      differentiableAt_pi.mpr fun i => ht i hu
    have hcomp :=
      ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.differentiableAt).comp t hpi
    simpa [Function.comp_def] using hcomp
  have hall : ∀ᵐ t, ∀ n : ℕ, t ∈ Set.Icc (0 : ℝ) n → DifferentiableAt ℝ x t :=
    ae_all_iff.mpr hall_n
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hall] with t ht (ht0 : 0 ≤ t)
  exact ht (Nat.ceil t) ⟨ht0, Nat.le_ceil t⟩

/-! ### Section 5: Existence of continuous-time mirror descent -/

private lemma mirror_descent_integral_var_ineq {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hKcompact : IsCompact K)
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {α LH : ℝ} (hα : 0 < α) (hLH_nn : 0 ≤ LH)
    (hgrad_lip : ∀ u ∈ K, ∀ v ∈ K, ‖grad Φ v - grad Φ u‖ ≤ LH * ‖v - u‖)
    {c : ℝ → EuclideanSpace ℝ (Fin N)} (hc : ContinuousOn c (Set.Ici 0))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ K)
    {disc : ℕ → ℕ → EuclideanSpace ℝ (Fin N)}
    (hdisc_mem : ∀ k m, disc k m ∈ K)
    (hdisc_opt : ∀ k m, ∀ y ∈ K,
      0 ≤ inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) +
        dyadicH k • c ((m : ℝ) * dyadicH k)) (y - disc k (m + 1)))
    (hdisc_dist : ∀ k m,
      ‖disc k (m + 1) - disc k m‖ ≤ (‖c ((m : ℝ) * dyadicH k)‖ / α) * dyadicH k)
    {Cfn : ℕ → ℝ} (hCfn_nn : ∀ n, 0 ≤ Cfn n)
    (hCfn_le : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ), ‖c t‖ ≤ Cfn n)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hxK : ∀ t ≥ 0, x t ∈ K)
    (hx_lip : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) n, ∀ t ∈ Set.Icc (0 : ℝ) n,
      ‖x t - x s‖ ≤ (Cfn n / α) * |t - s|)
    (hx_unif : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc (0 : ℝ) n,
      ‖pwLinear (disc (φ j)) (dyadicH (φ j)) t - x t‖ < ε)
    (n : ℕ) (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ K)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (htn : t ≤ n) :
    -(((LH / α + 1) * Cfn n * (Cfn n / α)) * (t - s) ^ 2) ≤
      inner ℝ (grad Φ (x t) - grad Φ (x s) + ∫ τ in s..t, c τ) (y - x t) := by
  let F : ℕ → ℝ → EuclideanSpace ℝ (Fin N) := fun k => pwLinear (disc k) (dyadicH k)
  let Lx : ℝ := Cfn n / α
  let K_err : ℝ := (LH / α + 1) * Cfn n * Lx
  have hC_nn : 0 ≤ Cfn n := hCfn_nn n
  have hLx_nn : 0 ≤ Lx := div_nonneg hC_nn hα.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hdiam : ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ K, ‖y - u‖ ≤ D := by
    obtain ⟨u₀, _, hmax⟩ := hKcompact.exists_isMaxOn ⟨x₀, hx₀⟩
      (continuous_const.sub continuous_id).norm.continuousOn
    exact ⟨‖y - u₀‖, norm_nonneg _, fun u hu => hmax hu⟩
  obtain ⟨D, hD_nn, hD_le⟩ := hdiam
  have hc_ucont : UniformContinuousOn c (Set.Icc (0 : ℝ) (n + 1 : ℕ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hc.mono fun τ hτ => hτ.1)
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hδ_c : ∃ δc > 0, ∀ a ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ), ∀ b ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ),
      |a - b| < δc → ‖c a - c b‖ < ε / (16 * (t - s) * (D + 1)) := by
    have hpos : 0 < ε / (16 * (t - s) * (D + 1)) := by positivity
    obtain ⟨δc, hδc, huc⟩ := Metric.uniformContinuousOn_iff.mp hc_ucont _ hpos
    exact ⟨δc, hδc, fun a ha b hb hab => by
      simpa [Real.dist_eq, dist_eq_norm] using huc a ha b hb hab⟩
  obtain ⟨δc, hδc, huc⟩ := hδ_c
  let hBound : ℝ := min (min δc (min 1 (t - s)))
    (min (ε / (16 * (LH * Lx + Cfn n + 1) * (D + 1)))
         (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1))))
  have hhBound_pos : 0 < hBound := by dsimp only [hBound]; positivity
  obtain ⟨J₁, hJ₁⟩ := exists_pow_lt_of_lt_one hhBound_pos (show (1 / 2 : ℝ) < 1 by norm_num)
  have hstep_small : ∀ j ≥ J₁, dyadicH (φ j) < hBound := by
    intro j hj
    have hmono : J₁ ≤ φ j := le_trans hj (hφ_mono.id_le j)
    have hle : dyadicH (φ j) ≤ dyadicH J₁ := by
      unfold dyadicH
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hmono)
    have hlt : dyadicH J₁ < hBound := by
      unfold dyadicH; simpa [one_div, inv_pow] using hJ₁
    exact lt_of_le_of_lt hle hlt
  have hunif_eps : 0 < min (ε / (16 * (LH + 1) * (D + 1)))
      (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) := by positivity
  obtain ⟨J₂, hJ₂⟩ := hx_unif (n + 1) _ hunif_eps
  let j : ℕ := max J₁ J₂
  let k : ℕ := φ j
  let h : ℝ := dyadicH k
  have hh : 0 < h := dyadicH_pos k
  have hh_lt : h < hBound := hstep_small j (le_max_left _ _)
  have hh_δc : h < δc := lt_of_lt_of_le hh_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have hh_1 : h < 1 :=
    lt_of_lt_of_le hh_lt
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hh_ts : h < t - s :=
    lt_of_lt_of_le hh_lt
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hh_b1 : h < ε / (16 * (LH * Lx + Cfn n + 1) * (D + 1)) :=
    lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hh_b2 : h < ε / (16 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1)) :=
    lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hFj : ∀ u ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ),
      ‖F k u - x u‖ < min (ε / (16 * (LH + 1) * (D + 1)))
        (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) :=
    hJ₂ j (le_max_right _ _)
  set ms : ℕ := Nat.floor (s / h)
  set mt : ℕ := Nat.floor (t / h)
  have hms_le_mt : ms ≤ mt := Nat.floor_mono (div_le_div_of_nonneg_right hst.le hh.le)
  have hms_lo : (ms : ℝ) * h ≤ s := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hs0 hh.le))
  have hms_hi : s < ((ms : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (s / h))
  have hmt_lo : (mt : ℝ) * h ≤ t :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith) hh.le))
  have hmt_hi : t < ((mt : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
  have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hsum_opt : 0 ≤ ∑ m ∈ Finset.Ico ms mt,
      inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
        (y - disc k (m + 1)) :=
    Finset.sum_nonneg fun m _ => hdisc_opt k m y hy
  have hsplit : (∑ m ∈ Finset.Ico ms mt,
      inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
        (y - disc k (m + 1))) =
      inner ℝ (grad Φ (disc k mt) - grad Φ (disc k ms) +
        ∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) (y - x t) +
      ∑ m ∈ Finset.Ico ms mt,
        inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
          (x t - disc k (m + 1)) := by
    have hterm : ∀ m ∈ Finset.Ico ms mt,
        inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
          (y - disc k (m + 1)) =
        inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h)) (y - x t) +
        inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
          (x t - disc k (m + 1)) := by
      intro m _
      rw [← inner_add_right]
      congr 1; abel
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [← sum_inner]
    congr 1
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_Ico_sub (fun m => grad Φ (disc k m)) hms_le_mt
  rw [hsplit] at hsum_opt
  have hS2_le : (∑ m ∈ Finset.Ico ms mt,
      inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
        (x t - disc k (m + 1))) ≤
      K_err * (t - s) ^ 2 + ε / 4 := by
    have hcard_le : ((mt - ms : ℕ) : ℝ) * h ≤ t - s + h := by
      rw [Nat.cast_sub hms_le_mt]; linarith
    have hterm_le : ∀ m ∈ Finset.Ico ms mt,
        inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h))
          (x t - disc k (m + 1)) ≤
        ((LH / α + 1) * Cfn n * h) *
          (Lx * (t - s) + Lx * h + ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) := by
      intro m hm
      have hm1 : ms ≤ m := (Finset.mem_Ico.mp hm).1
      have hm2 : m < mt := (Finset.mem_Ico.mp hm).2
      have hmh_mem : (m : ℝ) * h ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) := by
        refine ⟨by positivity, ?_⟩
        have h1 : (m : ℝ) * h ≤ (mt : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm2.le) hh.le
        rw [hn1_eq]; linarith
      have hm1h_mem : ((m + 1 : ℕ) : ℝ) * h ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) := by
        refine ⟨by positivity, ?_⟩
        have h1 : ((m + 1 : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hh.le
        rw [hn1_eq]; linarith
      have hv_norm : ‖grad Φ (disc k (m + 1)) - grad Φ (disc k m) + h • c ((m : ℝ) * h)‖ ≤
          (LH / α + 1) * Cfn n * h := by
        have h1 := norm_add_le (grad Φ (disc k (m + 1)) - grad Φ (disc k m)) (h • c ((m : ℝ) * h))
        have h2 : ‖grad Φ (disc k (m + 1)) - grad Φ (disc k m)‖ ≤ (LH / α) * Cfn n * h := by
          have ha := hgrad_lip (disc k m) (hdisc_mem k m) (disc k (m + 1)) (hdisc_mem k (m + 1))
          have hb := hdisc_dist k m
          have hc' : ‖c ((m : ℝ) * h)‖ ≤ Cfn n := hCfn_le n _ hmh_mem
          have hd : ‖disc k (m + 1) - disc k m‖ ≤ (Cfn n / α) * h :=
            le_trans hb (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc' hα.le) hh.le)
          calc
            ‖grad Φ (disc k (m + 1)) - grad Φ (disc k m)‖
              ≤ LH * ((Cfn n / α) * h) := le_trans ha (mul_le_mul_of_nonneg_left hd hLH_nn)
            _ = (LH / α) * Cfn n * h := by ring
        have h3 : ‖h • c ((m : ℝ) * h)‖ ≤ Cfn n * h := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          linarith [mul_le_mul_of_nonneg_left (hCfn_le n _ hmh_mem) hh.le]
        linarith
      have hx_dist : ‖x t - disc k (m + 1)‖ ≤
          Lx * (t - s) + Lx * h + ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1)) := by
        have hgrid : disc k (m + 1) = F k (((m + 1 : ℕ) : ℝ) * h) :=
          (pwLinear_grid (disc k) hh (m + 1)).symm
        rw [hgrid]
        have htri := norm_sub_le_norm_sub_add_norm_sub (x t)
          (x (((m + 1 : ℕ) : ℝ) * h)) (F k (((m + 1 : ℕ) : ℝ) * h))
        have h1 : ‖x t - x (((m + 1 : ℕ) : ℝ) * h)‖ ≤ Lx * (t - s) + Lx * h := by
          have hm1_le_n : ((m + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) := by
            have : ((m + 1 : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hh.le
            linarith
          have hlip := hx_lip n (((m + 1 : ℕ) : ℝ) * h) ⟨by positivity, hm1_le_n⟩ t
            ⟨by linarith, htn⟩
          have habs : |t - ((m + 1 : ℕ) : ℝ) * h| ≤ t - s + h := by
            have hlo : (ms : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hm1) hh.le
            have hhi : ((m + 1 : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hh.le
            rw [abs_of_nonneg (by linarith)]
            linarith
          have hmul := mul_le_mul_of_nonneg_left habs hLx_nn
          linarith
        have h2 : ‖x (((m + 1 : ℕ) : ℝ) * h) - F k (((m + 1 : ℕ) : ℝ) * h)‖ <
            ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1)) := by
          rw [norm_sub_rev]
          exact lt_of_lt_of_le (hFj _ hm1h_mem) (min_le_right _ _)
        linarith
      exact le_trans (real_inner_le_norm _ _)
        (mul_le_mul hv_norm hx_dist (norm_nonneg _) (by positivity))
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_assoc] at hsum_le
    have hA_nn : 0 ≤ (LH / α + 1) * Cfn n := by positivity
    have hB_nn : 0 ≤ Lx * (t - s) + Lx * h +
        ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1)) := by positivity
    have hmul_le : ((mt - ms : ℕ) : ℝ) * ((LH / α + 1) * Cfn n * h) ≤
        (LH / α + 1) * Cfn n * (t - s + h) := by
      have : ((mt - ms : ℕ) : ℝ) * ((LH / α + 1) * Cfn n * h) =
          (LH / α + 1) * Cfn n * (((mt - ms : ℕ) : ℝ) * h) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcard_le hA_nn
    have htot := le_trans hsum_le (mul_le_mul_of_nonneg_right hmul_le hB_nn)
    have hA_lt1 : (LH / α + 1) * Cfn n * (t - s + h) *
        (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) ≤ ε / 16 := by
      have hnum : (LH / α + 1) * Cfn n * (t - s + h) ≤
          ((LH / α + 1) * Cfn n + 1) * (t - s + 1) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      have hden : 0 < ((LH / α + 1) * Cfn n + 1) * (t - s + 1) := by positivity
      calc
        (LH / α + 1) * Cfn n * (t - s + h) *
            (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1)))
          ≤ ((LH / α + 1) * Cfn n + 1) * (t - s + 1) *
              (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = ε / 16 := by field_simp [hden.ne']
    have hA_lt2 : (LH / α + 1) * Cfn n * (h * Lx * (t - s) + (t - s + h) * (Lx * h)) ≤ ε / 8 := by
      have h1 : h * Lx * (t - s) + (t - s + h) * (Lx * h) =
          h * Lx * (2 * (t - s) + h) := by ring
      have h2 : (LH / α + 1) * Cfn n * (h * Lx * (2 * (t - s) + h)) ≤
          2 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1) * h := by
        have hts2 : 2 * (t - s) + h ≤ 2 * (t - s + 1) := by linarith
        have h1' : (LH / α + 1) * Cfn n * Lx ≤ ((LH / α + 1) * Cfn n + 1) * (Lx + 1) :=
          mul_le_mul (by linarith) (by linarith) hLx_nn (by linarith)
        have h2' : ((LH / α + 1) * Cfn n * Lx) * (2 * (t - s) + h) ≤
            (((LH / α + 1) * Cfn n + 1) * (Lx + 1)) * (2 * (t - s + 1)) :=
          mul_le_mul h1' hts2 (by linarith) (by positivity)
        have h3' := mul_le_mul_of_nonneg_right h2' hh.le
        have hl : (LH / α + 1) * Cfn n * (h * Lx * (2 * (t - s) + h)) =
            ((LH / α + 1) * Cfn n * Lx) * (2 * (t - s) + h) * h := by ring
        have hr : 2 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1) * h =
            (((LH / α + 1) * Cfn n + 1) * (Lx + 1)) * (2 * (t - s + 1)) * h := by ring
        rw [hl, hr]
        exact h3'
      have hden : 0 < ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1) := by positivity
      have h3 : 2 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1) * h ≤ ε / 8 := by
        have hmul := mul_le_mul_of_nonneg_left hh_b2.le
          (show 0 ≤ 2 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1) by positivity)
        have heq : 2 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1) *
            (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (Lx + 1) * (t - s + 1))) = ε / 8 := by
          field_simp [hden.ne']; ring
        linarith
      rw [h1]; linarith
    have hexp : (LH / α + 1) * Cfn n * (t - s + h) *
        (Lx * (t - s) + Lx * h + ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) =
        K_err * (t - s) ^ 2 +
        (LH / α + 1) * Cfn n * (h * Lx * (t - s) + (t - s + h) * (Lx * h)) +
        (LH / α + 1) * Cfn n * (t - s + h) *
          (ε / (16 * ((LH / α + 1) * Cfn n + 1) * (t - s + 1))) := by
      dsimp only [K_err]; ring
    rw [hexp] at htot
    linarith
  have hgrad_err : ‖(grad Φ (disc k mt) - grad Φ (disc k ms)) - (grad Φ (x t) - grad Φ (x s))‖ ≤
      ε / (4 * (D + 1)) := by
    have hpt : ∀ (u : ℝ) (mu : ℕ), 0 ≤ u → u ≤ n → (mu : ℝ) * h ≤ u → u < ((mu : ℝ) + 1) * h →
        ‖grad Φ (disc k mu) - grad Φ (x u)‖ ≤ ε / (8 * (D + 1)) := by
      intro u mu hu0 hun hmlo hmhi
      have hgrid : disc k mu = F k ((mu : ℝ) * h) := (pwLinear_grid (disc k) hh mu).symm
      have h1 := hgrad_lip (x u) (hxK u hu0) (disc k mu) (hdisc_mem k mu)
      rw [hgrid] at h1 ⊢
      have htri := norm_sub_le_norm_sub_add_norm_sub (F k ((mu : ℝ) * h)) (x ((mu : ℝ) * h)) (x u)
      have hmem_mu : (mu : ℝ) * h ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) :=
        ⟨by positivity, by rw [hn1_eq]; linarith⟩
      have h2 : ‖F k ((mu : ℝ) * h) - x ((mu : ℝ) * h)‖ < ε / (16 * (LH + 1) * (D + 1)) :=
        lt_of_lt_of_le (hFj _ hmem_mu) (min_le_left _ _)
      have h3 : ‖x ((mu : ℝ) * h) - x u‖ ≤ Lx * h := by
        have hlip := hx_lip n u ⟨hu0, hun⟩ ((mu : ℝ) * h) ⟨by positivity, by linarith⟩
        have habs : |(mu : ℝ) * h - u| ≤ h := by
          rw [abs_of_nonpos (by linarith)]; linarith
        exact le_trans hlip (mul_le_mul_of_nonneg_left habs hLx_nn)
      have h4 : LH * ‖F k ((mu : ℝ) * h) - x ((mu : ℝ) * h)‖ ≤ ε / (16 * (D + 1)) := by
        have hden : 0 < (LH + 1) * (D + 1) := by positivity
        calc
          LH * ‖F k ((mu : ℝ) * h) - x ((mu : ℝ) * h)‖
            ≤ (LH + 1) * (ε / (16 * (LH + 1) * (D + 1))) :=
              mul_le_mul (by linarith) h2.le (norm_nonneg _) (by positivity)
          _ = ε / (16 * (D + 1)) := by field_simp [hden.ne']
      have h5 : LH * (Lx * h) ≤ ε / (16 * (D + 1)) := by
        have hden : 0 < (LH * Lx + Cfn n + 1) * (D + 1) := by positivity
        calc
          LH * (Lx * h) = (LH * Lx) * h := by ring
          _ ≤ (LH * Lx + Cfn n + 1) * (ε / (16 * (LH * Lx + Cfn n + 1) * (D + 1))) :=
              mul_le_mul (by linarith) hh_b1.le hh.le (by positivity)
          _ = ε / (16 * (D + 1)) := by field_simp [hden.ne']
      have hmul := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add le_rfl h3)) hLH_nn
      rw [mul_add] at hmul
      have hsum8 : ε / (16 * (D + 1)) + ε / (16 * (D + 1)) = ε / (8 * (D + 1)) := by
        field_simp; ring
      linarith
    have ht_err := hpt t mt (by linarith) htn hmt_lo hmt_hi
    have hs_err := hpt s ms hs0 (by linarith) hms_lo hms_hi
    have hrew : (grad Φ (disc k mt) - grad Φ (disc k ms)) - (grad Φ (x t) - grad Φ (x s)) =
        (grad Φ (disc k mt) - grad Φ (x t)) - (grad Φ (disc k ms) - grad Φ (x s)) := by abel
    rw [hrew]
    have hsum4 : ε / (8 * (D + 1)) + ε / (8 * (D + 1)) = ε / (4 * (D + 1)) := by
      field_simp; ring
    exact le_trans (norm_sub_le _ _) (by linarith)
  have hint_err : ‖(∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) - ∫ τ in s..t, c τ‖ ≤
      ε / (4 * (D + 1)) := by
    have hc_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (n + 1 : ℕ) →
        IntervalIntegrable c volume a b := by
      intro a b ha hab hb
      exact (hc.mono fun τ hτ => by
        rw [Set.uIcc_of_le hab] at hτ; exact le_trans ha hτ.1).intervalIntegrable
    have hsplit_int : ∫ τ in s..t, c τ =
        (∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ) -
        (∫ τ in ((ms : ℝ) * h)..s, c τ) +
        (∫ τ in ((mt : ℝ) * h)..t, c τ) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hc_int ((ms : ℝ) * h) s (by positivity) hms_lo (by rw [hn1_eq]; linarith))
        (hc_int s t hs0 hst.le (by rw [hn1_eq]; linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hc_int ((ms : ℝ) * h) ((mt : ℝ) * h) (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hms_le_mt) hh.le)
          (by rw [hn1_eq]; linarith))
        (hc_int ((mt : ℝ) * h) t (by positivity) hmt_lo (by rw [hn1_eq]; linarith))
      have h3 := h1.trans h2.symm
      have h4 := eq_sub_of_add_eq' h3
      rw [h4]
      abel
    have hgrid_int : ∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ =
        ∑ m ∈ Finset.Ico ms mt, ∫ τ in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), c τ := by
      have hrec : ∀ d : ℕ, ms + d ≤ mt →
          ∫ τ in ((ms : ℝ) * h)..(((ms + d : ℕ) : ℝ) * h), c τ =
            ∑ m ∈ Finset.Ico ms (ms + d),
              ∫ τ in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), c τ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
            intro hd
            have hd' : ms + d ≤ mt := Nat.le_of_succ_le hd
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hc_int ((ms : ℝ) * h) (((ms + d : ℕ) : ℝ) * h) (by positivity)
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right ms d) hh.le)
                (by
                  have : ((ms + d : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hd') hh.le
                  rw [hn1_eq]; linarith))
              (hc_int (((ms + d : ℕ) : ℝ) * h) (((ms + d + 1 : ℕ) : ℝ) * h) (by positivity)
                (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (ms + d)) hh.le)
                (by
                  have : ((ms + d + 1 : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hh.le
                  rw [hn1_eq]; linarith))
            rw [← Nat.add_assoc, ← hadj, ih hd']
            have hIco : Finset.Ico ms (ms + d + 1) =
                insert (ms + d) (Finset.Ico ms (ms + d)) := by
              ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), add_comm]
      have h1 := hrec (mt - ms) (by omega)
      have h2 : ms + (mt - ms) = mt := by omega
      rwa [h2] at h1
    have hriem : ‖(∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) -
        ∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ‖ ≤ ε / (8 * (D + 1)) := by
      rw [hgrid_int, ← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.Ico ms mt,
          ‖h • c ((m : ℝ) * h) - ∫ τ in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), c τ‖ ≤
            (ε / (16 * (t - s) * (D + 1))) * h := by
        intro m hm
        have hm2 : m < mt := (Finset.mem_Ico.mp hm).2
        have hconst : h • c ((m : ℝ) * h) =
            ∫ _ in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), c ((m : ℝ) * h) := by
          rw [intervalIntegral.integral_const]
          have : (((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h) = h := by push_cast; ring
          rw [this]
        rw [hconst, ← intervalIntegral.integral_sub
          intervalIntegrable_const
          (hc_int ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) (by positivity)
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh.le)
            (by
              have : ((m + 1 : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hh.le
              rw [hn1_eq]; linarith))]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (m : ℝ) * h) (b := ((m + 1 : ℕ) : ℝ) * h)
          (C := ε / (16 * (t - s) * (D + 1))) fun τ hτ => by
            rw [Set.uIoc_of_le
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh.le)] at hτ
            have h1 : (m : ℝ) * h ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) := by
              refine ⟨by positivity, ?_⟩
              have : (m : ℝ) * h ≤ (mt : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hm2.le) hh.le
              rw [hn1_eq]; linarith
            have h2 : τ ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) := by
              refine ⟨by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg m) hh.le], ?_⟩
              have : ((m + 1 : ℕ) : ℝ) * h ≤ (mt : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hh.le
              rw [hn1_eq]; linarith [hτ.2]
            have hdist : |(m : ℝ) * h - τ| < δc := by
              rw [abs_of_nonpos (by linarith [hτ.1])]
              have : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
              linarith [hτ.2]
            exact (huc _ h1 _ h2 hdist).le
        have hlen : |((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h| = h := by
          have : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
          rw [this, abs_of_pos hh]
        rwa [hlen] at hle
      have hsum_le := le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_le
      have hcard_le : ((mt - ms : ℕ) : ℝ) * h ≤ 2 * (t - s) := by
        rw [Nat.cast_sub hms_le_mt]; linarith
      have hden : 0 < (t - s) * (D + 1) := by positivity
      calc
        ‖∑ m ∈ Finset.Ico ms mt,
            (h • c ((m : ℝ) * h) - ∫ τ in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), c τ)‖
          ≤ ((mt - ms : ℕ) : ℝ) * (ε / (16 * (t - s) * (D + 1)) * h) := hsum_le
        _ = (ε / (16 * (t - s) * (D + 1))) * (((mt - ms : ℕ) : ℝ) * h) := by ring
        _ ≤ (ε / (16 * (t - s) * (D + 1))) * (2 * (t - s)) :=
            mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = ε / (8 * (D + 1)) := by field_simp [hts_pos.ne', (show D + 1 ≠ 0 by linarith)]; ring
    have hsliv1 : ‖∫ τ in ((ms : ℝ) * h)..s, c τ‖ ≤ Cfn n * h := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Cfn n) fun τ hτ => by
        rw [Set.uIoc_of_le hms_lo] at hτ
        exact hCfn_le n τ ⟨by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg ms) hh.le],
          by rw [hn1_eq]; linarith [hτ.2]⟩
      have hlen : |s - (ms : ℝ) * h| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
      exact le_trans hle (mul_le_mul_of_nonneg_left hlen hC_nn)
    have hsliv2 : ‖∫ τ in ((mt : ℝ) * h)..t, c τ‖ ≤ Cfn n * h := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := Cfn n) fun τ hτ => by
        rw [Set.uIoc_of_le hmt_lo] at hτ
        exact hCfn_le n τ ⟨by linarith [hτ.1, mul_nonneg (Nat.cast_nonneg mt) hh.le],
          by rw [hn1_eq]; linarith [hτ.2]⟩
      have hlen : |t - (mt : ℝ) * h| ≤ h := by rw [abs_of_nonneg (by linarith)]; linarith
      exact le_trans hle (mul_le_mul_of_nonneg_left hlen hC_nn)
    have hCh : Cfn n * h ≤ ε / (16 * (D + 1)) := by
      have hden : 0 < (LH * Lx + Cfn n + 1) * (D + 1) := by positivity
      calc
        Cfn n * h ≤ (LH * Lx + Cfn n + 1) * (ε / (16 * (LH * Lx + Cfn n + 1) * (D + 1))) :=
          mul_le_mul (by linarith [mul_nonneg hLH_nn hLx_nn])
            hh_b1.le hh.le (by positivity)
        _ = ε / (16 * (D + 1)) := by field_simp [hden.ne']
    rw [hsplit_int]
    have hrew : (∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) -
        ((∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ) - (∫ τ in ((ms : ℝ) * h)..s, c τ) +
          (∫ τ in ((mt : ℝ) * h)..t, c τ)) =
        ((∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) -
          ∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ) +
        (∫ τ in ((ms : ℝ) * h)..s, c τ) - (∫ τ in ((mt : ℝ) * h)..t, c τ) := by abel
    rw [hrew]
    have htri := norm_sub_le
      (((∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) -
          (∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ)) + (∫ τ in ((ms : ℝ) * h)..s, c τ))
      (∫ τ in ((mt : ℝ) * h)..t, c τ)
    have htri2 := norm_add_le
      ((∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) -
          (∫ τ in ((ms : ℝ) * h)..((mt : ℝ) * h), c τ))
      (∫ τ in ((ms : ℝ) * h)..s, c τ)
    have hsum4 : ε / (8 * (D + 1)) + ε / (16 * (D + 1)) + ε / (16 * (D + 1)) =
        ε / (4 * (D + 1)) := by field_simp; ring
    linarith
  have hinner_diff :
      inner ℝ (grad Φ (disc k mt) - grad Φ (disc k ms) +
          ∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) (y - x t) -
      inner ℝ (grad Φ (x t) - grad Φ (x s) + ∫ τ in s..t, c τ) (y - x t) ≤ ε / 2 := by
    rw [← inner_sub_left]
    have hrew : (grad Φ (disc k mt) - grad Φ (disc k ms) +
          ∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) -
        (grad Φ (x t) - grad Φ (x s) + ∫ τ in s..t, c τ) =
        ((grad Φ (disc k mt) - grad Φ (disc k ms)) - (grad Φ (x t) - grad Φ (x s))) +
        ((∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) - ∫ τ in s..t, c τ) := by abel
    rw [hrew]
    have h1 := real_inner_le_norm
      (((grad Φ (disc k mt) - grad Φ (disc k ms)) - (grad Φ (x t) - grad Φ (x s))) +
        ((∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) - ∫ τ in s..t, c τ)) (y - x t)
    have h2 := norm_add_le
      ((grad Φ (disc k mt) - grad Φ (disc k ms)) - (grad Φ (x t) - grad Φ (x s)))
      ((∑ m ∈ Finset.Ico ms mt, h • c ((m : ℝ) * h)) - ∫ τ in s..t, c τ)
    have hD : ‖y - x t‖ ≤ D := hD_le (x t) (hxK t (by linarith))
    have h3 : (ε / (4 * (D + 1)) + ε / (4 * (D + 1))) * D ≤ ε / 2 := by
      have hD1 : 0 < D + 1 := by linarith only [hD_nn]
      have h4 : (ε / (4 * (D + 1)) + ε / (4 * (D + 1))) * D = (ε / 2) * (D / (D + 1)) := by
        field_simp [hD1.ne']; ring
      rw [h4]
      have h5 : D / (D + 1) ≤ 1 := (div_le_one hD1).mpr (by linarith only [hD_nn])
      exact mul_le_of_le_one_right (by positivity) h5
    have h4 := mul_le_mul (le_trans h2 (add_le_add hgrad_err hint_err)) hD (norm_nonneg _)
      (by positivity)
    exact le_trans h1 (le_trans h4 h3)
  dsimp only [K_err, Lx] at hS2_le
  linarith only [hsum_opt, hS2_le, hinner_diff, hε]

private lemma continuous_time_mirror_descent_exists
    (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (α : ℝ) (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K,
      α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    (Hinv : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinverse : ∀ x ∈ K,
      (hessian Φ x).comp (Hinv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
      (Hinv x).comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (hHinv : ContinuousOn Hinv K)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : EuclideanSpace ℝ (Fin N)) (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N), IsContinuousTimeMirrorDescent K Φ c x x₀ := by
  -- Build discrete proximal sequence `disc k : ℕ → K` for each dyadic step size `h_k = 2^{-k}`.
  let stepFn (k m : ℕ) (p : { y : EuclideanSpace ℝ (Fin N) // y ∈ K }) :
      { y : EuclideanSpace ℝ (Fin N) // y ∈ K } :=
    let h := exists_proxStep hKcompact hKconvex hΦ hα hstrong p.2
      (c ((m : ℝ) * dyadicH k)) (dyadicH_pos k).le
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let discSub (k : ℕ) : ℕ → { y : EuclideanSpace ℝ (Fin N) // y ∈ K } :=
    Nat.rec ⟨x₀, hx₀⟩ (fun m prev => stepFn k m prev)
  let disc (k m : ℕ) : EuclideanSpace ℝ (Fin N) := (discSub k m).1
  have hdisc_mem : ∀ k m, disc k m ∈ K := fun k m => (discSub k m).2
  have hdisc_opt : ∀ k m, ∀ y ∈ K,
      0 ≤ inner ℝ (grad Φ (disc k (m + 1)) - grad Φ (disc k m) +
        dyadicH k • c ((m : ℝ) * dyadicH k)) (y - disc k (m + 1)) := by
    intro k m
    exact (Classical.choose_spec (exists_proxStep hKcompact hKconvex hΦ hα hstrong
      (discSub k m).2 (c ((m : ℝ) * dyadicH k)) (dyadicH_pos k).le)).2.1
  have hdisc_dist : ∀ k m,
      ‖disc k (m + 1) - disc k m‖ ≤ (‖c ((m : ℝ) * dyadicH k)‖ / α) * dyadicH k := by
    intro k m
    exact (Classical.choose_spec (exists_proxStep hKcompact hKconvex hΦ hα hstrong
      (discSub k m).2 (c ((m : ℝ) * dyadicH k)) (dyadicH_pos k).le)).2.2
  -- Bound `‖c‖` on each `[0, n + 1]`.
  have hc_bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ), ‖c t‖ ≤ C := by
    intro n
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (n + 1 : ℕ)) := isCompact_Icc
    have hcont : ContinuousOn (fun t => ‖c t‖) (Set.Icc (0 : ℝ) (n + 1 : ℕ)) :=
      (hc.mono fun t (ht : t ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ)) => ht.1).norm
    obtain ⟨t₀, _, hmax⟩ := hcomp.exists_isMaxOn ⟨0, le_rfl, Nat.cast_nonneg _⟩ hcont
    exact ⟨‖c t₀‖, norm_nonneg _, fun t ht => hmax ht⟩
  choose Cfn hCfn_nn hCfn_le using hc_bound
  let F : ℕ → ℝ → EuclideanSpace ℝ (Fin N) := fun k => pwLinear (disc k) (dyadicH k)
  have hFK : ∀ k t, F k t ∈ K := fun k t =>
    pwLinear_mem hKconvex (disc k) (hdisc_mem k) (dyadicH_pos k) t
  have hFLip : ∀ (n k : ℕ), ∀ s ∈ Set.Icc (0 : ℝ) n, ∀ t ∈ Set.Icc (0 : ℝ) n,
      ‖F k t - F k s‖ ≤ (Cfn n / α) * |t - s| := by
    intro n k
    refine pwLinear_lipschitzOn (disc k) (dyadicH_pos k) n ?_
    intro m hm
    have hmem : (m : ℝ) * dyadicH k ∈ Set.Icc (0 : ℝ) (n + 1 : ℕ) :=
      ⟨mul_nonneg (Nat.cast_nonneg _) (dyadicH_pos k).le, le_trans hm (by push_cast; linarith)⟩
    have h1 := hdisc_dist k m
    have h2 : ‖c ((m : ℝ) * dyadicH k)‖ / α ≤ Cfn n / α :=
      div_le_div_of_nonneg_right (hCfn_le n _ hmem) hα.le
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (dyadicH_pos k).le)
  -- Extract uniformly convergent subsequence via Cantor diagonalization.
  obtain ⟨φ, x, hφ_mono, hxK, hx_lip, hx_unif⟩ :=
    exists_subseq_uniform_limit hKcompact F hFK (fun n => Cfn n / α)
      (fun n => div_nonneg (hCfn_nn n) hα.le) hFLip
  have hx0 : x 0 = x₀ := by
    have hF0 : ∀ j, F (φ j) 0 = x₀ := fun j => by
      simp [F, pwLinear, disc, discSub]
    have h0 : ∀ ε > 0, ‖x₀ - x 0‖ < ε := by
      intro ε hε
      obtain ⟨J, hJ⟩ := hx_unif 0 ε hε
      simpa [hF0 J] using hJ J le_rfl 0 ⟨le_rfl, by norm_num⟩
    have hnorm0 : ‖x₀ - x 0‖ = 0 := le_antisymm
      (le_of_forall_pos_le_add fun ε hε => by linarith [h0 ε hε]) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hx_ac : ∀ T ≥ 0, AbsolutelyContinuousOnInterval x 0 T := by
    intro T hT
    let n := Nat.ceil T
    have hlip_n : LipschitzOnWith ⟨Cfn n / α, div_nonneg (hCfn_nn n) hα.le⟩ x (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      simp only [dist_eq_norm, Real.norm_eq_abs]
      change ‖x s - x t‖ ≤ (Cfn n / α) * |s - t|
      exact hx_lip n t ⟨ht.1, le_trans ht.2 (Nat.le_ceil T)⟩ s
        ⟨hs.1, le_trans hs.2 (Nat.le_ceil T)⟩
    exact hlip_n.absolutelyContinuousOnInterval
  -- Bound `‖hessian Φ‖` on compact `K` so `grad Φ` is Lipschitz on `K`.
  have hH_cont : ContinuousOn (hessian Φ) K := hessian_continuousOn K Φ Hinv hinverse hHinv
  obtain ⟨pH, _, hpH_max⟩ := hKcompact.exists_isMaxOn ⟨x₀, hx₀⟩ hH_cont.norm
  let LH : ℝ := ‖hessian Φ pH‖
  have hLH_nn : 0 ≤ LH := norm_nonneg _
  have hgrad_lip : ∀ u ∈ K, ∀ v ∈ K, ‖grad Φ v - grad Φ u‖ ≤ LH * ‖v - u‖ := by
    intro u hu v hv
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, u + s • (v - u) ∈ K := by
      intro s hs
      have : u + s • (v - u) = (1 - s) • u + s • v := by rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]; exact hKconvex hu hv (sub_nonneg.mpr hs.2) hs.1 (by ring)
    let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s => grad Φ (u + s • (v - u))
    have hγ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt γ (hessian Φ (u + s • (v - u)) (v - u)) s := by
      intro s hs
      have h1 : HasDerivAt (fun r : ℝ => u + r • (v - u)) (v - u) s := by
        simpa [one_smul] using ((hasDerivAt_id s).smul_const (v - u)).const_add u
      exact (hasFDerivAt_grad Φ (hΦ _ (hseg s hs)).2).comp_hasDerivAt s h1
    have hbd : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖hessian Φ (u + s • (v - u)) (v - u)‖ ≤ LH * ‖v - u‖ := by
      intro s hs
      have h1 := (hessian Φ (u + s • (v - u))).le_opNorm (v - u)
      have h2 : ‖hessian Φ (u + s • (v - u))‖ ≤ LH := hpH_max (hseg s ⟨hs.1, hs.2.le⟩)
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) 1)
      (f := γ) (f' := fun s => hessian Φ (u + s • (v - u)) (v - u)) (C := LH * ‖v - u‖)
      (fun s hs => (hγ_d s hs).hasDerivWithinAt)
      (fun s hs => by
        have h1 := (hessian Φ (u + s • (v - u))).le_opNorm (v - u)
        have h2 : ‖hessian Φ (u + s • (v - u))‖ ≤ LH := hpH_max (hseg s hs)
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa [γ] using hmv
  -- Integral variational inequality on every `[0, n]`.
  have hvar_ineq : ∀ (n : ℕ) (y : EuclideanSpace ℝ (Fin N)), y ∈ K →
      ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ n →
        -(((LH / α + 1) * Cfn n * (Cfn n / α)) * (t - s) ^ 2) ≤
          inner ℝ (grad Φ (x t) - grad Φ (x s) + ∫ τ in s..t, c τ) (y - x t) :=
    fun n y hy _ _ hs0 hst htn =>
      mirror_descent_integral_var_ineq hKcompact hα hLH_nn hgrad_lip hc hx₀
        hdisc_mem hdisc_opt hdisc_dist hCfn_nn hCfn_le hφ_mono hxK hx_lip hx_unif
        n y hy hs0 hst htn
  -- Step 4: Divide the integral variational inequality by `t - s` and let `s ↑ t` a.e.
  refine ⟨x, hx0, hxK, hx_ac, ?_⟩
  have hae_diff := ae_differentiableAt_euclidean_of_ac hx_ac
  have hae_pos : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), 0 < t := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr h0] with t ht (ht0 : 0 ≤ t)
    exact lt_of_le_of_ne ht0 (Ne.symm ht)
  filter_upwards [hae_diff, hae_pos] with t ht_diff ht_pos
  refine ⟨deriv x t, ht_diff.hasDerivAt, hxK t ht_pos.le, fun y hy => ?_⟩
  -- Need `inner ℝ (-(hessian Φ (x t) (deriv x t) + c t)) (y - x t) ≤ 0`,
  -- i.e. `0 ≤ inner ℝ (hessian Φ (x t) (deriv x t) + c t) (y - x t)`.
  rw [inner_neg_left, neg_nonpos]
  let n : ℕ := Nat.ceil t
  have htn : t ≤ n := Nat.le_ceil t
  have hgx_d : HasDerivAt (fun s => grad Φ (x s)) (hessian Φ (x t) (deriv x t)) t :=
    (hasFDerivAt_grad Φ (hΦ (x t) (hxK t ht_pos.le)).2).comp_hasDerivAt t ht_diff.hasDerivAt
  have htend_g : Tendsto (fun s : ℝ => (t - s)⁻¹ • (grad Φ (x t) - grad Φ (x s)))
      (𝓝[<] t) (𝓝 (hessian Φ (x t) (deriv x t))) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hgx_d).mono_left
      (nhdsWithin_mono t (s := Set.Iio t) fun s (hs : s < t) => hs.ne)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [slope_def_module]
    have h1 : (s - t)⁻¹ = -(t - s)⁻¹ := by rw [← neg_sub t s, inv_neg]
    have h2 : grad Φ (x s) - grad Φ (x t) = -(grad Φ (x t) - grad Φ (x s)) := by abel
    rw [h1, h2, neg_smul, smul_neg, neg_neg]
  have hint_d : HasDerivAt (fun s => ∫ τ in s..t, c τ) (-c t) t := by
    have hcont_t : ContinuousAt c t := hc.continuousAt (Ici_mem_nhds ht_pos)
    have hmeas : StronglyMeasurableAtFilter c (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hc.mono Set.Ioi_subset_Ici_self) t ht_pos
    exact intervalIntegral.integral_hasDerivAt_left
      ((hc.mono fun τ hτ => by
        rw [Set.uIcc_of_le (le_refl t)] at hτ; exact le_trans ht_pos.le hτ.1).intervalIntegrable)
      hmeas hcont_t
  have htend_int : Tendsto (fun s : ℝ => (t - s)⁻¹ • ∫ τ in s..t, c τ)
      (𝓝[<] t) (𝓝 (c t)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hint_d).mono_left
      (nhdsWithin_mono t (s := Set.Iio t) fun s (hs : s < t) => hs.ne)
    have hneg := h.neg
    rw [neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [slope_def_module, intervalIntegral.integral_same, sub_zero]
    have h1 : (s - t)⁻¹ = -(t - s)⁻¹ := by rw [← neg_sub t s, inv_neg]
    rw [h1, neg_smul, neg_neg]
  have htend_rhs : Tendsto (fun s : ℝ =>
      (t - s)⁻¹ * inner ℝ (grad Φ (x t) - grad Φ (x s) + ∫ τ in s..t, c τ) (y - x t))
      (𝓝[<] t) (𝓝 (inner ℝ (hessian Φ (x t) (deriv x t) + c t) (y - x t))) := by
    have h := Filter.Tendsto.inner (𝕜 := ℝ) (htend_g.add htend_int)
      (tendsto_const_nhds (x := y - x t))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    rw [← smul_add, inner_smul_left]
    simp only [RCLike.conj_to_real]
  have htend_lhs : Tendsto (fun s : ℝ => -(((LH / α + 1) * Cfn n * (Cfn n / α)) * (t - s)))
      (𝓝[<] t) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => t - s) (𝓝[<] t) (𝓝 (t - t)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    rw [sub_self] at h1
    simpa using (h1.const_mul ((LH / α + 1) * Cfn n * (Cfn n / α))).neg
  have hle : ∀ᶠ s in 𝓝[<] t,
      -(((LH / α + 1) * Cfn n * (Cfn n / α)) * (t - s)) ≤
        (t - s)⁻¹ * inner ℝ (grad Φ (x t) - grad Φ (x s) + ∫ τ in s..t, c τ) (y - x t) := by
    filter_upwards [Ioo_mem_nhdsLT ht_pos] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hv := hvar_ineq n y hy s t hs.1.le hs.2 htn
    have hmul := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hts.le)
    have hrew : (t - s)⁻¹ * -(((LH / α + 1) * Cfn n * (Cfn n / α)) * (t - s) ^ 2) =
        -(((LH / α + 1) * Cfn n * (Cfn n / α)) * (t - s)) := by
      field_simp [hts.ne']
    rwa [hrew] at hmul
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hle

/-! ### Section 6: Conditional uniqueness via Grönwall on the Hessian energy -/

private lemma normal_orthog_vel {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} {v n : EuclideanSpace ℝ (Fin N)}
    (ht : 0 < t) (hxK : ∀ s ≥ 0, x s ∈ K) (hxd : HasDerivAt x v t)
    (hn : n ∈ normalCone K (x t)) :
    inner ℝ n v = 0 := by
  have hnd : HasDerivAt (fun s => inner ℝ n (x s)) (inner ℝ n v) t := by
    simpa using (hasDerivAt_const t n).inner ℝ hxd
  have htend_r : Tendsto (fun s : ℝ => (s - t)⁻¹ * inner ℝ n (x s - x t))
      (𝓝[>] t) (𝓝 (inner ℝ n v)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hnd).mono_left
      (nhdsWithin_mono t (s := Set.Ioi t) fun s (hs : t < s) => hs.ne')
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    rw [slope_def_field, ← inner_sub_right, div_eq_inv_mul]
  have hle0 : inner ℝ n v ≤ 0 := by
    refine le_of_tendsto htend_r ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr hs).le)
      (hn.2 (x s) (hxK s (by linarith)))
  have htend_l : Tendsto (fun s : ℝ => (s - t)⁻¹ * inner ℝ n (x s - x t))
      (𝓝[<] t) (𝓝 (inner ℝ n v)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hnd).mono_left
      (nhdsWithin_mono t (s := Set.Iio t) fun s (hs : s < t) => hs.ne)
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    rw [slope_def_field, ← inner_sub_right, div_eq_inv_mul]
  have hge0 : 0 ≤ inner ℝ n v := by
    refine ge_of_tendsto htend_l ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_neg.mpr hs.2).le)
      (hn.2 (x s) (hxK s hs.1.le))
  linarith

private lemma solution_lipschitzOn {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    {α : ℝ} (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K, α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    {c x : ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hsol : IsContinuousTimeMirrorDescent K Φ c x x₀)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hcM : ∀ t ∈ Set.Icc 0 T, ‖c t‖ ≤ M) :
    LipschitzOnWith ⟨M / α, div_nonneg hM hα.le⟩ x (Set.Icc 0 T) := by
  -- First show `‖deriv x t‖ ≤ M / α` a.e. on `Set.Icc 0 T`.
  have hae_vel : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ‖deriv x t‖ ≤ M / α := by
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (fun (_ : ℝ) (h : _ ∈ Set.Icc (0 : ℝ) T) => h.1) hsol.2.2.2
    have hpos : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), 0 < t ∧ t ≤ T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr h0] with t ht hmem
      exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm ht), hmem.2⟩
    filter_upwards [h1, hpos] with t ⟨v, hvd, hnc⟩ ⟨ht0, htT⟩
    rw [hvd.deriv]
    have horth := normal_orthog_vel ht0 hsol.2.1 hvd hnc
    rw [inner_neg_left, neg_eq_zero, inner_add_left] at horth
    have hcoerc := hessian_coercive_curve hΦ hstrong ht0.le hsol.2.1 hvd
    have hcs : -inner ℝ (c t) v ≤ M * ‖v‖ := by
      have h1' : |inner ℝ (c t) v| ≤ ‖c t‖ * ‖v‖ := abs_real_inner_le_norm (c t) v
      have h2' : ‖c t‖ * ‖v‖ ≤ M * ‖v‖ :=
        mul_le_mul_of_nonneg_right (hcM t ⟨ht0.le, htT⟩) (norm_nonneg _)
      linarith [neg_le_abs (inner ℝ (c t) v)]
    have hsq : α * ‖v‖ ^ 2 ≤ M * ‖v‖ := by linarith
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0]; positivity
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      rw [le_div_iff₀ hα]; nlinarith
  -- Integrate each coordinate `x t i - x s i = ∫ τ in s..t, deriv (fun r => x r i) τ`.
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  simp only [dist_eq_norm, Real.norm_eq_abs]
  change ‖x s - x t‖ ≤ (M / α) * |s - t|
  -- Prove `‖x t - x s‖ ≤ (M / α) * |t - s|` via `⟨u, x t - x s⟩` for `u = x t - x s`!
  by_cases hts : x t - x s = 0
  · rw [norm_sub_rev, hts, norm_zero]; positivity
  · let u : EuclideanSpace ℝ (Fin N) := x t - x s
    let f : ℝ → ℝ := fun r => inner ℝ u (x r)
    have hf_lip : LipschitzWith ⟨‖u‖, norm_nonneg u⟩
        (fun v : EuclideanSpace ℝ (Fin N) => inner ℝ u v) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      simp only [dist_eq_norm, Real.norm_eq_abs, ← inner_sub_right]
      exact abs_real_inner_le_norm u (a - b)
    have hf_ac : AbsolutelyContinuousOnInterval f 0 T :=
      hf_lip.comp_absolutelyContinuousOnInterval (hsol.2.2.1 T hT)
    have hf_ac_st : AbsolutelyContinuousOnInterval f s t :=
      hf_ac.mono (by rw [Set.uIcc_of_le hT]; exact Set.uIcc_subset_Icc hs ht)
    have hftc := hf_ac_st.integral_deriv_eq_sub
    have hderiv_le : ∀ᵐ r ∂volume.restrict (Set.uIoc s t), ‖deriv f r‖ ≤ ‖u‖ * (M / α) := by
      have hsub : Set.uIoc s t ⊆ Set.Icc 0 T :=
        Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs ht)
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub hae_vel
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (hsub.trans fun (_ : ℝ) (h : _ ∈ Set.Icc (0 : ℝ) T) => h.1) hsol.2.2.2
      filter_upwards [h1, h2] with r hr_vel ⟨v, hvd, _⟩
      have hfd : HasDerivAt f (inner ℝ u v) r := by
        simpa [f] using (hasDerivAt_const r u).inner ℝ hvd
      rw [hfd.deriv, Real.norm_eq_abs, ← hvd.deriv]
      exact le_trans (abs_real_inner_le_norm u (deriv x r))
        (mul_le_mul_of_nonneg_left hr_vel (norm_nonneg u))
    have hint_le : ‖∫ r in s..t, deriv f r‖ ≤ ‖u‖ * (M / α) * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae
        ((ae_restrict_iff' measurableSet_uIoc).mp hderiv_le)
    have hf_diff : f t - f s = ‖u‖ ^ 2 := by
      dsimp only [f, u]
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hftc, hf_diff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u‖)] at hint_le
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hts
    have h1 : ‖u‖ ≤ (M / α) * |t - s| := by nlinarith
    simpa [u, norm_sub_rev, abs_sub_comm] using h1

private lemma lipschitzOn_clm_ae_differentiableAt {N : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {T : ℝ} {K : ℝ≥0} (hT : 0 ≤ T) (hH_lip : LipschitzOnWith K H (Set.Icc 0 T)) :
    ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), DifferentiableAt ℝ H t ∧ ‖deriv H t‖ ≤ (K : ℝ) := by
  let rankOne (i j : Fin N) :
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hH_decomp : ∀ t : ℝ, H t = ∑ i : Fin N, ∑ j : Fin N,
      inner ℝ (H t (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1) • rankOne i j := by
    intro t
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    have hdecomp : ∀ u : EuclideanSpace ℝ (Fin N),
        u = ∑ j : Fin N, inner ℝ u (EuclideanSpace.single j 1) • EuclideanSpace.single j 1 := by
      intro u
      ext m
      have hinner : ∀ j : Fin N, inner ℝ u (EuclideanSpace.single j 1) = u.ofLp j := fun j => by
        rw [EuclideanSpace.inner_single_right]; simp
      simp only [hinner]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [EuclideanSpace.single]
    simp only [sum_apply, smul_apply, rankOne,
      ContinuousLinearMap.smulRight_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
    conv_lhs => rw [hdecomp v]
    rw [map_sum, sum_inner]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_left, RCLike.conj_to_real]
    have hvj : inner ℝ v (EuclideanSpace.single j 1) = EuclideanSpace.proj j v := by
      rw [EuclideanSpace.inner_single_right]; simp [EuclideanSpace.proj]
    rw [hvj]
    conv_lhs => rw [hdecomp w]
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm (EuclideanSpace.single i 1) w]
    ring
  have hentry_ae : ∀ p : Fin N × Fin N,
      ∀ᵐ t, t ∈ Set.uIcc 0 T →
        DifferentiableAt ℝ (fun s => inner ℝ (H s (EuclideanSpace.single p.2 1))
          (EuclideanSpace.single p.1 1)) t := by
    intro ⟨i, j⟩
    have hlip_entry : LipschitzOnWith K
        (fun t => inner ℝ (H t (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1))
        (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      have hproj : LipschitzWith 1
          (fun A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) =>
            inner ℝ (A (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1)) := by
        refine LipschitzWith.of_dist_le_mul fun A B => ?_
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, ← inner_sub_left,
          ← sub_apply]
        have h1 := abs_real_inner_le_norm ((A - B) (EuclideanSpace.single j 1))
          (EuclideanSpace.single i 1)
        have h2 := (A - B).le_opNorm (EuclideanSpace.single j 1)
        have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
          rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
        have hei : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
          rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
        rw [hej, mul_one] at h2; rw [hei, mul_one] at h1
        exact le_trans h1 h2
      simpa [one_mul, Function.comp_def] using hproj.comp_lipschitzOnWith hH_lip
    exact hlip_entry.absolutelyContinuousOnInterval.ae_differentiableAt
  have hall_entries := ae_all_iff.mpr hentry_ae
  have hT0 : volume ({T} : Set ℝ) = 0 := Real.volume_singleton
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hall_entries, compl_mem_ae_iff.mpr hT0] with t ht htT hmem
  rw [Set.uIoc_of_le hT] at hmem
  have htu : t ∈ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT]; exact ⟨hmem.1.le, hmem.2⟩
  have hHd : DifferentiableAt ℝ H t := by
    have hfun : H = fun s => ∑ i : Fin N, ∑ j : Fin N,
        inner ℝ (H s (EuclideanSpace.single j 1)) (EuclideanSpace.single i 1) • rankOne i j :=
      funext hH_decomp
    rw [hfun]
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
    exact (ht (i, j) htu).smul_const (rankOne i j)
  refine ⟨hHd, ?_⟩
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hHd.hasDerivAt).norm
  have ht_lt : t < T := lt_of_le_of_ne hmem.2 htT
  have hle_ev : ∀ᶠ s in 𝓝[≠] t, ‖slope H t s‖ ≤ (K : ℝ) := by
    have hIoo : Set.Ioo (0 : ℝ) T ∈ 𝓝 t := Ioo_mem_nhds hmem.1 ht_lt
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with s hs (hne : s ≠ t)
    rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv]
    have h2 : ‖H s - H t‖ ≤ (K : ℝ) * |s - t| := by
      have := hH_lip.dist_le_mul s ⟨hs.1.le, hs.2.le⟩ t ⟨hmem.1.le, hmem.2⟩
      simpa [dist_eq_norm, Real.norm_eq_abs] using this
    have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
    have hcancel : |s - t|⁻¹ * ((K : ℝ) * |s - t|) = (K : ℝ) := by field_simp [hpos.ne']
    linarith
  exact le_of_tendsto hslope hle_ev

private lemma continuous_time_mirror_descent_unique
    (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKconvex : Convex ℝ K)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (α : ℝ) (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K,
      α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    (Hinv : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinverse : ∀ x ∈ K,
      (hessian Φ x).comp (Hinv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
      (Hinv x).comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : EuclideanSpace ℝ (Fin N))
    (L : ℝ≥0) (hHlip : LipschitzOnWith L (hessian Φ) K)
    (x y : ℝ → EuclideanSpace ℝ (Fin N))
    (hx : IsContinuousTimeMirrorDescent K Φ c x x₀)
    (hy : IsContinuousTimeMirrorDescent K Φ c y x₀) :
    Set.EqOn y x (Set.Ici 0) := by
  intro T (hT : 0 ≤ T)
  -- Bound `‖c‖` on `[0, T]`.
  obtain ⟨t₀, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    ⟨0, le_rfl, hT⟩ (hc.mono fun t (ht : t ∈ Set.Icc (0 : ℝ) T) => ht.1).norm
  let M : ℝ := ‖c t₀‖
  have hM : 0 ≤ M := norm_nonneg _
  have hcM : ∀ t ∈ Set.Icc 0 T, ‖c t‖ ≤ M := fun t ht => hmax ht
  have hx_lip := solution_lipschitzOn hΦ hα hstrong hx hT hM hcM
  have hy_lip := solution_lipschitzOn hΦ hα hstrong hy hT hM hcM
  let H : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun t => hessian Φ (x t)
  have hH_lip : LipschitzOnWith (L * ⟨M / α, div_nonneg hM hα.le⟩) H (Set.Icc 0 T) :=
    hHlip.comp hx_lip (fun t ht => hx.2.1 t ht.1)
  let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * inner ℝ (H t (x t - y t)) (x t - y t)
  -- Show `E` is Lipschitz (hence `AbsolutelyContinuousOnInterval`) on `[0, T]`.
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T := by
    let Bd : ℝ := 2 * (M / α) * T
    let BH : ℝ := ‖H 0‖ + (L : ℝ) * (M / α) * T
    let KE : ℝ := (1 / 2 : ℝ) *
      ((L : ℝ) * (M / α) * Bd ^ 2 + 4 * BH * Bd * (M / α))
    have hBd_nn : 0 ≤ Bd := by dsimp only [Bd]; positivity
    have hBH_nn : 0 ≤ BH := by dsimp only [BH]; positivity
    have hKE_nn : 0 ≤ KE := by dsimp only [KE]; positivity
    have hE_lip : LipschitzOnWith ⟨KE, hKE_nn⟩ E (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
      simp only [dist_eq_norm, Real.norm_eq_abs]
      change |E s - E t| ≤ KE * |s - t|
      let ds := x s - y s
      let dt := x t - y t
      have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
      have hxs : ‖x s - x t‖ ≤ (M / α) * |s - t| := by
        have h := hx_lip.dist_le_mul s hs t ht
        rw [dist_eq_norm, Real.dist_eq] at h
        exact h
      have hys : ‖y s - y t‖ ≤ (M / α) * |s - t| := by
        have h := hy_lip.dist_le_mul s hs t ht
        rw [dist_eq_norm, Real.dist_eq] at h
        exact h
      have hHs : ‖H s - H t‖ ≤ (L : ℝ) * (M / α) * |s - t| := by
        have h := hH_lip.dist_le_mul s hs t ht
        rw [dist_eq_norm, Real.dist_eq] at h
        exact h
      have hds_dt : ‖ds - dt‖ ≤ 2 * (M / α) * |s - t| := by
        have hrew : ds - dt = (x s - x t) - (y s - y t) := by dsimp only [ds, dt]; abel
        rw [hrew]
        linarith [norm_sub_le (x s - x t) (y s - y t)]
      have hds_le : ‖ds‖ ≤ Bd := by
        have h1 : ‖x s - x 0‖ ≤ (M / α) * s := by
          have h := hx_lip.dist_le_mul s hs 0 h0mem
          rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at h
          exact h
        have h2 : ‖y s - y 0‖ ≤ (M / α) * s := by
          have h := hy_lip.dist_le_mul s hs 0 h0mem
          rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at h
          exact h
        have hrew : ds = (x s - x 0) - (y s - y 0) := by
          dsimp only [ds]; rw [hx.1, hy.1]; abel
        rw [hrew]
        have htri := norm_sub_le (x s - x 0) (y s - y 0)
        dsimp only [Bd]
        nlinarith [hs.2, div_nonneg hM hα.le]
      have hdt_le : ‖dt‖ ≤ Bd := by
        have h1 : ‖x t - x 0‖ ≤ (M / α) * t := by
          have h := hx_lip.dist_le_mul t ht 0 h0mem
          rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h
          exact h
        have h2 : ‖y t - y 0‖ ≤ (M / α) * t := by
          have h := hy_lip.dist_le_mul t ht 0 h0mem
          rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h
          exact h
        have hrew : dt = (x t - x 0) - (y t - y 0) := by
          dsimp only [dt]; rw [hx.1, hy.1]; abel
        rw [hrew]
        have htri := norm_sub_le (x t - x 0) (y t - y 0)
        dsimp only [Bd]
        nlinarith [ht.2, div_nonneg hM hα.le]
      have hHt_le : ‖H t‖ ≤ BH := by
        have h1 : ‖H t - H 0‖ ≤ (L : ℝ) * (M / α) * t := by
          have h := hH_lip.dist_le_mul t ht 0 h0mem
          rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at h
          exact h
        have htri := norm_sub_norm_le (H t) (H 0)
        dsimp only [BH]
        nlinarith [ht.2, mul_nonneg (NNReal.coe_nonneg L) (div_nonneg hM hα.le)]
      have hsplit : E s - E t = (1 / 2 : ℝ) *
          (inner ℝ ((H s - H t) ds) ds + inner ℝ (H t (ds - dt)) ds +
            inner ℝ (H t dt) (ds - dt)) := by
        dsimp only [E, ds, dt]
        simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]
        ring
      rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have ht1 : |inner ℝ ((H s - H t) ds) ds| ≤ (L : ℝ) * (M / α) * Bd ^ 2 * |s - t| := by
        have h1 := abs_real_inner_le_norm ((H s - H t) ds) ds
        have h2 := (H s - H t).le_opNorm ds
        have h3 : ‖H s - H t‖ * ‖ds‖ ≤ ((L : ℝ) * (M / α) * |s - t|) * Bd :=
          mul_le_mul hHs hds_le (norm_nonneg _) (by positivity)
        have h4 : ‖(H s - H t) ds‖ * ‖ds‖ ≤ ((L : ℝ) * (M / α) * |s - t| * Bd) * Bd :=
          mul_le_mul (le_trans h2 h3) hds_le (norm_nonneg _) (by positivity)
        nlinarith
      have ht2 : |inner ℝ (H t (ds - dt)) ds| ≤ 2 * BH * Bd * (M / α) * |s - t| := by
        have h1 := abs_real_inner_le_norm (H t (ds - dt)) ds
        have h2 := (H t).le_opNorm (ds - dt)
        have h3 : ‖H t‖ * ‖ds - dt‖ ≤ BH * (2 * (M / α) * |s - t|) :=
          mul_le_mul hHt_le hds_dt (norm_nonneg _) hBH_nn
        have h4 : ‖H t (ds - dt)‖ * ‖ds‖ ≤ (BH * (2 * (M / α) * |s - t|)) * Bd :=
          mul_le_mul (le_trans h2 h3) hds_le (norm_nonneg _) (by positivity)
        nlinarith
      have ht3 : |inner ℝ (H t dt) (ds - dt)| ≤ 2 * BH * Bd * (M / α) * |s - t| := by
        have h1 := abs_real_inner_le_norm (H t dt) (ds - dt)
        have h2 := (H t).le_opNorm dt
        have h3 : ‖H t‖ * ‖dt‖ ≤ BH * Bd := mul_le_mul hHt_le hdt_le (norm_nonneg _) hBH_nn
        have h4 : ‖H t dt‖ * ‖ds - dt‖ ≤ (BH * Bd) * (2 * (M / α) * |s - t|) :=
          mul_le_mul (le_trans h2 h3) hds_dt (norm_nonneg _) (by positivity)
        nlinarith
      have htri1 := abs_add_le (inner ℝ ((H s - H t) ds) ds + inner ℝ (H t (ds - dt)) ds)
        (inner ℝ (H t dt) (ds - dt))
      have htri2 := abs_add_le (inner ℝ ((H s - H t) ds) ds) (inner ℝ (H t (ds - dt)) ds)
      have hsum_le : |inner ℝ ((H s - H t) ds) ds + inner ℝ (H t (ds - dt)) ds +
          inner ℝ (H t dt) (ds - dt)| ≤
          ((L : ℝ) * (M / α) * Bd ^ 2 + 4 * BH * Bd * (M / α)) * |s - t| := by linarith
      dsimp only [KE]
      linarith
    exact hE_lip.absolutelyContinuousOnInterval
  -- Grönwall rate `K_gron := 3 * (L : ℝ) * (M / α) / α`.
  let K_gron : ℝ := 3 * (L : ℝ) * (M / α) / α
  let F : ℝ → ℝ := fun t => Real.exp (-K_gron * t) * E t
  have hF_ac : AbsolutelyContinuousOnInterval F 0 T := by
    have hexp_ac : AbsolutelyContinuousOnInterval (fun t => Real.exp (-K_gron * t)) 0 T := by
      have hcd : ContDiffOn ℝ 1 (fun t : ℝ => Real.exp (-K_gron * t)) (Set.uIcc 0 T) :=
        ((contDiff_const.mul contDiff_id).exp).contDiffOn
      exact hcd.absolutelyContinuousOnInterval
    exact hexp_ac.mul hE_ac
  have hF_ae : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), deriv F t ≤ 0 := by
    have hsub : Set.uIoc 0 T ⊆ Set.Icc 0 T := Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le hT])
    have hx_ae := ae_restrict_of_ae_restrict_of_subset
      (hsub.trans fun (_ : ℝ) (h : _ ∈ Set.Icc (0 : ℝ) T) => h.1) hx.2.2.2
    have hy_ae := ae_restrict_of_ae_restrict_of_subset
      (hsub.trans fun (_ : ℝ) (h : _ ∈ Set.Icc (0 : ℝ) T) => h.1) hy.2.2.2
    -- `H` is Lipschitz on `[0, T]`, hence a.e. differentiable with `‖deriv H t‖ ≤ L * M / α`.
    have hH_ae : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T),
        DifferentiableAt ℝ H t ∧ ‖deriv H t‖ ≤ (L : ℝ) * (M / α) := by
      filter_upwards [lipschitzOn_clm_ae_differentiableAt hT hH_lip] with t ⟨hHd, hle⟩
      exact ⟨hHd, hle⟩
    have hpos : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), 0 < t ∧ t < T := by
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hT0 : volume ({T} : Set ℝ) = 0 := Real.volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hT0] with t ht hmem
      rw [Set.uIoc_of_le hT] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    filter_upwards [hx_ae, hy_ae, hH_ae, hpos] with t ⟨vx, hvx, hncx⟩ ⟨vy, hvy, hncy⟩
        ⟨hHd, hHnorm⟩ ⟨ht0, htT⟩
    -- Compute `HasDerivAt E` at `t` using symmetry of `H t`.
    have hEd : HasDerivAt E
        ((1 / 2 : ℝ) * inner ℝ (deriv H t (x t - y t)) (x t - y t) +
          inner ℝ (H t (vx - vy)) (x t - y t)) t := by
      have h1 : HasDerivAt (fun s => H s (x s - y s))
          (deriv H t (x t - y t) + H t (vx - vy)) t :=
        hHd.hasDerivAt.clm_apply (hvx.sub hvy)
      have h2 := (h1.inner ℝ (hvx.sub hvy)).const_mul (1 / 2 : ℝ)
      have hsymm : inner ℝ (H t (x t - y t)) (vx - vy) = inner ℝ (H t (vx - vy)) (x t - y t) := by
        rw [real_inner_comm]
        exact (hessian_symmetric Φ (hΦ _ (hx.2.1 t ht0.le)).1 (hΦ _ (hx.2.1 t ht0.le)).2
          (Hinv (x t)) (hinverse _ (hx.2.1 t ht0.le)).2 (vx - vy) (x t - y t)).symm
      exact h2.congr_deriv (by rw [inner_add_left, hsymm, Pi.sub_apply]; ring)
    -- Velocity bound `‖vy‖ ≤ M / α`.
    have hvy_le : ‖vy‖ ≤ M / α := by
      have horth := normal_orthog_vel ht0 hy.2.1 hvy hncy
      rw [inner_neg_left, neg_eq_zero, inner_add_left] at horth
      have hcoerc := hessian_coercive_curve hΦ hstrong ht0.le hy.2.1 hvy
      have hcs : -inner ℝ (c t) vy ≤ M * ‖vy‖ := by
        have h1 := abs_real_inner_le_norm (c t) vy
        have h2 := mul_le_mul_of_nonneg_right (hcM t ⟨ht0.le, htT.le⟩) (norm_nonneg vy)
        linarith [neg_le_abs (inner ℝ (c t) vy)]
      have hsq : α * ‖vy‖ ^ 2 ≤ M * ‖vy‖ := by linarith
      by_cases hv0 : ‖vy‖ = 0
      · rw [hv0]; positivity
      · have hv_pos : 0 < ‖vy‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
        rw [le_div_iff₀ hα]; nlinarith
    -- Monotonicity of normal cones: `inner (H t vx - hessian Φ (y t) vy) (x t - y t) ≤ 0`.
    have hmono : inner ℝ (H t vx - hessian Φ (y t) vy) (x t - y t) ≤ 0 := by
      have h1 := hncx.2 (y t) (hy.2.1 t ht0.le)
      have h2 := hncy.2 (x t) (hx.2.1 t ht0.le)
      have h1' : inner ℝ (H t vx + c t) (x t - y t) ≤ 0 := by
        have : y t - x t = -(x t - y t) := by abel
        rw [this, inner_neg_left, inner_neg_right, neg_neg] at h1
        exact h1
      have h2' : inner ℝ (hessian Φ (y t) vy + c t) (y t - x t) ≤ 0 := by
        have : x t - y t = -(y t - x t) := by abel
        rw [this, inner_neg_left, inner_neg_right, neg_neg] at h2
        exact h2
      have h3 : inner ℝ (hessian Φ (y t) vy + c t) (y t - x t) =
          -inner ℝ (hessian Φ (y t) vy + c t) (x t - y t) := by
        rw [← inner_neg_right]; congr 1; abel
      rw [h3] at h2'
      simp only [inner_add_left, inner_sub_left] at h1' h2' ⊢
      linarith
    -- Bound `deriv E t ≤ K_gron * E t`.
    have hE_ge : (α / 2) * ‖x t - y t‖ ^ 2 ≤ E t := by
      have hc' := hessian_coercive_diff hKconvex hΦ hstrong (hx.2.1 t ht0.le) (hy.2.1 t ht0.le)
      have hneg : y t - x t = -(x t - y t) := by abel
      rw [hneg, norm_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hc'
      dsimp only [E, H]; linarith
    have hEd_le : deriv E t ≤ K_gron * E t := by
      rw [hEd.deriv]
      have hterm1 : (1 / 2 : ℝ) * inner ℝ (deriv H t (x t - y t)) (x t - y t) ≤
          (1 / 2 : ℝ) * ((L : ℝ) * (M / α)) * ‖x t - y t‖ ^ 2 := by
        have h1 := real_inner_le_norm (deriv H t (x t - y t)) (x t - y t)
        have h2 := (deriv H t).le_opNorm (x t - y t)
        have h3 := mul_le_mul_of_nonneg_right hHnorm (norm_nonneg (x t - y t))
        nlinarith [norm_nonneg (x t - y t)]
      have hterm2 : inner ℝ (H t (vx - vy)) (x t - y t) ≤
          ((L : ℝ) * (M / α)) * ‖x t - y t‖ ^ 2 := by
        have hsplit : inner ℝ (H t (vx - vy)) (x t - y t) =
            inner ℝ (H t vx - hessian Φ (y t) vy) (x t - y t) +
            inner ℝ ((hessian Φ (y t) - H t) vy) (x t - y t) := by
          rw [map_sub, ← inner_add_left]
          congr 1
          simp only [sub_apply]
          abel
        rw [hsplit]
        have hdiff_H : ‖hessian Φ (y t) - H t‖ ≤ (L : ℝ) * ‖x t - y t‖ := by
          have h2 := hHlip.dist_le_mul (y t) (hy.2.1 t ht0.le) (x t) (hx.2.1 t ht0.le)
          simpa [dist_eq_norm, H, norm_sub_rev (y t) (x t)] using h2
        have h1 := real_inner_le_norm ((hessian Φ (y t) - H t) vy) (x t - y t)
        have h2 := (hessian Φ (y t) - H t).le_opNorm vy
        have h3 : ‖hessian Φ (y t) - H t‖ * ‖vy‖ ≤ ((L : ℝ) * ‖x t - y t‖) * (M / α) :=
          mul_le_mul hdiff_H hvy_le (norm_nonneg _) (by positivity)
        have h4 : inner ℝ ((hessian Φ (y t) - H t) vy) (x t - y t) ≤
            (L : ℝ) * (M / α) * ‖x t - y t‖ ^ 2 := by
          nlinarith [norm_nonneg (x t - y t)]
        linarith
      have h1 : deriv E t ≤ (3 / 2 : ℝ) * ((L : ℝ) * (M / α)) * ‖x t - y t‖ ^ 2 := by
        rw [hEd.deriv]; linarith
      have h2 : (3 / 2 : ℝ) * ((L : ℝ) * (M / α)) * ‖x t - y t‖ ^ 2 ≤ K_gron * E t := by
        have hK_eq : K_gron * ((α / 2) * ‖x t - y t‖ ^ 2) =
            (3 / 2 : ℝ) * ((L : ℝ) * (M / α)) * ‖x t - y t‖ ^ 2 := by
          dsimp only [K_gron]; field_simp [hα.ne']
        have hK_nn : 0 ≤ K_gron := by dsimp only [K_gron]; positivity
        have hmul := mul_le_mul_of_nonneg_left hE_ge hK_nn
        linarith
      rw [← hEd.deriv]; exact le_trans h1 h2
    have hFd : HasDerivAt F (Real.exp (-K_gron * t) * (deriv E t - K_gron * E t)) t := by
      have hexp_d : HasDerivAt (fun s => Real.exp (-K_gron * s))
          (Real.exp (-K_gron * t) * (-K_gron)) t := by
        have h1 : HasDerivAt (fun s : ℝ => -K_gron * s) (-K_gron * 1) t :=
          (hasDerivAt_id t).const_mul (-K_gron)
        simpa using h1.exp
      have hmul := hexp_d.mul hEd.differentiableAt.hasDerivAt
      convert hmul using 1
      ring
    rw [hFd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hEd_le)
  have hFT : F T - F 0 = ∫ t in (0 : ℝ)..T, deriv F t := hF_ac.integral_deriv_eq_sub.symm
  have hF0 : F 0 = 0 := by simp [F, E, hx.1, hy.1]
  have hint_le0 : ∫ t in (0 : ℝ)..T, deriv F t ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    have h1 : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), deriv F t ≤ 0 := by
      rwa [Set.uIoc_of_le hT] at hF_ae
    exact integral_nonpos_of_ae h1
  have hET_le0 : E T ≤ 0 := by
    have hFT_le0 : F T ≤ 0 := by linarith
    dsimp only [F] at hFT_le0
    exact nonpos_of_mul_nonpos_right hFT_le0 (Real.exp_pos _)
  have hET_ge : (α / 2) * ‖x T - y T‖ ^ 2 ≤ E T := by
    have hc' := hessian_coercive_diff hKconvex hΦ hstrong (hx.2.1 T hT) (hy.2.1 T hT)
    have hneg : y T - x T = -(x T - y T) := by abel
    rw [hneg, norm_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg] at hc'
    dsimp only [E, H]; linarith
  have hsq0 : ‖x T - y T‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖x T - y T‖]) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-! ### Main theorem -/

/-- **Existence and conditional uniqueness of continuous-time mirror descent.** A continuous
cost on nonnegative time and a twice differentiable, strongly convex regularizer on a compact
convex set, with continuous inverse Hessian, admit an absolutely continuous trajectory from
each initial point, satisfying `∇²Φ(x(t)) ẋ(t) ∈ -c(t) - N_K(x(t))` almost everywhere.
If the Hessian is Lipschitz on the set and the cost is locally Lipschitz on nonnegative time,
the trajectory is unique there.

The regularizer is represented by an ambient extension: both Fréchet derivatives exist at
every point of `K`, including its boundary. Strong convexity is expressed by the equivalent
Bregman lower bound with positive modulus `α`. The inverse is explicitly two-sided; no
totalized inverse is used. Absolute continuity means absolute continuity on every bounded
time interval. Membership of `x₀` supplies nonemptiness, and uniqueness compares only
nonnegative times.

Sources: S. Bubeck, M. B. Cohen, Y. T. Lee, J. R. Lee and A. Mądry,
*k-Server via Multiscale Entropic Regularization*, STOC (2018), arXiv:1711.01085;
S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee,
*Metrical Task Systems on Trees via Mirror Descent and Unfair Gluing*, SODA (2019),
SIAM Journal on Computing 50(3) (2021), arXiv:1807.04404. -/
theorem continuous_time_mirror_descent_exists_unique
    (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (Φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (hΦ : ∀ x ∈ K, DifferentiableAt ℝ Φ x ∧ DifferentiableAt ℝ (fderiv ℝ Φ) x)
    (α : ℝ) (hα : 0 < α)
    (hstrong : ∀ x ∈ K, ∀ y ∈ K,
      α / 2 * ‖y - x‖ ^ 2 ≤ bregman Φ (fderiv ℝ Φ) x y)
    (Hinv : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hinverse : ∀ x ∈ K,
      (hessian Φ x).comp (Hinv x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) ∧
      (Hinv x).comp (hessian Φ x) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)))
    (hHinv : ContinuousOn Hinv K)
    (c : ℝ → EuclideanSpace ℝ (Fin N)) (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : EuclideanSpace ℝ (Fin N)) (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin N),
      IsContinuousTimeMirrorDescent K Φ c x x₀ ∧
        ((∃ L : ℝ≥0, LipschitzOnWith L (hessian Φ) K) →
          LocallyLipschitzOn (Set.Ici 0) c →
          ∀ y : ℝ → EuclideanSpace ℝ (Fin N),
            IsContinuousTimeMirrorDescent K Φ c y x₀ → Set.EqOn y x (Set.Ici 0)) := by
  obtain ⟨x, hx⟩ := continuous_time_mirror_descent_exists N K hKcompact hKconvex Φ hΦ α hα
    hstrong Hinv hinverse hHinv c hc x₀ hx₀
  refine ⟨x, hx, fun ⟨L, hHlip⟩ _ y hy => ?_⟩
  exact continuous_time_mirror_descent_unique N K hKconvex Φ hΦ α hα hstrong Hinv hinverse
    c hc x₀ L hHlip x y hx hy

end MathlibExt.Analysis.Convex.MirrorDescent
