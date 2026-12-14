/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Caccioppoli energy inequality

This module proves `caccioppoli_energy_inequality` for weak solutions $u \in H^1(U)$ of the
homogeneous divergence-form elliptic equation $-\operatorname{div}(A \nabla u) = 0$ on an open
set $U \subseteq \mathbb{R}^n$, with measurable essentially bounded coefficients $a_{ij}$
satisfying $\lambda \sum_i \xi_i^2 \le \sum_{i,j} a_{ij}(x) \xi_i \xi_j$ and
$|a_{ij}(x)| \le \Lambda$ a.e. on $U$, where $0 < \lambda \le \Lambda$ and
$\Lambda / \lambda = \kappa$.

## Proof outline

1. Construct a smooth radial cutoff $\eta \in C_c^\infty(B_R(x_0))$ from `Real.smoothTransition`
   applied to $(R_2^2 - \|x - x_0\|^2)/(R_2^2 - R_1^2)$ with $R_1 = r + \frac{1}{4}(R - r)$ and
   $R_2 = r + \frac{3}{4}(R - r)$, satisfying $0 \le \eta \le 1$, $\eta \equiv 1$ on $B_r(x_0)$,
   $\operatorname{tsupport} \eta \subseteq \overline{B_{R_2}(x_0)} \subset B_R(x_0)$, and
   $|\partial_j \eta(x)| \le 4 M_0 / (R - r)$.
2. Mollify $\mathbf{1}_{B_R(x_0)} (u - k)$ at scales $t_m = \frac{R - R_2}{m + 2} \to 0^+$.
   On $\overline{B_{R_2}(x_0)}$, the partial derivative of the mollification equals the
   mollification of $\mathbf{1}_{B_R(x_0)} Du_i$.
3. Test the weak equation with $\varphi_m = \eta^2 u_m \in C_c^\infty(U)$ and pass to the limit
   $m \to \infty$ in $L^2(\mathbb{R}^n)$ to obtain the tested identity for $\eta^2 (u - k)$.
4. Combine uniform ellipticity, $|a_{ij}| \le \Lambda$, and Young's inequality to absorb the
   gradient term into the left-hand side with constant $C = 64 (n + 1)^3 M_0^2 (\kappa^2 + 1)$.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.EllipticRegularityWanted

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

/-! ### Section 1: Smooth radial cutoff -/

private lemma exists_smoothTransition_deriv_bound :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M₀ := by
  have hcont : Continuous (fun t : ℝ => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · push Not at h0 h1
      have hle := hM t ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_abs] at hle
      exact le_trans hle (le_max_left _ _)

private noncomputable def radialArg {n : ℕ} (x₀ : E n) (r R : ℝ) (x : E n) : ℝ :=
  let R₁ := r + (R - r) / 4
  let R₂ := r + 3 * (R - r) / 4
  (R₂ ^ 2 - ∑ i : Fin n, (x i - x₀ i) ^ 2) / (R₂ ^ 2 - R₁ ^ 2)

private noncomputable def radialCutoff {n : ℕ} (x₀ : E n) (r R : ℝ) (x : E n) : ℝ :=
  Real.smoothTransition (radialArg x₀ r R x)

private lemma norm_sq_eq_sum_sq {n : ℕ} (v : E n) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma radialArg_contDiff {n : ℕ} (x₀ : E n) (r R : ℝ) :
    ContDiff ℝ ∞ (radialArg x₀ r R) := by
  unfold radialArg
  refine (contDiff_const.sub ?_).div_const _
  refine ContDiff.sum fun i _ => ?_
  exact (((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff).sub contDiff_const).pow 2

private lemma radialCutoff_contDiff {n : ℕ} (x₀ : E n) (r R : ℝ) :
    ContDiff ℝ ∞ (radialCutoff x₀ r R) :=
  Real.smoothTransition.contDiff.comp (radialArg_contDiff x₀ r R)

private lemma radialCutoff_nonneg {n : ℕ} (x₀ : E n) (r R : ℝ) (x : E n) :
    0 ≤ radialCutoff x₀ r R x :=
  Real.smoothTransition.nonneg _

private lemma radialCutoff_le_one {n : ℕ} (x₀ : E n) (r R : ℝ) (x : E n) :
    radialCutoff x₀ r R x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma radialCutoff_eq_one_of_mem_ball {n : ℕ} {x₀ : E n} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {x : E n} (hx : x ∈ Metric.ball x₀ r) :
    radialCutoff x₀ r R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold radialArg
  dsimp only
  have hsum : ∑ i : Fin n, (x i - x₀ i) ^ 2 = ‖x - x₀‖ ^ 2 := (norm_sq_eq_sum_sq (x - x₀)).symm
  rw [hsum]
  have hdist : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hx
  have hden : 0 < (r + 3 * (R - r) / 4) ^ 2 - (r + (R - r) / 4) ^ 2 := by nlinarith
  rw [one_le_div hden]
  have hsq : ‖x - x₀‖ ^ 2 ≤ (r + (R - r) / 4) ^ 2 := by
    nlinarith [norm_nonneg (x - x₀)]
  linarith

private lemma radialCutoff_eq_zero_of_not_mem_ball {n : ℕ} {x₀ : E n} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {x : E n} (hx : r + 3 * (R - r) / 4 ≤ ‖x - x₀‖) :
    radialCutoff x₀ r R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  unfold radialArg
  dsimp only
  have hsum : ∑ i : Fin n, (x i - x₀ i) ^ 2 = ‖x - x₀‖ ^ 2 := (norm_sq_eq_sum_sq (x - x₀)).symm
  rw [hsum]
  have hden : 0 < (r + 3 * (R - r) / 4) ^ 2 - (r + (R - r) / 4) ^ 2 := by nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le

private lemma radialCutoff_tsupport_subset {n : ℕ} {x₀ : E n} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    tsupport (radialCutoff x₀ r R) ⊆ Metric.closedBall x₀ (r + 3 * (R - r) / 4) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  exact hx (radialCutoff_eq_zero_of_not_mem_ball hr hrR hnot.le)

private lemma radialCutoff_hasCompactSupport {n : ℕ} {x₀ : E n} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    HasCompactSupport (radialCutoff x₀ r R) :=
  (isCompact_closedBall x₀ (r + 3 * (R - r) / 4)).of_isClosed_subset isClosed_closure
    (radialCutoff_tsupport_subset hr hrR)

private lemma partialDeriv_radialArg {n : ℕ} (x₀ : E n) (r R : ℝ) (j : Fin n) (x : E n) :
    partialDeriv j (radialArg x₀ r R) x =
      -2 * (x j - x₀ j) / ((r + 3 * (R - r) / 4) ^ 2 - (r + (R - r) / 4) ^ 2) := by
  set R₁ := r + (R - r) / 4
  set R₂ := r + 3 * (R - r) / 4
  have h1 : ∀ i : Fin n, HasFDerivAt (fun y : E n => (y i - x₀ i) ^ 2)
      ((2 * (x i - x₀ i)) • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)) x := by
    intro i
    have hp : HasFDerivAt (fun y : E n => y i - x₀ i)
        (EuclideanSpace.proj i : E n →L[ℝ] ℝ) x :=
      ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt).sub_const (x₀ i)
    simpa [pow_one, mul_comm] using hp.pow 2
  have hsum : HasFDerivAt (fun y : E n => ∑ i : Fin n, (y i - x₀ i) ^ 2)
      (∑ i : Fin n, (2 * (x i - x₀ i)) • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum fun i _ => h1 i
  have harg : HasFDerivAt (radialArg x₀ r R)
      (((R₂ ^ 2 - R₁ ^ 2)⁻¹ : ℝ) •
        (-(∑ i : Fin n, (2 * (x i - x₀ i)) • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)))) x := by
    have hsub := (hasFDerivAt_const (R₂ ^ 2) x).sub hsum
    have hdiv := hsub.mul_const ((R₂ ^ 2 - R₁ ^ 2)⁻¹ : ℝ)
    convert hdiv using 1
    · ext y; simp [radialArg, R₁, R₂, div_eq_mul_inv]
    · ext v; simp
  change fderiv ℝ (radialArg x₀ r R) x (EuclideanSpace.single j (1 : ℝ)) = _
  rw [harg.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_sum,
    Pi.smul_apply, Pi.neg_apply, Finset.sum_apply,
    EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [div_eq_mul_inv]; ring
  · intro i _ hij
    simp [hij]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma radialCutoff_partialDeriv_abs_le {n : ℕ} {x₀ : E n} {r R M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM₀ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M₀)
    (hM₀_pos : 0 < M₀) (j : Fin n) (x : E n) :
    |partialDeriv j (radialCutoff x₀ r R) x| ≤ 4 * M₀ / (R - r) := by
  by_cases hx : r + 3 * (R - r) / 4 < ‖x - x₀‖
  · have hopen : IsOpen {y : E n | r + 3 * (R - r) / 4 < ‖y - x₀‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hev : radialCutoff x₀ r R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact radialCutoff_eq_zero_of_not_mem_ball hr hrR hy.le
    have hfd : fderiv ℝ (radialCutoff x₀ r R) x = 0 := by
      simpa using hev.fderiv_eq
    change |fderiv ℝ (radialCutoff x₀ r R) x (EuclideanSpace.single j (1 : ℝ))| ≤ _
    rw [hfd]
    simp only [zero_apply, abs_zero]
    exact div_nonneg (by positivity) (by linarith)
  · push Not at hx
    have hcomp : HasFDerivAt (radialCutoff x₀ r R)
        ((deriv Real.smoothTransition (radialArg x₀ r R x)) •
          fderiv ℝ (radialArg x₀ r R) x) x := by
      have hd1 : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition (radialArg x₀ r R x)) (radialArg x₀ r R x) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      have hd2 : HasFDerivAt (radialArg x₀ r R) (fderiv ℝ (radialArg x₀ r R) x) x :=
        ((radialArg_contDiff x₀ r R).differentiable (by simp) x).hasFDerivAt
      exact hd1.comp_hasFDerivAt x hd2
    have hpd : partialDeriv j (radialCutoff x₀ r R) x =
        deriv Real.smoothTransition (radialArg x₀ r R x) * partialDeriv j (radialArg x₀ r R) x := by
      change fderiv ℝ (radialCutoff x₀ r R) x (EuclideanSpace.single j (1 : ℝ)) = _
      rw [hcomp.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hpd, abs_mul, partialDeriv_radialArg]
    set R₁ := r + (R - r) / 4
    set R₂ := r + 3 * (R - r) / 4
    have hden_pos : 0 < R₂ ^ 2 - R₁ ^ 2 := by dsimp only [R₁, R₂]; nlinarith
    have hcoord : |x j - x₀ j| ≤ R₂ := by
      have h1 : |x j - x₀ j| ≤ ‖x - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) j
      exact h1.trans hx
    have hden_ge : (R - r) / 2 * R₂ ≤ R₂ ^ 2 - R₁ ^ 2 := by dsimp only [R₁, R₂]; nlinarith
    have harg_le : |-2 * (x j - x₀ j) / (R₂ ^ 2 - R₁ ^ 2)| ≤ 4 / (R - r) := by
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_of_pos two_pos]
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      nlinarith
    calc |deriv Real.smoothTransition (radialArg x₀ r R x)| *
            |-2 * (x j - x₀ j) / (R₂ ^ 2 - R₁ ^ 2)|
        ≤ M₀ * (4 / (R - r)) :=
          mul_le_mul (hM₀ _) harg_le (abs_nonneg _) hM₀_pos.le
      _ = 4 * M₀ / (R - r) := by ring

/-! ### Section 2: Integration by parts and weak derivative uniqueness -/

private lemma partialDeriv_eq_zero_of_not_mem_tsupport {n : ℕ} {φ : E n → ℝ}
    {x : E n} (hx : x ∉ tsupport φ) (i : Fin n) :
    partialDeriv i φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  change fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) = 0
  have hfd : fderiv ℝ φ x = 0 := by simpa using hev.fderiv_eq
  rw [hfd]
  simp

private lemma partialDeriv_isTestFunctionOn {n : ℕ} {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin n) :
    IsTestFunctionOn U (partialDeriv i φ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd
  · refine hφ.2.1.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    by_contra hnot
    exact hx (partialDeriv_eq_zero_of_not_mem_tsupport hnot i)
  · refine (closure_minimal ?_ isClosed_closure).trans hφ.2.2
    intro x hx
    by_contra hnot
    exact hx (partialDeriv_eq_zero_of_not_mem_tsupport hnot i)

private lemma integral_partialDeriv_eq_zero {n : ℕ} {U : Set (E n)} {φ : E n → ℝ}
    (hφ : IsTestFunctionOn U φ) (i : Fin n) :
    ∫ x in U, partialDeriv i φ x = 0 := by
  have hpd := partialDeriv_isTestFunctionOn hφ i
  have hset : ∫ x in U, partialDeriv i φ x = ∫ x, partialDeriv i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hpd.2.2 h)
  rw [hset]
  have hpd_int : Integrable (fun x => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))) volume :=
    hpd.1.continuous.integrable_of_hasCompactSupport hpd.2.1
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (v := EuclideanSpace.single i (1 : ℝ)) (f := fun _ : E n => (1 : ℝ)) (g := φ)
    (by simp)
    (by simpa using hpd_int)
    (by simpa using hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1)
    (fun x _ => (hasFDerivAt_const (1 : ℝ) x).differentiableAt)
    (fun x _ => hφ.1.differentiable (by simp) x)
  simpa [partialDeriv] using h1

private lemma weakPartialDeriv_ae_eq {n : ℕ} {U : Set (E n)} (hU : IsOpen U) (i : Fin n)
    {u g₁ g₂ : E n → ℝ}
    (hg₁ : MemLp g₁ 2 (volume.restrict U)) (hw₁ : IsWeakPartialDerivOn U i u g₁)
    (hg₂ : MemLp g₂ 2 (volume.restrict U)) (hw₂ : IsWeakPartialDerivOn U i u g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hdiff_loc : LocallyIntegrableOn (fun x => g₁ x - g₂ x) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hg₁.sub hg₂).locallyIntegrable (by norm_num))
  have hzero : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, φ x • (g₁ x - g₂ x) = 0 := by
    intro φ hφ_c hφ_k hφ_s
    have hφ : IsTestFunctionOn U φ := ⟨hφ_c, hφ_k, hφ_s⟩
    have hset : ∫ x, φ x • (g₁ x - g₂ x) = ∫ x in U, φ x • (g₁ x - g₂ x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hnot : x ∉ tsupport φ := fun h => hx (hφ_s h)
        simp [image_eq_zero_of_notMem_tsupport hnot]).symm
    rw [hset]
    have hφ_memLp : MemLp φ 2 (volume.restrict U) :=
      (hφ_c.continuous.memLp_of_hasCompactSupport hφ_k).restrict U
    have hint1 : Integrable (fun x => g₁ x * φ x) (volume.restrict U) :=
      hg₁.integrable_mul hφ_memLp
    have hint2 : Integrable (fun x => g₂ x * φ x) (volume.restrict U) :=
      hg₂.integrable_mul hφ_memLp
    have heq : (∫ x in U, g₁ x * φ x) = ∫ x in U, g₂ x * φ x := by
      have h1 := hw₁ φ hφ
      have h2 := hw₂ φ hφ
      linarith
    have hsub : (∫ x in U, φ x • (g₁ x - g₂ x)) =
        (∫ x in U, g₁ x * φ x) - ∫ x in U, g₂ x * φ x := by
      have : (fun x => φ x • (g₁ x - g₂ x)) = fun x => g₁ x * φ x - g₂ x * φ x := by
        ext x; simp [smul_eq_mul]; ring
      rw [this, integral_sub hint1 hint2]
    rw [hsub, heq, sub_self]
  have hae := (ae_restrict_iff' hU.measurableSet).mpr
    (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc hzero)
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

/-! ### Section 3: Mollification and $L^2$ approximation of the identity -/

private noncomputable def mollBump {n : ℕ} (t : ℝ) (ht : 0 < t) : ContDiffBump (0 : E n) :=
  ⟨t / 2, t, half_pos ht, half_lt_self ht⟩

private noncomputable def mollify {n : ℕ} (t : ℝ) (ht : 0 < t) (f : E n → ℝ) (x : E n) : ℝ :=
  (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (mollBump (n := n) t ht).normed volume) x

private lemma mollify_eq_integral {n : ℕ} (t : ℝ) (ht : 0 < t) (f : E n → ℝ) (x : E n) :
    mollify t ht f x = ∫ y, f (x - y) * (mollBump (n := n) t ht).normed volume y := by
  unfold mollify
  rw [convolution_lsmul]
  have h := integral_sub_left_eq_self
    (fun y => f y * (mollBump (n := n) t ht).normed volume (x - y)) volume x
  simpa [sub_sub_cancel] using h.symm

private lemma mollify_contDiff {n : ℕ} {t : ℝ} (ht : 0 < t) {f : E n → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (mollify t ht f) :=
  (mollBump (n := n) t ht).hasCompactSupport_normed.contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hf (mollBump (n := n) t ht).contDiff_normed

private lemma mollify_sub {n : ℕ} {t : ℝ} (ht : 0 < t) {f g : E n → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : E n) :
    mollify t ht (fun y => f y - g y) x = mollify t ht f x - mollify t ht g x := by
  have hK_cs : HasCompactSupport ((mollBump (n := n) t ht).normed volume) :=
    (mollBump (n := n) t ht).hasCompactSupport_normed
  have hK_c : Continuous ((mollBump (n := n) t ht).normed volume) :=
    (mollBump (n := n) t ht).continuous_normed
  have h1 : Integrable (fun y => f (x - y) * (mollBump (n := n) t ht).normed volume y) volume := by
    have hc := hK_cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hf hK_c x
    have h2 : Integrable
        (fun y => f y * (mollBump (n := n) t ht).normed volume (x - y)) volume := by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hc
    simpa [sub_sub_cancel] using h2.comp_sub_left x
  have h2 : Integrable (fun y => g (x - y) * (mollBump (n := n) t ht).normed volume y) volume := by
    have hc := hK_cs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hg hK_c x
    have h2' : Integrable
        (fun y => g y * (mollBump (n := n) t ht).normed volume (x - y)) volume := by
      simpa [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hc
    simpa [sub_sub_cancel] using h2'.comp_sub_left x
  simp only [mollify_eq_integral, sub_mul]
  exact integral_sub h1 h2

private lemma mollify_partialDeriv_eq {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {x₀ : E n} {r R t : ℝ} (_hrR : r < R) (ht : 0 < t) (ht_lt : t < (R - r) / 4)
    (hball : closure (Metric.ball x₀ R) ⊆ U)
    {u : E n → ℝ} (hu : MemLp u 2 (volume.restrict U))
    {Du : Fin n → E n → ℝ}
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i))
    (k : ℝ) (i : Fin n) {x : E n} (hx : x ∈ Metric.closedBall x₀ (r + 3 * (R - r) / 4)) :
    partialDeriv i (mollify t ht ((Metric.ball x₀ R).indicator fun y => u y - k)) x =
      mollify t ht ((Metric.ball x₀ R).indicator (Du i)) x := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hBU : Metric.ball x₀ R ⊆ U := subset_closure.trans hball
  have hw_memLp : MemLp ((Metric.ball x₀ R).indicator fun y => u y - k) 2 volume := by
    rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact (hu.mono_measure (Measure.restrict_mono hBU le_rfl)).sub (memLp_const k)
  have hw_loc : LocallyIntegrable ((Metric.ball x₀ R).indicator fun y => u y - k) volume :=
    hw_memLp.locallyIntegrable (by norm_num)
  set K : E n → ℝ := (mollBump (n := n) t ht).normed volume
  have hK_cd : ContDiff ℝ ∞ K := (mollBump (n := n) t ht).contDiff_normed
  have hK_cs : HasCompactSupport K := (mollBump (n := n) t ht).hasCompactSupport_normed
  change fderiv ℝ (((Metric.ball x₀ R).indicator fun y => u y - k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      K) x (EuclideanSpace.single i (1 : ℝ)) = _
  rw [(hK_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hw_loc
    (hK_cd.of_le (by simp)) x).fderiv,
    convolution_precompR_apply _ hw_loc (hK_cs.fderiv ℝ) (hK_cd.continuous_fderiv (by simp)) x,
    convolution_lsmul]
  simp only [smul_eq_mul]
  let φ : E n → ℝ := fun y => K (x - y)
  have hφ_cd : ContDiff ℝ ∞ φ := hK_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_cs : HasCompactSupport φ := hK_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hφ_supp_ball : tsupport φ ⊆ Metric.ball x₀ R := by
    have h1 : tsupport φ ⊆ Metric.closedBall x t := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      simp only [Function.mem_support, ne_eq, φ] at hy
      have hball_t : x - y ∈ Metric.ball (0 : E n) t := by
        have hmem : x - y ∈ Function.support ((mollBump (n := n) t ht).normed volume) := hy
        rwa [(mollBump (n := n) t ht).support_normed_eq] at hmem
      simp only [Metric.mem_ball, dist_zero_right] at hball_t
      simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hball_t.le
    refine h1.trans fun y hy => ?_
    simp only [Metric.mem_closedBall] at hy hx
    simp only [Metric.mem_ball]
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ ≤ t + (r + 3 * (R - r) / 4) := add_le_add hy hx
      _ < R := by linarith
  have hφ_test : IsTestFunctionOn U φ := ⟨hφ_cd, hφ_cs, hφ_supp_ball.trans hBU⟩
  have hpartial (y : E n) :
      partialDeriv i φ y = -fderiv ℝ K (x - y) (EuclideanSpace.single i (1 : ℝ)) := by
    have hsub : HasFDerivAt (fun y : E n => x - y) (-(ContinuousLinearMap.id ℝ (E n))) y :=
      ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    have hD := ((hK_cd.differentiable (by simp) (x - y)).hasFDerivAt.comp y hsub).fderiv
    change fderiv ℝ (K ∘ (x - ·)) y (EuclideanSpace.single i (1 : ℝ)) = _
    rw [hD]
    simp
  have hpd_test := partialDeriv_isTestFunctionOn hφ_test i
  have hpd_supp_ball : tsupport (partialDeriv i φ) ⊆ Metric.ball x₀ R := by
    refine (closure_minimal ?_ isClosed_closure).trans hφ_supp_ball
    intro y hy
    by_contra hnot
    exact hy (partialDeriv_eq_zero_of_not_mem_tsupport hnot i)
  have hlhs_eq :
      (∫ y, ((Metric.ball x₀ R).indicator fun y => u y - k) y *
          fderiv ℝ K (x - y) (EuclideanSpace.single i (1 : ℝ))) =
        -∫ y in U, (u y - k) * partialDeriv i φ y := by
    rw [← integral_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun y hy => by
      have hy' : y ∉ Metric.ball x₀ R := fun h => hy (hBU h)
      simp [hy']]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    by_cases hyB : y ∈ Metric.ball x₀ R
    · simp [hyB, hpartial]
    · have hnot : y ∉ tsupport (partialDeriv i φ) := fun h => hyB (hpd_supp_ball h)
      have h0 : partialDeriv i φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hyB, h0]
  have hrhs_eq :
      (∫ y in U, Du i y * φ y) =
        mollify t ht ((Metric.ball x₀ R).indicator (Du i)) x := by
    unfold mollify
    rw [convolution_lsmul]
    simp only [smul_eq_mul]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun y hy => by
      have hy' : y ∉ Metric.ball x₀ R := fun h => hy (hBU h)
      simp [hy']]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    by_cases hyB : y ∈ Metric.ball x₀ R
    · simp [hyB, φ, K]
    · have hnot : y ∉ tsupport φ := fun h => hyB (hφ_supp_ball h)
      have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [hyB, h0]
  have hweak := (hDu i).2 φ hφ_test
  have hconst : ∫ y in U, k * partialDeriv i φ y = 0 := by
    rw [integral_const_mul, integral_partialDeriv_eq_zero hφ_test i, mul_zero]
  have hint_u : Integrable (fun y => u y * partialDeriv i φ y) (volume.restrict U) :=
    hu.integrable_mul
      ((hpd_test.1.continuous.memLp_of_hasCompactSupport (p := 2) hpd_test.2.1).restrict U)
  have hint_k : Integrable (fun y => k * partialDeriv i φ y) (volume.restrict U) :=
    (hpd_test.1.continuous.integrable_of_hasCompactSupport hpd_test.2.1).restrict.const_mul k
  have hsub_int : ∫ y in U, (u y - k) * partialDeriv i φ y =
      (∫ y in U, u y * partialDeriv i φ y) - ∫ y in U, k * partialDeriv i φ y := by
    simp_rw [sub_mul]
    exact integral_sub hint_u hint_k
  rw [hlhs_eq, hsub_int, hconst, sub_zero, hweak, neg_neg, hrhs_eq]

private lemma sq_integral_mul_le {n : ℕ} {ρ : E n → ℝ} (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ volume) (hρ_one : ∫ y, ρ y = 1)
    {a : E n → ℝ} (ha1 : Integrable (fun y => a y * ρ y) volume)
    (ha2 : Integrable (fun y => (a y) ^ 2 * ρ y) volume) :
    (∫ y, a y * ρ y) ^ 2 ≤ ∫ y, (a y) ^ 2 * ρ y := by
  set c := ∫ y, a y * ρ y
  have hnn : 0 ≤ ∫ y, (a y - c) ^ 2 * ρ y :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hρ_nn y)
  have hexp : (fun y => (a y - c) ^ 2 * ρ y) =
      fun y => (a y ^ 2 * ρ y - (2 * c) * (a y * ρ y)) + c ^ 2 * ρ y := by
    ext y; ring
  have hsub : Integrable (fun y => a y ^ 2 * ρ y - (2 * c) * (a y * ρ y)) volume :=
    ha2.sub (ha1.const_mul (2 * c))
  rw [hexp, integral_add hsub (hρ_int.const_mul (c ^ 2)),
    integral_sub ha2 (ha1.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    hρ_one] at hnn
  nlinarith

private lemma lintegral_sq_mollify_le {n : ℕ} {t : ℝ} (ht : 0 < t) {f : E n → ℝ}
    (hf : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((mollify t ht f x) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) := by
  set ρ : E n → ℝ := (mollBump (n := n) t ht).normed volume
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y => (mollBump (n := n) t ht).nonneg_normed y
  have hρ_c : Continuous ρ := (mollBump (n := n) t ht).continuous_normed
  have hρ_cs : HasCompactSupport ρ := (mollBump (n := n) t ht).hasCompactSupport_normed
  have hρ_int : Integrable ρ volume := hρ_c.integrable_of_hasCompactSupport hρ_cs
  have hρ_one : ∫ y, ρ y = 1 := (mollBump (n := n) t ht).integral_normed
  have hρ_memLp : MemLp ρ 2 volume := hρ_c.memLp_of_hasCompactSupport hρ_cs
  have hρ_bdd : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ y, ρ y ≤ Cρ := by
    obtain ⟨C, hC⟩ := hρ_c.bounded_above_of_compact_support hρ_cs
    exact ⟨max C 0, le_max_right _ _, fun y =>
      le_trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (hρ_nn y)] using hC y) (le_max_left _ _)⟩
  obtain ⟨Cρ, hCρ_nn, hCρ⟩ := hρ_bdd
  have hpt : ∀ x : E n, ENNReal.ofReal ((mollify t ht f x) ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal ((f (x - y)) ^ 2 * ρ y) := by
    intro x
    have hf_sub : MemLp (fun y => f (x - y)) 2 volume :=
      hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
    have ha1 : Integrable (fun y => f (x - y) * ρ y) volume := hf_sub.integrable_mul hρ_memLp
    have ha2 : Integrable (fun y => (f (x - y)) ^ 2 * ρ y) volume := by
      refine (hf_sub.integrable_sq.const_mul Cρ).mono'
        (hf_sub.aestronglyMeasurable.pow 2 |>.mul hρ_c.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hρ_nn y))]
      exact (mul_le_mul_of_nonneg_left (hCρ y) (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hsq := sq_integral_mul_le hρ_nn hρ_int hρ_one ha1 ha2
    rw [mollify_eq_integral]
    calc ENNReal.ofReal ((∫ y, f (x - y) * ρ y) ^ 2)
        ≤ ENNReal.ofReal (∫ y, (f (x - y)) ^ 2 * ρ y) := ENNReal.ofReal_le_ofReal hsq
      _ = ∫⁻ y, ENNReal.ofReal ((f (x - y)) ^ 2 * ρ y) :=
          ofReal_integral_eq_lintegral_ofReal ha2
            (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (hρ_nn y))
  have hmeas : AEMeasurable (fun p : E n × E n => ENNReal.ofReal ((f (p.1 - p.2)) ^ 2 * ρ p.2))
      (volume.prod volume) := by
    have hsub_mp : MeasurePreserving (fun p : E n × E n => (p.1 - p.2, p.2))
        (volume.prod volume) (volume.prod volume) :=
      measurePreserving_sub_prod volume volume
    have h1 : AEMeasurable (fun p : E n × E n => f p.1) (volume.prod volume) :=
      hf.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have h2 : AEMeasurable (fun p : E n × E n => f (p.1 - p.2)) (volume.prod volume) :=
      h1.comp_quasiMeasurePreserving hsub_mp.quasiMeasurePreserving
    exact ((h2.pow_const 2).mul
      (hρ_c.measurable.comp measurable_snd).aemeasurable).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((mollify t ht f x) ^ 2)
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((f (x - y)) ^ 2 * ρ y) := lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal ((f (x - y)) ^ 2 * ρ y) := lintegral_lintegral_swap hmeas
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ x, ENNReal.ofReal ((f (x - y)) ^ 2) := by
        refine lintegral_congr fun y => ?_
        simp_rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm (ENNReal.ofReal ((f (_ - y)) ^ 2))]
        exact lintegral_const_mul'' _
          ((hf.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume y).quasiMeasurePreserving).pow_const 2
              |>.ennreal_ofReal)
    _ = ∫⁻ y, ENNReal.ofReal (ρ y) * ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal ((f x) ^ 2)) y]
    _ = (∫⁻ y, ENNReal.ofReal (ρ y)) * ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) :=
        lintegral_mul_const _ hρ_c.measurable.ennreal_ofReal
    _ = ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
          hρ_one, ENNReal.ofReal_one, one_mul]

private lemma eLpNorm_two_eq_rpow {n : ℕ} {f : E n → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = (∫⁻ x, ENNReal.ofReal ((f x) ^ 2)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)]
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  · norm_num

private lemma memLp_mollify {n : ℕ} {t : ℝ} (ht : 0 < t) {f : E n → ℝ} (hf : MemLp f 2 volume) :
    MemLp (mollify t ht f) 2 volume ∧ eLpNorm (mollify t ht f) 2 volume ≤ eLpNorm f 2 volume := by
  have hcont : Continuous (mollify t ht f) :=
    (mollify_contDiff ht (hf.locallyIntegrable (by norm_num))).continuous
  have hle : eLpNorm (mollify t ht f) 2 volume ≤ eLpNorm f 2 volume := by
    rw [eLpNorm_two_eq_rpow hcont.aestronglyMeasurable,
      eLpNorm_two_eq_rpow hf.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow (lintegral_sq_mollify_le ht hf) (by norm_num)
  exact ⟨lt_of_le_of_lt hle hf, hle⟩

private lemma tendsto_eLpNorm_mollify_sub_continuous {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {h : E n → ℝ} (hh_c : Continuous h) (hh_cs : HasCompactSupport h) :
    let t : ℕ → ℝ := fun m => δ / (m + 2 : ℝ)
    let ht : ∀ m, 0 < t m := fun m => by positivity
    Tendsto (fun m => eLpNorm (mollify (t m) (ht m) h - h) 2 volume) atTop (𝓝 0) := by
  intro t ht
  obtain ⟨Rh, hRh⟩ := hh_cs.isBounded.subset_closedBall (0 : E n)
  set R0 := max Rh 0 + δ
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |h x| ≤ M := by
    obtain ⟨M, hM⟩ := hh_c.abs.bounded_above_of_compact_support hh_cs.abs
    exact ⟨max M 0, le_max_right _ _, fun x =>
      le_trans (by simpa [Real.norm_eq_abs] using hM x) (le_max_left _ _)⟩
  obtain ⟨M, hM_nn, hM⟩ := hM_ex
  have hpt : ∀ x : E n, Tendsto (fun m => (mollify (t m) (ht m) h x - h x) ^ 2) atTop (𝓝 0) := by
    intro x
    have hsupp : Tendsto (fun m => (mollBump (n := n) (t m) (ht m)).rOut) atTop (𝓝 0) := by
      simpa [mollBump, t] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hconv : Tendsto (fun m =>
        ((mollBump (n := n) (t m) (ht m)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] h) x)
        atTop (𝓝 (h x)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous hsupp hh_c x
    have heq : ∀ m,
        ((mollBump (n := n) (t m) (ht m)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] h) x =
        mollify (t m) (ht m) h x := fun m => by
      unfold mollify
      rw [convolution_lsmul_swap, convolution_lsmul]
      refine integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    simp_rw [heq] at hconv
    simpa using (hconv.sub_const (h x)).pow 2
  have hbound : ∀ m (x : E n),
      ‖(mollify (t m) (ht m) h x - h x) ^ 2‖ ≤
        (Metric.closedBall (0 : E n) R0).indicator (fun _ => (2 * M) ^ 2) x := by
    intro m x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htm_le : t m ≤ δ := by
      dsimp only [t]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    by_cases hx : x ∈ Metric.closedBall (0 : E n) R0
    · rw [Set.indicator_of_mem hx]
      have hmol_le : |mollify (t m) (ht m) h x| ≤ M := by
        rw [mollify_eq_integral]
        calc |∫ y, h (x - y) * (mollBump (t m) (ht m)).normed volume y|
            ≤ ∫ y, |h (x - y) * (mollBump (t m) (ht m)).normed volume y| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, M * (mollBump (t m) (ht m)).normed volume y := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                (((mollBump (t m) (ht m)).continuous_normed.integrable_of_hasCompactSupport
                  (mollBump (t m) (ht m)).hasCompactSupport_normed).const_mul M)
                (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [abs_mul, abs_of_nonneg ((mollBump (n := n) (t m) (ht m)).nonneg_normed y)]
              exact mul_le_mul_of_nonneg_right (hM _)
                ((mollBump (n := n) (t m) (ht m)).nonneg_normed y)
          _ = M := by
              rw [integral_const_mul, (mollBump (n := n) (t m) (ht m)).integral_normed, mul_one]
      have hdiff : |mollify (t m) (ht m) h x - h x| ≤ 2 * M := by
        calc |mollify (t m) (ht m) h x - h x|
            ≤ |mollify (t m) (ht m) h x| + |h x| := abs_sub _ _
          _ ≤ M + M := add_le_add hmol_le (hM x)
          _ = 2 * M := by ring
      nlinarith [sq_abs (mollify (t m) (ht m) h x - h x),
        abs_nonneg (mollify (t m) (ht m) h x - h x)]
    · rw [Set.indicator_of_notMem hx]
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hh0 : h x = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
        have h1 : ‖x‖ ≤ Rh := by simpa [Metric.mem_closedBall, dist_zero_right] using hRh hmem
        have : Rh ≤ R0 := by dsimp only [R0]; linarith [le_max_left Rh 0]
        linarith
      have hm0 : mollify (t m) (ht m) h x = 0 := by
        rw [mollify_eq_integral]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Function.support ((mollBump (n := n) (t m) (ht m)).normed volume)
        · have hyb : ‖y‖ < t m := by
            have hy' : y ∈ Metric.ball (0 : E n) (t m) := by
              rwa [(mollBump (n := n) (t m) (ht m)).support_normed_eq] at hy
            simpa [Metric.mem_ball, dist_zero_right] using hy'
          have hxy : h (x - y) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
            have h1 : ‖x - y‖ ≤ Rh := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hRh hmem
            have h2 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa using norm_add_le (x - y) y
            have : Rh ≤ max Rh 0 := le_max_left _ _
            linarith
          simp [hxy]
        · simp [Function.notMem_support.mp hy]
      simp [hh0, hm0]
  have hint_dom : Integrable ((Metric.closedBall (0 : E n) R0).indicator (fun _ => (2 * M) ^ 2))
      volume :=
    (integrableOn_const (by exact measure_closedBall_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have htend_int : Tendsto (fun m => ∫ x, (mollify (t m) (ht m) h x - h x) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence _
      (fun m => (((mollify_contDiff (ht m) hh_c.locallyIntegrable).continuous.sub
        hh_c).pow 2).aestronglyMeasurable)
      hint_dom (fun m => Eventually.of_forall (hbound m)) (Eventually.of_forall hpt)
  have htend_lin : Tendsto (fun m => ∫⁻ x, ENNReal.ofReal ((mollify (t m) (ht m) h x - h x) ^ 2))
      atTop (𝓝 0) := by
    have heq : ∀ m, ∫⁻ x, ENNReal.ofReal ((mollify (t m) (ht m) h x - h x) ^ 2) =
        ENNReal.ofReal (∫ x, (mollify (t m) (ht m) h x - h x) ^ 2) := fun m => by
      have hint_m : Integrable (fun x => (mollify (t m) (ht m) h x - h x) ^ 2) volume :=
        hint_dom.mono'
          ((((mollify_contDiff (ht m) hh_c.locallyIntegrable).continuous.sub
            hh_c).pow 2).aestronglyMeasurable)
          (Eventually.of_forall (hbound m))
      exact (ofReal_integral_eq_lintegral_ofReal hint_m
        (Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp_rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_int
  have hrpow : Tendsto (fun m => (∫⁻ x, ENNReal.ofReal ((mollify (t m) (ht m) h x - h x) ^ 2)) ^
      (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
      (ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).tendsto 0 |>.comp htend_lin
  exact hrpow.congr fun m =>
    (eLpNorm_two_eq_rpow (((mollify_contDiff (ht m) hh_c.locallyIntegrable).continuous.sub
      hh_c).aestronglyMeasurable)).symm

private lemma tendsto_eLpNorm_mollify_sub {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {f : E n → ℝ} (hf : MemLp f 2 volume) :
    let t : ℕ → ℝ := fun m => δ / (m + 2 : ℝ)
    let ht : ∀ m, 0 < t m := fun m => by positivity
    Tendsto (fun m => eLpNorm (mollify (t m) (ht m) f - f) 2 volume) atTop (𝓝 0) := by
  intro t ht
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨ε₃, hε₃_pos, hε₃_le⟩ : ∃ ε₃ : ℝ≥0∞, 0 < ε₃ ∧ ε₃ + ε₃ + ε₃ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · refine ⟨ENNReal.ofReal (ε.toReal / 3), ENNReal.ofReal_pos.mpr (by
        exact div_pos (ENNReal.toReal_pos hε.ne' htop) (by norm_num)), ?_⟩
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum : ε.toReal / 3 + ε.toReal / 3 + ε.toReal / 3 = ε.toReal := by ring
      rw [hsum, ENNReal.ofReal_toReal htop]
  obtain ⟨h, hh_cs, hfh_le, hh_c, hh_memLp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε₃_pos.ne'
  have hcont_t := tendsto_eLpNorm_mollify_sub_continuous hδ hh_c hh_cs
  rw [ENNReal.tendsto_atTop_zero] at hcont_t
  obtain ⟨N, hN⟩ := hcont_t ε₃ hε₃_pos
  refine ⟨N, fun m hm => ?_⟩
  have hsplit : mollify (t m) (ht m) f - f =
      (mollify (t m) (ht m) (f - h) + (mollify (t m) (ht m) h - h)) - (f - h) := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply]
    have hsub := mollify_sub (ht m) (hf.locallyIntegrable (by norm_num)) hh_c.locallyIntegrable x
    change mollify (t m) (ht m) f x - f x =
      mollify (t m) (ht m) (fun y => f y - h y) x + (mollify (t m) (ht m) h x - h x) - (f x - h x)
    rw [hsub]
    ring
  rw [hsplit]
  have h1 := (memLp_mollify (ht m) (hf.sub hh_memLp)).1
  have h2 := ((memLp_mollify (ht m) hh_memLp).1).sub hh_memLp
  have h3 := hf.sub hh_memLp
  calc eLpNorm ((mollify (t m) (ht m) (f - h) + (mollify (t m) (ht m) h - h)) - (f - h)) 2 volume
      ≤ eLpNorm (mollify (t m) (ht m) (f - h) + (mollify (t m) (ht m) h - h)) 2 volume +
          eLpNorm (f - h) 2 volume :=
        eLpNorm_sub_le (by norm_num)
    _ ≤ (eLpNorm (mollify (t m) (ht m) (f - h)) 2 volume +
          eLpNorm (mollify (t m) (ht m) h - h) 2 volume) + eLpNorm (f - h) 2 volume := by
        gcongr
        exact eLpNorm_add_le (by norm_num)
    _ ≤ (eLpNorm (f - h) 2 volume + eLpNorm (mollify (t m) (ht m) h - h) 2 volume) +
          eLpNorm (f - h) 2 volume := by
        gcongr
        exact (memLp_mollify (ht m) h3).2
    _ ≤ ε₃ + ε₃ + ε₃ := add_le_add (add_le_add hfh_le (hN m hm)) hfh_le
    _ ≤ ε := hε₃_le

private lemma tendsto_integral_mul_mollify {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g f : E n → ℝ} (hg : MemLp g 2 volume) (hf : MemLp f 2 volume) :
    let t : ℕ → ℝ := fun m => δ / (m + 2 : ℝ)
    let ht : ∀ m, 0 < t m := fun m => by positivity
    Tendsto (fun m => ∫ x, g x * mollify (t m) (ht m) f x) atTop (𝓝 (∫ x, g x * f x)) := by
  intro t ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hconv := tendsto_eLpNorm_mollify_sub hδ hf
  have hconv_r : Tendsto (fun m => (eLpNorm (mollify (t m) (ht m) f - f) 2 volume).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hconv
  have hmul : Tendsto (fun m => (eLpNorm g 2 volume).toReal *
      (eLpNorm (mollify (t m) (ht m) f - f) 2 volume).toReal) atTop (𝓝 0) := by
    simpa using hconv_r.const_mul (eLpNorm g 2 volume).toReal
  rw [Metric.tendsto_atTop] at hmul
  obtain ⟨N, hN⟩ := hmul ε hε
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq]
  have hint1 : Integrable (fun x => g x * mollify (t m) (ht m) f x) volume :=
    hg.integrable_mul (memLp_mollify (ht m) hf).1
  have hint2 : Integrable (fun x => g x * f x) volume := hg.integrable_mul hf
  rw [← integral_sub hint1 hint2]
  have hdiff : (fun x => g x * mollify (t m) (ht m) f x - g x * f x) =
      fun x => g x * (mollify (t m) (ht m) f - f) x := by
    ext x; simp [mul_sub]
  rw [hdiff]
  have hcs : |∫ x, g x * (mollify (t m) (ht m) f - f) x| ≤
      (eLpNorm g 2 volume).toReal * (eLpNorm (mollify (t m) (ht m) f - f) 2 volume).toReal := by
    have h1 := abs_integral_le_integral_abs (μ := volume)
      (f := fun x => g x * (mollify (t m) (ht m) f - f) x)
    have h2 : ∫ x, |g x * (mollify (t m) (ht m) f - f) x| =
        (∫⁻ x, ENNReal.ofReal |g x * (mollify (t m) (ht m) f - f) x|).toReal := by
      have hint_abs : Integrable (fun x => |g x * (mollify (t m) (ht m) f - f) x|) volume :=
        (hg.integrable_mul ((memLp_mollify (ht m) hf).1.sub hf)).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
          (Eventually.of_forall fun _ => abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)]
    have hholder : ∫⁻ x, ENNReal.ofReal |g x * (mollify (t m) (ht m) f - f) x| ≤
        eLpNorm g 2 volume * eLpNorm (mollify (t m) (ht m) f - f) 2 volume := by
      have hlin := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hg.aestronglyMeasurable.eNorm
        ((memLp_mollify (ht m) hf).1.sub hf).aestronglyMeasurable.eNorm
      have heq_l : ∫⁻ x, ENNReal.ofReal |g x * (mollify (t m) (ht m) f - f) x| =
          ∫⁻ x, ‖g x‖ₑ * ‖(mollify (t m) (ht m) f - f) x‖ₑ := by
        refine lintegral_congr fun x => ?_
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs,
          Real.eNorm_eq_ofReal_abs]
      rw [heq_l]
      calc ∫⁻ x, ‖g x‖ₑ * ‖(mollify (t m) (ht m) f - f) x‖ₑ
          ≤ (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫⁻ x, ‖(mollify (t m) (ht m) f - f) x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hlin
        _ = eLpNorm g 2 volume * eLpNorm (mollify (t m) (ht m) f - f) 2 volume := by
            rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg.aestronglyMeasurable,
              eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
                ((memLp_mollify (ht m) hf).1.sub hf).aestronglyMeasurable,
              eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
            simp
    have hfin : eLpNorm g 2 volume * eLpNorm (mollify (t m) (ht m) f - f) 2 volume ≠ ⊤ :=
      ENNReal.mul_ne_top hg.eLpNorm_lt_top.ne
        (((memLp_mollify (ht m) hf).1.sub hf).eLpNorm_lt_top).ne
    calc |∫ x, g x * (mollify (t m) (ht m) f - f) x|
        ≤ (∫⁻ x, ENNReal.ofReal |g x * (mollify (t m) (ht m) f - f) x|).toReal := h2 ▸ h1
      _ ≤ (eLpNorm g 2 volume * eLpNorm (mollify (t m) (ht m) f - f) 2 volume).toReal :=
          ENNReal.toReal_mono hfin hholder
      _ = (eLpNorm g 2 volume).toReal * (eLpNorm (mollify (t m) (ht m) f - f) 2 volume).toReal :=
          ENNReal.toReal_mul
  have hlt := hN m hm
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at hlt
  exact lt_of_le_of_lt hcs hlt

/-! ### Section 4: Tested weak identity for $\eta^2 (u - k)$ -/

private lemma partialDeriv_mul {n : ℕ} {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (j : Fin n) (x : E n) :
    partialDeriv j (fun y => f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  have hd : HasFDerivAt (fun y => f y * g y)
      (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    ((hf.differentiable (by simp) x).hasFDerivAt).mul ((hg.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun y => f y * g y) x (EuclideanSpace.single j (1 : ℝ)) = _
  rw [hd.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change f x * partialDeriv j g x + g x * partialDeriv j f x = _
  ring

private lemma tested_weak_identity {n : ℕ} {U : Set (E n)} (hU : IsOpen U)
    {a : Fin n → Fin n → E n → ℝ} (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
    {u : E n → ℝ} (hu : MemLp u 2 (volume.restrict U))
    {Du : Fin n → E n → ℝ}
    (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i))
    (hsol : IsWeakSolutionOn U (fun i j x => a j i x) 0 0 0 u)
    {x₀ : E n} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hball : closure (Metric.ball x₀ R) ⊆ U) (k : ℝ) :
    let η := radialCutoff x₀ r R
    (∫ x in U, ∑ i, ∑ j, a i j x * Du j x * (η x ^ 2 * Du i x)) +
      (∫ x in U, ∑ i, ∑ j, a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))) = 0 := by
  intro η
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hBU : Metric.ball x₀ R ⊆ U := subset_closure.trans hball
  -- Identify the weak gradient from `hsol` with `Du` a.e. on `U`
  rcases hsol with ⟨_, Du', hDu', hweak'⟩
  have hDu_ae : ∀ i, Du' i =ᵐ[volume.restrict U] Du i := fun i =>
    weakPartialDeriv_ae_eq hU i (hDu' i).1 (hDu' i).2 (hDu i).1 (hDu i).2
  have hweak : ∀ φ : E n → ℝ, IsTestFunctionOn U φ →
      ∫ x in U, ∑ i, ∑ j, a i j x * Du j x * partialDeriv i φ x = 0 := by
    intro φ hφ
    have h0 := hweak' φ hφ
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, integral_zero] at h0
    rw [← h0]
    have hae_all : ∀ᵐ x ∂volume.restrict U, ∀ j, Du' j x = Du j x :=
      ae_all_iff.mpr hDu_ae
    refine integral_congr_ae (hae_all.mono fun x hx => ?_)
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hx i]
  -- Mollification sequences for `w = 1_{B_R} (u - k)` and `1_{B_R} Du_i`
  set δ := (R - r) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set t : ℕ → ℝ := fun m => δ / (m + 2 : ℝ)
  have ht : ∀ m, 0 < t m := fun m => by positivity
  have ht_lt : ∀ m, t m < δ := fun m => by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  set w : E n → ℝ := (Metric.ball x₀ R).indicator fun y => u y - k
  have hw_memLp : MemLp w 2 volume := by
    rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact (hu.mono_measure (Measure.restrict_mono hBU le_rfl)).sub (memLp_const k)
  have hDu_ind_memLp : ∀ i, MemLp ((Metric.ball x₀ R).indicator (Du i)) 2 volume := fun i => by
    rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    exact (hDu i).1.mono_measure (Measure.restrict_mono hBU le_rfl)
  -- Smooth cutoff properties
  have hη_cd : ContDiff ℝ ∞ η := radialCutoff_contDiff x₀ r R
  have hη_cs : HasCompactSupport η := radialCutoff_hasCompactSupport hr hrR
  have hη_supp : tsupport η ⊆ Metric.closedBall x₀ (r + 3 * (R - r) / 4) :=
    radialCutoff_tsupport_subset hr hrR
  have hη_supp_ball : tsupport η ⊆ Metric.ball x₀ R :=
    hη_supp.trans (Metric.closedBall_subset_ball (by linarith))
  have hη_test : IsTestFunctionOn U η := ⟨hη_cd, hη_cs, hη_supp_ball.trans hBU⟩
  have hη2_cd : ContDiff ℝ ∞ (fun x => η x ^ 2) := hη_cd.pow 2
  have hη2_supp : tsupport (fun x => η x ^ 2) ⊆ tsupport η := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hx
    exact subset_closure hx
  have hη2_cs : HasCompactSupport (fun x => η x ^ 2) :=
    hη_cs.of_isClosed_subset isClosed_closure hη2_supp
  -- For each `m`, test `hweak` with `φ_m = η^2 * mollify (t m) w`
  have hstep : ∀ m : ℕ,
      (∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x) +
      (∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x *
            mollify (t m) (ht m) w x) = 0 := by
    intro m
    set um := mollify (t m) (ht m) w
    have hum_cd : ContDiff ℝ ∞ um :=
      mollify_contDiff (ht m) (hw_memLp.locallyIntegrable (by norm_num))
    let φm : E n → ℝ := fun x => η x ^ 2 * um x
    have hφm_test : IsTestFunctionOn U φm := by
      refine ⟨hη2_cd.mul hum_cd, hη2_cs.mul_right, ?_⟩
      refine (tsupport_mul_subset_left (f := fun x => η x ^ 2) (g := um)).trans ?_
      exact hη2_supp.trans (hη_supp_ball.trans hBU)
    have h0 := hweak φm hφm_test
    have hpd_φm : ∀ i x, partialDeriv i φm x =
        η x ^ 2 * partialDeriv i um x + 2 * η x * partialDeriv i η x * um x := by
      intro i x
      have h1 := partialDeriv_mul hη2_cd hum_cd i x
      have h2 : partialDeriv i (fun y => η y ^ 2) x = 2 * η x * partialDeriv i η x := by
        have hsq : (fun y => η y ^ 2) = fun y => η y * η y := by ext y; ring
        rw [hsq, partialDeriv_mul hη_cd hη_cd i x]; ring
      rw [h1, h2]; ring
    -- Integrability of each `(i, j)` term on `U`
    have hint_g1 : ∀ i j, MemLp ((Metric.ball x₀ R).indicator
        (fun y => a i j y * Du j y * (η y ^ 2))) 2 volume := fun i j => by
      rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
      have ha_B : MemLp (a i j) ∞ (volume.restrict (Metric.ball x₀ R)) :=
        (ha i j).mono_measure (Measure.restrict_mono hBU le_rfl)
      have hDu_B : MemLp (Du j) 2 (volume.restrict (Metric.ball x₀ R)) :=
        (hDu j).1.mono_measure (Measure.restrict_mono hBU le_rfl)
      have hη2_B : MemLp (fun y => η y ^ 2) ∞ (volume.restrict (Metric.ball x₀ R)) :=
        memLp_top_of_bound hη2_cd.continuous.aestronglyMeasurable 1
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [radialCutoff_nonneg x₀ r R y, radialCutoff_le_one x₀ r R y])
      have h1 : MemLp (fun y => a i j y * Du j y) 2 (volume.restrict (Metric.ball x₀ R)) :=
        ha_B.mul hDu_B
      exact h1.mul hη2_B
    have hint_g2 : ∀ i j, MemLp ((Metric.ball x₀ R).indicator
        (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) 2 volume := fun i j => by
      rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
      have ha_B : MemLp (a i j) ∞ (volume.restrict (Metric.ball x₀ R)) :=
        (ha i j).mono_measure (Measure.restrict_mono hBU le_rfl)
      have hDu_B : MemLp (Du j) 2 (volume.restrict (Metric.ball x₀ R)) :=
        (hDu j).1.mono_measure (Measure.restrict_mono hBU le_rfl)
      have hpd_test := partialDeriv_isTestFunctionOn hη_test i
      have h2ηd_c : Continuous (fun y => 2 * η y * partialDeriv i η y) :=
        (continuous_const.mul hη_cd.continuous).mul hpd_test.1.continuous
      have h2ηd_cs : HasCompactSupport (fun y => 2 * η y * partialDeriv i η y) :=
        hpd_test.2.1.mul_left
      obtain ⟨C2, hC2⟩ := h2ηd_c.abs.bounded_above_of_compact_support h2ηd_cs.abs
      have h2ηd_B : MemLp (fun y => 2 * η y * partialDeriv i η y) ∞
          (volume.restrict (Metric.ball x₀ R)) :=
        memLp_top_of_bound h2ηd_c.aestronglyMeasurable C2
          (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC2 y)
      have h1 : MemLp (fun y => a i j y * Du j y) 2 (volume.restrict (Metric.ball x₀ R)) :=
        ha_B.mul hDu_B
      exact h1.mul h2ηd_B
    have hint_t1 : ∀ i j, Integrable (fun x =>
        ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
          mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x) volume := fun i j =>
      (hint_g1 i j).integrable_mul (memLp_mollify (ht m) (hDu_ind_memLp i)).1
    have hint_t2 : ∀ i j, Integrable (fun x =>
        ((Metric.ball x₀ R).indicator
          (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * um x) volume :=
      fun i j => (hint_g2 i j).integrable_mul (memLp_mollify (ht m) hw_memLp).1
    -- Rewrite `h0` as the sum of the two integrals over `volume`
    have h0_vol : ∫ x, (∑ i, ∑ j,
        (((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x +
          ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * um x)) = 0 := by
      rw [← h0, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
        have hxB : x ∉ Metric.ball x₀ R := fun h => hx (hBU h)
        simp [hxB]]
      refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hpd_φm i x]
      by_cases hxC : x ∈ Metric.closedBall x₀ (r + 3 * (R - r) / 4)
      · have hxB : x ∈ Metric.ball x₀ R := Metric.closedBall_subset_ball (by linarith) hxC
        rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB,
          mollify_partialDeriv_eq hU hrR (ht m) (ht_lt m) hball hu hDu k i hxC]
        ring
      · have hnot : x ∉ tsupport η := fun h => hxC (hη_supp h)
        have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hd0 : partialDeriv i η x = 0 := partialDeriv_eq_zero_of_not_mem_tsupport hnot i
        by_cases hxB : x ∈ Metric.ball x₀ R
        · simp [hxB, hη0, hd0]
        · simp [hxB, hη0, hd0]
    have hsum1 : ∫ x, (∑ i : Fin n, ∑ j : Fin n,
        (((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x +
          ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * um x)) =
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x) +
        (∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * um x) := by
      have hint_ij : ∀ i j, Integrable (fun x =>
          ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x +
          ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * um x) volume :=
        fun i j => (hint_t1 i j).add (hint_t2 i j)
      have hint_i : ∀ i, Integrable (fun x => ∑ j : Fin n,
          (((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
              mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x +
            ((Metric.ball x₀ R).indicator
              (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * um x)) volume :=
        fun i => integrable_finsetSum Finset.univ fun j _ => hint_ij i j
      rw [integral_finsetSum Finset.univ fun i _ => hint_i i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ fun j _ => hint_ij i j, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => integral_add (hint_t1 i j) (hint_t2 i j)
    linarith
  -- Pass `m → ∞` in `hstep` using `tendsto_integral_mul_mollify`
  have hint_g1 : ∀ i j, MemLp ((Metric.ball x₀ R).indicator
      (fun y => a i j y * Du j y * (η y ^ 2))) 2 volume := fun i j => by
    rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    have ha_B : MemLp (a i j) ∞ (volume.restrict (Metric.ball x₀ R)) :=
      (ha i j).mono_measure (Measure.restrict_mono hBU le_rfl)
    have hDu_B : MemLp (Du j) 2 (volume.restrict (Metric.ball x₀ R)) :=
      (hDu j).1.mono_measure (Measure.restrict_mono hBU le_rfl)
    have hη2_B : MemLp (fun y => η y ^ 2) ∞ (volume.restrict (Metric.ball x₀ R)) :=
      memLp_top_of_bound hη2_cd.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [radialCutoff_nonneg x₀ r R y, radialCutoff_le_one x₀ r R y])
    have h1 : MemLp (fun y => a i j y * Du j y) 2 (volume.restrict (Metric.ball x₀ R)) :=
      ha_B.mul hDu_B
    exact h1.mul hη2_B
  have hint_g2 : ∀ i j, MemLp ((Metric.ball x₀ R).indicator
      (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) 2 volume := fun i j => by
    rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    have ha_B : MemLp (a i j) ∞ (volume.restrict (Metric.ball x₀ R)) :=
      (ha i j).mono_measure (Measure.restrict_mono hBU le_rfl)
    have hDu_B : MemLp (Du j) 2 (volume.restrict (Metric.ball x₀ R)) :=
      (hDu j).1.mono_measure (Measure.restrict_mono hBU le_rfl)
    have hpd_test := partialDeriv_isTestFunctionOn hη_test i
    have h2ηd_c : Continuous (fun y => 2 * η y * partialDeriv i η y) :=
      (continuous_const.mul hη_cd.continuous).mul hpd_test.1.continuous
    have h2ηd_cs : HasCompactSupport (fun y => 2 * η y * partialDeriv i η y) :=
      hpd_test.2.1.mul_left
    obtain ⟨C2, hC2⟩ := h2ηd_c.abs.bounded_above_of_compact_support h2ηd_cs.abs
    have h2ηd_B : MemLp (fun y => 2 * η y * partialDeriv i η y) ∞
        (volume.restrict (Metric.ball x₀ R)) :=
      memLp_top_of_bound h2ηd_c.aestronglyMeasurable C2
        (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC2 y)
    have h1 : MemLp (fun y => a i j y * Du j y) 2 (volume.restrict (Metric.ball x₀ R)) :=
      ha_B.mul hDu_B
    exact h1.mul h2ηd_B
  have hlim1 : Tendsto (fun m => ∑ i : Fin n, ∑ j : Fin n,
      ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
        mollify (t m) (ht m) ((Metric.ball x₀ R).indicator (Du i)) x) atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
          ((Metric.ball x₀ R).indicator (Du i)) x)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_integral_mul_mollify hδ (hint_g1 i j) (hDu_ind_memLp i)
  have hlim2 : Tendsto (fun m => ∑ i : Fin n, ∑ j : Fin n,
      ∫ x, ((Metric.ball x₀ R).indicator
        (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x *
        mollify (t m) (ht m) w x) atTop
      (𝓝 (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ((Metric.ball x₀ R).indicator
          (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * w x)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      tendsto_integral_mul_mollify hδ (hint_g2 i j) hw_memLp
  have hlim_zero :
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
          ((Metric.ball x₀ R).indicator (Du i)) x) +
      (∑ i : Fin n, ∑ j : Fin n,
        ∫ x, ((Metric.ball x₀ R).indicator
          (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * w x) = 0 :=
    tendsto_nhds_unique (hlim1.add hlim2) (by simpa only [hstep] using tendsto_const_nhds)
  -- Recombine the finite sums into integrals over `U`
  have hcomb1 : (∑ i : Fin n, ∑ j : Fin n,
      ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
        ((Metric.ball x₀ R).indicator (Du i)) x) =
      ∫ x in U, ∑ i, ∑ j, a i j x * Du j x * (η x ^ 2 * Du i x) := by
    have hpull : (∫ x, ∑ i : Fin n, ∑ j : Fin n,
        ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
          ((Metric.ball x₀ R).indicator (Du i)) x) =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            ((Metric.ball x₀ R).indicator (Du i)) x := by
      have hint_ij : ∀ i j, Integrable (fun x =>
          ((Metric.ball x₀ R).indicator (fun y => a i j y * Du j y * (η y ^ 2))) x *
            ((Metric.ball x₀ R).indicator (Du i)) x) volume :=
        fun i j => (hint_g1 i j).integrable_mul (hDu_ind_memLp i)
      rw [integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
      refine Finset.sum_congr rfl fun i _ =>
        integral_finsetSum Finset.univ fun j _ => hint_ij i j
    rw [← hpull, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
      have hxB : x ∉ Metric.ball x₀ R := fun h => hx (hBU h)
      simp [hxB]]
    refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hxB : x ∈ Metric.ball x₀ R
    · simp only [Set.indicator_of_mem hxB]; ring
    · have hnot : x ∉ tsupport η := fun h => hxB (hη_supp_ball h)
      simp [hxB, image_eq_zero_of_notMem_tsupport hnot]
  have hcomb2 : (∑ i : Fin n, ∑ j : Fin n,
      ∫ x, ((Metric.ball x₀ R).indicator
        (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * w x) =
      ∫ x in U, ∑ i, ∑ j, a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k)) := by
    have hpull : (∫ x, ∑ i : Fin n, ∑ j : Fin n,
        ((Metric.ball x₀ R).indicator
          (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * w x) =
        ∑ i : Fin n, ∑ j : Fin n,
          ∫ x, ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * w x := by
      have hint_ij : ∀ i j, Integrable (fun x =>
          ((Metric.ball x₀ R).indicator
            (fun y => a i j y * Du j y * (2 * η y * partialDeriv i η y))) x * w x) volume :=
        fun i j => (hint_g2 i j).integrable_mul hw_memLp
      rw [integral_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => hint_ij i j]
      refine Finset.sum_congr rfl fun i _ =>
        integral_finsetSum Finset.univ fun j _ => hint_ij i j
    rw [← hpull, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
      have hxB : x ∉ Metric.ball x₀ R := fun h => hx (hBU h)
      simp [hxB]]
    refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hxB : x ∈ Metric.ball x₀ R
    · simp only [w, Set.indicator_of_mem hxB]; ring
    · have hnot : x ∉ tsupport η := fun h => hxB (hη_supp_ball h)
      simp [w, hxB, image_eq_zero_of_notMem_tsupport hnot]
  rw [← hcomb1, ← hcomb2]
  exact hlim_zero

/-! ### Section 5: Caccioppoli energy inequality -/

set_option linter.unusedVariables false in
/-- **Caccioppoli energy inequality.** For each dimension `n` and ellipticity ratio `κ`,
there is `C > 0` such that every weak solution `u ∈ H¹(U)` of `-div(A ∇u) = 0` on an open
set `U ⊆ ℝⁿ`, with measurable, essentially bounded coefficients satisfying
`λ ∑ᵢ ξᵢ² ≤ ∑ᵢⱼ aⁱʲ(x) ξᵢ ξⱼ` and `|aⁱʲ(x)| ≤ Λ` almost everywhere, where
`0 < λ ≤ Λ` and `Λ / λ = κ`, satisfies
`∫_{B_r(x₀)} ∑ᵢ |∂ᵢu|² ≤ C / (R - r)² * ∫_{B_R(x₀)} |u - k|²`
for every `0 < r < R`, every outer ball with compact closure contained in `U`, and every
`k ∈ ℝ`. The derivatives are arbitrary `L²(U)` representatives of the weak partial
derivatives. The coefficient indices in `IsWeakSolutionOn` are transposed so that the flux
has components `∑ⱼ aⁱʲ ∂ⱼu`. The constant is chosen before all data except `n` and `κ`.

Sources: J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure
Appl. Math. 14 (1961), 577–591, Section 2, pp. 579–581,
https://doi.org/10.1002/cpa.3160140329; D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, Springer, 2001, Section 8.6, proof of Theorem 8.17,
pp. 194–196, https://doi.org/10.1007/978-3-642-61798-0. -/
public theorem caccioppoli_energy_inequality (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam Λ : ℝ) (hlam : 0 < lam) (hlam_le : lam ≤ Λ) (hratio : Λ / lam = κ)
        (U : Set (E n)) (hU : IsOpen U) (a : Fin n → Fin n → E n → ℝ)
        (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
        (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Fin n → ℝ,
          lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
        (hbound : ∀ᵐ x ∂volume.restrict U, ∀ i j, |a i j x| ≤ Λ)
        (u : E n → ℝ) (hu : MemH1On U u)
        (hsol : IsWeakSolutionOn U (fun i j x => a j i x) 0 0 0 u)
        (Du : Fin n → E n → ℝ)
        (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧
          IsWeakPartialDerivOn U i u (Du i))
        (x₀ : E n) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
        (hcompact : IsCompact (closure (Metric.ball x₀ R)))
        (hball : closure (Metric.ball x₀ R) ⊆ U) (k : ℝ),
        (∫ x in Metric.ball x₀ r, ∑ i, (Du i x) ^ 2) ≤
          C / (R - r) ^ 2 * ∫ x in Metric.ball x₀ R, (u x - k) ^ 2 := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_smoothTransition_deriv_bound
  refine ⟨64 * ((n + 1 : ℕ) : ℝ) ^ 3 * M₀ ^ 2 * (κ ^ 2 + 1), by positivity, ?_⟩
  intro lam Λ hlam hlam_le hratio U hU a ha hell hbound u hu hsol Du hDu x₀ r R hr hrR
    _hcompact hball k
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero]
    exact mul_nonneg (div_nonneg (by positivity) (sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set η := radialCutoff x₀ r R
  have hη_cd : ContDiff ℝ ∞ η := radialCutoff_contDiff x₀ r R
  have hη_cs : HasCompactSupport η := radialCutoff_hasCompactSupport hr hrR
  have hη_supp_ball : tsupport η ⊆ Metric.ball x₀ R :=
    (radialCutoff_tsupport_subset hr hrR).trans (Metric.closedBall_subset_ball (by linarith))
  have hBU : Metric.ball x₀ R ⊆ U := subset_closure.trans hball
  have hBrR : Metric.ball x₀ r ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hrR.le
  have hη_test : IsTestFunctionOn U η := ⟨hη_cd, hη_cs, hη_supp_ball.trans hBU⟩
  have hid := tested_weak_identity hU ha hu.1 hDu hsol hr hrR hball k
  dsimp only at hid
  -- Integrability of the three quantities on `U`
  have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hint_Du2 : Integrable (fun x => η x ^ 2 * ∑ i, (Du i x) ^ 2) (volume.restrict U) := by
    have hη2_top : MemLp (fun x => η x ^ 2) ∞ (volume.restrict U) :=
      memLp_top_of_bound (hη_cd.pow 2).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [radialCutoff_nonneg x₀ r R x, radialCutoff_le_one x₀ r R x])
    have hsum_int : Integrable (fun x => ∑ i, (Du i x) ^ 2) (volume.restrict U) :=
      integrable_finsetSum _ fun i _ => (hDu i).1.integrable_sq
    simpa [mul_comm] using hsum_int.bdd_mul (c := 1) hη2_top.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [radialCutoff_nonneg x₀ r R x, radialCutoff_le_one x₀ r R x])
  have hint_lhs : Integrable (fun x => ∑ i, ∑ j, a i j x * Du j x * (η x ^ 2 * Du i x))
      (volume.restrict U) := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hη2_top : MemLp (fun x => η x ^ 2) ∞ (volume.restrict U) :=
      memLp_top_of_bound (hη_cd.pow 2).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [radialCutoff_nonneg x₀ r R x, radialCutoff_le_one x₀ r R x])
    have h1 : MemLp (fun x => a i j x * Du j x) 2 (volume.restrict U) :=
      (ha i j).mul (hDu j).1
    have h2 : MemLp (fun x => η x ^ 2 * Du i x) 2 (volume.restrict U) :=
      hη2_top.mul (hDu i).1
    exact h1.integrable_mul h2
  have hint_rhs : Integrable
      (fun x => -(∑ i, ∑ j, a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))))
      (volume.restrict U) := by
    refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).neg
    have h1 : MemLp (fun x => a i j x * Du j x) 2 (volume.restrict U) :=
      (ha i j).mul (hDu j).1
    have hpd_test := partialDeriv_isTestFunctionOn hη_test i
    have h2ηd_c : Continuous (fun y => 2 * η y * partialDeriv i η y) :=
      (continuous_const.mul hη_cd.continuous).mul hpd_test.1.continuous
    have h2ηd_cs : HasCompactSupport (fun y => 2 * η y * partialDeriv i η y) :=
      hpd_test.2.1.mul_left
    have h2ηd_supp : tsupport (fun y => 2 * η y * partialDeriv i η y) ⊆ Metric.ball x₀ R :=
      (tsupport_mul_subset_right.trans (by
        refine (closure_minimal ?_ isClosed_closure).trans hη_supp_ball
        intro y hy; by_contra hnot; exact hy (partialDeriv_eq_zero_of_not_mem_tsupport hnot i)))
    have h2 : MemLp (fun x => 2 * η x * partialDeriv i η x * (u x - k)) 2 (volume.restrict U) := by
      obtain ⟨C2, hC2⟩ := h2ηd_c.abs.bounded_above_of_compact_support h2ηd_cs.abs
      have hu_ind :
          MemLp ((Metric.ball x₀ R).indicator fun x => u x - k) 2 (volume.restrict U) := by
        have hB : MemLp ((Metric.ball x₀ R).indicator fun x => u x - k) 2 volume := by
          rw [memLp_indicator_iff_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
          exact (hu.1.mono_measure (Measure.restrict_mono hBU le_rfl)).sub (memLp_const k)
        exact hB.restrict U
      have htop : MemLp (fun y => 2 * η y * partialDeriv i η y) ∞ (volume.restrict U) :=
        memLp_top_of_bound h2ηd_c.aestronglyMeasurable C2
          (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC2 y)
      have hmul : MemLp (fun x => 2 * η x * partialDeriv i η x *
          ((Metric.ball x₀ R).indicator fun x => u x - k) x) 2 (volume.restrict U) :=
        htop.mul hu_ind
      refine hmul.ae_eq (Eventually.of_forall fun x => ?_)
      by_cases hxB : x ∈ Metric.ball x₀ R
      · simp [hxB]
      · have hnot : x ∉ tsupport (fun y => 2 * η y * partialDeriv i η y) :=
          fun h => hxB (h2ηd_supp h)
        simp [hxB, image_eq_zero_of_notMem_tsupport hnot]
    exact h1.integrable_mul h2
  have hint_uk2 : Integrable (fun x => (Metric.ball x₀ R).indicator (fun y => (u y - k) ^ 2) x)
      (volume.restrict U) := by
    have hB : Integrable ((Metric.ball x₀ R).indicator fun y => (u y - k) ^ 2) volume := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact ((hu.1.mono_measure (Measure.restrict_mono hBU le_rfl)).sub
        (memLp_const k)).integrable_sq
    exact hB.restrict
  -- Lower bound LHS by ellipticity
  have hlow : lam * ∫ x in U, η x ^ 2 * ∑ i, (Du i x) ^ 2 ≤
      ∫ x in U, ∑ i, ∑ j, a i j x * Du j x * (η x ^ 2 * Du i x) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint_Du2.const_mul lam) hint_lhs (hell.mono fun x hx => ?_)
    have h1 := hx (fun i => η x * Du i x)
    have hsum1 : ∑ i, (η x * Du i x) ^ 2 = η x ^ 2 * ∑ i, (Du i x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : ∑ i, ∑ j, a i j x * (η x * Du i x) * (η x * Du j x) =
        ∑ i, ∑ j, a i j x * Du j x * (η x ^ 2 * Du i x) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum1, hsum2] at h1
    exact h1
  -- Upper bound RHS by `|a_{ij}| ≤ Λ` and Young's inequality
  have hup :
      (∫ x in U, -(∑ i, ∑ j, a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k)))) ≤
        (lam / 2) * (∫ x in U, η x ^ 2 * ∑ i, (Du i x) ^ 2) +
          (32 * (n : ℝ) ^ 3 * Λ ^ 2 * M₀ ^ 2 / (lam * (R - r) ^ 2)) *
            (∫ x in Metric.ball x₀ R, (u x - k) ^ 2) := by
    have hball_eq : ∫ x in Metric.ball x₀ R, (u x - k) ^ 2 =
        ∫ x in U, (Metric.ball x₀ R).indicator (fun y => (u y - k) ^ 2) x := by
      rw [← integral_indicator measurableSet_ball,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
          have hxB : x ∉ Metric.ball x₀ R := fun h => hx (hBU h)
          simp [hxB]]
    rw [hball_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_Du2.const_mul (lam / 2))
        (hint_uk2.const_mul (32 * (n : ℝ) ^ 3 * Λ ^ 2 * M₀ ^ 2 / (lam * (R - r) ^ 2)))]
    refine integral_mono_ae hint_rhs
      ((hint_Du2.const_mul (lam / 2)).add
        (hint_uk2.const_mul (32 * (n : ℝ) ^ 3 * Λ ^ 2 * M₀ ^ 2 / (lam * (R - r) ^ 2))))
      (hbound.mono fun x hx => ?_)
    -- Pointwise Young's inequality at `x`
    have hterm : ∀ i j : Fin n,
        -(a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))) ≤
          (lam / (2 * (n : ℝ))) * (η x ^ 2 * (Du j x) ^ 2) +
            (2 * (n : ℝ) * Λ ^ 2 / lam) * ((partialDeriv i η x) ^ 2 * (u x - k) ^ 2) := by
      intro i j
      have habs : -(a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))) ≤
          2 * Λ * |η x * Du j x| * |partialDeriv i η x * (u x - k)| := by
        calc -(a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k)))
            ≤ |a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))| := neg_le_abs _
          _ = 2 * |a i j x| * |η x * Du j x| * |partialDeriv i η x * (u x - k)| := by
              rw [show a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k)) =
                2 * a i j x * (η x * Du j x) * (partialDeriv i η x * (u x - k)) by ring,
                abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * Λ * |η x * Du j x| * |partialDeriv i η x * (u x - k)| := by
              gcongr
              exact hx i j
      have hyoung : 0 ≤ (Real.sqrt (lam / (2 * (n : ℝ))) * |η x * Du j x| -
          Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam) * |partialDeriv i η x * (u x - k)|) ^ 2 :=
        sq_nonneg _
      have hsq1 : Real.sqrt (lam / (2 * (n : ℝ))) ^ 2 = lam / (2 * (n : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam) ^ 2 = 2 * (n : ℝ) * Λ ^ 2 / lam :=
        Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt (lam / (2 * (n : ℝ))) * Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam) = Λ := by
        rw [← Real.sqrt_mul (by positivity)]
        have hΛ_pos : 0 ≤ Λ := le_trans hlam.le hlam_le
        have hsimp : lam / (2 * (n : ℝ)) * (2 * (n : ℝ) * Λ ^ 2 / lam) = Λ ^ 2 := by
          field_simp [hlam.ne', hn_pos.ne']
        rw [hsimp, Real.sqrt_sq hΛ_pos]
      have hsq_a : |η x * Du j x| ^ 2 = η x ^ 2 * (Du j x) ^ 2 := by
        rw [sq_abs]; ring
      have hsq_b : |partialDeriv i η x * (u x - k)| ^ 2 =
          (partialDeriv i η x) ^ 2 * (u x - k) ^ 2 := by
        rw [sq_abs]; ring
      have hexp : (Real.sqrt (lam / (2 * (n : ℝ))) * |η x * Du j x| -
          Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam) * |partialDeriv i η x * (u x - k)|) ^ 2 =
          (lam / (2 * (n : ℝ))) * (η x ^ 2 * (Du j x) ^ 2) +
          (2 * (n : ℝ) * Λ ^ 2 / lam) * ((partialDeriv i η x) ^ 2 * (u x - k) ^ 2) -
          2 * Λ * |η x * Du j x| * |partialDeriv i η x * (u x - k)| := by
        calc (Real.sqrt (lam / (2 * (n : ℝ))) * |η x * Du j x| -
              Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam) * |partialDeriv i η x * (u x - k)|) ^ 2
            = Real.sqrt (lam / (2 * (n : ℝ))) ^ 2 * |η x * Du j x| ^ 2 +
              Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam) ^ 2 * |partialDeriv i η x * (u x - k)| ^ 2 -
              2 * (Real.sqrt (lam / (2 * (n : ℝ))) * Real.sqrt (2 * (n : ℝ) * Λ ^ 2 / lam)) *
                |η x * Du j x| * |partialDeriv i η x * (u x - k)| := by ring
          _ = _ := by rw [hsq1, hsq2, hprod, hsq_a, hsq_b]
      linarith
    calc -(∑ i, ∑ j, a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k)))
        = ∑ i, ∑ j, -(a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))) := by
          simp [Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            ((lam / (2 * (n : ℝ))) * (η x ^ 2 * (Du j x) ^ 2) +
              (2 * (n : ℝ) * Λ ^ 2 / lam) * ((partialDeriv i η x) ^ 2 * (u x - k) ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (lam / 2) * (η x ^ 2 * ∑ j, (Du j x) ^ 2) +
            (2 * (n : ℝ) ^ 2 * Λ ^ 2 / lam) *
              ((∑ i, (partialDeriv i η x) ^ 2) * (u x - k) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.sum_mul]
          field_simp [hn_pos.ne']
      _ ≤ (lam / 2) * (η x ^ 2 * ∑ j, (Du j x) ^ 2) +
            (32 * (n : ℝ) ^ 3 * Λ ^ 2 * M₀ ^ 2 / (lam * (R - r) ^ 2)) *
              (Metric.ball x₀ R).indicator (fun y => (u y - k) ^ 2) x := by
          refine add_le_add le_rfl ?_
          by_cases hxB : x ∈ Metric.ball x₀ R
          · rw [Set.indicator_of_mem hxB]
            have hgrad : ∑ i : Fin n, (partialDeriv i η x) ^ 2 ≤
                (n : ℝ) * (16 * M₀ ^ 2 / (R - r) ^ 2) := by
              calc ∑ i : Fin n, (partialDeriv i η x) ^ 2
                  ≤ ∑ _i : Fin n, (4 * M₀ / (R - r)) ^ 2 := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    have hbi := radialCutoff_partialDeriv_abs_le (x₀ := x₀) hr hrR hM₀ hM₀_pos i x
                    have hsq : |partialDeriv i η x| ^ 2 ≤ (4 * M₀ / (R - r)) ^ 2 :=
                      sq_le_sq' (by linarith [abs_nonneg (partialDeriv i η x)]) hbi
                    simpa [sq_abs] using hsq
                _ = (n : ℝ) * (16 * M₀ ^ 2 / (R - r) ^ 2) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    field_simp [(sub_pos.mpr hrR).ne']
                    ring
            have hmul := mul_le_mul_of_nonneg_right hgrad (sq_nonneg (u x - k))
            have hmul2 := mul_le_mul_of_nonneg_left hmul
              (show 0 ≤ 2 * (n : ℝ) ^ 2 * Λ ^ 2 / lam by positivity)
            refine hmul2.trans_eq ?_
            field_simp [hlam.ne', (sub_pos.mpr hrR).ne']
            ring
          · rw [Set.indicator_of_notMem hxB, mul_zero]
            have hnot : x ∉ tsupport η := fun h => hxB (hη_supp_ball h)
            have h0 : ∑ i : Fin n, (partialDeriv i η x) ^ 2 = 0 :=
              Finset.sum_eq_zero fun i _ => by
                rw [partialDeriv_eq_zero_of_not_mem_tsupport hnot i, zero_pow (by norm_num)]
            simp [h0]
  -- Combine `hid`, `hlow`, `hup` and restrict to `B_r(x₀)`
  have hcomb : (lam / 2) * (∫ x in U, η x ^ 2 * ∑ i, (Du i x) ^ 2) ≤
      (32 * (n : ℝ) ^ 3 * Λ ^ 2 * M₀ ^ 2 / (lam * (R - r) ^ 2)) *
        (∫ x in Metric.ball x₀ R, (u x - k) ^ 2) := by
    have heq : (∫ x in U, ∑ i, ∑ j, a i j x * Du j x * (η x ^ 2 * Du i x)) =
        ∫ x in U, -(∑ i, ∑ j, a i j x * Du j x * (2 * η x * partialDeriv i η x * (u x - k))) := by
      rw [integral_neg]
      linarith
    linarith
  have hball_le : (∫ x in Metric.ball x₀ r, ∑ i, (Du i x) ^ 2) ≤
      ∫ x in U, η x ^ 2 * ∑ i, (Du i x) ^ 2 := by
    have h1 : (∫ x in Metric.ball x₀ r, ∑ i, (Du i x) ^ 2) =
        ∫ x in Metric.ball x₀ r, η x ^ 2 * ∑ i, (Du i x) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by
        rw [show η x = 1 from radialCutoff_eq_one_of_mem_ball hr hrR hx, one_pow, one_mul]
    rw [h1]
    exact setIntegral_mono_set hint_Du2
      (Eventually.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Eventually.of_forall (hBrR.trans hBU))
  have hdiv : (∫ x in U, η x ^ 2 * ∑ i, (Du i x) ^ 2) ≤
      (64 * (n : ℝ) ^ 3 * κ ^ 2 * M₀ ^ 2 / (R - r) ^ 2) *
        (∫ x in Metric.ball x₀ R, (u x - k) ^ 2) := by
    have hlam2 : 0 < lam / 2 := half_pos hlam
    have hcoeff : (32 * (n : ℝ) ^ 3 * Λ ^ 2 * M₀ ^ 2 / (lam * (R - r) ^ 2)) / (lam / 2) =
        64 * (n : ℝ) ^ 3 * κ ^ 2 * M₀ ^ 2 / (R - r) ^ 2 := by
      rw [← hratio]
      field_simp [hlam.ne', (sub_pos.mpr hrR).ne']
      ring
    have hstep_div := (le_div_iff₀' hlam2).mpr hcomb
    rw [mul_div_right_comm, hcoeff] at hstep_div
    exact hstep_div
  have hC_ge : 64 * (n : ℝ) ^ 3 * κ ^ 2 * M₀ ^ 2 / (R - r) ^ 2 ≤
      64 * ((n + 1 : ℕ) : ℝ) ^ 3 * M₀ ^ 2 * (κ ^ 2 + 1) / (R - r) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hn3 : (n : ℝ) ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 :=
      pow_le_pow_left₀ hn_pos.le hn_le 3
    have hprod : (n : ℝ) ^ 3 * κ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 * (κ ^ 2 + 1) :=
      mul_le_mul hn3 (by linarith) (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg M₀]
  calc (∫ x in Metric.ball x₀ r, ∑ i, (Du i x) ^ 2)
      ≤ ∫ x in U, η x ^ 2 * ∑ i, (Du i x) ^ 2 := hball_le
    _ ≤ (64 * (n : ℝ) ^ 3 * κ ^ 2 * M₀ ^ 2 / (R - r) ^ 2) *
          (∫ x in Metric.ball x₀ R, (u x - k) ^ 2) := hdiv
    _ ≤ (64 * ((n + 1 : ℕ) : ℝ) ^ 3 * M₀ ^ 2 * (κ ^ 2 + 1) / (R - r) ^ 2) *
          (∫ x in Metric.ball x₀ R, (u x - k) ^ 2) :=
        mul_le_mul_of_nonneg_right hC_ge (integral_nonneg fun _ => sq_nonneg _)

end MathlibExt.Analysis.PDE.EllipticRegularityWanted
