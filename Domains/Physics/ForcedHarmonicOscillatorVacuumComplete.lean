/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vacuum persistence for a linearly forced harmonic oscillator -/

open MeasureTheory Complex Filter Topology

namespace WantedExt.Physics

/-! ### Real-to-complex calculus helpers -/

private lemma hasDerivAt_ofReal_comp' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcont : ContinuousAt Complex.ofReal f' := Complex.continuous_ofReal.continuousAt
  refine (hcont.tendsto.comp hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp [Function.comp_apply, Complex.real_smul]

private lemma hasDerivAt_cexp_I_mul_real (c x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (I * (c : ℂ) * (t : ℂ)))
      (I * (c : ℂ) * Complex.exp (I * (c : ℂ) * (x : ℂ))) x := by
  have hcast : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
    simpa using hasDerivAt_ofReal_comp' (hasDerivAt_id x)
  have harg : HasDerivAt (fun t : ℝ => I * (c : ℂ) * (t : ℂ)) (I * (c : ℂ)) x := by
    simpa using hcast.const_mul (I * (c : ℂ))
  have hexp := (Complex.hasDerivAt_exp _).comp x harg
  convert hexp using 1
  · funext t; rfl
  · ring

/-! ### Ground state characterization from `a φ₀ = 0` -/

private lemma hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

private lemma ground_state_deriv_eq {ω : ℝ} (hω : 0 < ω) (φ₀ : SchwartzMap ℝ ℂ)
    (hGround : (((Real.sqrt (2 * ω) : ℂ)⁻¹) •
      ((ω : ℂ) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) +
        SchwartzMap.derivCLM ℂ ℂ)) φ₀ = 0) :
    ∀ x : ℝ, deriv φ₀ x = -(ω : ℂ) * (x : ℂ) * φ₀ x := by
  intro x
  have hx := congrFun (congrArg DFunLike.coe hGround) x
  simp only [smul_apply, add_apply, zero_apply,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
    SchwartzMap.derivCLM_apply, smul_eq_mul] at hx
  have hsqrt : ((Real.sqrt (2 * ω) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have h0 := (mul_eq_zero.mp hx).resolve_left hsqrt
  linear_combination h0

private lemma ground_state_eq_gaussian {ω : ℝ} (hω : 0 < ω) (φ₀ : SchwartzMap ℝ ℂ)
    (hderiv : ∀ x : ℝ, deriv φ₀ x = -(ω : ℂ) * (x : ℂ) * φ₀ x) :
    ∀ x : ℝ, φ₀ x = φ₀ 0 * (Real.exp (-ω * x ^ 2 / 2) : ℂ) := by
  have _ := hω
  let G : ℝ → ℂ := fun x => (Real.exp (ω * x ^ 2 / 2) : ℂ) * φ₀ x
  have hG : ∀ x : ℝ, HasDerivAt G 0 x := by
    intro x
    have hexp_r : HasDerivAt (fun t : ℝ => Real.exp (ω * t ^ 2 / 2))
        (ω * x * Real.exp (ω * x ^ 2 / 2)) x := by
      have harg : HasDerivAt (fun t : ℝ => ω * t ^ 2 / 2) (ω * x) x := by
        have h1 := (((hasDerivAt_id x).pow 2).const_mul ω).div_const 2
        convert h1 using 1
        · funext t; rfl
        · simp; ring
      convert harg.exp using 1
      ring
    have hexp_c := hasDerivAt_ofReal_comp' hexp_r
    have hφ : HasDerivAt φ₀ (-(ω : ℂ) * (x : ℂ) * φ₀ x) x := by
      rw [← hderiv x]
      exact (φ₀.smooth 1).differentiable one_ne_zero x |>.hasDerivAt
    have hprod := hexp_c.mul hφ
    convert hprod using 1
    push_cast; ring
  intro x
  have hconst : G x = G 0 :=
    is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) x 0
  have hG0 : G 0 = φ₀ 0 := by simp [G]
  rw [hG0] at hconst
  calc
    φ₀ x = (Real.exp (-ω * x ^ 2 / 2) : ℂ) * G x := by
      simp only [G, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -ω * x ^ 2 / 2 + ω * x ^ 2 / 2 = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
    _ = φ₀ 0 * (Real.exp (-ω * x ^ 2 / 2) : ℂ) := by rw [hconst, mul_comm]

private lemma L2_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hre := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) f f)
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) f,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at hre
  simpa [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_pow] using hre

private lemma ground_state_norm_sq_zero {ω : ℝ} (hω : 0 < ω) (φ₀ : SchwartzMap ℝ ℂ)
    (hgauss : ∀ x : ℝ, φ₀ x = φ₀ 0 * (Real.exp (-ω * x ^ 2 / 2) : ℂ))
    (hNorm : ‖φ₀.toLp 2 volume‖ = 1) :
    ‖φ₀ 0‖ ^ 2 * Real.sqrt (Real.pi / ω) = 1 := by
  have _ := hω
  have hL2 : ∫ x : ℝ, ‖φ₀ x‖ ^ 2 = 1 := by
    have h1 : ‖φ₀.toLp 2 volume‖ ^ 2 = ∫ x : ℝ, ‖φ₀ x‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [φ₀.coeFn_toLp 2 volume] with x hx
      rw [hx]
    rw [← h1, hNorm, one_pow]
  have hint : (∫ x : ℝ, ‖φ₀ x‖ ^ 2) = ‖φ₀ 0‖ ^ 2 * Real.sqrt (Real.pi / ω) := by
    have hcongr : (fun x : ℝ => ‖φ₀ x‖ ^ 2) =
        fun x : ℝ => ‖φ₀ 0‖ ^ 2 * Real.exp (-ω * x ^ 2) := by
      funext x
      rw [hgauss x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hcongr, integral_const_mul, integral_gaussian ω]
  linarith

/-! ### Modulation & translation on Schwartz space -/

private lemma iteratedDeriv_cexp_I_mul (p : ℝ) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun t : ℝ => Complex.exp (I * (p : ℂ) * (t : ℂ))) x =
        (I * (p : ℂ)) ^ n * Complex.exp (I * (p : ℂ) * (x : ℂ))
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun t : ℝ => Complex.exp (I * (p : ℂ) * (t : ℂ))) =
        fun t : ℝ => (I * (p : ℂ)) ^ n * Complex.exp (I * (p : ℂ) * (t : ℂ)) :=
      funext (iteratedDeriv_cexp_I_mul p n)
    rw [hfn]
    have hd := (hasDerivAt_cexp_I_mul_real p x).const_mul ((I * (p : ℂ)) ^ n)
    rw [hd.deriv]
    ring

private lemma hasTemperateGrowth_cexp_I_mul (p : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => Complex.exp (I * (p : ℂ) * (x : ℂ))) := by
  refine ⟨?_, fun n => ⟨0, |p| ^ n, fun x => ?_⟩⟩
  · exact Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_I_mul, norm_mul, norm_pow,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    have hnorm : ‖Complex.exp (I * (p : ℂ) * (x : ℂ))‖ = 1 := by
      have harg : I * (p : ℂ) * (x : ℂ) = ((p * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]

private lemma hasTemperateGrowth_sub_const (c : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => x - c) := by
  fun_prop

private lemma antilipschitzWith_sub_const (c : ℝ) :
    AntilipschitzWith 1 (fun x : ℝ => x - c) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  simp [Real.dist_eq]

private noncomputable def displacedState (φ₀ : SchwartzMap ℝ ℂ) (θ p xc : ℝ) :
    SchwartzMap ℝ ℂ :=
  Complex.exp (I * (θ : ℂ)) •
    SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => Complex.exp (I * (p : ℂ) * (x : ℂ)))
      (SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_sub_const xc)
        (antilipschitzWith_sub_const xc) φ₀)

private lemma displacedState_apply (φ₀ : SchwartzMap ℝ ℂ) (θ p xc x : ℝ) :
    displacedState φ₀ θ p xc x =
      Complex.exp (I * (θ : ℂ)) * Complex.exp (I * (p : ℂ) * (x : ℂ)) * φ₀ (x - xc) := by
  simp only [displacedState, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cexp_I_mul p),
    SchwartzMap.compCLMOfAntilipschitz_apply, Function.comp_apply, smul_eq_mul]
  ring

private lemma displacedState_norm_toLp (φ₀ : SchwartzMap ℝ ℂ) (θ p xc : ℝ) :
    ‖(displacedState φ₀ θ p xc).toLp 2 volume‖ = ‖φ₀.toLp 2 volume‖ := by
  have hsq : ‖(displacedState φ₀ θ p xc).toLp 2 volume‖ ^ 2 = ‖φ₀.toLp 2 volume‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
    have h1 : (∫ x : ℝ, ‖(displacedState φ₀ θ p xc).toLp 2 volume x‖ ^ 2) =
        ∫ x : ℝ, ‖φ₀ (x - xc)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(displacedState φ₀ θ p xc).coeFn_toLp 2 volume] with x hx
      rw [hx, displacedState_apply, norm_mul, norm_mul]
      have h1' : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have h2' : ‖Complex.exp (I * (p : ℂ) * (x : ℂ))‖ = 1 := by
        have harg : I * (p : ℂ) * (x : ℂ) = ((p * x : ℝ) : ℂ) * I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [h1', h2', one_mul, one_mul]
    have h2 : (∫ x : ℝ, ‖φ₀.toLp 2 volume x‖ ^ 2) = ∫ x : ℝ, ‖φ₀ x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [φ₀.coeFn_toLp 2 volume] with x hx
      rw [hx]
    rw [h1, h2, integral_sub_right_eq_self (fun x => ‖φ₀ x‖ ^ 2) xc]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma hamiltonian_displacedState {ω : ℝ} (hω : 0 < ω) (φ₀ : SchwartzMap ℝ ℂ)
    (hderiv : ∀ x : ℝ, deriv φ₀ x = -(ω : ℂ) * (x : ℂ) * φ₀ x) (γt θ p xc x : ℝ) :
    let q : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
    let D := SchwartzMap.derivCLM ℂ ℂ
    let a := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q + D)
    let ad := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q - D)
    let H₀ := (ω : ℂ) • (ad ∘L a + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _)
    let Ht := H₀ - (γt : ℂ) • q
    (Ht (displacedState φ₀ θ p xc)) x =
      (((ω / 2 + p ^ 2 / 2 - ω ^ 2 * xc ^ 2 / 2 : ℝ) : ℂ) +
        ((ω ^ 2 * xc - γt : ℝ) : ℂ) * (x : ℂ) +
        I * ((ω * p : ℝ) : ℂ) * ((x - xc : ℝ) : ℂ)) *
        displacedState φ₀ θ p xc x := by
  intro q D a ad H₀ Ht
  let ψ := displacedState φ₀ θ p xc
  have hd1 : ∀ y : ℝ, deriv ψ y = (I * (p : ℂ) - (ω : ℂ) * ((y - xc : ℝ) : ℂ)) * ψ y := by
    intro y
    have hφ : HasDerivAt (fun t : ℝ => φ₀ (t - xc))
        (-(ω : ℂ) * ((y - xc : ℝ) : ℂ) * φ₀ (y - xc)) y := by
      have hsub : HasDerivAt (fun t : ℝ => t - xc) 1 y := (hasDerivAt_id y).sub_const xc
      have hφy : HasDerivAt φ₀ (-(ω : ℂ) * ((y - xc : ℝ) : ℂ) * φ₀ (y - xc)) (y - xc) := by
        rw [← hderiv (y - xc)]
        exact (φ₀.smooth 1).differentiable one_ne_zero (y - xc) |>.hasDerivAt
      have hc := hφy.scomp y hsub
      simpa [Function.comp_def, Complex.real_smul] using hc
    have hprod := ((hasDerivAt_cexp_I_mul_real p y).mul hφ).const_mul (Complex.exp (I * (θ : ℂ)))
    have hfn : (fun t : ℝ => ψ t) =
        fun t : ℝ => Complex.exp (I * (θ : ℂ)) *
          (Complex.exp (I * (p : ℂ) * (t : ℂ)) * φ₀ (t - xc)) := by
      funext t; rw [displacedState_apply]; ring
    rw [show deriv ψ y = deriv (fun t => ψ t) y from rfl, hfn]
    have hd_eq : deriv (fun t : ℝ => Complex.exp (I * (θ : ℂ)) *
        (Complex.exp (I * (p : ℂ) * (t : ℂ)) * φ₀ (t - xc))) y =
        Complex.exp (I * (θ : ℂ)) *
          (I * (p : ℂ) * Complex.exp (I * (p : ℂ) * (y : ℂ)) * φ₀ (y - xc) +
            Complex.exp (I * (p : ℂ) * (y : ℂ)) *
              (-(ω : ℂ) * ((y - xc : ℝ) : ℂ) * φ₀ (y - xc))) := hprod.deriv
    rw [hd_eq]
    rw [show ψ y = Complex.exp (I * (θ : ℂ)) * Complex.exp (I * (p : ℂ) * (y : ℂ)) * φ₀ (y - xc)
      from displacedState_apply φ₀ θ p xc y]
    ring
  have hd2 : deriv (deriv ψ) x =
      ((I * (p : ℂ) - (ω : ℂ) * ((x - xc : ℝ) : ℂ)) ^ 2 - (ω : ℂ)) * ψ x := by
    have hfn : deriv ψ = fun y => (I * (p : ℂ) - (ω : ℂ) * ((y - xc : ℝ) : ℂ)) * ψ y :=
      funext hd1
    rw [hfn]
    have hlin : HasDerivAt (fun y : ℝ => I * (p : ℂ) - (ω : ℂ) * ((y - xc : ℝ) : ℂ))
        (-(ω : ℂ)) x := by
      have hc : HasDerivAt (fun y : ℝ => ((y - xc : ℝ) : ℂ)) (1 : ℂ) x :=
        hasDerivAt_ofReal_comp' ((hasDerivAt_id x).sub_const xc)
      have h1 := (hc.const_mul (ω : ℂ)).const_sub (I * (p : ℂ))
      convert h1 using 1
      ring
    have hψx : HasDerivAt ψ ((I * (p : ℂ) - (ω : ℂ) * ((x - xc : ℝ) : ℂ)) * ψ x) x := by
      rw [← hd1 x]
      exact (ψ.smooth 1).differentiable one_ne_zero x |>.hasDerivAt
    have hprod := hlin.mul hψx
    have hd_eq : deriv (fun y => (I * (p : ℂ) - (ω : ℂ) * ((y - xc : ℝ) : ℂ)) * ψ y) x =
        -(ω : ℂ) * ψ x + (I * (p : ℂ) - (ω : ℂ) * ((x - xc : ℝ) : ℂ)) *
          ((I * (p : ℂ) - (ω : ℂ) * ((x - xc : ℝ) : ℂ)) * ψ x) := hprod.deriv
    rw [hd_eq]
    ring
  have hax : (a ψ) x = ((Real.sqrt (2 * ω) : ℂ)⁻¹) *
      ((ω : ℂ) * (x : ℂ) * ψ x + deriv ψ x) := by
    simp only [a, q, D, smul_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply, smul_eq_mul]
    ring
  have hda : deriv (a ψ) x = ((Real.sqrt (2 * ω) : ℂ)⁻¹) *
      ((ω : ℂ) * ψ x + (ω : ℂ) * (x : ℂ) * deriv ψ x + deriv (deriv ψ) x) := by
    have hfn : (fun y : ℝ => (a ψ) y) = fun y : ℝ => ((Real.sqrt (2 * ω) : ℂ)⁻¹) *
        ((ω : ℂ) * (y : ℂ) * ψ y + deriv ψ y) := by
      funext y
      simp only [a, q, D, smul_apply, add_apply,
        SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
        SchwartzMap.derivCLM_apply, smul_eq_mul]
      ring
    rw [show deriv (a ψ) x = deriv (fun y => (a ψ) y) x from rfl, hfn]
    have hcast : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) x :=
      hasDerivAt_ofReal_comp' (hasDerivAt_id x)
    have hψx : HasDerivAt ψ (deriv ψ x) x :=
      (ψ.smooth 1).differentiable one_ne_zero x |>.hasDerivAt
    have hdψx : HasDerivAt (deriv ψ) (deriv (deriv ψ) x) x := by
      have h1 : ContDiff ℝ 1 (D ψ) := (D ψ).smooth 1
      have hD : (fun y => (D ψ) y) = deriv ψ := funext fun y => SchwartzMap.derivCLM_apply ℂ ψ y
      rw [← hD]
      exact (h1.differentiable one_ne_zero x).hasDerivAt
    have hmul := ((hcast.const_mul (ω : ℂ)).mul hψx).add hdψx
    have htot := hmul.const_mul ((Real.sqrt (2 * ω) : ℂ)⁻¹)
    have hd_eq : deriv (fun y : ℝ => ((Real.sqrt (2 * ω) : ℂ)⁻¹) *
        ((ω : ℂ) * (y : ℂ) * ψ y + deriv ψ y)) x =
        ((Real.sqrt (2 * ω) : ℂ)⁻¹) *
          (((ω : ℂ) * 1 * ψ x + (ω : ℂ) * (x : ℂ) * deriv ψ x) + deriv (deriv ψ) x) := htot.deriv
    rw [hd_eq]
    ring
  have hHt : (Ht ψ) x = (ω : ℂ) * (((Real.sqrt (2 * ω) : ℂ)⁻¹) *
      ((ω : ℂ) * (x : ℂ) * (a ψ) x - deriv (a ψ) x) + (1 / 2 : ℂ) * ψ x) -
      (γt : ℂ) * (x : ℂ) * ψ x := by
    simp only [Ht, H₀, ad, q, D, sub_apply, smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal,
      SchwartzMap.derivCLM_apply, smul_eq_mul]
    ring
  rw [hHt, hax, hda, hd1 x, hd2]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hsqrt_ne : (Real.sqrt (2 * ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq' : (Real.sqrt (2 * ω) : ℂ) ^ 2 = 2 * (ω : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  push_cast
  field_simp [hωc, hsqrt_ne]
  rw [hsq']
  linear_combination -(2 * (ω : ℂ) * (p : ℂ) ^ 2 * ψ x) * Complex.I_sq

/-! ### Classical driven harmonic oscillator trajectory -/

private noncomputable def cInt (ω t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in t₀..t, Real.cos (ω * s) * γ s

private noncomputable def sInt (ω t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in t₀..t, Real.sin (ω * s) * γ s

private noncomputable def xClass (ω t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sin (ω * t) * cInt ω t₀ γ t - Real.cos (ω * t) * sInt ω t₀ γ t) / ω

private noncomputable def pClass (ω t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos (ω * t) * cInt ω t₀ γ t + Real.sin (ω * t) * sInt ω t₀ γ t

private noncomputable def thetaClass (ω t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -ω * (t - t₀) / 2 -
    (1 / 2) * ∫ s in t₀..t, (pClass ω t₀ γ s ^ 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2)

private lemma hasDerivAt_cInt (ω t₀ : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ) (t : ℝ) :
    HasDerivAt (cInt ω t₀ γ) (Real.cos (ω * t) * γ t) t := by
  have hc : Continuous (fun s : ℝ => Real.cos (ω * s) * γ s) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_sInt (ω t₀ : ℝ) {γ : ℝ → ℝ} (hγ : Continuous γ) (t : ℝ) :
    HasDerivAt (sInt ω t₀ γ) (Real.sin (ω * t) * γ t) t := by
  have hc : Continuous (fun s : ℝ => Real.sin (ω * s) * γ s) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_xClass {ω : ℝ} (t₀ : ℝ) (hω : 0 < ω) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (t : ℝ) :
    HasDerivAt (xClass ω t₀ γ) (pClass ω t₀ γ t) t := by
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    have hmul : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    convert hmul.sin using 1; ring
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
    have hmul : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    convert hmul.cos using 1; ring
  have h1 :=
    ((hsin.mul (hasDerivAt_cInt ω t₀ hγ t)).sub (hcos.mul (hasDerivAt_sInt ω t₀ hγ t))).div_const ω
  convert h1 using 1
  · funext s; rfl
  · simp only [pClass]; field_simp [hω.ne']; ring

private lemma hasDerivAt_pClass {ω : ℝ} (t₀ : ℝ) (hω : 0 < ω) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (t : ℝ) :
    HasDerivAt (pClass ω t₀ γ) (-ω ^ 2 * xClass ω t₀ γ t + γ t) t := by
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
    have hmul : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    convert hmul.sin using 1; ring
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
    have hmul : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    convert hmul.cos using 1; ring
  have h1 := (hcos.mul (hasDerivAt_cInt ω t₀ hγ t)).add (hsin.mul (hasDerivAt_sInt ω t₀ hγ t))
  convert h1 using 1
  · funext s; rfl
  · simp only [xClass]
    have htrig := Real.cos_sq_add_sin_sq (ω * t)
    have _ := hω
    field_simp [hω.ne']
    linear_combination -γ t * htrig

private lemma hasDerivAt_thetaClass {ω : ℝ} (t₀ : ℝ) (hω : 0 < ω) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (t : ℝ) :
    HasDerivAt (thetaClass ω t₀ γ)
      (-ω / 2 - (pClass ω t₀ γ t ^ 2 - ω ^ 2 * xClass ω t₀ γ t ^ 2) / 2) t := by
  have hcont_x : Continuous (xClass ω t₀ γ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_xClass t₀ hω hγ s).continuousAt
  have hcont_p : Continuous (pClass ω t₀ γ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pClass t₀ hω hγ s).continuousAt
  have hcont_int : Continuous (fun s => pClass ω t₀ γ s ^ 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2) :=
    (hcont_p.pow 2).sub (continuous_const.mul (hcont_x.pow 2))
  have hint : HasDerivAt
      (fun τ => ∫ s in t₀..τ, (pClass ω t₀ γ s ^ 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2))
      (pClass ω t₀ γ t ^ 2 - ω ^ 2 * xClass ω t₀ γ t ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont_int.intervalIntegrable _ _)
      (hcont_int.stronglyMeasurableAtFilter _ _) hcont_int.continuousAt
  have hlin : HasDerivAt (fun τ => -ω * (τ - t₀) / 2) (-ω / 2) t := by
    have h1 := (((hasDerivAt_id t).sub_const t₀).const_mul (-ω)).div_const 2
    convert h1 using 1
    · funext τ; simp
    · ring
  have htot := hlin.sub (hint.const_mul (1 / 2))
  convert htot using 1
  · funext τ; rfl
  · ring

private lemma xClass_eq_integral {ω t₀ : ℝ} (hω : 0 < ω) {γ : ℝ → ℝ} (hγ : Continuous γ) (t : ℝ) :
    xClass ω t₀ γ t = (1 / ω) * ∫ s in t₀..t, Real.sin (ω * (t - s)) * γ s := by
  have _ := hω
  have h1 : (fun s : ℝ => Real.sin (ω * (t - s)) * γ s) =
      fun s => Real.sin (ω * t) * (Real.cos (ω * s) * γ s) -
        Real.cos (ω * t) * (Real.sin (ω * s) * γ s) := by
    funext s
    rw [mul_sub, Real.sin_sub]
    ring
  have hi1 : IntervalIntegrable (fun s => Real.sin (ω * t) * (Real.cos (ω * s) * γ s))
      volume t₀ t := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => Real.cos (ω * t) * (Real.sin (ω * s) * γ s))
      volume t₀ t := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [h1, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [xClass, cInt, sInt]
  ring

private lemma pClass_sq_add_xClass_sq {ω t₀ : ℝ} (hω : 0 < ω) (γ : ℝ → ℝ) (t : ℝ) :
    pClass ω t₀ γ t ^ 2 + ω ^ 2 * xClass ω t₀ γ t ^ 2 =
      cInt ω t₀ γ t ^ 2 + sInt ω t₀ γ t ^ 2 := by
  simp only [pClass, xClass]
  have htrig := Real.cos_sq_add_sin_sq (ω * t)
  field_simp [hω.ne']
  linear_combination (cInt ω t₀ γ t ^ 2 + sInt ω t₀ γ t ^ 2) * htrig

private lemma thetaClass_ibp {ω t₀ : ℝ} (hω : 0 < ω) {γ : ℝ → ℝ} (hγ : Continuous γ) (t₁ : ℝ) :
    (1 / 2) * pClass ω t₀ γ t₁ * xClass ω t₀ γ t₁ +
      (thetaClass ω t₀ γ t₁ + ω * (t₁ - t₀) / 2) =
      (1 / 2) * ∫ s in t₀..t₁, γ s * xClass ω t₀ γ s := by
  have hcont_x : Continuous (xClass ω t₀ γ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_xClass t₀ hω hγ s).continuousAt
  have hcont_p : Continuous (pClass ω t₀ γ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pClass t₀ hω hγ s).continuousAt
  have hd : ∀ s ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun u => (1 / 2) * pClass ω t₀ γ u * xClass ω t₀ γ u)
        ((1 / 2) * (pClass ω t₀ γ s ^ 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2) +
          (1 / 2) * (γ s * xClass ω t₀ γ s)) s := by
    intro s _
    have h1 := (((hasDerivAt_pClass t₀ hω hγ s).const_mul (1 / 2)).mul
      (hasDerivAt_xClass t₀ hω hγ s))
    convert h1 using 1
    ring
  have hint1 : IntervalIntegrable
      (fun s => (1 / 2) * (pClass ω t₀ γ s ^ 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2)) volume t₀ t₁ :=
    (continuous_const.mul ((hcont_p.pow 2).sub
      (continuous_const.mul (hcont_x.pow 2)))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s => (1 / 2) * (γ s * xClass ω t₀ γ s)) volume t₀ t₁ :=
    (continuous_const.mul (hγ.mul hcont_x)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint1.add hint2)
  have hx0 : xClass ω t₀ γ t₀ = 0 := by simp [xClass, cInt, sInt]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hx0, mul_zero, sub_zero] at hftc
  simp only [thetaClass]
  linarith

/-! ### L² differentiability of the coherent-state trajectory -/

private lemma L2_hasDerivAt_displaced {ω : ℝ} (t₀ : ℝ) (hω : 0 < ω) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (φ₀ : SchwartzMap ℝ ℂ)
    (hderiv : ∀ x : ℝ, deriv φ₀ x = -(ω : ℂ) * (x : ℂ) * φ₀ x)
    (hgauss : ∀ x : ℝ, φ₀ x = φ₀ 0 * (Real.exp (-ω * x ^ 2 / 2) : ℂ)) (τ : ℝ) :
    let q : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
    let D := SchwartzMap.derivCLM ℂ ℂ
    let a := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q + D)
    let ad := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q - D)
    let H₀ := (ω : ℂ) • (ad ∘L a + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _)
    let H := fun t : ℝ => H₀ - (γ t : ℂ) • q
    let Ψ := fun t : ℝ => displacedState φ₀ (thetaClass ω t₀ γ t) (pClass ω t₀ γ t)
      (xClass ω t₀ γ t)
    Tendsto (fun h : ℝ => h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume))
      (𝓝[≠] 0) (𝓝 ((-I • H τ (Ψ τ)).toLp 2 volume)) := by
  intro q D a ad H₀ H Ψ
  have hpt : ∀ (s x : ℝ), HasDerivAt (fun t : ℝ => Ψ t x) (-I * (H s (Ψ s)) x) s := by
    intro s x
    have hθ := hasDerivAt_thetaClass t₀ hω hγ s
    have hp := hasDerivAt_pClass t₀ hω hγ s
    have hx := hasDerivAt_xClass t₀ hω hγ s
    have harg1 : HasDerivAt (fun t : ℝ => I * (thetaClass ω t₀ γ t : ℂ))
        (I * ((-ω / 2 - (pClass ω t₀ γ s ^ 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2) / 2 : ℝ) : ℂ)) s :=
      (hasDerivAt_ofReal_comp' hθ).const_mul I
    have harg2 : HasDerivAt (fun t : ℝ => I * (pClass ω t₀ γ t : ℂ) * (x : ℂ))
        (I * ((-ω ^ 2 * xClass ω t₀ γ s + γ s : ℝ) : ℂ) * (x : ℂ)) s :=
      ((hasDerivAt_ofReal_comp' hp).const_mul I).mul_const (x : ℂ)
    have hφ : HasDerivAt (fun t : ℝ => φ₀ (x - xClass ω t₀ γ t))
        ((ω : ℂ) * ((x - xClass ω t₀ γ s : ℝ) : ℂ) * (pClass ω t₀ γ s : ℂ) *
          φ₀ (x - xClass ω t₀ γ s)) s := by
      have hsub : HasDerivAt (fun t : ℝ => x - xClass ω t₀ γ t) (-pClass ω t₀ γ s) s := by
        simpa using hx.const_sub x
      have hφs : HasDerivAt φ₀
          (-(ω : ℂ) * ((x - xClass ω t₀ γ s : ℝ) : ℂ) * φ₀ (x - xClass ω t₀ γ s))
          (x - xClass ω t₀ γ s) := by
        rw [← hderiv (x - xClass ω t₀ γ s)]
        exact (φ₀.smooth 1).differentiable one_ne_zero _ |>.hasDerivAt
      have hc := hφs.scomp s hsub
      convert hc using 1
      · funext t; rfl
      · rw [neg_smul, Complex.real_smul]
        push_cast
        ring
    have hexp1 := (Complex.hasDerivAt_exp _).comp s harg1
    have hexp2 := (Complex.hasDerivAt_exp _).comp s harg2
    have hprod := (hexp1.mul hexp2).mul hφ
    have hfn : (fun t : ℝ => Ψ t x) = fun t =>
        (Complex.exp (I * (thetaClass ω t₀ γ t : ℂ)) *
          Complex.exp (I * (pClass ω t₀ γ t : ℂ) * (x : ℂ))) * φ₀ (x - xClass ω t₀ γ t) := by
      funext t; exact displacedState_apply φ₀ _ _ _ x
    rw [hfn]
    convert hprod using 1
    · funext t; simp [Function.comp_def]
    · rw [hamiltonian_displacedState hω φ₀ hderiv (γ s) (thetaClass ω t₀ γ s)
        (pClass ω t₀ γ s) (xClass ω t₀ γ s) x, displacedState_apply]
      simp only [Function.comp_def, Pi.mul_apply]
      push_cast
      linear_combination
        -((ω : ℂ) * (pClass ω t₀ γ s : ℂ) * ((x : ℂ) - (xClass ω t₀ γ s : ℂ)) *
          Complex.exp (I * (thetaClass ω t₀ γ s : ℂ)) *
          Complex.exp (I * (pClass ω t₀ γ s : ℂ) * (x : ℂ)) *
          φ₀ (x - xClass ω t₀ γ s)) * Complex.I_sq
  have hcont_x : Continuous (xClass ω t₀ γ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_xClass t₀ hω hγ s).continuousAt
  have hcont_p : Continuous (pClass ω t₀ γ) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_pClass t₀ hω hγ s).continuousAt
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (τ - 1) (τ + 1)) hcont_x.continuousOn
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (τ - 1) (τ + 1)) hcont_p.continuousOn
  obtain ⟨Mγ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (τ - 1) (τ + 1)) hγ.continuousOn
  let M : ℝ := max 1 (max Mx (max Mp Mγ))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hdom_deriv : ∀ s ∈ Set.Icc (τ - 1) (τ + 1), ∀ x : ℝ,
      ‖-I * (H s (Ψ s)) x‖ ≤
        ((ω / 2 + M ^ 2 / 2 + ω ^ 2 * M ^ 2 / 2 + (ω ^ 2 * M + M) + ω * M + ω * M ^ 2) *
          ‖φ₀ 0‖ * Real.exp (ω * M ^ 2 / 2)) * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4)) := by
    intro s hs x
    have hx_le : |xClass ω t₀ γ s| ≤ M :=
      (Real.norm_eq_abs _ ▸ hMx s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hp_le : |pClass ω t₀ γ s| ≤ M :=
      (Real.norm_eq_abs _ ▸ hMp s hs).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hγ_le : |γ s| ≤ M :=
      (Real.norm_eq_abs _ ▸ hMγ s hs).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    rw [hamiltonian_displacedState hω φ₀ hderiv (γ s) (thetaClass ω t₀ γ s)
      (pClass ω t₀ γ s) (xClass ω t₀ γ s) x, norm_mul, norm_neg, Complex.norm_I, one_mul,
      norm_mul]
    have hψ_norm : ‖Ψ s x‖ ≤ ‖φ₀ 0‖ * Real.exp (ω * M ^ 2 / 2) * Real.exp (-ω * x ^ 2 / 4) := by
      rw [show Ψ s x = displacedState φ₀ _ _ _ x from rfl, displacedState_apply, norm_mul, norm_mul]
      have h1 : ‖Complex.exp (I * (thetaClass ω t₀ γ s : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (I * (pClass ω t₀ γ s : ℂ) * (x : ℂ))‖ = 1 := by
        have harg : I * (pClass ω t₀ γ s : ℂ) * (x : ℂ) = ((pClass ω t₀ γ s * x : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [h1, h2, one_mul, one_mul, hgauss, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have hsq : xClass ω t₀ γ s ^ 2 ≤ M ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hM_pos]; exact hx_le)
      have hquad : 0 ≤ (x - 2 * xClass ω t₀ γ s) ^ 2 := sq_nonneg _
      nlinarith
    have hcoef_norm :
        ‖(((ω / 2 + pClass ω t₀ γ s ^ 2 / 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2 / 2 : ℝ) : ℂ) +
          ((ω ^ 2 * xClass ω t₀ γ s - γ s : ℝ) : ℂ) * (x : ℂ) +
          I * ((ω * pClass ω t₀ γ s : ℝ) : ℂ) * ((x - xClass ω t₀ γ s : ℝ) : ℂ))‖ ≤
        (ω / 2 + M ^ 2 / 2 + ω ^ 2 * M ^ 2 / 2 + (ω ^ 2 * M + M) + ω * M + ω * M ^ 2) *
          (1 + |x|) := by
      have h1 := norm_add_le
        ((((ω / 2 + pClass ω t₀ γ s ^ 2 / 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2 / 2 : ℝ) : ℂ) +
          ((ω ^ 2 * xClass ω t₀ γ s - γ s : ℝ) : ℂ) * (x : ℂ)))
        (I * ((ω * pClass ω t₀ γ s : ℝ) : ℂ) * ((x - xClass ω t₀ γ s : ℝ) : ℂ))
      have h2 := norm_add_le
        (((ω / 2 + pClass ω t₀ γ s ^ 2 / 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2 / 2 : ℝ) : ℂ))
        (((ω ^ 2 * xClass ω t₀ γ s - γ s : ℝ) : ℂ) * (x : ℂ))
      have hA : ‖((ω / 2 + pClass ω t₀ γ s ^ 2 / 2 - ω ^ 2 * xClass ω t₀ γ s ^ 2 / 2 : ℝ) : ℂ)‖ ≤
          ω / 2 + M ^ 2 / 2 + ω ^ 2 * M ^ 2 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hx2 : xClass ω t₀ γ s ^ 2 ≤ M ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hM_pos]; exact hx_le)
        have hp2 : pClass ω t₀ γ s ^ 2 ≤ M ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hM_pos]; exact hp_le)
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (pClass ω t₀ γ s), sq_nonneg (xClass ω t₀ γ s)]
      have hB : ‖((ω ^ 2 * xClass ω t₀ γ s - γ s : ℝ) : ℂ) * (x : ℂ)‖ ≤
          (ω ^ 2 * M + M) * |x| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
        have : |ω ^ 2 * xClass ω t₀ γ s - γ s| ≤ |ω ^ 2 * xClass ω t₀ γ s| + |γ s| :=
          abs_sub _ _
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hω)] at this
        nlinarith [sq_pos_of_pos hω]
      have hC : ‖I * ((ω * pClass ω t₀ γ s : ℝ) : ℂ) * ((x - xClass ω t₀ γ s : ℝ) : ℂ)‖ ≤
          ω * M * |x| + ω * M ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hω]
        have hsub : |x - xClass ω t₀ γ s| ≤ |x| + M :=
          (abs_sub _ _).trans (by linarith)
        have hmul1 : ω * |pClass ω t₀ γ s| * |x - xClass ω t₀ γ s| ≤ ω * M * (|x| + M) := by
          gcongr
        nlinarith
      have hnn1 : 0 ≤ (ω / 2 + M ^ 2 / 2 + ω ^ 2 * M ^ 2 / 2 + ω * M ^ 2) * |x| := by positivity
      have hnn2 : 0 ≤ ω ^ 2 * M + M + ω * M := by positivity
      nlinarith
    have hmul := mul_le_mul hcoef_norm hψ_norm (norm_nonneg _) (by positivity)
    calc
      _ ≤ _ := hmul
      _ = _ := by ring
  let C_dom : ℝ := (ω / 2 + M ^ 2 / 2 + ω ^ 2 * M ^ 2 / 2 + (ω ^ 2 * M + M) + ω * M + ω * M ^ 2) *
    ‖φ₀ 0‖ * Real.exp (ω * M ^ 2 / 2)
  have hC_nn : 0 ≤ C_dom := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbound_int :
      Integrable (fun x : ℝ => (2 * C_dom * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4))) ^ 2)
        volume := by
    have h1 : Integrable (fun x : ℝ => (2 * C_dom) ^ 2 * ((2 + 8 / ω) * Real.exp (-ω * x ^ 2 / 4)))
        volume := by
      have hexp : Integrable (fun x : ℝ => Real.exp (-ω * x ^ 2 / 4)) volume :=
        (integrable_exp_neg_mul_sq (b := ω / 4) (by positivity)).congr
          (Eventually.of_forall fun x => by ring_nf)
      exact (hexp.const_mul (2 + 8 / ω)).const_mul ((2 * C_dom) ^ 2)
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hstep : ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4)) ^ 2 ≤
        (2 + 8 / ω) * Real.exp (-ω * x ^ 2 / 4) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have h2 : (1 + |x|) ^ 2 ≤ 2 + 2 * x ^ 2 := by
        rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 1)]
      have hexp_le : (2 + 2 * x ^ 2) * Real.exp (-(ω * x ^ 2 / 4)) ≤ 2 + 8 / ω := by
        have h3 : 1 + ω * x ^ 2 / 4 ≤ Real.exp (ω * x ^ 2 / 4) := by
          linarith [Real.add_one_le_exp (ω * x ^ 2 / 4)]
        have h4 : Real.exp (-(ω * x ^ 2 / 4)) = (Real.exp (ω * x ^ 2 / 4))⁻¹ := Real.exp_neg _
        rw [h4, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h5 : 2 + 2 * x ^ 2 ≤ (2 + 8 / ω) * (1 + ω * x ^ 2 / 4) := by
          have : (2 + 8 / ω) * (1 + ω * x ^ 2 / 4) = 2 + 8 / ω + (ω / 2 + 2) * x ^ 2 := by
            field_simp [hω.ne']; ring
          rw [this]
          nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hω, sq_nonneg x]
        have h6 : (2 + 8 / ω) * (1 + ω * x ^ 2 / 4) ≤ (2 + 8 / ω) * Real.exp (ω * x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have hsplit : Real.exp ((2 : ℕ) * (-ω * x ^ 2 / 4)) =
          Real.exp (-(ω * x ^ 2 / 4)) * Real.exp (-ω * x ^ 2 / 4) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hsplit, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hexp_le
    nlinarith [sq_nonneg (2 * C_dom)]
  have htend_int : Tendsto
      (fun h : ℝ => ∫ x : ℝ, ‖h⁻¹ • (Ψ (τ + h) x - Ψ τ x) - (-I * (H τ (Ψ τ)) x)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 : 𝓝 (0 : ℝ) = 𝓝 (∫ _ : ℝ, (0 : ℝ)) := by rw [integral_zero]
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * C_dom * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4))) ^ 2) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun h => ?_
      have h1 := (Ψ (τ + h)).continuous
      have h2 := (Ψ τ).continuous
      have h3 := (H τ (Ψ τ)).continuous
      have hcont : Continuous (fun x : ℝ =>
          ‖h⁻¹ • (Ψ (τ + h) x - Ψ τ x) - (-I * (H τ (Ψ τ)) x)‖ ^ 2) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
      filter_upwards [hmem, self_mem_nhdsWithin] with h hh hne
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hmvt : ‖h⁻¹ • (Ψ (τ + h) x - Ψ τ x)‖ ≤
          C_dom * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4)) := by
        have hsub : Set.uIcc τ (τ + h) ⊆ Set.Icc (τ - 1) (τ + 1) := by
          intro s hs
          rw [Set.mem_uIcc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
        have hdiff_on : ∀ s ∈ Set.uIcc τ (τ + h),
            HasDerivWithinAt (fun t => Ψ t x) (-I * (H s (Ψ s)) x) (Set.uIcc τ (τ + h)) s :=
          fun s _ => (hpt s x).hasDerivWithinAt
        have hbound_s : ∀ s ∈ Set.uIcc τ (τ + h),
            ‖-I * (H s (Ψ s)) x‖ ≤ C_dom * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4)) :=
          fun s hs => hdom_deriv s (hsub hs) x
        have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          hdiff_on hbound_s (convex_uIcc τ (τ + h)) Set.left_mem_uIcc Set.right_mem_uIcc
        rw [norm_smul, Real.norm_eq_abs, abs_inv]
        have hne' : (0 : ℝ) < |h| := abs_pos.mpr hne
        rw [← div_eq_inv_mul, div_le_iff₀ hne']
        simpa [add_sub_cancel_left] using hlip
      have htau : ‖-I * (H τ (Ψ τ)) x‖ ≤ C_dom * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4)) :=
        hdom_deriv τ ⟨by linarith, by linarith⟩ x
      have htri : ‖h⁻¹ • (Ψ (τ + h) x - Ψ τ x) - (-I * (H τ (Ψ τ)) x)‖ ≤
          2 * C_dom * ((1 + |x|) * Real.exp (-ω * x ^ 2 / 4)) :=
        (norm_sub_le _ _).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    · filter_upwards with x
      have hlim := hasDerivAt_iff_tendsto_slope_zero.mp (hpt τ x)
      have hlim2 : Tendsto
          (fun h : ℝ => ‖h⁻¹ • (Ψ (τ + h) x - Ψ τ x) - (-I * (H τ (Ψ τ)) x)‖ ^ 2)
          (𝓝[≠] 0) (𝓝 0) := by
        have hc := ((hlim.sub_const (-I * (H τ (Ψ τ)) x)).norm).pow 2
        simpa [sub_self] using hc
      exact hlim2
  filter_upwards [htend_int.eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with h hh
  rw [dist_eq_norm]
  have hnorm_sq : ‖h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume) -
      (-I • H τ (Ψ τ)).toLp 2 volume‖ ^ 2 =
      ∫ x : ℝ, ‖h⁻¹ • (Ψ (τ + h) x - Ψ τ x) - (-I * (H τ (Ψ τ)) x)‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume))
      ((-I • H τ (Ψ τ)).toLp 2 volume),
      Lp.coeFn_smul h⁻¹ ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume),
      Lp.coeFn_sub ((Ψ (τ + h)).toLp 2 volume) ((Ψ τ).toLp 2 volume),
      (Ψ (τ + h)).coeFn_toLp 2 volume, (Ψ τ).coeFn_toLp 2 volume,
      (-I • H τ (Ψ τ)).coeFn_toLp 2 volume] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
    simp [smul_apply]
  have hlt : ‖h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume) -
      (-I • H τ (Ψ τ)).toLp 2 volume‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq]; exact hh
  nlinarith [norm_nonneg (h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume) -
    (-I • H τ (Ψ τ)).toLp 2 volume)]

/-! ### Gaussian overlap and double-integral identities -/

private lemma gaussian_overlap_integral {ω : ℝ} (hω : 0 < ω) (φ₀ : SchwartzMap ℝ ℂ)
    (hgauss : ∀ x : ℝ, φ₀ x = φ₀ 0 * (Real.exp (-ω * x ^ 2 / 2) : ℂ))
    (hNorm : ‖φ₀.toLp 2 volume‖ = 1) (θ p xc : ℝ) :
    inner ℂ (φ₀.toLp 2 volume) ((displacedState φ₀ θ p xc).toLp 2 volume) =
      Complex.exp (I * (θ : ℂ)) *
        Complex.exp (-((ω * xc ^ 2 / 4 + p ^ 2 / (4 * ω) : ℝ) : ℂ) +
          I * ((p * xc / 2 : ℝ) : ℂ)) := by
  have hnorm0 := ground_state_norm_sq_zero hω φ₀ hgauss hNorm
  rw [L2.inner_def]
  have hcongr : (∫ x : ℝ, inner ℂ (φ₀.toLp 2 volume x)
      ((displacedState φ₀ θ p xc).toLp 2 volume x)) =
      (Complex.exp (I * (θ : ℂ)) * ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((ω * xc ^ 2 / 4 : ℝ) : ℂ) + I * ((p * xc / 2 : ℝ) : ℂ))) *
      ∫ y : ℝ, Complex.exp (I * (p : ℂ) * (y : ℂ)) * Complex.exp (-(ω : ℂ) * (y : ℂ) ^ 2) := by
    have h1 : (∫ x : ℝ, inner ℂ (φ₀.toLp 2 volume x)
        ((displacedState φ₀ θ p xc).toLp 2 volume x)) =
        ∫ x : ℝ, (Complex.exp (I * (θ : ℂ)) * ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((ω * xc ^ 2 / 4 : ℝ) : ℂ) + I * ((p * xc / 2 : ℝ) : ℂ))) *
          (Complex.exp (I * (p : ℂ) * ((x - xc / 2 : ℝ) : ℂ)) *
            Complex.exp (-(ω : ℂ) * ((x - xc / 2 : ℝ) : ℂ) ^ 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [φ₀.coeFn_toLp 2 volume,
        (displacedState φ₀ θ p xc).coeFn_toLp 2 volume] with x hx1 hx2
      rw [hx1, hx2, displacedState_apply, hgauss x, hgauss (x - xc),
        RCLike.inner_apply, starRingEnd_apply, star_mul', star_def, Complex.conj_ofReal]
      have hconj : starRingEnd ℂ (φ₀ 0) * φ₀ 0 = ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_exp, Complex.ofReal_exp]
      have hreord :
          Complex.exp (I * (θ : ℂ)) * Complex.exp (I * (p : ℂ) * (x : ℂ)) *
            (φ₀ 0 * Complex.exp (((-ω * (x - xc) ^ 2 / 2 : ℝ) : ℂ))) *
            (starRingEnd ℂ (φ₀ 0) * Complex.exp (((-ω * x ^ 2 / 2 : ℝ) : ℂ))) =
          Complex.exp (I * (θ : ℂ)) * (starRingEnd ℂ (φ₀ 0) * φ₀ 0) *
            (Complex.exp (I * (p : ℂ) * (x : ℂ)) *
              Complex.exp (((-ω * (x - xc) ^ 2 / 2 : ℝ) : ℂ)) *
              Complex.exp (((-ω * x ^ 2 / 2 : ℝ) : ℂ))) := by ring
      rw [hreord, hconj, ← Complex.exp_add, ← Complex.exp_add]
      have hrhs : Complex.exp (I * (θ : ℂ)) * ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((ω * xc ^ 2 / 4 : ℝ) : ℂ) + I * ((p * xc / 2 : ℝ) : ℂ)) *
          (Complex.exp (I * (p : ℂ) * ((x - xc / 2 : ℝ) : ℂ)) *
            Complex.exp (-(ω : ℂ) * ((x - xc / 2 : ℝ) : ℂ) ^ 2)) =
          Complex.exp (I * (θ : ℂ)) * ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((ω * xc ^ 2 / 4 : ℝ) : ℂ) + I * ((p * xc / 2 : ℝ) : ℂ) +
            I * (p : ℂ) * ((x - xc / 2 : ℝ) : ℂ) +
            -(ω : ℂ) * ((x - xc / 2 : ℝ) : ℂ) ^ 2) := by
        rw [← Complex.exp_add, mul_assoc (Complex.exp (I * (θ : ℂ)) * ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ)),
          ← Complex.exp_add]
        congr 2; ring
      rw [hrhs]
      congr 2
      push_cast
      ring
    rw [h1, integral_const_mul,
      integral_sub_right_eq_self
        (fun y : ℝ => Complex.exp (I * (p : ℂ) * (y : ℂ)) *
          Complex.exp (-(ω : ℂ) * (y : ℂ) ^ 2)) (xc / 2)]
  rw [hcongr, fourierIntegral_gaussian (by simpa using hω : 0 < (ω : ℂ).re)]
  have hcpow : ((Real.pi : ℂ) / (ω : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / ω) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_div,
      Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hω.le)]
    push_cast; rfl
  rw [hcpow]
  have hnorm_c : ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * ((Real.sqrt (Real.pi / ω) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hnorm0, Complex.ofReal_one]
  calc
    Complex.exp (I * (θ : ℂ)) * ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((ω * xc ^ 2 / 4 : ℝ) : ℂ) + I * ((p * xc / 2 : ℝ) : ℂ)) *
        (((Real.sqrt (Real.pi / ω) : ℝ) : ℂ) * Complex.exp (-(p : ℂ) ^ 2 / (4 * (ω : ℂ))))
        = Complex.exp (I * (θ : ℂ)) *
          (((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * ((Real.sqrt (Real.pi / ω) : ℝ) : ℂ)) *
          (Complex.exp (-((ω * xc ^ 2 / 4 : ℝ) : ℂ) + I * ((p * xc / 2 : ℝ) : ℂ)) *
            Complex.exp (-(p : ℂ) ^ 2 / (4 * (ω : ℂ)))) := by ring
    _ = Complex.exp (I * (θ : ℂ)) *
        Complex.exp (-((ω * xc ^ 2 / 4 + p ^ 2 / (4 * ω) : ℝ) : ℂ) +
          I * ((p * xc / 2 : ℝ) : ℂ)) := by
        rw [hnorm_c, mul_one, ← Complex.exp_add]
        congr 2
        push_cast
        ring

private lemma gamma_hat_eq {ω t₀ t₁ : ℝ} (hTimes : t₀ ≤ t₁) {γ : ℝ → ℝ}
    (hContinuousForce : Continuous γ) (hSupport : ∀ t : ℝ, t ∉ Set.Icc t₀ t₁ → γ t = 0) :
    (∫ t : ℝ, Complex.exp (-I * (ω * t : ℝ)) * (γ t : ℂ)) =
      ((cInt ω t₀ γ t₁ : ℂ) - I * (sInt ω t₀ γ t₁ : ℂ)) := by
  have hsupp : (∫ t : ℝ, Complex.exp (-I * (ω * t : ℝ)) * (γ t : ℂ)) =
      ∫ t in t₀..t₁, Complex.exp (-I * (ω * t : ℝ)) * (γ t : ℂ) := by
    rw [intervalIntegral.integral_of_le hTimes]
    have hIoc : (∫ t in Set.Ioc t₀ t₁, Complex.exp (-I * (ω * t : ℝ)) * (γ t : ℂ)) =
        ∫ t in Set.Icc t₀ t₁, Complex.exp (-I * (ω * t : ℝ)) * (γ t : ℂ) :=
      setIntegral_congr_set Ioc_ae_eq_Icc
    rw [hIoc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc t₀ t₁
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, hSupport t ht]
  rw [hsupp]
  have hde : (fun t : ℝ => Complex.exp (-I * (ω * t : ℝ)) * (γ t : ℂ)) =
      fun t => ((Real.cos (ω * t) * γ t : ℝ) : ℂ) - I * ((Real.sin (ω * t) * γ t : ℝ) : ℂ) := by
    funext t
    have harg : -I * ((ω * t : ℝ) : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hi1 : IntervalIntegrable (fun t : ℝ => ((Real.cos (ω * t) * γ t : ℝ) : ℂ))
      volume t₀ t₁ := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => I * ((Real.sin (ω * t) * γ t : ℝ) : ℂ))
      volume t₀ t₁ := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hde, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  rfl

private lemma double_integral_kernel {ω t₀ t₁ : ℝ} (hω : 0 < ω) (hTimes : t₀ ≤ t₁) {γ : ℝ → ℝ}
    (hContinuousForce : Continuous γ) (hSupport : ∀ t : ℝ, t ∉ Set.Icc t₀ t₁ → γ t = 0) :
    (∫ t : ℝ, ∫ s : ℝ, Complex.exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) =
      ((cInt ω t₀ γ t₁ ^ 2 + sInt ω t₀ γ t₁ ^ 2 : ℝ) : ℂ) -
        I * ((2 * ω * ∫ t in t₀..t₁, γ t * xClass ω t₀ γ t : ℝ) : ℂ) := by
  have hinner : ∀ t : ℝ,
      (∫ s : ℝ, Complex.exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) =
      ((γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ + Real.sin (ω * t) * sInt ω t₀ γ t₁) : ℝ) : ℂ) -
      I * ((γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s : ℝ) : ℂ) := by
    intro t
    have hsupp : (∫ s : ℝ, Complex.exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) =
        ∫ s in t₀..t₁, Complex.exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ) := by
      rw [intervalIntegral.integral_of_le hTimes,
        setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Set.Icc t₀ t₁
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs, hSupport s hs]
    rw [hsupp]
    have hde : (fun s : ℝ => Complex.exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) =
        fun s => ((γ t * (Real.cos (ω * t) * (Real.cos (ω * s) * γ s) +
            Real.sin (ω * t) * (Real.sin (ω * s) * γ s)) : ℝ) : ℂ) -
          I * ((γ t * (Real.sin (ω * |t - s|) * γ s) : ℝ) : ℂ) := by
      funext s
      have harg : -I * ((ω * |t - s| : ℝ) : ℂ) = ((-(ω * |t - s|) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos_abs : Real.cos (ω * |t - s|) = Real.cos (ω * t) * Real.cos (ω * s) +
          Real.sin (ω * t) * Real.sin (ω * s) := by
        rcases le_total s t with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_sub, Real.cos_sub]
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, mul_sub, Real.cos_sub]; ring
      rw [hcos_abs]
      push_cast
      ring
    have hcont1 : Continuous (fun s : ℝ => Real.cos (ω * s) * γ s) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hContinuousForce
    have hcont2 : Continuous (fun s : ℝ => Real.sin (ω * s) * γ s) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hContinuousForce
    have hcont3 : Continuous (fun s : ℝ => Real.sin (ω * |t - s|) * γ s) :=
      (Real.continuous_sin.comp (continuous_const.mul
        (continuous_abs.comp (continuous_const.sub continuous_id)))).mul hContinuousForce
    have hi_a : IntervalIntegrable
        (fun s : ℝ => ((γ t * (Real.cos (ω * t) * (Real.cos (ω * s) * γ s) +
          Real.sin (ω * t) * (Real.sin (ω * s) * γ s)) : ℝ) : ℂ)) volume t₀ t₁ :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_b : IntervalIntegrable
        (fun s : ℝ => I * ((γ t * (Real.sin (ω * |t - s|) * γ s) : ℝ) : ℂ)) volume t₀ t₁ :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_c1 : IntervalIntegrable (fun s : ℝ => Real.cos (ω * t) * (Real.cos (ω * s) * γ s))
        volume t₀ t₁ := (continuous_const.mul hcont1).intervalIntegrable _ _
    have hi_c2 : IntervalIntegrable (fun s : ℝ => Real.sin (ω * t) * (Real.sin (ω * s) * γ s))
        volume t₀ t₁ := (continuous_const.mul hcont2).intervalIntegrable _ _
    rw [hde, intervalIntegral.integral_sub hi_a hi_b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_c1 hi_c2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  simp_rw [hinner]
  have houter_supp :
      (∫ t : ℝ,
        (((γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ + Real.sin (ω * t) * sInt ω t₀ γ t₁) : ℝ) : ℂ) -
        I * ((γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s : ℝ) : ℂ))) =
      ∫ t in t₀..t₁,
        (((γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ + Real.sin (ω * t) * sInt ω t₀ γ t₁) : ℝ) : ℂ) -
        I * ((γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le hTimes,
      setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Icc t₀ t₁
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht, hSupport t ht]
  rw [houter_supp]
  have hcont_r : Continuous (fun t : ℝ =>
      γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ + Real.sin (ω * t) * sInt ω t₀ γ t₁)) :=
    hContinuousForce.mul
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hcont_i_inner : Continuous (fun t : ℝ => ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ t₀ t₁
    exact (Real.continuous_sin.comp (continuous_const.mul
      (continuous_abs.comp (continuous_fst.sub continuous_snd)))).mul
      (hContinuousForce.comp continuous_snd)
  have hcont_i : Continuous (fun t : ℝ => γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s) :=
    hContinuousForce.mul hcont_i_inner
  have hi_r : IntervalIntegrable
      (fun t : ℝ => ((γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ +
        Real.sin (ω * t) * sInt ω t₀ γ t₁) : ℝ) : ℂ)) volume t₀ t₁ :=
    (Complex.continuous_ofReal.comp hcont_r).intervalIntegrable _ _
  have hi_i : IntervalIntegrable
      (fun t : ℝ => I * ((γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s : ℝ) : ℂ))
      volume t₀ t₁ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hcont_i)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi_r hi_i,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hreal_part :
      (∫ t in t₀..t₁,
        γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ + Real.sin (ω * t) * sInt ω t₀ γ t₁)) =
      cInt ω t₀ γ t₁ ^ 2 + sInt ω t₀ γ t₁ ^ 2 := by
    have hsplit : (fun t : ℝ =>
        γ t * (Real.cos (ω * t) * cInt ω t₀ γ t₁ + Real.sin (ω * t) * sInt ω t₀ γ t₁)) =
        fun t => cInt ω t₀ γ t₁ * (Real.cos (ω * t) * γ t) +
          sInt ω t₀ γ t₁ * (Real.sin (ω * t) * γ t) := by
      funext t; ring
    have hi_p1 : IntervalIntegrable (fun t : ℝ => cInt ω t₀ γ t₁ * (Real.cos (ω * t) * γ t))
        volume t₀ t₁ := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_p2 : IntervalIntegrable (fun t : ℝ => sInt ω t₀ γ t₁ * (Real.sin (ω * t) * γ t))
        volume t₀ t₁ := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add hi_p1 hi_p2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [cInt, sInt]
    ring
  have himag_part :
      (∫ t in t₀..t₁, γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s) =
      2 * ω * ∫ t in t₀..t₁, γ t * xClass ω t₀ γ t := by
    have hsplit : ∀ t ∈ Set.uIcc t₀ t₁,
        (∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s) =
        (∫ s in t₀..t, Real.sin (ω * (t - s)) * γ s) +
        (∫ s in t..t₁, Real.sin (ω * (s - t)) * γ s) := by
      intro t ht
      rw [Set.uIcc_of_le hTimes] at ht
      have hcont_s : Continuous (fun s : ℝ => Real.sin (ω * |t - s|) * γ s) :=
        (Real.continuous_sin.comp (continuous_const.mul
          (continuous_abs.comp (continuous_const.sub continuous_id)))).mul hContinuousForce
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.intervalIntegrable t₀ t) (hcont_s.intervalIntegrable t t₁)]
      congr 1
      · refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.1] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      · refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.2] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
    have h1 : (∫ t in t₀..t₁, γ t * ∫ s in t₀..t₁, Real.sin (ω * |t - s|) * γ s) =
        (∫ t in t₀..t₁, γ t * ∫ s in t₀..t, Real.sin (ω * (t - s)) * γ s) +
        (∫ t in t₀..t₁, γ t * ∫ s in t..t₁, Real.sin (ω * (s - t)) * γ s) := by
      have hc1 : Continuous (fun t : ℝ => γ t * ∫ s in t₀..t, Real.sin (ω * (t - s)) * γ s) := by
        have hEq : ∀ t : ℝ, (∫ s in t₀..t, Real.sin (ω * (t - s)) * γ s) =
            ω * xClass ω t₀ γ t := by
          intro t; rw [xClass_eq_integral hω hContinuousForce t]; field_simp [hω.ne']
        simp_rw [hEq]
        exact hContinuousForce.mul (continuous_const.mul
          (continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_xClass t₀ hω hContinuousForce t).continuousAt))
      have hc2 : Continuous (fun t : ℝ => γ t * ∫ s in t..t₁, Real.sin (ω * (s - t)) * γ s) := by
        have hEq : ∀ t : ℝ, (∫ s in t..t₁, Real.sin (ω * (s - t)) * γ s) =
            Real.cos (ω * t) * (sInt ω t₀ γ t₁ - sInt ω t₀ γ t) -
              Real.sin (ω * t) * (cInt ω t₀ γ t₁ - cInt ω t₀ γ t) := by
          intro t
          have hf : (fun s => Real.sin (ω * (s - t)) * γ s) =
              fun s => Real.cos (ω * t) * (Real.sin (ω * s) * γ s) -
                Real.sin (ω * t) * (Real.cos (ω * s) * γ s) := by
            funext s; rw [mul_sub, Real.sin_sub]; ring
          have hi_s1 : IntervalIntegrable (fun s => Real.cos (ω * t) * (Real.sin (ω * s) * γ s))
              volume t t₁ := (by fun_prop : Continuous _).intervalIntegrable _ _
          have hi_s2 : IntervalIntegrable (fun s => Real.sin (ω * t) * (Real.cos (ω * s) * γ s))
              volume t t₁ := (by fun_prop : Continuous _).intervalIntegrable _ _
          rw [hf, intervalIntegral.integral_sub hi_s1 hi_s2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hcont_sin : Continuous (fun s : ℝ => Real.sin (ω * s) * γ s) := by fun_prop
          have hcont_cos : Continuous (fun s : ℝ => Real.cos (ω * s) * γ s) := by fun_prop
          have hs_adj := intervalIntegral.integral_add_adjacent_intervals
            (hcont_sin.intervalIntegrable (μ := volume) t₀ t)
            (hcont_sin.intervalIntegrable (μ := volume) t t₁)
          have hc_adj := intervalIntegral.integral_add_adjacent_intervals
            (hcont_cos.intervalIntegrable (μ := volume) t₀ t)
            (hcont_cos.intervalIntegrable (μ := volume) t t₁)
          simp only [cInt, sInt]
          linear_combination Real.cos (ω * t) * hs_adj - Real.sin (ω * t) * hc_adj
        simp_rw [hEq]
        exact hContinuousForce.mul
          (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            (continuous_const.sub (continuous_iff_continuousAt.mpr fun t =>
              (hasDerivAt_sInt ω t₀ hContinuousForce t).continuousAt))).sub
            ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
              (continuous_const.sub (continuous_iff_continuousAt.mpr fun t =>
                (hasDerivAt_cInt ω t₀ hContinuousForce t).continuousAt))))
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [hsplit t ht]; ring
    have hsymm : (∫ t in t₀..t₁, γ t * ∫ s in t..t₁, Real.sin (ω * (s - t)) * γ s) =
        ∫ s in t₀..t₁, γ s * ∫ t in t₀..s, Real.sin (ω * (s - t)) * γ t := by
      let F : ℝ × ℝ → ℝ := fun p =>
        if p.1 ≤ p.2 then γ p.1 * γ p.2 * Real.sin (ω * (p.2 - p.1)) else 0
      have hF_int : IntegrableOn F (Set.Ioc t₀ t₁ ×ˢ Set.Ioc t₀ t₁) volume := by
        have hcont_g : Continuous (fun p : ℝ × ℝ => γ p.1 * γ p.2 * Real.sin (ω * (p.2 - p.1))) :=
          ((hContinuousForce.comp continuous_fst).mul (hContinuousForce.comp continuous_snd)).mul
            (Real.continuous_sin.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))
        have hsub : Set.Ioc t₀ t₁ ×ˢ Set.Ioc t₀ t₁ ⊆ Set.Icc t₀ t₁ ×ˢ Set.Icc t₀ t₁ :=
          Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
        have hdom' : IntegrableOn (fun p : ℝ × ℝ => γ p.1 * γ p.2 * Real.sin (ω * (p.2 - p.1)))
            (Set.Ioc t₀ t₁ ×ˢ Set.Ioc t₀ t₁) volume :=
          (hcont_g.continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
        have hmeas : AEStronglyMeasurable F (volume.restrict (Set.Ioc t₀ t₁ ×ˢ Set.Ioc t₀ t₁)) :=
          (hcont_g.aestronglyMeasurable.indicator
            (measurableSet_le measurable_fst measurable_snd)).congr
            (Eventually.of_forall fun p => by simp [F, Set.indicator])
        refine hdom'.norm.mono' hmeas (Eventually.of_forall fun p => ?_)
        by_cases hp : p.1 ≤ p.2
        · simp [F, hp]
        · simp only [F, hp, ↓reduceIte, norm_zero]
          exact norm_nonneg _
      have hF_int' : Integrable (Function.uncurry (fun t s => F (t, s)))
          ((volume.restrict (Set.Ioc t₀ t₁)).prod (volume.restrict (Set.Ioc t₀ t₁))) := by
        rw [Measure.prod_restrict]
        exact hF_int
      have hswap := MeasureTheory.integral_integral_swap hF_int'
      have hL : (∫ t in t₀..t₁, γ t * ∫ s in t..t₁, Real.sin (ω * (s - t)) * γ s) =
          ∫ t in Set.Ioc t₀ t₁, ∫ s in Set.Ioc t₀ t₁, F (t, s) := by
        rw [intervalIntegral.integral_of_le hTimes]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [intervalIntegral.integral_of_le ht.2, ← integral_const_mul]
        have hsplit_s : (fun s => F (t, s)) =
            Set.indicator (Set.Ici t) (fun s => γ t * (Real.sin (ω * (s - t)) * γ s)) := by
          funext s; simp only [F, Set.indicator, Set.mem_Ici]; split_ifs <;> ring
        rw [hsplit_s, setIntegral_indicator measurableSet_Ici,
          show Set.Ioc t₀ t₁ ∩ Set.Ici t = Set.Icc t t₁ by
            ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
            exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩,
              fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le ht.1 h1, h2⟩, h1⟩⟩]
        exact setIntegral_congr_set Ioc_ae_eq_Icc
      have hR : (∫ s in t₀..t₁, γ s * ∫ t in t₀..s, Real.sin (ω * (s - t)) * γ t) =
          ∫ s in Set.Ioc t₀ t₁, ∫ t in Set.Ioc t₀ t₁, F (t, s) := by
        rw [intervalIntegral.integral_of_le hTimes]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul]
        have hsplit_t : (fun t => F (t, s)) =
            Set.indicator (Set.Iic s) (fun t => γ s * (Real.sin (ω * (s - t)) * γ t)) := by
          funext t; simp only [F, Set.indicator, Set.mem_Iic]; split_ifs <;> ring
        rw [hsplit_t, setIntegral_indicator measurableSet_Iic,
          show Set.Ioc t₀ t₁ ∩ Set.Iic s = Set.Ioc t₀ s by
            ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩]
      rw [hL, hR, hswap]
    rw [h1, hsymm]
    have hmul : (∫ t in t₀..t₁, γ t * ∫ s in t₀..t, Real.sin (ω * (t - s)) * γ s) =
        ω * ∫ t in t₀..t₁, γ t * xClass ω t₀ γ t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [xClass_eq_integral hω hContinuousForce t]
      field_simp [hω.ne']
    rw [hmul]
    ring
  rw [hreal_part, himag_part]

/-! ### Main Theorem -/

set_option linter.unusedVariables false in
/-- In units `ℏ = m = 1`, let `ω > 0` and let the continuous real force `γ` vanish outside
the finite interval `[t₀, t₁]`, with `t₀ ≤ t₁`. On the Schwartz core in `L²(ℝ)`, position is
`q f x = x * f x`, and the ladder operators are `a = (ω q + d/dx) / √(2ω)` and
`a† = (ω q - d/dx) / √(2ω)`. Thus `q = (a + a†) / √(2ω)` and
`H₀ = ω (a† a + 1/2) = -(1/2) d²/dx² + (ω²/2) q²`.
Let `φ₀` be normalized and annihilated by `a`, hence the ground state of energy `ω / 2`.
Let `U(t,s)` be the unitary propagator for `H(t) = H₀ - γ(t) q`.

The propagator is specified by identity and composition, strong continuity, and the weak
Schrödinger equation tested against every Schwartz function. These are the standard propagator
conditions; the unbounded operators act on the Schwartz core, rather than on all of `L²(ℝ)`.
The complex inner product is conjugate-linear in its first argument.

Removing the free ground-state phase gives the double-integral exponential below. Its modulus
is `exp (-‖γ̂(ω)‖² / (4ω)) ≤ 1`, where `γ̂(ω) = ∫ t, exp (-iωt) γ(t)`, and the survival
probability is `exp (-‖γ̂(ω)‖² / (2ω))`.

Sources: R. P. Feynman, *Mathematical Formulation of the Quantum Theory of Electromagnetic
Interaction*, Physical Review 80 (1950), 440–457, Section 3, equations (13)–(15) and footnote 8,
doi:10.1103/PhysRev.80.440; R. P. Feynman, *Space-Time Approach to Non-Relativistic Quantum
Mechanics*, Reviews of Modern Physics 20 (1948), 367–387, doi:10.1103/RevModPhys.20.367;
M. Srednicki, *Quantum Field Theory* (2007), Chapter 7, equations (7.1)–(7.3), (7.9)–(7.11),
and (7.14), doi:10.1017/CBO9780511813917. -/
public theorem forced_harmonic_oscillator_vacuum_persistence
    (ω t₀ t₁ : ℝ) (hω : 0 < ω) (hTimes : t₀ ≤ t₁)
    (γ : ℝ → ℝ) (hContinuousForce : Continuous γ)
    (hSupport : ∀ t : ℝ, t ∉ Set.Icc t₀ t₁ → γ t = 0)
    (φ₀ : SchwartzMap ℝ ℂ) (hNormalized : ‖φ₀.toLp 2 volume‖ = 1)
    (U : ℝ → ℝ → Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 volume)
    (hIdentity : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ), U s s ψ = ψ)
    (hComposition : ∀ r s t : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      U t s (U s r ψ) = U t r ψ)
    (hStrongContinuous : ∀ s : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      Continuous (fun t : ℝ => U t s ψ)) :
    let q : SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
    let D := SchwartzMap.derivCLM ℂ ℂ
    let a := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q + D)
    let ad := ((Real.sqrt (2 * ω) : ℂ)⁻¹) • ((ω : ℂ) • q - D)
    let H₀ := (ω : ℂ) • (ad ∘L a + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _)
    let H := fun t : ℝ => H₀ - (γ t : ℂ) • q
    ∀ (hGround : a φ₀ = 0)
      (hEvolution : ∀ s t : ℝ, ∀ f : SchwartzMap ℝ ℂ,
        ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
        HasDerivAt (fun τ : ℝ => inner ℂ (f.toLp 2 volume) (U τ s ψ))
          (-I * inner ℂ ((H t f).toLp 2 volume) (U t s ψ)) t),
    let amplitude := inner ℂ (φ₀.toLp 2 volume) (U t₁ t₀ (φ₀.toLp 2 volume))
    let vacuum := exp (I * (ω * (t₁ - t₀) / 2 : ℝ)) * amplitude
    let γhat := ∫ t : ℝ, exp (-I * (ω * t : ℝ)) * (γ t : ℂ)
    vacuum = exp (-(1 / (4 * ω) : ℝ) *
      ∫ t : ℝ, ∫ s : ℝ, exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) ∧
    ‖vacuum‖ = Real.exp (-(‖γhat‖ ^ 2) / (4 * ω)) ∧
    ‖vacuum‖ ≤ 1 ∧
    ‖amplitude‖ ^ 2 = Real.exp (-(‖γhat‖ ^ 2) / (2 * ω)) := by
  intro q D a ad H₀ H hGround hEvolution amplitude vacuum γhat
  have _ := hComposition
  have hderiv := ground_state_deriv_eq hω φ₀ hGround
  have hgauss := ground_state_eq_gaussian hω φ₀ hderiv
  let Ψ : ℝ → SchwartzMap ℝ ℂ := fun t =>
    displacedState φ₀ (thetaClass ω t₀ γ t) (pClass ω t₀ γ t) (xClass ω t₀ γ t)
  let g : ℝ → ℂ := fun τ => inner ℂ ((Ψ τ).toLp 2 volume) (U τ t₀ (φ₀.toLp 2 volume))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := by
    intro τ
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hL2 := L2_hasDerivAt_displaced t₀ hω hContinuousForce φ₀ hderiv hgauss τ
    have hU_cont : Tendsto (fun h : ℝ => U (τ + h) t₀ (φ₀.toLp 2 volume))
        (𝓝[≠] 0) (𝓝 (U τ t₀ (φ₀.toLp 2 volume))) := by
      have hc : Continuous (fun h : ℝ => U (τ + h) t₀ (φ₀.toLp 2 volume)) :=
        (hStrongContinuous t₀ (φ₀.toLp 2 volume)).comp (continuous_const.add continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun h : ℝ =>
        inner ℂ (h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume))
          (U (τ + h) t₀ (φ₀.toLp 2 volume)))
        (𝓝[≠] 0)
        (𝓝 (inner ℂ ((-I • H τ (Ψ τ)).toLp 2 volume) (U τ t₀ (φ₀.toLp 2 volume)))) :=
      (continuous_inner.continuousAt.tendsto).comp (hL2.prodMk_nhds hU_cont)
    have hterm2 := hasDerivAt_iff_tendsto_slope_zero.mp
      (hEvolution t₀ τ (Ψ τ) (φ₀.toLp 2 volume))
    have hsum := hterm1.add hterm2
    have hlim0 :
        inner ℂ ((-I • H τ (Ψ τ)).toLp 2 volume) (U τ t₀ (φ₀.toLp 2 volume)) +
          -I * inner ℂ ((H τ (Ψ τ)).toLp 2 volume) (U τ t₀ (φ₀.toLp 2 volume)) = 0 := by
      have hsmul : (-I • H τ (Ψ τ)).toLp 2 volume = (-I) • ((H τ (Ψ τ)).toLp 2 volume) := by
        ext1
        filter_upwards [(-I • H τ (Ψ τ)).coeFn_toLp 2 volume,
          Lp.coeFn_smul (-I) ((H τ (Ψ τ)).toLp 2 volume),
          (H τ (Ψ τ)).coeFn_toLp 2 volume] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_apply]
      rw [hsmul, inner_smul_left, map_neg, Complex.conj_I]
      ring
    rw [hlim0] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [g, Complex.real_smul]
    have hsmul_r : h⁻¹ • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume) =
        ((h⁻¹ : ℝ) : ℂ) • ((Ψ (τ + h)).toLp 2 volume - (Ψ τ).toLp 2 volume) :=
      (algebraMap_smul ℂ h⁻¹ _).symm
    rw [hsmul_r, inner_smul_left, inner_sub_left, Complex.conj_ofReal]
    ring
  have hg_const : g t₁ = g t₀ :=
    is_const_of_deriv_eq_zero (fun τ => (hg_deriv τ).differentiableAt)
      (fun τ => (hg_deriv τ).deriv) t₁ t₀
  have hΨ_t0 : Ψ t₀ = φ₀ := by
    ext x
    simp only [Ψ, displacedState_apply, thetaClass, pClass, xClass, cInt, sInt,
      sub_self, mul_zero, zero_div, intervalIntegral.integral_same, sub_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul]
    simp
  have hg_t0 : g t₀ = 1 := by
    simp only [g, hΨ_t0, hIdentity t₀]
    rw [inner_self_eq_norm_sq_to_K, hNormalized]
    simp
  have hU_eq : U t₁ t₀ (φ₀.toLp 2 volume) = (Ψ t₁).toLp 2 volume := by
    have hnorm1 : ‖(Ψ t₁).toLp 2 volume‖ = 1 := by
      rw [displacedState_norm_toLp, hNormalized]
    have hnorm2 : ‖U t₁ t₀ (φ₀.toLp 2 volume)‖ = 1 := by
      rw [(U t₁ t₀).norm_map, hNormalized]
    have hdiff_sq : ‖(Ψ t₁).toLp 2 volume - U t₁ t₀ (φ₀.toLp 2 volume)‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hnorm1, hnorm2]
      have hre : RCLike.re (inner ℂ ((Ψ t₁).toLp 2 volume) (U t₁ t₀ (φ₀.toLp 2 volume))) = 1 := by
        change (g t₁).re = 1
        rw [hg_const, hg_t0]
        simp
      rw [hre]
      norm_num
    have hdiff0 : (Ψ t₁).toLp 2 volume - U t₁ t₀ (φ₀.toLp 2 volume) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    exact (sub_eq_zero.mp hdiff0).symm
  have hvac_eq : vacuum = Complex.exp (-(1 / (4 * ω) : ℝ) *
      ∫ t : ℝ, ∫ s : ℝ, Complex.exp (-I * (ω * |t - s| : ℝ)) * (γ t : ℂ) * (γ s : ℂ)) := by
    simp only [vacuum, amplitude]
    rw [hU_eq, gaussian_overlap_integral hω φ₀ hgauss hNormalized, ← Complex.exp_add,
      ← Complex.exp_add, double_integral_kernel hω hTimes hContinuousForce hSupport]
    congr 1
    have hibp := thetaClass_ibp (t₀ := t₀) hω hContinuousForce t₁
    have hcs := pClass_sq_add_xClass_sq (t₀ := t₀) hω γ t₁
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hibp_c := congrArg Complex.ofReal hibp
    push_cast at hibp_c
    have hcs_c := congrArg Complex.ofReal hcs
    push_cast at hcs_c
    push_cast
    field_simp [hωc]
    linear_combination 8 * (ω : ℂ) * I * hibp_c - 2 * hcs_c
  have hγhat_norm_sq : ‖γhat‖ ^ 2 = cInt ω t₀ γ t₁ ^ 2 + sInt ω t₀ γ t₁ ^ 2 := by
    have hgh := gamma_hat_eq (ω := ω) hTimes hContinuousForce hSupport
    rw [show γhat = (cInt ω t₀ γ t₁ : ℂ) - I * (sInt ω t₀ γ t₁ : ℂ) from hgh,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hvac_norm : ‖vacuum‖ = Real.exp (-(‖γhat‖ ^ 2) / (4 * ω)) := by
    rw [hvac_eq, double_integral_kernel hω hTimes hContinuousForce hSupport,
      Complex.norm_exp]
    congr 1
    rw [hγhat_norm_sq]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      mul_zero, zero_sub]
    ring
  have hvac_le : ‖vacuum‖ ≤ 1 := by
    rw [hvac_norm, Real.exp_le_one_iff, neg_div]
    have hnn : 0 ≤ ‖γhat‖ ^ 2 / (4 * ω) := by positivity
    linarith
  have hamp_sq : ‖amplitude‖ ^ 2 = Real.exp (-(‖γhat‖ ^ 2) / (2 * ω)) := by
    have hnorm_eq : ‖vacuum‖ = ‖amplitude‖ := by
      simp only [vacuum, norm_mul]
      rw [mul_comm I _, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← hnorm_eq, hvac_norm, ← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp [hω.ne']
    ring
  exact ⟨hvac_eq, hvac_norm, hvac_le, hamp_sq⟩

end WantedExt.Physics
