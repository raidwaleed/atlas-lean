/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.EhrenfestRelationsComplete
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace DomainsTest.Physics.EhrenfestRelationsComplete

open MeasureTheory Quantum.FiniteState WantedExt.Physics
open scoped SchwartzMap

private lemma abs_pow_mul_exp_neg_sq_div_two_le (m : ℕ) (x : ℝ) :
    |x| ^ m * Real.exp (-x ^ 2 / 2) ≤ max 1 (2 ^ m * (m.factorial : ℝ)) := by
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    have h3 : |x| ^ m * Real.exp (-x ^ 2 / 2) ≤ 1 := by
      nlinarith [pow_nonneg (abs_nonneg x) m, Real.exp_pos (-x ^ 2 / 2)]
    exact le_trans h3 (le_max_left _ _)
  · push Not at hx
    have h1 : |x| ≤ x ^ 2 := by
      nlinarith [sq_abs x, abs_nonneg x]
    have hpow : |x| ^ m ≤ 2 ^ m * (x ^ 2 / 2) ^ m := by
      calc |x| ^ m ≤ (x ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg x) h1 m
        _ = (2 * (x ^ 2 / 2)) ^ m := by ring
        _ = 2 ^ m * (x ^ 2 / 2) ^ m := mul_pow 2 (x ^ 2 / 2) m
    have hx2 : 0 ≤ x ^ 2 / 2 := div_nonneg (sq_nonneg x) two_pos.le
    have hexp : (x ^ 2 / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (x ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg hx2 (m + 1)
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have hterm : (x ^ 2 / 2) ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (x ^ 2 / 2) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum
          (fun i _ => div_nonneg (pow_nonneg hx2 i) (Nat.cast_nonneg _)) hmem
      exact le_trans hterm hsum
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hmul : (x ^ 2 / 2) ^ m * Real.exp (-x ^ 2 / 2) ≤ (m.factorial : ℝ) := by
      have hle : (x ^ 2 / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (x ^ 2 / 2) := by
        rw [mul_comm]
        exact (div_le_iff₀ hfac).mp hexp
      have hpos : 0 < Real.exp (-x ^ 2 / 2) := Real.exp_pos _
      calc (x ^ 2 / 2) ^ m * Real.exp (-x ^ 2 / 2)
          ≤ (m.factorial : ℝ) * Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) := by
            gcongr
        _ = (m.factorial : ℝ) * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) := by
            rw [neg_div]; ring
        _ = (m.factorial : ℝ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hbound : |x| ^ m * Real.exp (-x ^ 2 / 2) ≤ 2 ^ m * (m.factorial : ℝ) := by
      calc |x| ^ m * Real.exp (-x ^ 2 / 2)
          ≤ 2 ^ m * (x ^ 2 / 2) ^ m * Real.exp (-x ^ 2 / 2) := by
            gcongr
        _ = 2 ^ m * ((x ^ 2 / 2) ^ m * Real.exp (-x ^ 2 / 2)) := by ring
        _ ≤ 2 ^ m * (m.factorial : ℝ) := by gcongr
    exact le_trans hbound (le_max_right _ _)

private lemma exists_poly_iteratedDeriv_gaussian (n : ℕ) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x =
        P.eval x * Real.exp (-x ^ 2 / 2) := by
  induction n with
  | zero =>
    refine ⟨1, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P.derivative - Polynomial.X * P, fun x => ?_⟩
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) =
        fun y => P.eval y * Real.exp (-y ^ 2 / 2) := funext hP
    rw [hEq]
    have hExp : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2))
        (-x * Real.exp (-x ^ 2 / 2)) x := by
      have hArg : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        simpa [neg_div] using (hsq.neg.div_const 2)
      simpa [mul_comm] using hArg.exp
    have hMul : HasDerivAt (fun y : ℝ => P.eval y * Real.exp (-y ^ 2 / 2))
        (P.derivative.eval x * Real.exp (-x ^ 2 / 2) +
          P.eval x * (-x * Real.exp (-x ^ 2 / 2))) x :=
      (P.hasDerivAt x).mul hExp
    rw [hMul.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring

private noncomputable def gaussianSchwartz : 𝓢(ℝ, ℂ) where
  toFun x := (Real.exp (-x ^ 2 / 2) : ℂ)
  smooth' := by
    have hArg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => -x ^ 2 / 2) :=
      ((contDiff_id.pow 2).neg).div_const 2
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hArg)
  decay' k n := by
    obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_gaussian n
    let C : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1),
      |P.coeff i| * max 1 (2 ^ (k + i) * ((k + i).factorial : ℝ))
    refine ⟨C, fun x => ?_⟩
    have hNorm : ‖iteratedFDeriv ℝ n (fun y : ℝ => (Real.exp (-y ^ 2 / 2) : ℂ)) x‖ ≤
        |iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x| := by
      have hR : iteratedFDeriv ℝ n (fun y : ℝ => (Real.exp (-y ^ 2 / 2) : ℂ)) x =
          Complex.ofRealCLM.compContinuousMultilinearMap
            (iteratedFDeriv ℝ n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x) := by
        have hArg : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => -y ^ 2 / 2) :=
          ((contDiff_id.pow 2).neg).div_const 2
        exact Complex.ofRealCLM.iteratedFDeriv_comp_left
          (Real.contDiff_exp.comp hArg).contDiffAt (mod_cast le_top)
      rw [hR]
      calc ‖Complex.ofRealCLM.compContinuousMultilinearMap
              (iteratedFDeriv ℝ n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x)‖
          ≤ ‖Complex.ofRealCLM‖ *
              ‖iteratedFDeriv ℝ n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x‖ :=
            Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * ‖iteratedFDeriv ℝ n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x‖ := by
            gcongr
            exact Complex.ofRealLI.norm_toContinuousLinearMap_le
        _ = |iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x| := by
            rw [one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : ℝ => (Real.exp (-y ^ 2 / 2) : ℂ)) x‖
        ≤ |x| ^ k * |iteratedDeriv n (fun y : ℝ => Real.exp (-y ^ 2 / 2)) x| := by
          rw [Real.norm_eq_abs]
          gcongr
      _ = |x| ^ k * (|∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i| *
            Real.exp (-x ^ 2 / 2)) := by
          rw [hP x, abs_mul, abs_of_pos (Real.exp_pos _), Polynomial.eval_eq_sum_range]
      _ ≤ |x| ^ k * ((∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * x ^ i|) *
            Real.exp (-x ^ 2 / 2)) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * (|x| ^ (k + i) * Real.exp (-x ^ 2 / 2)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow, pow_add]
          ring
      _ ≤ C := by
          refine Finset.sum_le_sum fun i _ => ?_
          gcongr
          exact abs_pow_mul_exp_neg_sq_div_two_le (k + i) x

private lemma gaussianSchwartz_norm_integral :
    ∫ x : ℝ, ‖gaussianSchwartz x‖ ^ 2 = Real.sqrt Real.pi := by
  have hEq : (fun x : ℝ => ‖gaussianSchwartz x‖ ^ 2) = fun x => Real.exp (-(1 : ℝ) * x ^ 2) := by
    ext x
    change ‖(Real.exp (-x ^ 2 / 2) : ℂ)‖ ^ 2 = Real.exp (-(1 : ℝ) * x ^ 2)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring
  rw [hEq, integral_gaussian 1, div_one]

private lemma hasFDerivAt_smul_schwartz {c : ℝ → ℂ} {c' : ℂ} {t : ℝ}
    (hc : HasDerivAt c c' t) (g : 𝓢(ℝ, ℂ)) :
    HasFDerivAt (fun s => c s • g)
      ((((ContinuousLinearMap.id ℂ ℂ).smulRight g).restrictScalars ℝ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ c')) t := by
  let L : ℂ →L[ℝ] 𝓢(ℝ, ℂ) := ((ContinuousLinearMap.id ℂ ℂ).smulRight g).restrictScalars ℝ
  exact HasFDerivAtFilter.of_isLittleOTVS <| by
    simpa [L, Function.comp_def, sub_smul] using
      L.isBigOTVS_comp.trans_isLittleOTVS hc.hasFDerivAt.isLittleOTVS

/-- Positive nonzero test for `ehrenfest_relations`: the ground state
`ψ t x = exp (-i t / 2) * exp (-x ^ 2 / 2)` of the 1D quantum harmonic oscillator
(`m = 1`, `ℏ = 1`, `V x = x ^ 2 / 2`) has strictly nonzero norm `√π` and satisfies all
Ehrenfest relations. -/
theorem ehrenfest_harmonic_oscillator_ground_state :
    let V : ℝ → ℝ := fun x => x ^ 2 / 2
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun t => Complex.exp (-Complex.I * ((t : ℂ) / 2)) • gaussianSchwartz
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
    let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
      ((1 : ℂ) * momentumOperator.op ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
    N 0 = Real.sqrt Real.pi ∧ N 0 ≠ 0 ∧
      Differentiable ℝ N ∧ Differentiable ℝ X ∧ Differentiable ℝ P ∧
      ∀ t : ℝ,
        (P t).im = 0 ∧
        (∫ x : ℝ, star (ψ t x) * positionOperator.op
          ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) ∧
        HasDerivAt N 0 t ∧
        HasDerivAt X ((P t).re / 1) t ∧
        HasDerivAt P (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t := by
  intro V ψ N X P
  have hV : Function.HasTemperateGrowth V := by
    have hId : Function.HasTemperateGrowth (fun x : ℝ => x) :=
      (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth
    have hMul : Function.HasTemperateGrowth (fun x : ℝ => (x * x) * (2 : ℝ)⁻¹) :=
      (hId.mul hId).mul (Function.HasTemperateGrowth.const (2 : ℝ)⁻¹)
    convert hMul using 1
    funext x
    simp only [V, sq, div_eq_mul_inv]
  have hPhase : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * ((s : ℂ) / 2)))
      ((-Complex.I / 2) * Complex.exp (-Complex.I * ((t : ℂ) / 2))) t := by
    intro t
    have hArg : HasDerivAt (fun s : ℝ => -Complex.I * ((s : ℂ) / 2)) (-Complex.I / 2) t := by
      have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      convert (hs.div_const 2).const_mul (-Complex.I) using 1
      ring
    simpa [mul_comm] using hArg.cexp
  have hψFDeriv : ∀ t : ℝ, HasFDerivAt ψ
      ((((ContinuousLinearMap.id ℂ ℂ).smulRight gaussianSchwartz).restrictScalars ℝ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ
          ((-Complex.I / 2) * Complex.exp (-Complex.I * ((t : ℂ) / 2))))) t :=
    fun t => hasFDerivAt_smul_schwartz (hPhase t) gaussianSchwartz
  have hψ : Differentiable ℝ ψ := fun t => (hψFDeriv t).differentiableAt
  have hSchrodinger : ∀ t x : ℝ,
      Complex.I * (1 : ℂ) * (deriv ψ t) x =
        -((1 ^ 2 / (2 * 1) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x := by
    intro t x
    have hg1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (gaussianSchwartz z : ℂ))
        (-(y : ℂ) * gaussianSchwartz y) y := by
      intro y
      have hArg : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-y) y := by
        simpa [neg_div] using ((hasDerivAt_pow 2 y).neg.div_const 2)
      have hR := hArg.exp
      have hC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hR
      change HasDerivAt (fun z : ℝ => (Real.exp (-z ^ 2 / 2) : ℂ))
        (-(y : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ)) y
      simpa [Function.comp_def, mul_comm, Complex.ofReal_neg, Complex.ofReal_mul] using hC
    have hg2 : HasDerivAt (fun y : ℝ => -(y : ℂ) * gaussianSchwartz y)
        (((x : ℂ) ^ 2 - 1) * gaussianSchwartz x) x := by
      have hx : HasDerivAt (fun y : ℝ => -(y : ℂ)) (-1) x :=
        Complex.ofRealCLM.hasDerivAt.neg
      convert hx.mul (hg1 x) using 1
      ring
    have hψ_d1 : deriv (fun y : ℝ => ψ t y) =
        fun y : ℝ => Complex.exp (-Complex.I * ((t : ℂ) / 2)) *
          (-(y : ℂ) * gaussianSchwartz y) := by
      funext y
      have h := (hg1 y).const_mul (Complex.exp (-Complex.I * ((t : ℂ) / 2)))
      exact h.deriv
    have hψ_d2 : deriv (deriv (fun y : ℝ => ψ t y)) x =
        Complex.exp (-Complex.I * ((t : ℂ) / 2)) *
          (((x : ℂ) ^ 2 - 1) * gaussianSchwartz x) := by
      rw [hψ_d1]
      exact (hg2.const_mul _).deriv
    have hDerivψ : deriv ψ t =
        ((-Complex.I / 2) * Complex.exp (-Complex.I * ((t : ℂ) / 2))) • gaussianSchwartz := by
      change fderiv ℝ ψ t 1 = _
      rw [(hψFDeriv t).fderiv]
      simp
    rw [hDerivψ, hψ_d2]
    simp only [ψ, V, smul_apply, smul_eq_mul]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hRes := ehrenfest_relations 1 1 one_pos one_pos V hV ψ hψ hSchrodinger
  have hN0 : N 0 = Real.sqrt Real.pi := by
    have hEq : (fun x : ℝ => ‖ψ 0 x‖ ^ 2) = fun x => ‖gaussianSchwartz x‖ ^ 2 := by
      funext x
      simp [ψ]
    simpa [N, hEq] using gaussianSchwartz_norm_integral
  have hN0_ne : N 0 ≠ 0 := by
    rw [hN0]
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact ⟨hN0, hN0_ne, hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2⟩

/-- Genuine negative boundary test: dropping `hSchrodinger` while keeping `0 < m`, `0 < ℏ`,
`V.HasTemperateGrowth` (`V = 0`), and `Differentiable ℝ ψ` for the growing Gaussian
`ψ t = exp t • gaussianSchwartz` violates norm conservation (`HasDerivAt N 0 0`). -/
theorem ehrenfest_fails_without_schrodinger :
    let V : ℝ → ℝ := fun _ => 0
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun t => (Real.exp t : ℂ) • gaussianSchwartz
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    Function.HasTemperateGrowth V ∧ Differentiable ℝ ψ ∧ ¬ HasDerivAt N 0 0 := by
  intro V ψ N
  have hV : Function.HasTemperateGrowth V := Function.HasTemperateGrowth.const 0
  have hψ : Differentiable ℝ ψ := by
    intro t
    have hE : HasDerivAt (fun s : ℝ => (Real.exp s : ℂ)) (Real.exp t : ℂ) t := by
      simpa [Function.comp_def] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_exp t)
    exact (hasFDerivAt_smul_schwartz hE gaussianSchwartz).differentiableAt
  refine ⟨hV, hψ, ?_⟩
  intro hZero
  have hNeq : N = fun t => Real.exp (2 * t) * Real.sqrt Real.pi := by
    funext t
    have hPt : (fun x : ℝ => ‖ψ t x‖ ^ 2) =
        fun x => Real.exp (2 * t) * ‖gaussianSchwartz x‖ ^ 2 := by
      funext x
      simp only [ψ, smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      rw [mul_pow, sq, ← Real.exp_add, ← two_mul]
    rw [show N t = ∫ x : ℝ, ‖ψ t x‖ ^ 2 from rfl, hPt, integral_const_mul,
      gaussianSchwartz_norm_integral]
  have hTrue : HasDerivAt N (2 * Real.sqrt Real.pi) 0 := by
    rw [hNeq]
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    simpa [mul_zero, Real.exp_zero] using h1.exp.mul_const (Real.sqrt Real.pi)
  have hEq : (2 : ℝ) * Real.sqrt Real.pi = 0 := hTrue.unique hZero
  have hPos : 0 < 2 * Real.sqrt Real.pi := mul_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)
  linarith

end DomainsTest.Physics.EhrenfestRelationsComplete
