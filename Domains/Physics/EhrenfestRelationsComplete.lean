/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhyslibExt.Quantum.FiniteState
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Ehrenfest relations for a particle on the line -/

namespace WantedExt.Physics

open MeasureTheory Quantum.FiniteState
open scoped SchwartzMap

private noncomputable def toL2CLM : 𝓢(ℝ, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  SchwartzMap.toLpCLM ℝ ℂ 2 volume

private noncomputable def conjCLM : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM (Complex.conjCLE.toContinuousLinearMap)

private lemma conjCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : conjCLM f x = star (f x) :=
  rfl

private lemma ofReal_hasTemperateGrowth :
    Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

private noncomputable def mulXCLM : 𝓢(ℝ, ℂ) →L[ℝ] 𝓢(ℝ, ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))).restrictScalars ℝ

private lemma mulXCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : mulXCLM f x = (x : ℂ) * f x := by
  change SchwartzMap.smulLeftCLM ℂ (fun y : ℝ => (y : ℂ)) f x = (x : ℂ) * f x
  rw [SchwartzMap.smulLeftCLM_apply ofReal_hasTemperateGrowth]
  rfl

private noncomputable def mulS (f g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) f g

private lemma mulS_apply (f g : 𝓢(ℝ, ℂ)) (x : ℝ) : mulS f g x = f x * g x :=
  rfl

private lemma hasDerivAt_mulS (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (mulS f g) (deriv f x * g x + f x * deriv g x) x :=
  (f.hasDerivAt x).mul (g.hasDerivAt x)

private lemma coe_derivCLM (f : 𝓢(ℝ, ℂ)) :
    (SchwartzMap.derivCLM ℝ ℂ f : ℝ → ℂ) = deriv f :=
  funext fun _ => rfl

private lemma integrable_deriv_schwartz (h : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => deriv h x) :=
  (SchwartzMap.derivCLM ℝ ℂ h).integrable

private lemma integral_complex_ofReal (f : ℝ → ℝ) :
    ∫ x : ℝ, (f x : ℂ) = ((∫ x : ℝ, f x : ℝ) : ℂ) :=
  integral_ofReal

private lemma hasDerivAt_clm_comp (L : 𝓢(ℝ, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ))
    {ψ : ℝ → 𝓢(ℝ, ℂ)} (hψ : Differentiable ℝ ψ) (t : ℝ) :
    HasDerivAt (fun s => L (ψ s)) (L (deriv ψ t)) t := by
  have hF : HasFDerivAt (fun s => L (ψ s)) (L.comp (fderiv ℝ ψ t)) t :=
    HasFDerivAtFilter.of_isLittleOTVS <| by
      simpa [Function.comp_def] using
        L.isBigOTVS_comp.trans_isLittleOTVS (hψ t).hasFDerivAt.isLittleOTVS
  simpa [deriv, ContinuousLinearMap.comp_apply] using hF.hasDerivAt

private lemma inner_toL2_eq (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (toL2CLM f) (toL2CLM g) = ∫ x : ℝ, star (f x) * g x := by
  change inner ℂ (f.toLp 2 (volume : Measure ℝ)) (g.toLp 2 (volume : Measure ℝ)) = _
  rw [SchwartzMap.inner_toL2_toL2_eq f g volume]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma deriv_conjCLM_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (conjCLM f) x = star (deriv f x) := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (f.hasDerivAt x)
  have hEq : (conjCLM f : ℝ → ℂ) = fun y => (starRingEnd ℂ) (f y) := rfl
  rw [hEq, Complex.star_def]
  exact h.deriv

private lemma integral_deriv_schwartz_eq_zero (h : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, deriv h x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x => h.hasDerivAt x) (integrable_deriv_schwartz h) h.integrable

private lemma schrodinger_solved {m ℏ : ℝ} (hm : 0 < m) (hℏ : 0 < ℏ)
    {V : ℝ → ℝ} {ψ : ℝ → 𝓢(ℝ, ℂ)}
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t x : ℝ) :
    (deriv ψ t) x =
      (Complex.I * (ℏ : ℂ) / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x -
        (Complex.I / (ℏ : ℂ)) * (V x : ℂ) * ψ t x := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hEq := hSchrodinger t x
  push_cast at hEq
  apply mul_left_cancel₀ (mul_ne_zero hI hℏC)
  rw [hEq]
  field_simp [hℏC, hmC]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma star_schrodinger_solved {m ℏ : ℝ} (hm : 0 < m) (hℏ : 0 < ℏ)
    {V : ℝ → ℝ} {ψ : ℝ → 𝓢(ℝ, ℂ)}
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x)
    (t x : ℝ) :
    star ((deriv ψ t) x) =
      -(Complex.I * (ℏ : ℂ) / (2 * (m : ℂ))) * star (deriv (deriv (ψ t)) x) +
        (Complex.I / (ℏ : ℂ)) * (V x : ℂ) * star (ψ t x) := by
  have h := congrArg (starRingEnd ℂ) (schrodinger_solved hm hℏ hSchrodinger t x)
  simp only [map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat] at h
  simp only [Complex.star_def]
  rw [h]
  ring

/-- **Ehrenfest relations for a particle on the line, as a statement.**
For positive mass `m` and Planck constant `ℏ`, a Schwartz-valued solution of the
Schrödinger equation for a real smooth potential whose every derivative is polynomially bounded
has real, differentiable unnormalized norm, position and momentum integrals. Their derivatives
are respectively zero, momentum divided by mass, and the integral of the force `-V'` against
the squared modulus of the wavefunction.

`Differentiable ℝ ψ` uses the Fréchet topology of `SchwartzMap ℝ ℂ` itself, and
`Function.HasTemperateGrowth V` includes smoothness and polynomial bounds for every derivative.
The position integral agrees with the expectation of `positionOperator`; physical momentum
uses `ℏ` times `momentumOperator`, with its differentiability domain supplied by Schwartz
regularity. The momentum integral has zero imaginary part, so its real part loses no information.
No normalization or nonzero-state hypothesis is imposed.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, California Institute of Technology, §20-7 with §7-4,
https://www.feynmanlectures.caltech.edu/III_20.html#Ch20-S7. -/
public theorem ehrenfest_relations
    (m ℏ : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (V : ℝ → ℝ) (hV : Function.HasTemperateGrowth V)
    (ψ : ℝ → SchwartzMap ℝ ℂ) (hψ : Differentiable ℝ ψ)
    (hSchrodinger : ∀ t x : ℝ,
      Complex.I * (ℏ : ℂ) * (deriv ψ t) x =
        -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          deriv (deriv (fun y : ℝ => ψ t y)) x + (V x : ℂ) * ψ t x) :
    let N : ℝ → ℝ := fun t => ∫ x : ℝ, ‖ψ t x‖ ^ 2
    let X : ℝ → ℝ := fun t => ∫ x : ℝ, x * ‖ψ t x‖ ^ 2
    let P : ℝ → ℂ := fun t => ∫ x : ℝ, star (ψ t x) *
      ((ℏ : ℂ) * momentumOperator.op
        ⟨(ψ t : ℝ → ℂ), (ψ t).differentiable⟩ x)
    Differentiable ℝ N ∧ Differentiable ℝ X ∧ Differentiable ℝ P ∧
      ∀ t : ℝ,
        (P t).im = 0 ∧
        (∫ x : ℝ, star (ψ t x) * positionOperator.op
          ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) ∧
        HasDerivAt N 0 t ∧
        HasDerivAt X ((P t).re / m) t ∧
        HasDerivAt P (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t := by
  intro N X P
  have hN_eq : N = fun t => (inner ℂ (toL2CLM (ψ t)) (toL2CLM (ψ t))).re := by
    funext t
    rw [inner_toL2_eq]
    have hpt : (fun x : ℝ => star (ψ t x) * ψ t x) = fun x : ℝ => ((‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      exact star_mul_self_eq_norm_sq (ψ t x)
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
  have hPos_eq : ∀ t : ℝ,
      (∫ x : ℝ, star (ψ t x) * positionOperator.op
        ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) = (X t : ℂ) := by
    intro t
    have hpt : (fun x : ℝ => star (ψ t x) * positionOperator.op
        ⟨(ψ t : ℝ → ℂ), Set.mem_univ _⟩ x) =
        fun x : ℝ => ((x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      simp only [positionOperator, Complex.ofReal_mul]
      rw [← mul_assoc, mul_comm (star (ψ t x)) (x : ℂ), mul_assoc,
        star_mul_self_eq_norm_sq]
    rw [hpt, integral_complex_ofReal]
  have hX_eq : X = fun t => (inner ℂ (toL2CLM (ψ t)) (toL2CLM (mulXCLM (ψ t)))).re := by
    funext t
    rw [inner_toL2_eq]
    have hpt : (fun x : ℝ => star (ψ t x) * mulXCLM (ψ t) x) =
        fun x : ℝ => ((x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      rw [mulXCLM_apply, ← mul_assoc, mul_comm (star (ψ t x)) (x : ℂ), mul_assoc,
        star_mul_self_eq_norm_sq, Complex.ofReal_mul]
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
  have hP_eq : P = fun t =>
      (-Complex.I * (ℏ : ℂ)) *
        inner ℂ (toL2CLM (ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (ψ t))) := by
    funext t
    rw [inner_toL2_eq, ← integral_const_mul]
    change ∫ x : ℝ, star (ψ t x) * ((ℏ : ℂ) * momentumOperator.op _ x) = _
    congr 1
    funext x
    simp only [momentumOperator, SchwartzMap.derivCLM_apply]
    ring
  have hP_im : ∀ t : ℝ, (P t).im = 0 := by
    intro t
    have hConj : (starRingEnd ℂ) (P t) = P t := by
      rw [hP_eq]
      dsimp only
      rw [inner_toL2_eq]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      have hConjInt := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((mulS (conjCLM (ψ t)) (SchwartzMap.derivCLM ℝ ℂ (ψ t))).integrable (μ := volume))).symm
      change (starRingEnd ℂ) (∫ x : ℝ, star (ψ t x) * SchwartzMap.derivCLM ℝ ℂ (ψ t) x) =
        ∫ x : ℝ, (starRingEnd ℂ) (star (ψ t x) * SchwartzMap.derivCLM ℝ ℂ (ψ t) x) at hConjInt
      rw [hConjInt]
      have hIBP : ∫ x : ℝ, (starRingEnd ℂ) (star (ψ t x) * deriv (ψ t) x) =
          -∫ x : ℝ, star (ψ t x) * deriv (ψ t) x := by
        have hEq : (fun x : ℝ => (starRingEnd ℂ) (star (ψ t x) * deriv (ψ t) x)) =
            fun x : ℝ => (ψ t x) * deriv (conjCLM (ψ t)) x := by
          funext x
          rw [← Complex.star_def, deriv_conjCLM_apply, star_mul', star_star, mul_comm]
        rw [hEq, SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul]
        congr 2
        funext x
        rw [conjCLM_apply, mul_comm]
      have hArg : (fun x : ℝ =>
            (starRingEnd ℂ) (star (ψ t x) * SchwartzMap.derivCLM ℝ ℂ (ψ t) x)) =
          fun x : ℝ => (starRingEnd ℂ) (star (ψ t x) * deriv (ψ t) x) := rfl
      rw [hArg, hIBP]
      simp only [SchwartzMap.derivCLM_apply]
      ring
    have hIm := congrArg Complex.im hConj
    simp only [Complex.conj_im] at hIm
    linarith
  have hN_deriv : ∀ t : ℝ, HasDerivAt N 0 t := by
    intro t
    have hL := hasDerivAt_clm_comp toL2CLM hψ t
    have hIn : HasDerivAt (fun s => inner ℂ (toL2CLM (ψ s)) (toL2CLM (ψ s)))
        (inner ℂ (toL2CLM (ψ t)) (toL2CLM (deriv ψ t)) +
          inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (ψ t))) t :=
      hL.inner ℂ hL
    have hRe : HasDerivAt N
        (inner ℂ (toL2CLM (ψ t)) (toL2CLM (deriv ψ t)) +
          inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (ψ t))).re t := by
      rw [hN_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hIn)
    have hVal : inner ℂ (toL2CLM (ψ t)) (toL2CLM (deriv ψ t)) +
        inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (ψ t)) = 0 := by
      rw [inner_toL2_eq, inner_toL2_eq, ← integral_add]
      · let f := ψ t
        let f' := SchwartzMap.derivCLM ℝ ℂ f
        let J : 𝓢(ℝ, ℂ) := mulS (conjCLM f) f' - mulS (conjCLM f') f
        have hPt : (fun x : ℝ =>
            star (ψ t x) * (deriv ψ t) x + star ((deriv ψ t) x) * ψ t x) =
            fun x : ℝ => (Complex.I * (ℏ : ℂ) / (2 * (m : ℂ))) * deriv J x := by
          funext x
          have h1 := hasDerivAt_mulS (conjCLM f) f' x
          have h2 := hasDerivAt_mulS (conjCLM f') f x
          have hJ : HasDerivAt J
              (deriv (conjCLM f) x * f' x + conjCLM f x * deriv f' x -
                (deriv (conjCLM f') x * f x + conjCLM f' x * deriv f x)) x :=
            h1.sub h2
          rw [hJ.deriv, deriv_conjCLM_apply, deriv_conjCLM_apply,
            conjCLM_apply, conjCLM_apply,
            star_schrodinger_solved hm hℏ hSchrodinger t x,
            schrodinger_solved hm hℏ hSchrodinger t x]
          simp only [f, f', coe_derivCLM, SchwartzMap.derivCLM_apply]
          ring
        rw [hPt, integral_const_mul, integral_deriv_schwartz_eq_zero J, mul_zero]
      · exact (mulS (conjCLM (ψ t)) (deriv ψ t)).integrable
      · exact (mulS (conjCLM (deriv ψ t)) (ψ t)).integrable
    simpa [hVal] using hRe
  have hX_deriv : ∀ t : ℝ, HasDerivAt X ((P t).re / m) t := by
    intro t
    have hL1 := hasDerivAt_clm_comp toL2CLM hψ t
    have hL2 := hasDerivAt_clm_comp (toL2CLM.comp mulXCLM) hψ t
    have hIn : HasDerivAt (fun s => inner ℂ (toL2CLM (ψ s)) (toL2CLM (mulXCLM (ψ s))))
        (inner ℂ (toL2CLM (ψ t)) (toL2CLM (mulXCLM (deriv ψ t))) +
          inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (mulXCLM (ψ t)))) t :=
      hL1.inner ℂ hL2
    have hRe : HasDerivAt X
        (inner ℂ (toL2CLM (ψ t)) (toL2CLM (mulXCLM (deriv ψ t))) +
          inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (mulXCLM (ψ t)))).re t := by
      rw [hX_eq]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hIn)
    have hVal : inner ℂ (toL2CLM (ψ t)) (toL2CLM (mulXCLM (deriv ψ t))) +
        inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (mulXCLM (ψ t))) = P t / (m : ℂ) := by
      rw [inner_toL2_eq, inner_toL2_eq, ← integral_add]
      · let f := ψ t
        let f' := SchwartzMap.derivCLM ℝ ℂ f
        let J : 𝓢(ℝ, ℂ) := mulS (conjCLM f) f' - mulS (conjCLM f') f
        have hPt : (fun x : ℝ =>
            star (ψ t x) * mulXCLM (deriv ψ t) x +
              star ((deriv ψ t) x) * mulXCLM (ψ t) x) =
            fun x : ℝ =>
              (Complex.I * (ℏ : ℂ) / (2 * (m : ℂ))) * (deriv (mulXCLM J) x - J x) := by
          funext x
          have h1 := hasDerivAt_mulS (conjCLM f) f' x
          have h2 := hasDerivAt_mulS (conjCLM f') f x
          have hJ : HasDerivAt J
              (deriv (conjCLM f) x * f' x + conjCLM f x * deriv f' x -
                (deriv (conjCLM f') x * f x + conjCLM f' x * deriv f x)) x :=
            h1.sub h2
          have hXJ : HasDerivAt (mulXCLM J)
              (1 * J x + (x : ℂ) *
                (deriv (conjCLM f) x * f' x + conjCLM f x * deriv f' x -
                  (deriv (conjCLM f') x * f x + conjCLM f' x * deriv f x))) x := by
            have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
              Complex.ofRealCLM.hasDerivAt
            have hEq : (mulXCLM J : ℝ → ℂ) = fun y : ℝ => (y : ℂ) * J y := by
              funext y; exact mulXCLM_apply J y
            rw [hEq]
            exact hx.mul hJ
          rw [hXJ.deriv, deriv_conjCLM_apply, deriv_conjCLM_apply,
            conjCLM_apply, conjCLM_apply, mulXCLM_apply, mulXCLM_apply,
            star_schrodinger_solved hm hℏ hSchrodinger t x,
            schrodinger_solved hm hℏ hSchrodinger t x]
          simp only [f, f', coe_derivCLM, SchwartzMap.derivCLM_apply]
          ring
        have hSubInt : ∫ x : ℝ, (deriv (mulXCLM J) x - J x) =
            (∫ x : ℝ, deriv (mulXCLM J) x) - ∫ x : ℝ, J x :=
          integral_sub (integrable_deriv_schwartz (mulXCLM J)) J.integrable
        rw [hPt, integral_const_mul]
        change (Complex.I * (ℏ : ℂ) / (2 * (m : ℂ))) *
            (∫ x : ℝ, (deriv (mulXCLM J) x - J x)) = _
        rw [hSubInt, integral_deriv_schwartz_eq_zero (mulXCLM J), zero_sub]
        have hJ_int : ∫ x : ℝ, J x = 2 * ∫ x : ℝ, star (f x) * deriv f x := by
          have hSub : ∫ x : ℝ, J x =
              (∫ x : ℝ, mulS (conjCLM f) f' x) - ∫ x : ℝ, mulS (conjCLM f') f x :=
            integral_sub (mulS (conjCLM f) f').integrable (mulS (conjCLM f') f).integrable
          rw [hSub]
          have hIBP : ∫ x : ℝ, mulS (conjCLM f') f x =
              -∫ x : ℝ, star (f x) * deriv f x := by
            have hEq : (fun x : ℝ => mulS (conjCLM f') f x) =
                fun x : ℝ => deriv (conjCLM f) x * f x := by
              funext x
              rw [mulS_apply, conjCLM_apply, deriv_conjCLM_apply]
              rfl
            rw [hEq]
            have hNeg := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (conjCLM f) f
            have h1 : ∫ x : ℝ, deriv (conjCLM f) x * f x =
                -∫ x : ℝ, conjCLM f x * deriv f x := by
              rw [hNeg, neg_neg]
            simpa [conjCLM_apply] using h1
          have hFirst : ∫ x : ℝ, mulS (conjCLM f) f' x =
              ∫ x : ℝ, star (f x) * deriv f x := rfl
          rw [hFirst, hIBP]
          ring
        rw [hJ_int, hP_eq]
        dsimp only
        rw [inner_toL2_eq]
        have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
        simp only [f, SchwartzMap.derivCLM_apply]
        field_simp [hmC]
      · exact (mulS (conjCLM (ψ t)) (mulXCLM (deriv ψ t))).integrable
      · exact (mulS (conjCLM (deriv ψ t)) (mulXCLM (ψ t))).integrable
    have hReVal : (P t / (m : ℂ)).re = (P t).re / m := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    simpa [hVal, hReVal] using hRe
  have hP_deriv : ∀ t : ℝ,
      HasDerivAt P (-((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2) : ℝ) : ℂ) t := by
    intro t
    have hL1 := hasDerivAt_clm_comp toL2CLM hψ t
    have hL2 := hasDerivAt_clm_comp (toL2CLM.comp (SchwartzMap.derivCLM ℝ ℂ)) hψ t
    have hIn : HasDerivAt
        (fun s => inner ℂ (toL2CLM (ψ s)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (ψ s))))
        (inner ℂ (toL2CLM (ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (deriv ψ t))) +
          inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (ψ t)))) t :=
      hL1.inner ℂ hL2
    have hScaled : HasDerivAt P
        ((-Complex.I * (ℏ : ℂ)) *
          (inner ℂ (toL2CLM (ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (deriv ψ t))) +
            inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (ψ t))))) t := by
      rw [hP_eq]
      exact hIn.const_mul (-Complex.I * (ℏ : ℂ))
    have hVal : (-Complex.I * (ℏ : ℂ)) *
        (inner ℂ (toL2CLM (ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (deriv ψ t))) +
          inner ℂ (toL2CLM (deriv ψ t)) (toL2CLM (SchwartzMap.derivCLM ℝ ℂ (ψ t)))) =
        -((∫ x : ℝ, deriv V x * ‖ψ t x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_toL2_eq, inner_toL2_eq]
      let f := ψ t
      let f' := SchwartzMap.derivCLM ℝ ℂ f
      let ψt : 𝓢(ℝ, ℂ) := deriv ψ t
      have hIBP : ∫ x : ℝ, star (f x) * SchwartzMap.derivCLM ℝ ℂ ψt x =
          -∫ x : ℝ, star (deriv f x) * ψt x := by
        have hEq : (fun x : ℝ => star (f x) * SchwartzMap.derivCLM ℝ ℂ ψt x) =
            fun x : ℝ => conjCLM f x * deriv ψt x := by
          funext x
          rfl
        rw [hEq, SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul]
        congr 2
        funext x
        rw [deriv_conjCLM_apply]
      have hInt1 : Integrable (fun x : ℝ => -(star (deriv f x) * ψt x)) :=
        (mulS (conjCLM f') ψt).integrable.neg
      have hInt2 : Integrable (fun x : ℝ =>
          star (ψt x) * SchwartzMap.derivCLM ℝ ℂ f x) :=
        (mulS (conjCLM ψt) f').integrable
      rw [show deriv ψ t = ψt from rfl, hIBP, ← integral_neg, ← integral_add hInt1 hInt2,
        ← integral_const_mul]
      have hVC : Function.HasTemperateGrowth (fun x : ℝ => (V x : ℂ)) :=
        Complex.ofRealCLM.hasTemperateGrowth.comp hV
      let K : 𝓢(ℝ, ℂ) := mulS (conjCLM f') f'
      let R : 𝓢(ℝ, ℂ) := mulS (conjCLM f) f
      let VR : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (V x : ℂ)) R
      have hPt : (fun x : ℝ => (-Complex.I * (ℏ : ℂ)) *
          (-(star (deriv f x) * ψt x) +
            star (ψt x) * SchwartzMap.derivCLM ℝ ℂ f x)) =
          fun x : ℝ =>
            -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv K x +
              (deriv VR x - ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ)) := by
        funext x
        have hK := hasDerivAt_mulS (conjCLM f') f' x
        have hR := hasDerivAt_mulS (conjCLM f) f x
        have hVd : HasDerivAt (fun y : ℝ => (V y : ℂ)) ((deriv V x : ℝ) : ℂ) x := by
          have hDiff : DifferentiableAt ℝ V x :=
            (hV.1.differentiable (by simp)).differentiableAt
          simpa [Function.comp_def] using
            Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hDiff.hasDerivAt
        have hVR : HasDerivAt VR
            (((deriv V x : ℝ) : ℂ) * R x +
              (V x : ℂ) * (deriv (conjCLM f) x * f x + conjCLM f x * deriv f x)) x := by
          have hEq : (VR : ℝ → ℂ) = fun y : ℝ => (V y : ℂ) * R y :=
            SchwartzMap.smulLeftCLM_apply hVC R
          rw [hEq]
          exact hVd.mul hR
        rw [hK.deriv, hVR.deriv, deriv_conjCLM_apply, deriv_conjCLM_apply,
          conjCLM_apply, conjCLM_apply,
          show ψt x = (deriv ψ t) x from rfl,
          star_schrodinger_solved hm hℏ hSchrodinger t x,
          schrodinger_solved hm hℏ hSchrodinger t x]
        have hRx : R x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          simpa [R, mulS_apply, conjCLM_apply] using star_mul_self_eq_norm_sq (f x)
        rw [hRx]
        have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
        have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
        simp only [f, f', coe_derivCLM, SchwartzMap.derivCLM_apply, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
        field_simp [hℏC, hmC]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hIntF : Integrable (fun x : ℝ => ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ)) := by
        have hV'C : Function.HasTemperateGrowth (fun x : ℝ => ((deriv V x : ℝ) : ℂ)) := by
          have hV' : Function.HasTemperateGrowth (deriv V) := by
            refine ⟨?_, fun n => ?_⟩
            · have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ V) :=
                hV.1.fderiv_right (by simp)
              have hEq : deriv V =
                  fun x => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ V x) := by
                funext x; rfl
              rw [hEq]
              exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd
            · obtain ⟨k, C, hC⟩ := hV.2 (n + 1)
              refine ⟨k, C, fun x => ?_⟩
              rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ',
                ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
              exact hC x
          exact Complex.ofRealCLM.hasTemperateGrowth.comp hV'
        have hS :=
          (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => ((deriv V x : ℝ) : ℂ)) R).integrable
            (μ := volume)
        have hEq : (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => ((deriv V x : ℝ) : ℂ)) R : ℝ → ℂ) =
            fun x : ℝ => ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [SchwartzMap.smulLeftCLM_apply hV'C R]
          funext x
          simp only [smul_eq_mul, R, mulS_apply, conjCLM_apply, star_mul_self_eq_norm_sq,
            Complex.ofReal_mul]
        rwa [hEq] at hS
      have hAdd : ∫ x : ℝ,
          (-((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv K x +
            (deriv VR x - ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ))) =
          (∫ x : ℝ, -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv K x) +
            ∫ x : ℝ, (deriv VR x - ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ)) :=
        integral_add ((integrable_deriv_schwartz K).const_mul _)
          ((integrable_deriv_schwartz VR).sub hIntF)
      have hSub : ∫ x : ℝ, (deriv VR x - ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ)) =
          (∫ x : ℝ, deriv VR x) - ∫ x : ℝ, ((deriv V x * ‖f x‖ ^ 2 : ℝ) : ℂ) :=
        integral_sub (integrable_deriv_schwartz VR) hIntF
      rw [hPt, hAdd, integral_const_mul, integral_deriv_schwartz_eq_zero K, mul_zero, zero_add,
        hSub, integral_deriv_schwartz_eq_zero VR, zero_sub, integral_complex_ofReal]
    rw [← hVal]
    exact hScaled
  refine ⟨fun t => (hN_deriv t).differentiableAt, fun t => (hX_deriv t).differentiableAt,
    fun t => (hP_deriv t).differentiableAt, ?_⟩
  intro t
  exact ⟨hP_im t, hPos_eq t, hN_deriv t, hX_deriv t, hP_deriv t⟩

end WantedExt.Physics
