/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Jeans instability of a uniform self-gravitating medium -/

namespace WantedExt.Physics

open scoped BigOperators

/-- The plane-wave phase `exp (i (k · x - ω t))`, with real spatial coordinates and complex
frequency. -/
public noncomputable def jeansPlaneWave (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ k x : ℂ) - ω * (t : ℂ)))

/-- The density, velocity and potential plane waves with amplitudes `C`, `V` and `P` satisfy
linearized continuity, momentum and Poisson equations everywhere. Spatial derivatives use the
standard Euclidean coordinate vectors; the velocity is represented by its three complex
components. The background potential is set to zero by the Jeans swindle. -/
public noncomputable def JeansPlaneWaveSolves (G ρ₀ cₛ : ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) (ω C : ℂ) (V : Fin 3 → ℂ) (P : ℂ) : Prop :=
  let ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t x => C * jeansPlaneWave k ω t x
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℂ :=
    fun t x j => V j * jeansPlaneWave k ω t x
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ := fun t x => P * jeansPlaneWave k ω t x
  ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
    deriv (fun s => ρ s x) t + (ρ₀ : ℂ) *
        (∑ j : Fin 3, fderiv ℝ (fun y => v t y j) x (EuclideanSpace.single j 1)) = 0 ∧
    (∀ j : Fin 3, deriv (fun s => v s x j) t =
      -((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * fderiv ℝ (ρ t) x (EuclideanSpace.single j 1) -
        fderiv ℝ (Φ t) x (EuclideanSpace.single j 1)) ∧
    Laplacian.laplacian (Φ t) x = ((4 * Real.pi * G : ℝ) : ℂ) * ρ t x

private lemma jeansPlaneWave_ne_zero (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : jeansPlaneWave k ω t x ≠ 0 :=
  Complex.exp_ne_zero _

private lemma deriv_mul_jeansPlaneWave_t (A : ℂ) (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun s : ℝ => A * jeansPlaneWave k ω s x) t =
      -Complex.I * ω * A * jeansPlaneWave k ω t x := by
  have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    simp [Complex.real_smul, Complex.ofReal_ne_zero.mpr hh']
  have harg : HasDerivAt (fun s : ℝ => Complex.I * ((inner ℝ k x : ℂ) - ω * (s : ℂ)))
      (-Complex.I * ω) t := by
    have h1 := ((hcast.const_mul ω).const_sub (inner ℝ k x : ℂ)).const_mul Complex.I
    convert h1 using 1
    ring
  have hexp : HasDerivAt (fun s : ℝ => jeansPlaneWave k ω s x)
      (jeansPlaneWave k ω t x * (-Complex.I * ω)) t :=
    (Complex.hasDerivAt_exp _).comp t harg
  have hmul := hexp.const_mul A
  rw [hmul.deriv]
  ring

private noncomputable def wavePhaseCLM (k : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))

private lemma wavePhaseCLM_apply (k v : EuclideanSpace ℝ (Fin 3)) :
    wavePhaseCLM k v = Complex.I * (inner ℝ k v : ℂ) := by
  simp [wavePhaseCLM]

private lemma hasFDerivAt_mul_jeansPlaneWave_x (A : ℂ) (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => A * jeansPlaneWave k ω t y)
      ((A * jeansPlaneWave k ω t x) • wavePhaseCLM k) x := by
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      Complex.I * ((inner ℝ k y : ℂ) - ω * (t : ℂ))) (wavePhaseCLM k) x := by
    have h1 := (wavePhaseCLM k).hasFDerivAt (x := x) |>.add_const (-Complex.I * ω * (t : ℂ))
    convert h1 using 1
    funext y
    rw [wavePhaseCLM_apply]
    ring
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => jeansPlaneWave k ω t y)
      ((jeansPlaneWave k ω t x) • wavePhaseCLM k) x := by
    have hc := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x harg
    convert hc using 1
    · funext y; rfl
    · ext v
      simp [jeansPlaneWave, mul_comm]
  have hmul := hexp.const_smul A
  convert hmul using 1
  ext v
  simp only [smul_apply, smul_eq_mul, mul_assoc]

private lemma fderiv_mul_jeansPlaneWave_single (A : ℂ) (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => A * jeansPlaneWave k ω t y) x
        (EuclideanSpace.single j 1) =
      Complex.I * (k j : ℂ) * A * jeansPlaneWave k ω t x := by
  rw [(hasFDerivAt_mul_jeansPlaneWave_x A k ω t x).fderiv]
  simp only [smul_apply, wavePhaseCLM_apply, smul_eq_mul]
  have hinner : inner ℝ k (EuclideanSpace.single j (1 : ℝ)) = k j := by
    simp [EuclideanSpace.inner_single_right]
  rw [hinner]
  ring

private lemma laplacian_mul_jeansPlaneWave (P : ℂ) (k : EuclideanSpace ℝ (Fin 3)) (ω : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 3) => P * jeansPlaneWave k ω t y) x =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * P * jeansPlaneWave k ω t x := by
  let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun y => P * jeansPlaneWave k ω t y
  have hfderiv : fderiv ℝ f = fun y => f y • wavePhaseCLM k := by
    funext y
    exact (hasFDerivAt_mul_jeansPlaneWave_x P k ω t y).fderiv
  have h2 : HasFDerivAt (fderiv ℝ f)
      (((P * jeansPlaneWave k ω t x) • wavePhaseCLM k).smulRight (wavePhaseCLM k)) x := by
    rw [hfderiv]
    exact (hasFDerivAt_mul_jeansPlaneWave_x P k ω t x).smul_const (wavePhaseCLM k)
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  have hterm : ∀ j : Fin 3,
      iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.basisFun (Fin 3) ℝ j, EuclideanSpace.basisFun (Fin 3) ℝ j] =
        -(((k j : ℝ) ^ 2 : ℝ) : ℂ) * P * jeansPlaneWave k ω t x := by
    intro j
    rw [iteratedFDeriv_two_apply, h2.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      wavePhaseCLM_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hinner : inner ℝ k (EuclideanSpace.basisFun (Fin 3) ℝ j) = k j := by
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    rw [hinner]
    push_cast
    linear_combination ((k j : ℂ) ^ 2 * P * jeansPlaneWave k ω t x) * Complex.I_sq
  simp_rw [hterm]
  have hsum : (∑ j : Fin 3, -(((k j : ℝ) ^ 2 : ℝ) : ℂ) * P * jeansPlaneWave k ω t x) =
      -((∑ j : Fin 3, (k j : ℝ) ^ 2 : ℝ) : ℂ) * P * jeansPlaneWave k ω t x := by
    push_cast
    simp only [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hsum]
  have hnorm : (∑ j : Fin 3, (k j : ℝ) ^ 2) = ‖k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]

private lemma jeansPlaneWaveSolves_iff (G ρ₀ cₛ : ℝ)
    (k : EuclideanSpace ℝ (Fin 3)) (ω C : ℂ) (V : Fin 3 → ℂ) (P : ℂ) :
    JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P ↔
      ((ρ₀ : ℂ) * (∑ j : Fin 3, (k j : ℂ) * V j) = ω * C) ∧
      (∀ j : Fin 3, ω * V j = (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P) * (k j : ℂ)) ∧
      (-((‖k‖ ^ 2 : ℝ) : ℂ) * P = ((4 * Real.pi * G : ℝ) : ℂ) * C) := by
  unfold JeansPlaneWaveSolves
  dsimp only
  simp_rw [deriv_mul_jeansPlaneWave_t, fderiv_mul_jeansPlaneWave_single,
    laplacian_mul_jeansPlaneWave]
  constructor
  · intro h
    obtain ⟨hcont, hmom, hpois⟩ := h 0 0
    have hw : jeansPlaneWave k ω 0 0 ≠ 0 := jeansPlaneWave_ne_zero k ω 0 0
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (Complex.I * ((ρ₀ : ℂ) * (∑ j : Fin 3, (k j : ℂ) * V j) - ω * C)) *
          jeansPlaneWave k ω 0 0 = 0 := by
        calc
          (Complex.I * ((ρ₀ : ℂ) * (∑ j : Fin 3, (k j : ℂ) * V j) - ω * C)) *
              jeansPlaneWave k ω 0 0
              = -Complex.I * ω * C * jeansPlaneWave k ω 0 0 +
                (ρ₀ : ℂ) * ∑ j : Fin 3,
                  Complex.I * (k j : ℂ) * V j * jeansPlaneWave k ω 0 0 := by
                rw [← Finset.sum_mul]
                simp_rw [mul_assoc]
                rw [← Finset.mul_sum]
                ring
          _ = 0 := hcont
      have h2 := (mul_eq_zero.mp h1).resolve_right hw
      have h3 := (mul_eq_zero.mp h2).resolve_left hI
      exact sub_eq_zero.mp h3
    · intro j
      have hmj := hmom j
      have h1 : (Complex.I * (ω * V j - (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P) * (k j : ℂ))) *
          jeansPlaneWave k ω 0 0 = 0 := by
        linear_combination -hmj
      have h2 := (mul_eq_zero.mp h1).resolve_right hw
      have h3 := (mul_eq_zero.mp h2).resolve_left hI
      exact sub_eq_zero.mp h3
    · have h1 : (-((‖k‖ ^ 2 : ℝ) : ℂ) * P - ((4 * Real.pi * G : ℝ) : ℂ) * C) *
          jeansPlaneWave k ω 0 0 = 0 := by
        linear_combination hpois
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hw)
  · rintro ⟨hcont, hmom, hpois⟩ t x
    refine ⟨?_, ?_, ?_⟩
    · calc
        -Complex.I * ω * C * jeansPlaneWave k ω t x +
            (ρ₀ : ℂ) * ∑ j : Fin 3, Complex.I * (k j : ℂ) * V j * jeansPlaneWave k ω t x
            = Complex.I * ((ρ₀ : ℂ) * (∑ j : Fin 3, (k j : ℂ) * V j) - ω * C) *
                jeansPlaneWave k ω t x := by
              rw [← Finset.sum_mul]
              simp_rw [mul_assoc]
              rw [← Finset.mul_sum]
              ring
        _ = 0 := by rw [hcont, sub_self, mul_zero, zero_mul]
    · intro j
      have hmj := hmom j
      linear_combination -Complex.I * jeansPlaneWave k ω t x * hmj
    · linear_combination jeansPlaneWave k ω t x * hpois

private lemma sum_k_sq_complex (k : EuclideanSpace ℝ (Fin 3)) :
    (∑ j : Fin 3, (k j : ℂ) ^ 2) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  have hreal : (∑ j : Fin 3, (k j : ℝ) ^ 2) = ‖k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [← hreal]
  push_cast
  rfl

/-- Jeans instability for a uniform static barotropic medium with positive gravitational
constant `G`, background density `ρ₀` and sound speed `cₛ`. For a nonzero real wavevector `k` and
nonzero complex density amplitude `C`, velocity and potential amplitudes solving the linearized
Euler–Poisson system exist exactly when `ω² = cₛ² ‖k‖² - 4πGρ₀`, including `ω = 0`. Every solution
has `P = -4πGC / ‖k‖²`; when `ω ≠ 0`, its velocity is `ωC k / (ρ₀ ‖k‖²)`.

Set `kJ = sqrt (4πGρ₀) / cₛ`. Above `kJ` the two real frequencies give periodic density modes
with constant magnitude. Below `kJ` there is a growing mode with frequency `iγ`, where
`γ = sqrt (4πGρ₀ - cₛ² ‖k‖²) > 0`, and temporal factor `exp (γt)`. Equivalently the wavelength
`2π / ‖k‖` exceeds the Jeans length `lambdaJ = 2π / kJ = sqrt (πcₛ² / (Gρ₀))`. The Jeans mass in the
convention `MJ = (4/3)πρ₀lambdaJ³` equals `(4/3)πρ₀ (πcₛ² / (Gρ₀))^(3/2)`, with real exponent.

The background potential is set to zero (the Jeans swindle), and only the perturbation Poisson
equation is imposed.

Source: MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, lecture notes, Section 1.12,
“Stability: Jeans mass and spiral structure”, Eqs. (1.174)–(1.186), for the perturbation equations,
the scalar dispersion relation and the length and mass convention; the notes do not construct the
vector amplitudes for the converse direction.
https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/ -/
public theorem jeans_instability (G ρ₀ cₛ : ℝ) (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hcₛ : 0 < cₛ) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (ω C : ℂ) (hC : C ≠ 0) :
    let kJ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀) / cₛ
    let lambdaJ : ℝ := 2 * Real.pi / kJ
    let MJ : ℝ := (4 / 3 : ℝ) * Real.pi * ρ₀ * lambdaJ ^ 3
    ((∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P) ↔
      ω ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ)) ∧
    (∀ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω C V P →
      P = -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ) ∧
      (ω ≠ 0 → ∀ j : Fin 3,
        V j = (ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ))) ∧
    (kJ < ‖k‖ →
      let Ω : ℝ := Real.sqrt (cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀)
      0 < Ω ∧
      (∀ ω' : ℂ,
        (∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω' C V P) ↔
          ω' = (Ω : ℂ) ∨ ω' = -(Ω : ℂ)) ∧
      (∀ ω' : ℂ, ω' = (Ω : ℂ) ∨ ω' = -(Ω : ℂ) →
        ∀ x : EuclideanSpace ℝ (Fin 3),
          Function.Periodic (fun t : ℝ => C * jeansPlaneWave k ω' t x)
            (2 * Real.pi / Ω) ∧
          ∀ t : ℝ, ‖C * jeansPlaneWave k ω' t x‖ = ‖C‖)) ∧
    (‖k‖ < kJ →
      let γ : ℝ := Real.sqrt (4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2)
      0 < γ ∧
      ∃ (V : Fin 3 → ℂ) (P : ℂ),
        JeansPlaneWaveSolves G ρ₀ cₛ k (Complex.I * (γ : ℂ)) C V P ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          jeansPlaneWave k (Complex.I * (γ : ℂ)) t x =
            jeansPlaneWave k (Complex.I * (γ : ℂ)) 0 x * (Real.exp (γ * t) : ℂ)) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
          ‖C * jeansPlaneWave k (Complex.I * (γ : ℂ)) t x‖ = ‖C‖ * Real.exp (γ * t))) ∧
    lambdaJ = Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) ∧
    (lambdaJ < 2 * Real.pi / ‖k‖ ↔ ‖k‖ < kJ) ∧
    MJ = (4 / 3 : ℝ) * Real.pi * ρ₀ *
      (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ (3 / 2 : ℝ) := by
  intro kJ lambdaJ MJ
  have hkn_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hkn2_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos hkn_pos
  have hkn2_c : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkn2_pos.ne'
  have hρ₀_c : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀.ne'
  have hdisp : ∀ ω' : ℂ,
      (∃ (V : Fin 3 → ℂ) (P : ℂ), JeansPlaneWaveSolves G ρ₀ cₛ k ω' C V P) ↔
        ω' ^ 2 = ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) := by
    intro ω'
    constructor
    · rintro ⟨V, P, hsol⟩
      rw [jeansPlaneWaveSolves_iff] at hsol
      obtain ⟨hcont, hmom, hpois⟩ := hsol
      have hsum : ω' * (∑ j : Fin 3, (k j : ℂ) * V j) =
          (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.mul_sum, ← sum_k_sq_complex k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmj := hmom j
        linear_combination (k j : ℂ) * hmj
      have h1 : (ρ₀ : ℂ) * (ω' * (∑ j : Fin 3, (k j : ℂ) * V j)) = ω' ^ 2 * C := by
        linear_combination ω' * hcont
      have h2 : (ρ₀ : ℂ) * ((((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C + P) * ((‖k‖ ^ 2 : ℝ) : ℂ)) =
          ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) * C := by
        have hdiv : (ρ₀ : ℂ) * ((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) = ((cₛ ^ 2 : ℝ) : ℂ) := by
          push_cast
          field_simp [hρ₀_c]
        push_cast at hdiv hpois ⊢
        linear_combination ((‖k‖ : ℂ) ^ 2 * C) * hdiv - (ρ₀ : ℂ) * hpois
      have hmul : ω' ^ 2 * C =
          ((cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ : ℝ) : ℂ) * C := by
        rw [← h1, hsum, h2]
      exact mul_right_cancel₀ hC hmul
    · intro hω'
      let P : ℂ := -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ)
      let V : Fin 3 → ℂ := fun j => (ω' * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ)
      refine ⟨V, P, ?_⟩
      rw [jeansPlaneWaveSolves_iff]
      refine ⟨?_, ?_, ?_⟩
      · have hsum : (∑ j : Fin 3, (k j : ℂ) * V j) =
            (ω' * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * ((‖k‖ ^ 2 : ℝ) : ℂ) := by
          rw [← sum_k_sq_complex k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp only [V]; ring
        rw [hsum]
        push_cast
        field_simp [hρ₀_c, Complex.ofReal_ne_zero.mpr hkn_pos.ne']
      · intro j
        simp only [V, P]
        have hkn_c : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkn_pos.ne'
        push_cast at hω' ⊢
        field_simp [hρ₀_c, hkn_c]
        rw [hω']
        ring
      · simp only [P]
        field_simp [hkn2_c]
  have h4pi : 0 < 4 * Real.pi * G * ρ₀ := by positivity
  have hkJ_pos : 0 < kJ := by
    simp only [kJ]
    positivity
  have hkJ_sq : kJ ^ 2 = 4 * Real.pi * G * ρ₀ / cₛ ^ 2 := by
    simp only [kJ]
    rw [div_pow, Real.sq_sqrt h4pi.le]
  have hlambdaJ : lambdaJ = Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) := by
    have hnonneg : 0 ≤ lambdaJ := by
      simp only [lambdaJ]
      positivity
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hnonneg]
    simp only [lambdaJ]
    rw [div_pow, hkJ_sq]
    field_simp [hG.ne', hρ₀.ne', hcₛ.ne', Real.pi_ne_zero]
    norm_num
  refine ⟨hdisp ω, ?_, ?_, ?_, hlambdaJ, ?_, ?_⟩
  · intro V P hsol
    have hωsq := (hdisp ω).mp ⟨V, P, hsol⟩
    rw [jeansPlaneWaveSolves_iff] at hsol
    obtain ⟨_, hmom, hpois⟩ := hsol
    have hP : P = -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ) := by
      field_simp [hkn2_c]
      linear_combination -hpois
    refine ⟨hP, fun hω j => ?_⟩
    have hmj := hmom j
    rw [hP] at hmj
    have hkn_c : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkn_pos.ne'
    have hrhs : (((cₛ ^ 2 / ρ₀ : ℝ) : ℂ) * C +
        -((4 * Real.pi * G : ℝ) : ℂ) * C / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ) =
        ω * ((ω * C / ((ρ₀ * ‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ)) := by
      push_cast at hωsq ⊢
      field_simp [hρ₀_c, hkn_c]
      rw [hωsq]
      ring
    rw [hrhs] at hmj
    exact mul_left_cancel₀ hω hmj
  · intro hgt Ω
    have hpos : 0 < cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ := by
      have hsq : kJ ^ 2 < ‖k‖ ^ 2 := sq_lt_sq' (by linarith) hgt
      rw [hkJ_sq, div_lt_iff₀ (sq_pos_of_pos hcₛ)] at hsq
      linarith
    have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr hpos
    have hΩ_sq : Ω ^ 2 = cₛ ^ 2 * ‖k‖ ^ 2 - 4 * Real.pi * G * ρ₀ := Real.sq_sqrt hpos.le
    refine ⟨hΩ_pos, ?_, ?_⟩
    · intro ω'
      rw [hdisp ω', ← hΩ_sq]
      push_cast
      exact sq_eq_sq_iff_eq_or_eq_neg
    · intro ω' hω' x
      have hper : Function.Periodic (fun t : ℝ => C * jeansPlaneWave k ω' t x)
          (2 * Real.pi / Ω) := by
        intro t
        dsimp only [jeansPlaneWave]
        rcases hω' with rfl | rfl
        · have harg : Complex.I * ((inner ℝ k x : ℂ) - (Ω : ℂ) * ((t + 2 * Real.pi / Ω : ℝ) : ℂ)) =
              Complex.I * ((inner ℝ k x : ℂ) - (Ω : ℂ) * (t : ℂ)) -
                (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr hΩ_pos.ne']
            ring
          rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        · have harg : Complex.I * ((inner ℝ k x : ℂ) - -(Ω : ℂ) * ((t + 2 * Real.pi / Ω : ℝ) : ℂ)) =
              Complex.I * ((inner ℝ k x : ℂ) - -(Ω : ℂ) * (t : ℂ)) +
                (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [Complex.ofReal_ne_zero.mpr hΩ_pos.ne']
            ring
          rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      refine ⟨hper, fun t => ?_⟩
      rw [norm_mul]
      rcases hω' with rfl | rfl
      · have harg : Complex.I * ((inner ℝ k x : ℂ) - (Ω : ℂ) * (t : ℂ)) =
            ((inner ℝ k x - Ω * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [jeansPlaneWave, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      · have harg : Complex.I * ((inner ℝ k x : ℂ) - -(Ω : ℂ) * (t : ℂ)) =
            ((inner ℝ k x + Ω * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [jeansPlaneWave, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  · intro hlt γ
    have hpos : 0 < 4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2 := by
      have hsq : ‖k‖ ^ 2 < kJ ^ 2 := sq_lt_sq' (by linarith) hlt
      rw [hkJ_sq, lt_div_iff₀ (sq_pos_of_pos hcₛ)] at hsq
      linarith
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hpos
    have hγ_sq : γ ^ 2 = 4 * Real.pi * G * ρ₀ - cₛ ^ 2 * ‖k‖ ^ 2 := Real.sq_sqrt hpos.le
    have hsol_ex : ∃ (V : Fin 3 → ℂ) (P : ℂ),
        JeansPlaneWaveSolves G ρ₀ cₛ k (Complex.I * (γ : ℂ)) C V P := by
      rw [hdisp]
      have h1 : (Complex.I * (γ : ℂ)) ^ 2 = -((γ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [mul_pow, Complex.I_sq]
        ring
      rw [h1, hγ_sq]
      push_cast
      ring
    obtain ⟨V, P, hsol⟩ := hsol_ex
    refine ⟨hγ_pos, V, P, hsol, ?_, ?_⟩
    · intro t x
      have harg : Complex.I * ((inner ℝ k x : ℂ) - Complex.I * (γ : ℂ) * (t : ℂ)) =
          Complex.I * ((inner ℝ k x : ℂ) - Complex.I * (γ : ℂ) * ((0 : ℝ) : ℂ)) +
            ((γ * t : ℝ) : ℂ) := by
        push_cast
        linear_combination -((γ : ℂ) * (t : ℂ)) * Complex.I_sq
      rw [jeansPlaneWave, jeansPlaneWave, harg, Complex.exp_add, Complex.ofReal_exp]
    · intro t x
      have harg : Complex.I * ((inner ℝ k x : ℂ) - Complex.I * (γ : ℂ) * (t : ℂ)) =
          ((inner ℝ k x : ℝ) : ℂ) * Complex.I + ((γ * t : ℝ) : ℂ) := by
        push_cast
        linear_combination -((γ : ℂ) * (t : ℂ)) * Complex.I_sq
      rw [jeansPlaneWave, harg, Complex.exp_add, norm_mul, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_ofReal]
  · simp only [lambdaJ]
    rw [div_lt_div_iff₀ hkJ_pos hkn_pos]
    constructor
    · intro h; nlinarith [Real.pi_pos]
    · intro h; nlinarith [Real.pi_pos]
  · simp only [MJ]
    rw [hlambdaJ]
    have harg : 0 ≤ Real.pi * cₛ ^ 2 / (G * ρ₀) := by positivity
    have hpow : Real.sqrt (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ 3 =
        (Real.pi * cₛ ^ 2 / (G * ρ₀)) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul harg]
      norm_num
    rw [hpow]

end WantedExt.Physics
