/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.JeansInstability
public import PhyslibExt.ClassicalMechanics.Acoustics.LinearizedEquations
public import Mathlib.LinearAlgebra.Matrix.Dual

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane waves in a compressible fluid at rest

The linearized mass, momentum and entropy balances determine the shear and longitudinal modes.

## i. Overview

The wave vector `q` is real and the frequency `ω` may be complex. The common factor is
`jeansPlaneWave q ω t x`, namely `exp (i (q · x - ω t))`. Spatial derivatives act in real
coordinate directions on complex components, so the divergence is the sum of the diagonal
entries of the derivative, separately on real and imaginary parts. The dot product is bilinear.

## ii. Key results

- `RestModes.plane_wave_equations` identifies physical modes with reduced amplitudes.
- `RestModes.amplitude_classification` gives the longitudinal cubic and all its amplitudes.
- `RestModes.shear_polarizations` gives the unique shear frequency and the transverse plane.

## iii. Table of contents

- A. Plane waves and viscous stress
- B. Equilibrium and the classical balances
- C. Reduction to dimensionless variables
- D. Longitudinal and shear modes

## iv. References

- G. Farag, *Beyond ideal gas: a comprehensive analysis of linear wave dynamics in arbitrary
  compressible fluids*, J. Fluid Mech. 1020 (2025), A43, §§2–5, pp. 3–11 (not read; unverified).
- J. F. Camacho and R. F. Rodríguez, *Equilibrium and Nonequilibrium Hydrodynamic Modes of a
  Nematic Liquid Crystal*, in *Non-Equilibrium Particle Dynamics*, IntechOpen (2019), §§5–5.1,
  pp. 8–9, §6.2, (17)–(19), (22)–(23), pp. 13–15, for comparison of coefficients only
  (not read; unverified).
-/

@[expose] public noncomputable section

open Complex WantedExt.Physics

namespace RestModes

/-! ## A. Plane waves and viscous stress -/

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Vec" => Fin 3 → ℂ

/-- The three real coordinates of the wave vector viewed as complex numbers. -/
def waveVector (q : Space) : Vec := fun i => q i

/-- A scalar component with amplitude `A` and the common space-time factor. -/
def wave (q : Space) (ω A : ℂ) (t : ℝ) : Space → ℂ := fun x => A * jeansPlaneWave q ω t x

/-- A spatial partial derivative in the real coordinate direction `j`. -/
def dx (j : Fin 3) (f : Space → ℂ) (x : Space) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Entry `(i,j)` of the linear viscous stress on a complex velocity perturbation `u` at a
fixed time. `η` is shear viscosity and `ζ` is bulk viscosity. Pressure is not included. -/
def stress (η ζ : ℝ) (u : Fin 3 → Space → ℂ) (i j : Fin 3) (x : Space) : ℂ :=
  η * (dx j (u i) x + dx i (u j) x) +
    ((ζ : ℂ) - 2 * η / 3) * (∑ l, dx l (u l) x) * if j = i then 1 else 0

variable (q : Space) (ω : ℂ)

private lemma wave_coordinate (A : ℂ) (t : ℝ) (x : Space) (j : Fin 3) :
    fderiv ℝ (fun y => A * jeansPlaneWave q ω t y) x (EuclideanSpace.single j 1) =
      I * (q j : ℂ) * A * jeansPlaneWave q ω t x := by
  have h : HasFDerivAt (fun y : Space => (inner ℝ q y : ℂ))
      (ofRealCLM.comp (innerSL ℝ q)) x := (ofRealCLM.comp (innerSL ℝ q)).hasFDerivAt
  unfold jeansPlaneWave
  rw [(((h.sub_const (ω * t)).const_mul I).cexp.const_mul A).fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  ring

private lemma wave_time (A : ℂ) (t : ℝ) (x : Space) :
    deriv (fun s => A * jeansPlaneWave q ω s x) t =
      -I * ω * A * jeansPlaneWave q ω t x := by
  have h := ((hasDerivAt_id' t).ofReal_comp.const_mul ω).const_sub (inner ℝ q x : ℂ)
  unfold jeansPlaneWave
  rw [((h.const_mul I).cexp.const_mul A).deriv]
  simp only [ofReal_one, mul_one]
  ring

private lemma div_wave (U : Vec) (t : ℝ) (x : Space) :
    ∑ j, dx j (wave q ω (U j) t) x = I * (waveVector q ⬝ᵥ U) * jeansPlaneWave q ω t x := by
  unfold dx wave
  simp only [wave_coordinate, waveVector, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The amplitude row of the viscous stress for a velocity with amplitude `U`. -/
private def stressRow (η ζ : ℝ) (U : Vec) (i : Fin 3) : Vec :=
  I • ((η : ℂ) • (U i • waveVector q + waveVector q i • U) +
    (((ζ : ℂ) - 2 * η / 3) * (waveVector q ⬝ᵥ U)) • Pi.single i (1 : ℂ))

private lemma stress_wave (η ζ : ℝ) (U : Vec) (i j : Fin 3) (t : ℝ) :
    stress η ζ (fun l => wave q ω (U l) t) i j = wave q ω (stressRow q η ζ U i j) t := by
  funext x
  unfold stress
  rw [div_wave]
  unfold dx wave
  simp only [wave_coordinate, stressRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Pi.single_apply, waveVector]
  split_ifs <;> ring

private lemma div_stress (η ζ : ℝ) (U : Vec) (i : Fin 3) (t : ℝ) (x : Space) :
    ∑ j, dx j (stress η ζ (fun l => wave q ω (U l) t) i j) x =
      I * (I * (η * (waveVector q ⬝ᵥ waveVector q) * U i +
        ((ζ : ℂ) + η / 3) * waveVector q i *
        (waveVector q ⬝ᵥ U))) * jeansPlaneWave q ω t x := by
  simp_rw [stress_wave]
  rw [div_wave]
  simp only [stressRow, dotProduct_smul, dotProduct_add, dotProduct_single_one, smul_eq_mul]
  ring

/-! ## B. Equilibrium and the classical balances -/

/-- A uniform equilibrium for the linearized compressible Newtonian fluid in three dimensions.
`QuiescentFluid` supplies only the rest density, pressure, adiabatic sound speed and isentropic
pressure data. The two other equation-of-state slices record the partial derivatives used at
equilibrium. The transport coefficients are constant and isotropic. -/
structure Fluid extends Acoustics.QuiescentFluid where
  /-- Absolute temperature. -/
  T : ℝ
  /-- Specific entropy at rest. -/
  s : ℝ
  /-- Shear viscosity. -/
  η : ℝ
  /-- Bulk viscosity. -/
  ζ : ℝ
  /-- Thermal conductivity. -/
  κ : ℝ
  /-- Specific heat per unit mass at constant pressure. -/
  Cp : ℝ
  /-- Specific heat per unit mass at constant volume. -/
  Cv : ℝ
  /-- Isothermal sound speed. -/
  cT : ℝ
  /-- Grüneisen parameter. -/
  h : ℝ
  /-- Pressure as a function of density along the isotherm through the rest state. -/
  isotherm : ℝ → ℝ
  /-- Temperature as a function of density at fixed specific entropy `s`. -/
  adiabat : ℝ → ℝ
  /-- Temperature is positive. -/
  T_pos : 0 < T
  /-- Shear viscosity is positive. -/
  η_pos : 0 < η
  /-- Bulk viscosity is nonnegative. -/
  ζ_nonneg : 0 ≤ ζ
  /-- Thermal conductivity is positive. -/
  κ_pos : 0 < κ
  /-- The constant-volume heat capacity is positive. -/
  Cv_pos : 0 < Cv
  /-- The constant-pressure heat capacity is larger. -/
  Cv_lt_Cp : Cv < Cp
  /-- The isothermal speed is positive. -/
  cT_pos : 0 < cT
  /-- The isotherm passes through the rest state. -/
  isotherm_eq : isotherm ρ₀ = p₀
  /-- Isothermal pressure derivative. -/
  isotherm_deriv : HasDerivAt isotherm (cT ^ 2) ρ₀
  /-- The isentrope passes through the rest temperature. -/
  adiabat_eq : adiabat ρ₀ = T
  /-- Isentropic temperature derivative defining `h`. -/
  adiabat_deriv : HasDerivAt adiabat (h * T / ρ₀) ρ₀
  /-- The ratio of squared sound speeds is the heat-capacity ratio. -/
  sound : cT ^ 2 = c₀ ^ 2 / (Cp / Cv)
  /-- The Grüneisen relation at equilibrium. -/
  heat : h ^ 2 * Cv * T / c₀ ^ 2 = 1 - 1 / (Cp / Cv)

variable (F : Fluid)

/-- Kinematic shear viscosity. -/
def Fluid.ν := F.η / F.ρ₀

/-- Thermal diffusivity. -/
def Fluid.DT := F.κ / (F.ρ₀ * F.Cp)

/-- Ratio of specific heats. -/
def Fluid.γ := F.Cp / F.Cv

/-- Longitudinal viscosity coefficient. -/
def Fluid.b := (4 * F.η / 3 + F.ζ) / F.ρ₀

/-- Pressure amplitude given the density and specific entropy amplitudes `d` and `s`. -/
def pressure (d s : ℂ) : ℂ :=
  (F.c₀ : ℂ) ^ 2 * d + (F.ρ₀ : ℂ) * F.T * F.h * s

/-- Temperature amplitude from the pressure and entropy closure. -/
def temperature (d s : ℂ) : ℂ :=
  F.T * (F.h / ((F.ρ₀ : ℂ) * (F.c₀ : ℂ) ^ 2) * pressure F d s + s / F.Cp)

/-- The `j`th component of the heat flux for temperature perturbation `θ` at fixed time. -/
def heatFlux (κ : ℝ) (θ : Space → ℂ) (j : Fin 3) (x : Space) : ℂ := -κ * dx j θ x

private lemma div_heat (κ : ℝ) (θ : ℂ) (t : ℝ) (x : Space) :
    ∑ j, dx j (heatFlux κ (wave q ω θ t) j) x =
      I * (-I * κ * (waveVector q ⬝ᵥ waveVector q) * θ) * jeansPlaneWave q ω t x := by
  have hf (j : Fin 3) : heatFlux κ (wave q ω θ t) j =
      wave q ω (((-I * κ * θ) • waveVector q) j) t := by
    funext y
    unfold heatFlux dx wave
    simp only [wave_coordinate, waveVector, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hf]
  rw [div_wave, dotProduct_smul, smul_eq_mul]
  ring

/-- Independent physical amplitudes: density, velocity and specific entropy. -/
abbrev Amplitudes := ℂ × (Fin 3 → ℂ) × ℂ

/-- A mode is a nonzero triple of constant complex amplitudes whose plane waves satisfy the
source-free linearized mass, momentum and entropy balances everywhere. Pressure and temperature
are fixed by the closure, stress by the Newtonian law and heat flux by Fourier's law. The stress
divergence is taken row by row. -/
def IsMode (F : Fluid) (q : Space) (ω : ℂ) (z : Amplitudes) : Prop :=
  let d := z.1
  let U := z.2.1
  let s := z.2.2
  z ≠ 0 ∧ ∀ (t : ℝ) (x : Space),
    deriv (fun r => wave q ω d r x) t + F.ρ₀ * (∑ j, dx j (wave q ω (U j) t) x) = 0 ∧
    (∀ i, F.ρ₀ * deriv (fun r => wave q ω (U i) r x) t +
      dx i (wave q ω (pressure F d s) t) x -
      (∑ j, dx j (stress F.η F.ζ (fun l => wave q ω (U l) t) i j) x) = 0) ∧
    (F.ρ₀ : ℂ) * F.T * deriv (fun r => wave q ω s r x) t +
      (∑ j, dx j (heatFlux F.κ (wave q ω (temperature F d s) t) j) x) = 0

/-- The Fourier coefficient of the momentum balance after cancelling `-i` times the wave. -/
private def momentum (d : ℂ) (U : Vec) (s : ℂ) (i : Fin 3) : ℂ :=
  F.ρ₀ * ω * U i - waveVector q i * pressure F d s +
    I * (F.η * (‖q‖ : ℂ) ^ 2 * U i + ((F.ζ : ℂ) + F.η / 3) * waveVector q i *
      (waveVector q ⬝ᵥ U))

private lemma mode_iff (d : ℂ) (U : Vec) (s : ℂ) :
    IsMode F q ω (d, U, s) ↔ (d, U, s) ≠ 0 ∧
      ω * d - F.ρ₀ * (waveVector q ⬝ᵥ U) = 0 ∧
      (∀ i, momentum q ω F d U s i = 0) ∧
      (F.ρ₀ : ℂ) * F.T * ω * s + I * F.κ * (‖q‖ : ℂ) ^ 2 * temperature F d s = 0 := by
  have cancel (t : ℝ) (x : Space) (z : ℂ) :
      -I * jeansPlaneWave q ω t x * z = 0 ↔ z = 0 :=
    mul_eq_zero_iff_left (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (exp_ne_zero _))
  have hnorm : waveVector q ⬝ᵥ waveVector q = (‖q‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
    simp [dotProduct, waveVector, pow_two]
  unfold IsMode
  dsimp only
  simp_rw [div_wave, div_stress, div_heat, hnorm]
  unfold dx wave
  simp only [wave_time, wave_coordinate]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h t x => ?_⟩
  · obtain ⟨hd, hu, hs⟩ := h 0 0
    refine ⟨(cancel 0 0 _).mp ?_, fun i => (cancel 0 0 _).mp ?_, (cancel 0 0 _).mp ?_⟩
    · linear_combination hd
    · unfold momentum
      unfold waveVector at hu ⊢
      linear_combination hu i
    · linear_combination hs
  · obtain ⟨hd, hu, hs⟩ := h
    refine ⟨?_, fun i => ?_, ?_⟩
    · linear_combination (cancel t x _).mpr hd
    · unfold momentum at hu
      unfold waveVector at hu ⊢
      linear_combination (cancel t x _).mpr (hu i)
    · linear_combination (cancel t x _).mpr hs

/-! ## C. Reduction to dimensionless variables -/

/-- The unit wave direction, viewed in complex coordinates, for `‖q‖ > 0`. -/
def direction : Vec := (‖q‖ : ℂ)⁻¹ • waveVector q

/-- Frequency in units of sound speed times wave number. -/
def X (F : Fluid) (q : Space) (ω : ℂ) : ℂ := ω / ((F.c₀ : ℂ) * ‖q‖)

/-- Dimensionless thermal coefficient `γ D_T k / c`. -/
def L (F : Fluid) (q : Space) : ℂ := (F.γ : ℂ) * F.DT * ‖q‖ / F.c₀

/-- Dimensionless longitudinal viscous coefficient `b k / c`. -/
def V (F : Fluid) (q : Space) : ℂ := (F.b : ℂ) * ‖q‖ / F.c₀

/-- Scaled transverse velocity, density, longitudinal velocity and specific entropy, in order. -/
abbrev Scaled := (Fin 3 → ℂ) × ℂ × ℂ × ℂ

/-- Split velocity along the wave direction using the complex bilinear dot product, and scale
velocity by `c`, density by `ρ` and specific entropy by `c²/(Th)`. -/
def scale (F : Fluid) (q : Space) (z : Amplitudes) : Scaled :=
  let w := (direction q ⬝ᵥ z.2.1) / F.c₀
  ((F.c₀ : ℂ)⁻¹ • z.2.1 - w • direction q, z.1 / F.ρ₀, w,
    (F.T : ℂ) * F.h * z.2.2 / (F.c₀ : ℂ) ^ 2)

/-- Reconstruct the three independent physical amplitudes from `(v,a,w,e)`. -/
def recover (F : Fluid) (q : Space) (z : Scaled) : Amplitudes :=
  (F.ρ₀ * z.2.1, (F.c₀ : ℂ) • (z.1 + z.2.2.1 • direction q),
    (F.c₀ : ℂ) ^ 2 * z.2.2.2 / ((F.T : ℂ) * F.h))

/-- The three scalar equations coupling density, longitudinal velocity and entropy. -/
def Longitudinal (F : Fluid) (q : Space) (ω a w e : ℂ) : Prop :=
  X F q ω * a = w ∧ X F q ω * w = a + e - I * V F q * w ∧
    X F q ω * e = -I * L F q * ((1 - 1 / (F.γ : ℂ)) * a + e)

/-- The reduced equations for a nonzero tuple. The first component must be transverse. -/
def Reduced (F : Fluid) (q : Space) (ω : ℂ) (z : Scaled) : Prop :=
  z ≠ 0 ∧ direction q ⬝ᵥ z.1 = 0 ∧ (ω + I * F.ν * (‖q‖ : ℂ) ^ 2) • z.1 = 0 ∧
    Longitudinal F q ω z.2.1 z.2.2.1 z.2.2.2

private lemma h_ne : F.h ≠ 0 := by
  have hγ : 1 < F.Cp / F.Cv := (one_lt_div F.Cv_pos).2 F.Cv_lt_Cp
  have ht : 0 < 1 - 1 / (F.Cp / F.Cv) :=
    sub_pos.mpr ((div_lt_one (zero_lt_one.trans hγ)).2 hγ)
  rw [← F.heat] at ht
  intro he
  simp [he] at ht

private lemma direction_sq (hk : 0 < ‖q‖) : direction q ⬝ᵥ direction q = 1 := by
  rw [direction, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hn : (‖q‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  field_simp
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum]
  simp [dotProduct, waveVector, pow_two]

private lemma scale_perp (hk : 0 < ‖q‖) (z : Amplitudes) :
    direction q ⬝ᵥ (scale F q z).1 = 0 := by
  simp only [scale, dotProduct_sub, dotProduct_smul, smul_eq_mul, direction_sq q hk]
  ring

private lemma recover_scale : Function.LeftInverse (recover F q) (scale F q) := by
  rintro ⟨d, u, s⟩
  have hc := ofReal_ne_zero.mpr F.c₀_pos.ne'
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have ht := ofReal_ne_zero.mpr F.T_pos.ne'
  have hh := ofReal_ne_zero.mpr (h_ne F)
  simp only [recover, scale, sub_add_cancel, smul_inv_smul₀ hc, Prod.mk.injEq, true_and,
    mul_div_cancel₀ _ hr]
  field_simp

private lemma scale_recover (hk : 0 < ‖q‖) (v : Vec) (a w e : ℂ) (hv : direction q ⬝ᵥ v = 0) :
    scale F q (recover F q (v, a, w, e)) = (v, a, w, e) := by
  have hc := ofReal_ne_zero.mpr F.c₀_pos.ne'
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have ht := ofReal_ne_zero.mpr F.T_pos.ne'
  have hh := ofReal_ne_zero.mpr (h_ne F)
  simp only [scale, recover, dotProduct_smul, dotProduct_add, hv, direction_sq q hk, smul_eq_mul,
    mul_one, zero_add, inv_smul_smul₀ hc, mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ hr,
    add_sub_cancel_right, Prod.mk.injEq, true_and]
  field_simp

private lemma recovered_pressure (a e : ℂ) :
    pressure F (F.ρ₀ * a) ((F.c₀ : ℂ) ^ 2 * e / ((F.T : ℂ) * F.h)) =
      (F.ρ₀ : ℂ) * (F.c₀ : ℂ) ^ 2 * (a + e) := by
  have ht := ofReal_ne_zero.mpr F.T_pos.ne'
  have hh := ofReal_ne_zero.mpr (h_ne F)
  unfold pressure
  field_simp

private lemma recovered_temperature (a e : ℂ) :
    temperature F (F.ρ₀ * a) ((F.c₀ : ℂ) ^ 2 * e / ((F.T : ℂ) * F.h)) =
      (F.c₀ : ℂ) ^ 2 / ((F.h : ℂ) * F.Cv) * ((1 - 1 / (F.γ : ℂ)) * a + e) := by
  have hc := ofReal_ne_zero.mpr F.c₀_pos.ne'
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have ht := ofReal_ne_zero.mpr F.T_pos.ne'
  have hh := ofReal_ne_zero.mpr (h_ne F)
  have hv := ofReal_ne_zero.mpr F.Cv_pos.ne'
  have hp := ofReal_ne_zero.mpr (F.Cv_pos.trans F.Cv_lt_Cp).ne'
  have hrel : (F.h : ℂ) ^ 2 * F.Cv * F.T / (F.c₀ : ℂ) ^ 2 = 1 - 1 / (F.γ : ℂ) := by
    simpa [Fluid.γ] using congrArg Complex.ofReal F.heat
  rw [temperature, recovered_pressure]
  calc
    _ = (F.c₀ : ℂ) ^ 2 / ((F.h : ℂ) * F.Cv) *
        ((F.h : ℂ) ^ 2 * F.Cv * F.T / (F.c₀ : ℂ) ^ 2 * (a + e) + 1 / (F.γ : ℂ) * e) := by
      simp only [Fluid.γ, ofReal_div]
      field_simp
    _ = _ := by rw [hrel]; ring

private lemma axial_velocity (hk : 0 < ‖q‖) (v : Vec) (w : ℂ) (hv : direction q ⬝ᵥ v = 0) :
    waveVector q ⬝ᵥ ((F.c₀ : ℂ) • (v + w • direction q)) = (‖q‖ : ℂ) * F.c₀ * w := by
  have hq : waveVector q = (‖q‖ : ℂ) • direction q :=
    (smul_inv_smul₀ (ofReal_ne_zero.mpr hk.ne') _).symm
  rw [hq, smul_dotProduct, dotProduct_smul, dotProduct_add, dotProduct_smul,
    hv, direction_sq q hk]
  simp [mul_assoc]

private lemma split_force (hk : 0 < ‖q‖) (v : Vec) (hv : direction q ⬝ᵥ v = 0) (A B : ℂ) :
    (∀ i, A * v i + B * direction q i = 0) ↔ A • v = 0 ∧ B = 0 := by
  constructor
  · intro h
    have he : A • v + B • direction q = 0 := funext h
    have hb := congrArg (dotProduct (direction q)) he
    simp only [dotProduct_add, dotProduct_smul, hv, direction_sq q hk, smul_eq_mul,
      mul_zero, zero_add, mul_one, dotProduct_zero] at hb
    exact ⟨by simpa [hb] using he, hb⟩
  · rintro ⟨ha, rfl⟩ i
    simpa using congrFun ha i

private lemma momentum_iff (hk : 0 < ‖q‖) (v : Vec) (a w e : ℂ) (hv : direction q ⬝ᵥ v = 0) :
    (∀ i, momentum q ω F (F.ρ₀ * a) ((F.c₀ : ℂ) • (v + w • direction q))
      ((F.c₀ : ℂ) ^ 2 * e / ((F.T : ℂ) * F.h)) i = 0) ↔
      (ω + I * F.ν * (‖q‖ : ℂ) ^ 2) • v = 0 ∧ X F q ω * w = a + e - I * V F q * w := by
  have hc := ofReal_ne_zero.mpr F.c₀_pos.ne'
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have hn := ofReal_ne_zero.mpr hk.ne'
  have hm (i : Fin 3) : momentum q ω F (F.ρ₀ * a) ((F.c₀ : ℂ) • (v + w • direction q))
      ((F.c₀ : ℂ) ^ 2 * e / ((F.T : ℂ) * F.h)) i =
      (F.ρ₀ : ℂ) * F.c₀ * (ω + I * F.ν * (‖q‖ : ℂ) ^ 2) * v i +
      ((F.ρ₀ : ℂ) * (F.c₀ : ℂ) ^ 2 * ‖q‖ * (X F q ω * w - (a + e - I * V F q * w))) *
        direction q i := by
    have hq : waveVector q = (‖q‖ : ℂ) • direction q := (smul_inv_smul₀ hn _).symm
    rw [momentum, recovered_pressure, axial_velocity q F hk v w hv, hq]
    simp only [V, X, Fluid.ν, Fluid.b, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat]
    field_simp
    ring
  simp_rw [hm]
  rw [split_force q hk v hv, mul_smul, smul_eq_zero_iff_right (mul_ne_zero hr hc),
    mul_eq_zero_iff_left (mul_ne_zero (mul_ne_zero hr (pow_ne_zero 2 hc)) hn), sub_eq_zero]

private lemma entropy_iff (hk : 0 < ‖q‖) (a e : ℂ) :
    (F.ρ₀ : ℂ) * F.T * ω * ((F.c₀ : ℂ) ^ 2 * e / ((F.T : ℂ) * F.h)) +
      I * F.κ * (‖q‖ : ℂ) ^ 2 * temperature F (F.ρ₀ * a)
        ((F.c₀ : ℂ) ^ 2 * e / ((F.T : ℂ) * F.h)) = 0 ↔
    X F q ω * e = -I * L F q * ((1 - 1 / (F.γ : ℂ)) * a + e) := by
  have hc := ofReal_ne_zero.mpr F.c₀_pos.ne'
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have ht := ofReal_ne_zero.mpr F.T_pos.ne'
  have hh := ofReal_ne_zero.mpr (h_ne F)
  have hv := ofReal_ne_zero.mpr F.Cv_pos.ne'
  have hp := ofReal_ne_zero.mpr (F.Cv_pos.trans F.Cv_lt_Cp).ne'
  have hn := ofReal_ne_zero.mpr hk.ne'
  have hz : (F.ρ₀ : ℂ) * (F.c₀ : ℂ) ^ 3 * ‖q‖ / F.h ≠ 0 := by positivity
  rw [recovered_temperature]
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_left hz]
  apply iff_of_eq
  congr 1
  simp only [X, L, Fluid.γ, Fluid.DT, ofReal_div, ofReal_mul]
  field_simp
  ring

private lemma mode_recover (hk : 0 < ‖q‖) (v : Vec) (a w e : ℂ) (hv : direction q ⬝ᵥ v = 0) :
    IsMode F q ω (recover F q (v, a, w, e)) ↔ Reduced F q ω (v, a, w, e) := by
  have hc := ofReal_ne_zero.mpr F.c₀_pos.ne'
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have hn := ofReal_ne_zero.mpr hk.ne'
  have hz : recover F q (v, a, w, e) ≠ 0 ↔ (v, a, w, e) ≠ 0 := by
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rw [← scale_recover q F hk v a w e hv, h]
      simp [scale]
    · rw [h]
      simp [recover]
  have hm : ω * (F.ρ₀ * a) - F.ρ₀ * ((‖q‖ : ℂ) * F.c₀ * w) = 0 ↔ X F q ω * a = w := by
    rw [sub_eq_zero, X, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hc hn)]
    constructor
    · intro h
      apply mul_left_cancel₀ hr
      linear_combination h
    · intro h
      linear_combination (F.ρ₀ : ℂ) * h
  unfold recover at hz ⊢
  rw [mode_iff, hz, momentum_iff q ω F hk v a w e hv, entropy_iff, axial_velocity q F hk v w hv,
    hm]
  · simp only [Reduced, Longitudinal, hv, true_and]
    tauto
  · exact hk

/-- **Plane-wave equations for a compressible fluid at rest.** For a `Fluid` with constant
isotropic transport and the stated equilibrium relations, a real wave vector of positive
length and any complex frequency, `scale` is a bijection from the nonzero classical plane-wave
modes to the nonzero solutions of `Reduced`. Its inverse `recover` restores density, velocity
and specific entropy. The two closure laws, Newtonian stress and Fourier flux fix the other
amplitudes. The heat-capacity relation rules out zero Grüneisen parameter.

Source: G. Farag, *Beyond ideal gas: a comprehensive analysis of linear wave dynamics in
arbitrary compressible fluids*, J. Fluid Mech. 1020 (2025), A43, §§2–3, (2.1)–(2.7), (2.9),
(3.1)–(3.5), (3.8)–(3.16), pp. 3–9 (not read; unverified). The bijection is derived here. -/
lemma plane_wave_equations (hk : 0 < ‖q‖) :
    Set.BijOn (scale F q) {z | IsMode F q ω z} {z | Reduced F q ω z} ∧
    Function.LeftInverse (recover F q) (scale F q) ∧
    ∀ z, Reduced F q ω z → scale F q (recover F q z) = z := by
  have hinv := recover_scale q F
  have hright : ∀ z, Reduced F q ω z → scale F q (recover F q z) = z := by
    rintro ⟨v, a, w, e⟩ h
    exact scale_recover q F hk v a w e h.2.1
  have hiff : ∀ z : Scaled, direction q ⬝ᵥ z.1 = 0 →
      (IsMode F q ω (recover F q z) ↔ Reduced F q ω z) := by
    rintro ⟨v, a, w, e⟩
    exact mode_recover q ω F hk v a w e
  refine ⟨Set.BijOn.mk ?_ hinv.injective.injOn ?_, hinv, hright⟩
  · intro z hz
    exact (hiff _ (scale_perp q F hk z)).mp (by rwa [hinv z])
  · intro z hz
    exact ⟨recover F q z, (hiff z (show Reduced F q ω z from hz).2.1).mpr hz, hright z hz⟩

/-! ## D. Longitudinal and shear modes -/

/-- The rest-frame dispersion cubic at the scaled frequency `X = ω/(ck)`. -/
def cubic (F : Fluid) (q : Space) (ω : ℂ) : ℂ :=
  X F q ω ^ 3 + I * (L F q + V F q) * X F q ω ^ 2 -
    (1 + L F q * V F q) * X F q ω - I * L F q / F.γ

/-- The triple `(a,w,e)` of scaled amplitudes occurs in a physical mode with no transverse
velocity. -/
def IsLongitudinalTriple (F : Fluid) (q : Space) (ω a w e : ℂ) : Prop :=
  ∃ z, IsMode F q ω z ∧ scale F q z = (0, a, w, e)

private lemma triple_iff (hk : 0 < ‖q‖) (a w e : ℂ) :
    IsLongitudinalTriple F q ω a w e ↔ cubic F q ω = 0 ∧ a ≠ 0 ∧
      w = a * X F q ω ∧ e = a * (X F q ω ^ 2 + I * V F q * X F q ω - 1) := by
  have hb := (plane_wave_equations q ω F hk).1
  have hr : IsLongitudinalTriple F q ω a w e ↔ Reduced F q ω (0, a, w, e) := by
    change (0, a, w, e) ∈ scale F q '' {z | IsMode F q ω z} ↔ _
    rw [hb.image_eq]
    rfl
  let x := X F q ω
  let E := a * (x ^ 2 + I * V F q * x - 1)
  have hres : x * E - (-I * L F q * ((1 - 1 / (F.γ : ℂ)) * a + E)) = a * cubic F q ω := by
    unfold E x cubic
    linear_combination (a * L F q * V F q * X F q ω) * I_sq
  rw [hr]
  constructor
  · rintro ⟨hne, -, -, h₁, h₂, h₃⟩
    have hw : w = a * x := h₁.symm.trans (mul_comm _ _)
    have he : e = E := by
      rw [hw] at h₂
      unfold E x
      linear_combination -h₂
    have ha : a ≠ 0 := by
      intro ha
      apply hne
      rw [hw, he]
      simp [E, ha]
    rw [he] at h₃
    exact ⟨(mul_eq_zero_iff_left ha).mp (hres.symm.trans (sub_eq_zero.mpr h₃)), ha, hw, he⟩
  · rintro ⟨hf, ha, rfl, rfl⟩
    refine ⟨fun h => ha (congrArg (fun z : Scaled => z.2.1) h), dotProduct_zero _, smul_zero _,
      mul_comm _ _, by ring, sub_eq_zero.mp ?_⟩
    exact hres.trans (by rw [hf, mul_zero])

/-- **Longitudinal dispersion and amplitudes.** For every real wave vector of positive length
in the linearized fluid at rest, a complex frequency admits a longitudinal mode exactly when
its scaled frequency solves the cubic. At a root the triples are exactly the nonzero multiples
of `(1, X, X² + i V X - 1)`, without any multiplicity condition.

Source: G. Farag, *Beyond ideal gas: a comprehensive analysis of linear wave dynamics in
arbitrary compressible fluids*, J. Fluid Mech. 1020 (2025), A43, §§4–5, (4.2), (4.8),
(5.3)–(5.5), pp. 9–11 (not read; unverified). The amplitude classification is derived here. -/
lemma amplitude_classification (hk : 0 < ‖q‖) :
    ((∃ a w e, IsLongitudinalTriple F q ω a w e) ↔ cubic F q ω = 0) ∧
    ∀ a w e, IsLongitudinalTriple F q ω a w e ↔ cubic F q ω = 0 ∧ a ≠ 0 ∧
      w = a * X F q ω ∧ e = a * (X F q ω ^ 2 + I * V F q * X F q ω - 1) := by
  refine ⟨⟨?_, ?_⟩, triple_iff q ω F hk⟩
  · rintro ⟨a, w, e, h⟩
    exact ((triple_iff q ω F hk a w e).mp h).1
  · intro h
    exact ⟨1, _, _, (triple_iff q ω F hk 1 _ _).mpr ⟨h, one_ne_zero, rfl, rfl⟩⟩

/-- Pure shear has zero density and entropy amplitudes and a nonzero velocity amplitude
perpendicular to the real wave vector. -/
def IsShear (F : Fluid) (q : Space) (ω : ℂ) (u : Vec) : Prop :=
  u ≠ 0 ∧ waveVector q ⬝ᵥ u = 0 ∧ IsMode F q ω (0, u, 0)

/-- The shear frequency for the time convention `exp (-iωt)`. -/
def shearFrequency (F : Fluid) (q : Space) : ℂ := -(I * F.ν * (‖q‖ : ℂ) ^ 2)

/-- The complex plane perpendicular to the wave vector when `q ≠ 0`. -/
def transversePlane := LinearMap.ker (dotProductEquiv ℂ (Fin 3) (waveVector q))

private lemma shear_iff (u : Vec) :
    IsShear F q ω u ↔ u ≠ 0 ∧ u ∈ transversePlane q ∧ ω = shearFrequency F q := by
  unfold IsShear
  change _ ↔ u ≠ 0 ∧ waveVector q ⬝ᵥ u = 0 ∧ _
  refine and_congr_right fun hu => and_congr_right fun hp => ?_
  have hr := ofReal_ne_zero.mpr F.ρ₀_pos.ne'
  have hm : (∀ i, momentum q ω F 0 u 0 i = 0) ↔ ω = shearFrequency F q := by
    rw [shearFrequency, ← add_eq_zero_iff_eq_neg, ← smul_eq_zero_iff_left hu, funext_iff]
    refine forall_congr' fun i => ?_
    change _ ↔ (ω + I * F.ν * (‖q‖ : ℂ) ^ 2) * u i = 0
    rw [← mul_eq_zero_iff_left hr (b := (ω + I * F.ν * (‖q‖ : ℂ) ^ 2) * u i)]
    apply iff_of_eq
    congr 1
    simp only [momentum, hp, pressure, Fluid.ν, ofReal_div]
    field_simp
    ring
  rw [mode_iff, hm]
  simp [hu, hp, pressure, temperature]

/-- **Two transverse shear polarizations.** For any positive wave number in a `Fluid`, the
only frequency admitting pure shear is `-iνk²`. At this frequency the attainable velocities
together with zero form the whole complex plane perpendicular to the wave vector, of complex
dimension two. This describes only the pure shear modes, even at a shared frequency.

Source: G. Farag, *Beyond ideal gas: a comprehensive analysis of linear wave dynamics in
arbitrary compressible fluids*, J. Fluid Mech. 1020 (2025), A43, §§4–5, (4.2), (4.8),
(5.3)–(5.5), pp. 9–11 (not read; unverified). The amplitude space is derived here. -/
lemma shear_polarizations (hk : 0 < ‖q‖) :
    (∀ z : ℂ, (∃ u, IsShear F q z u) ↔ z = shearFrequency F q) ∧
    {u | u = 0 ∨ IsShear F q (shearFrequency F q) u} = (transversePlane q : Set (Fin 3 → ℂ)) ∧
    Module.finrank ℂ (transversePlane q) = 2 := by
  have hn : dotProductEquiv ℂ (Fin 3) (waveVector q) ≠ 0 := by
    intro he
    have hz := DFunLike.congr_fun he (direction q)
    rw [dotProductEquiv_apply_apply, LinearMap.zero_apply] at hz
    have hd := direction_sq q hk
    conv_lhs at hd => lhs; unfold direction
    rw [smul_dotProduct, hz, smul_zero] at hd
    exact zero_ne_one hd
  have hd : Module.finrank ℂ (transversePlane q) = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact Nat.add_right_cancel (show Module.finrank ℂ (transversePlane q) + 1 = 2 + 1 from h)
  refine ⟨fun z => ⟨?_, ?_⟩, ?_, hd⟩
  · rintro ⟨u, h⟩
    exact ((shear_iff q z F u).mp h).2.2
  · intro hz
    obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)
      (M := transversePlane q)).mp (by rw [hd]; decide)
    exact ⟨u, (shear_iff q z F u).mpr ⟨fun h => hu (Subtype.ext h), u.property, hz⟩⟩
  · ext u
    by_cases hu : u = 0 <;> simp [shear_iff, hu]

end RestModes
