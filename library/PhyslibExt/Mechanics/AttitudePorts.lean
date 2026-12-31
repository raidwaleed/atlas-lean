/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.QuaternionRotation
public import Physlib.Mathematics.Modules.CrossProductMatrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Attitude ports: quaternion angular-velocity correspondence and reaction-wheel momentum

## i. Overview

An attitude is a unit quaternion `q`; its rotation matrix is `R = rotMatrix q`, the matrix of the
action `v ↦ q v q⋆` on pure quaternions in the basis `i, j, k` (`QuaternionRotation.rotMatrix`).
With the body angular velocity `ω_B`, the quaternion kinematics are `q' = (1/2) q (0, ω_B)`, the
body vector multiplied on the right. Differentiating the action along this equation gives
`R' = R [ω_B]ₓ`, with `[ω]ₓ` Physlib's hat matrix, `[ω]ₓ v = ω ⨯₃ v`. This is the convention of
Physlib's rigid-body angular velocity: `R' = R Ω_body` with `Ω_body = [ω_B]ₓ`, and `ω_B` is
recovered as the vee of `Rᵀ R'`.

The kinematic equation keeps the quaternion norm, so a unit initial state stays unit for all
time; the equation alone, without this invariant, does not need `|q| = 1` for `R' = R [ω_B]ₓ`.
Multiplying on the left instead, `q' = (1/2) (0, ω) q`, gives `R' = [ω]ₓ R`: `ω` is then the
angular velocity in inertial components, a different frame convention, and the two products
differ in general.

Matrix-valued derivatives use Mathlib's default topology on matrices, the product topology; no
matrix norm is chosen.

A reaction wheel exchanges angular momentum with the body about a fixed axis, a principal axis
common to body and wheel, on which the gyroscopic term of Euler's equations vanishes. With `J_b`
the axial inertia of the body without the wheel, `I_w` that of the wheel, the body rate `ω`, the
wheel's spin rate `Ω` relative to the body, the motor torque `T_m` on the wheel (its reaction
`-T_m` acts on the body) and the external torque `τ_ext`, the body obeys `J_b ω' = τ_ext - T_m`
and the wheel `I_w (ω' + Ω') = T_m`. The locked inertia `J = J_b + I_w > 0`, the wheel's momentum
`h = I_w Ω` relative to the body and the commanded momentum rate `u = h'` turn these exactly into
the reduced model `J ω' = τ_ext - u`, `h' = u`, and `J ω + h = J_b ω + I_w (ω + Ω)` is the total
angular momentum about the axis. The motor torque is `T_m = u + I_w ω'`: it equals `u` while the
body rate is constant, so a motor-torque limit bounds `u` only up to `I_w |ω'|`. The total
momentum has rate `τ_ext`, so without external torque it is conserved whatever the command, and
the body rate changes by `-(h(t) - h(0)) / J`. The limits `|u| ≤ umax` on the commanded rate and
`|h| ≤ hmax` on the relative momentum, a wheel-speed limit, over a horizon `[0, T]` with `T ≥ 0`
become a condition on the command and the initial momentum, `|h(0) + ∫₀ᵗ u| ≤ hmax`, which every
command with `|u| ≤ umax` meets once `|h(0)| + umax T ≤ hmax`. A constant command `c` drives
`h(t) = h(0) + c t`; for `c ≠ 0` it reaches the momentum limit at a finite time and is
inadmissible on every longer horizon, whatever the command limit.

Model inputs: the quaternion product order and the body-frame reading of `ω_B` are fixed as
above; time is a real parameter; the wheel model is the scalar fixed-axis model above, with axial
components in one consistent unit system. Non-goals: discrete integration or renormalization
schemes (not exact continuous kinematics), Euler-angle charts, three-axis attitude dynamics,
multibody rotor dynamics, friction and motor models, and momentum management or desaturation
laws.

## ii. Key results

- `Mechanics.AttitudePorts.hasDerivAt_rotMatrix_mulVec`: the derivative of the action,
  `(R v)' = R (ω_B ⨯₃ v)`.
- `Mechanics.AttitudePorts.hasDerivAt_rotMatrix`: `R' = R [ω_B]ₓ`.
- `Mechanics.AttitudePorts.crossProductVee_transpose_mul_deriv_rotMatrix`: for a unit state, the
  vee of `Rᵀ R'` is `ω_B`.
- `Mechanics.AttitudePorts.norm_eq_one_of_hasDerivAt`: the kinematics keep a unit quaternion
  unit.
- `Mechanics.AttitudePorts.hasDerivAt_rotMatrix_of_left`: the left product gives `R' = [ω]ₓ R`.
- `Mechanics.AttitudePorts.hasDerivAt_wheel_totalMomentum`,
  `Mechanics.AttitudePorts.wheel_momentum_exchange`: the total momentum `J ω + h` has rate
  `τ_ext`, and without external torque the wheel and the body exchange momentum.
- `Mechanics.AttitudePorts.WheelAdmissible`, `Mechanics.AttitudePorts.wheelAdmissible_iff_integral`,
  `Mechanics.AttitudePorts.wheelAdmissible_of_reserve`: actuator admissibility on a horizon, as a
  condition on the command and from a momentum reserve.
- `Mechanics.AttitudePorts.constCommand_admissible_iff`,
  `Mechanics.AttitudePorts.constCommand_momentum_limit`: a constant command is admissible exactly
  when its endpoint momenta are, and a nonzero one reaches the momentum limit at a finite time.

## iii. Table of contents

- A. Body-rate quaternion kinematics and the rotation matrix
  - A.1. Private helpers
  - A.2. The derivative of the rotation matrix
- B. Norm preservation
- C. The other multiplication order
- D. Fixed-axis reaction wheel

## iv. References

- J. Diebel, *Representing Attitude: Euler Angles, Unit Quaternions, and Rotation Vectors*,
  2006: quaternion kinematics and their product conventions.
- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and
  Control*, 2014, ch. 3: attitude kinematics.
- L. D. Landau and E. M. Lifshitz, *Mechanics*, Section 35 (angular velocity in body axes).
- B. Wie, *Space Vehicle Dynamics and Control*, 2nd edition, 2008 (reaction wheels;
  momentum-exchange actuators and wheel momentum saturation).
- Mathlib's quaternions, `MathlibExt.Analysis.QuaternionRotation`, and Physlib's hat and vee maps
  (`Physlib.Mathematics.Modules.CrossProductMatrix`) and rigid-body angular velocity.
-/

@[expose] public section

open Quaternion
open scoped Matrix

namespace Mechanics.AttitudePorts

open QuaternionRotation Matrix

/-! ## A. Body-rate quaternion kinematics and the rotation matrix -/

/-- The pure quaternion `(0, u) = u₀ i + u₁ j + u₂ k` with imaginary coordinates `u`. -/
def pureQuat (u : Fin 3 → ℝ) : ℍ := ⟨0, u 0, u 1, u 2⟩

/-! ### A.1. Private helpers -/

/-- The imaginary coordinates of a quaternion as a continuous real-linear map. -/
private noncomputable def imCoordsCLM : ℍ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => imCoords x
      map_add' := fun x y => by ext i; fin_cases i <;> simp [imCoords]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [imCoords] }

/-- `R v` is the imaginary part of the conjugate `q (0, v) q⋆`, for every quaternion `q`:
`QuaternionRotation.rotMatrix_mulVec` at the pure quaternion `(0, v)`. -/
private lemma rotMatrix_mulVec_eq (q : ℍ) (v : Fin 3 → ℝ) :
    rotMatrix q *ᵥ v = imCoords (q * pureQuat v * star q) := by
  have hv : pureQuat v ∈ pureIm := by simp [pureIm, pureQuat]
  have hc : imCoords (pureQuat v) = v := by
    ext i
    fin_cases i <;> simp [imCoords, pureQuat]
  have h := rotMatrix_mulVec (q := q) hv
  rwa [hc] at h

/-- Along `q' = (1/2) q (0, w)`, the derivative of `q (0, v) q⋆` is `q (0, w ⨯₃ v) q⋆`. -/
private lemma conj_deriv_identity (q : ℍ) (w v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • (q * pureQuat w) * pureQuat v * star q +
        q * pureQuat v * star ((1 / 2 : ℝ) • (q * pureQuat w)) =
      q * pureQuat (w ⨯₃ v) * star q := by
  ext <;> simp [pureQuat, cross_apply] <;> ring

/-- Along `q' = (1/2) (0, w) q`, the derivative of `q (0, v) q⋆` is `(0, w ⨯₃ u)`, with `u`
the imaginary coordinates of `q (0, v) q⋆`. -/
private lemma conj_deriv_identity_left (q : ℍ) (w v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • (pureQuat w * q) * pureQuat v * star q +
        q * pureQuat v * star ((1 / 2 : ℝ) • (pureQuat w * q)) =
      pureQuat (w ⨯₃ imCoords (q * pureQuat v * star q)) := by
  ext <;> simp [pureQuat, imCoords, cross_apply] <;> ring

/-- A matrix-valued curve has derivative `A` when each column has the matching column of `A`
as derivative. -/
private lemma hasDerivAt_matrix_of_mulVec {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h : ∀ j : Fin 3, HasDerivAt (fun s => f s *ᵥ Pi.single j 1) (A *ᵥ Pi.single j 1) t) :
    HasDerivAt f A t := by
  have h' : HasDerivAt (fun s => (f s : Fin 3 → Fin 3 → ℝ)) (A : Fin 3 → Fin 3 → ℝ) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hasDerivAt_pi.mp (h j) i
  exact h'

/-! ### A.2. The derivative of the rotation matrix -/

/-- If `q` has derivative `q'` at `t`, then for every vector `v` the curve `R(s) v`, with
`R = rotMatrix q`, has derivative the imaginary coordinates of `q' (0, v) q⋆ + q (0, v) q'⋆`
at `t`. -/
private lemma hasDerivAt_rotMatrix_mulVec_of_hasDerivAt {q : ℝ → ℍ} {q' : ℍ} {t : ℝ}
    (hq : HasDerivAt q q' t) (v : Fin 3 → ℝ) :
    HasDerivAt (fun s => rotMatrix (q s) *ᵥ v)
      (imCoords (q' * pureQuat v * star (q t) + q t * pureQuat v * star q')) t := by
  have : StarModule ℝ ℍ := ⟨Quaternion.star_smul⟩
  have hprod : HasDerivAt (fun s => q s * pureQuat v * star (q s))
      (q' * pureQuat v * star (q t) + q t * pureQuat v * star q') t :=
    (hq.mul_const (pureQuat v)).fun_mul hq.star
  have hfun : (fun s => rotMatrix (q s) *ᵥ v) =
      imCoordsCLM ∘ fun s => q s * pureQuat v * star (q s) := by
    funext s
    rw [rotMatrix_mulVec_eq]
    rfl
  rw [hfun]
  exact imCoordsCLM.hasFDerivAt.comp_hasDerivAt t hprod

/-- Derivative of the action along the body-rate kinematics: if `q' = (1/2) q (0, ω_B)` at `t`,
then for every vector `v`, `(R v)' = R (ω_B ⨯₃ v)` with `R = rotMatrix q`. This is the form
`R' v = R (ω_B × v)` of Physlib's rigid-body angular velocity. -/
lemma hasDerivAt_rotMatrix_mulVec {q : ℝ → ℍ} {ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQuat (ω t))) t) (v : Fin 3 → ℝ) :
    HasDerivAt (fun s => rotMatrix (q s) *ᵥ v) (rotMatrix (q t) *ᵥ (ω t ⨯₃ v)) t := by
  have h := hasDerivAt_rotMatrix_mulVec_of_hasDerivAt hq v
  rw [conj_deriv_identity, ← rotMatrix_mulVec_eq] at h
  exact h

/-- The matrix kinematics: if `q' = (1/2) q (0, ω_B)` at `t`, then `R' = R [ω_B]ₓ` at `t` for
`R = rotMatrix q`, with the default topology on matrices. No unit-norm hypothesis is needed. -/
lemma hasDerivAt_rotMatrix {q : ℝ → ℍ} {ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQuat (ω t))) t) :
    HasDerivAt (fun s => rotMatrix (q s)) (rotMatrix (q t) * crossProductMatrix (ω t)) t := by
  apply hasDerivAt_matrix_of_mulVec
  intro j
  rw [← Matrix.mulVec_mulVec]
  have h := hasDerivAt_rotMatrix_mulVec hq (Pi.single j 1)
  convert h using 2
  ext i
  fin_cases i <;> fin_cases j <;>
    simp [crossProductMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]

/-- Matching Physlib's body angular velocity, the vee of `Rᵀ R'`: for a unit state `|q(t)| = 1`
obeying `q' = (1/2) q (0, ω_B)` at `t`, the vee of `R(t)ᵀ R'(t)` is `ω_B(t)`. -/
lemma crossProductVee_transpose_mul_deriv_rotMatrix {q : ℝ → ℍ} {ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQuat (ω t))) t) (hunit : ‖q t‖ = 1) :
    crossProductVee ((rotMatrix (q t))ᵀ * deriv (fun s => rotMatrix (q s)) t) = ω t := by
  have hN : normSq (q t) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hunit, mul_one]
  have hd : deriv (fun s => rotMatrix (q s)) t = rotMatrix (q t) * crossProductMatrix (ω t) := by
    exact HasDerivAt.deriv (F := Fin 3 → Fin 3 → ℝ) (hasDerivAt_rotMatrix hq)
  rw [hd, ← Matrix.mul_assoc, rotMatrix_transpose_mul_self, hN, one_pow, one_smul,
    Matrix.one_mul]
  ext i
  fin_cases i <;> simp [crossProductVee, crossProductMatrix]

/-! ## B. Norm preservation -/

/-- The body-rate kinematics keep the quaternion norm: if `q' = (1/2) q (0, ω_B)` at every time
and `|q(0)| = 1`, then `|q(t)| = 1` for every `t`. -/
lemma norm_eq_one_of_hasDerivAt {q : ℝ → ℍ} {ω : ℝ → Fin 3 → ℝ}
    (hq : ∀ t, HasDerivAt q ((1 / 2 : ℝ) • (q t * pureQuat (ω t))) t) (h₀ : ‖q 0‖ = 1) (t : ℝ) :
    ‖q t‖ = 1 := by
  have hderiv : ∀ s, HasDerivAt (fun s => ‖q s‖ ^ 2) 0 s := by
    intro s
    have h := (hq s).norm_sq
    convert h using 1
    rw [real_inner_smul_right, Quaternion.inner_def]
    simp [pureQuat]
    ring
  have hconst := is_const_of_deriv_eq_zero (f := fun s => ‖q s‖ ^ 2)
    (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((hconst t 0).trans (by simp only [h₀, one_pow]))

/-! ## C. The other multiplication order -/

/-- Left multiplication is a different frame convention: if `q' = (1/2) (0, ω) q` at `t`, then
`R' = [ω]ₓ R`, so `ω` is the angular velocity in inertial components (`R' Rᵀ = [ω]ₓ` for a unit
state). -/
lemma hasDerivAt_rotMatrix_of_left {q : ℝ → ℍ} {ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q ((1 / 2 : ℝ) • (pureQuat (ω t) * q t)) t) :
    HasDerivAt (fun s => rotMatrix (q s)) (crossProductMatrix (ω t) * rotMatrix (q t)) t := by
  apply hasDerivAt_matrix_of_mulVec
  intro j
  have h := hasDerivAt_rotMatrix_mulVec_of_hasDerivAt hq (Pi.single j 1)
  rw [conj_deriv_identity_left] at h
  rw [← Matrix.mulVec_mulVec, rotMatrix_mulVec_eq]
  convert h using 1
  ext i
  fin_cases i <;>
    simp [crossProductMatrix, imCoords, pureQuat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, cross_apply] <;>
    ring

open Set

/-! ## D. Fixed-axis reaction wheel -/

/-- A wheel command `u` with wheel momentum `h` is admissible on the horizon `[0, T]` for the
command limit `umax` and the momentum limit `hmax`: the horizon is a duration, `0 ≤ T`, and
`|u t| ≤ umax` and `|h t| ≤ hmax` at every `t ∈ [0, T]`. In the reduced model `h` is the wheel's
momentum relative to the body, so `hmax` is a wheel-speed limit, and `u = h'` is its commanded
rate. Since `0 ∈ [0, T]`, no command is admissible when `umax < 0` or `hmax < 0`. -/
def WheelAdmissible (umax hmax T : ℝ) (u h : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ∀ t ∈ Icc 0 T, |u t| ≤ umax ∧ |h t| ≤ hmax

/-- Momentum exchange: if the body obeys `J ω' = τ_ext - u` and the wheel `h' = u` at `t`, the
total angular momentum `J ω + h` about the axis has derivative `τ_ext` at `t`. With `J` the axial
inertia of the body with the wheel locked and `h` the wheel's momentum relative to the body,
`J ω + h` is the exact total angular momentum, and the body equation is exact when `u` is the rate
`h'`. The identity does not use the value of `J`; the model takes `J > 0`. -/
lemma hasDerivAt_wheel_totalMomentum {J : ℝ} {ω ω' h u τ : ℝ → ℝ} {t : ℝ}
    (hω : HasDerivAt ω (ω' t) t) (hh : HasDerivAt h (u t) t) (hbody : J * ω' t = τ t - u t) :
    HasDerivAt (fun s => J * ω s + h s) (τ t) t :=
  ((hω.const_mul J).add hh).congr_deriv (by linarith)

/-- For `J > 0`, without external torque on `[0, T]` the total momentum `J ω + h` is conserved,
whatever the command `u`, and the body rate changes by `-(h t - h 0) / J`: the momentum the wheel
gains relative to the body, the locked vehicle `J ω` loses. -/
lemma wheel_momentum_exchange {J T : ℝ} (hJ : 0 < J) {ω ω' h u τ : ℝ → ℝ}
    (hω : ∀ t ∈ Icc 0 T, HasDerivAt ω (ω' t) t) (hh : ∀ t ∈ Icc 0 T, HasDerivAt h (u t) t)
    (hbody : ∀ t ∈ Icc 0 T, J * ω' t = τ t - u t) (hτ : ∀ t ∈ Icc 0 T, τ t = 0) :
    ∀ t ∈ Icc 0 T, J * ω t + h t = J * ω 0 + h 0 ∧ ω t - ω 0 = -(h t - h 0) / J := by
  have hH : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => J * ω s + h s) 0 t := fun t ht =>
    hτ t ht ▸ hasDerivAt_wheel_totalMomentum (hω t ht) (hh t ht) (hbody t ht)
  intro t ht
  have hc : J * ω t + h t = J * ω 0 + h 0 :=
    constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hH)
      (fun x hx => (hH x (Ico_subset_Icc_self hx)).hasDerivWithinAt) t ht
  refine ⟨hc, ?_⟩
  field_simp
  linarith

/-- The momentum limit as a condition on the input: along the wheel equation `h' = u` on `[0, T]`,
with `u` integrable there, the command is admissible on `[0, T]` exactly when `0 ≤ T` and
`|u t| ≤ umax` and `|h 0 + ∫₀ᵗ u| ≤ hmax` for every `t ∈ [0, T]`. -/
lemma wheelAdmissible_iff_integral {umax hmax T : ℝ} {u h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt h (u t) t)
    (hu : IntervalIntegrable u MeasureTheory.volume 0 T) :
    WheelAdmissible umax hmax T u h ↔
      0 ≤ T ∧ ∀ t ∈ Icc 0 T, |u t| ≤ umax ∧ |h 0 + ∫ s in (0 : ℝ)..t, u s| ≤ hmax := by
  refine and_congr_right fun hT => forall₂_congr fun t ht => ?_
  have hsub : uIcc 0 t ⊆ Icc 0 T := (uIcc_of_le ht.1).trans_subset (Icc_subset_Icc_right ht.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hh x (hsub hx))
    (hu.mono_set (hsub.trans (uIcc_of_le hT).ge)), add_sub_cancel]

/-- Finite-horizon reserve condition: along the wheel equation `h' = u` on `[0, T]`, `T ≥ 0`, a
command with `|u| ≤ umax` on `[0, T]` is admissible on `[0, T]` whenever `|h 0| + umax T ≤ hmax`. -/
lemma wheelAdmissible_of_reserve {umax hmax T : ℝ} {u h : ℝ → ℝ} (hT : 0 ≤ T)
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt h (u t) t) (hu : ∀ t ∈ Icc 0 T, |u t| ≤ umax)
    (hres : |h 0| + umax * T ≤ hmax) : WheelAdmissible umax hmax T u h := by
  refine ⟨hT, fun t ht => ⟨hu t ht, ?_⟩⟩
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment' (f := h) (f' := u) (C := umax)
    (a := 0) (b := T) (fun x hx => (hh x hx).hasDerivWithinAt)
    (fun x hx => hu x (Ico_subset_Icc_self hx)) t ht
  rw [Real.norm_eq_abs, sub_zero] at hbound
  linarith [abs_sub_abs_le_abs_sub (h t) (h 0),
    mul_le_mul_of_nonneg_left ht.2 ((abs_nonneg _).trans (hu t ht))]

/-- A constant command `c` drives the affine momentum `h t = h 0 + c * t` on `[0, T]`. -/
private lemma constCommand_eq {c T : ℝ} {h : ℝ → ℝ}
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt h c t) :
    ∀ t ∈ Icc 0 T, h t = h 0 + c * t := by
  have hd : ∀ x ∈ Icc 0 T, HasDerivAt (fun s => h s - c * s) 0 x := by
    intro x hx
    simpa only [sub_self] using (hh x hx).fun_sub (hasDerivAt_const_mul c)
  intro t ht
  have heq := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hd)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) t ht
  simpa using sub_eq_iff_eq_add.mp heq

/-- A constant command `c` on `[0, T]`, `T ≥ 0`: the wheel momentum is `h 0 + c t`, and the command
is admissible on `[0, T]` exactly when `|c| ≤ umax`, `|h 0| ≤ hmax` and `|h 0 + c T| ≤ hmax`. -/
lemma constCommand_admissible_iff {umax hmax c T : ℝ} {h : ℝ → ℝ} (hT : 0 ≤ T)
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt h c t) :
    WheelAdmissible umax hmax T (fun _ => c) h ↔
      |c| ≤ umax ∧ |h 0| ≤ hmax ∧ |h 0 + c * T| ≤ hmax := by
  have hform := constCommand_eq hh
  have hTmem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  constructor
  · rintro ⟨-, hadm⟩
    exact ⟨(hadm T hTmem).1, (hadm 0 ⟨le_rfl, hT⟩).2, hform T hTmem ▸ (hadm T hTmem).2⟩
  · rintro ⟨huc, hh0, hhT⟩
    refine ⟨hT, fun t ht => ⟨huc, ?_⟩⟩
    rw [hform t ht, abs_le]
    rw [abs_le] at hh0 hhT
    rcases le_total 0 c with hc | hc
    · have h1 := mul_nonneg hc ht.1
      have h2 := mul_le_mul_of_nonneg_left ht.2 hc
      constructor <;> linarith
    · have h1 := mul_nonpos_of_nonpos_of_nonneg hc ht.1
      have h2 := mul_le_mul_of_nonpos_left ht.2 hc
      constructor <;> linarith

/-- If `h` has constant derivative `c > 0` at every `t ≥ 0` and `h 0 ≤ hmax`, then there exists
a time `T_sat ≥ 0` such that `h T_sat = hmax` and `hmax < h T` for every `T > T_sat`. -/
private lemma constCommand_reaches_limit_of_pos {hmax c : ℝ} {h : ℝ → ℝ} (hc : 0 < c)
    (hh : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h c t) (h0 : h 0 ≤ hmax) :
    ∃ Tsat, 0 ≤ Tsat ∧ h Tsat = hmax ∧ ∀ T, Tsat < T → hmax < h T := by
  have hform (t : ℝ) (ht0 : 0 ≤ t) : h t = h 0 + c * t :=
    constCommand_eq (T := t) (fun s hs => hh s hs.1) t ⟨ht0, le_rfl⟩
  have hTsat0 : 0 ≤ (hmax - h 0) / c := div_nonneg (sub_nonneg.2 h0) hc.le
  refine ⟨(hmax - h 0) / c, hTsat0, ?_, fun T hT => ?_⟩
  · rw [hform _ hTsat0, mul_div_cancel₀ _ hc.ne', add_sub_cancel]
  · rw [hform T (hTsat0.trans hT.le)]
    linarith [(div_lt_iff₀' hc).1 hT]

/-- A constant command reaches a finite momentum limit: applied at every `t ≥ 0` from
`|h 0| ≤ hmax`, a command `c ≠ 0` brings the wheel momentum to the limit, `|h T_sat| = hmax`, at a
finite time `T_sat ≥ 0`, and the command is inadmissible on every horizon `[0, T]` with
`T > T_sat`, whatever the command limit `umax`. -/
lemma constCommand_momentum_limit {umax hmax c : ℝ} {h : ℝ → ℝ} (hc : c ≠ 0)
    (hh : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h c t) (h0 : |h 0| ≤ hmax) :
    ∃ Tsat, 0 ≤ Tsat ∧ |h Tsat| = hmax ∧
      ∀ T, Tsat < T → ¬ WheelAdmissible umax hmax T (fun _ => c) h := by
  have hhmax : 0 ≤ hmax := le_trans (abs_nonneg _) h0
  have hsat : ∃ Tsat, 0 ≤ Tsat ∧ |h Tsat| = hmax ∧ ∀ T, Tsat < T → hmax < |h T| := by
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · -- the momentum `-h` has the positive rate `-c`
      obtain ⟨Tsat, hTsat0, hTsat, hlim⟩ := constCommand_reaches_limit_of_pos
        (h := fun t => -h t) (neg_pos.mpr hcneg) (fun t ht => (hh t ht).neg)
        (le_trans (neg_le_abs _) h0)
      refine ⟨Tsat, hTsat0, ?_, fun T hT => lt_of_lt_of_le (hlim T hT) (neg_le_abs _)⟩
      rw [← abs_neg, hTsat, abs_of_nonneg hhmax]
    · obtain ⟨Tsat, hTsat0, hTsat, hlim⟩ := constCommand_reaches_limit_of_pos hcpos hh
        (le_trans (le_abs_self _) h0)
      refine ⟨Tsat, hTsat0, ?_, fun T hT => lt_of_lt_of_le (hlim T hT) (le_abs_self _)⟩
      rw [hTsat, abs_of_nonneg hhmax]
  obtain ⟨Tsat, hTsat0, hTsat, hlim⟩ := hsat
  exact ⟨Tsat, hTsat0, hTsat, fun T hT hadm =>
    (hlim T hT).not_ge (hadm.2 T ⟨hTsat0.trans hT.le, le_rfl⟩).2⟩

end Mechanics.AttitudePorts
