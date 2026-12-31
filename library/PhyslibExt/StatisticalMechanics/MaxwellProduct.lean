/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.ElasticBoltzmann
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maxwellian product balance and stationarity

A Maxwellian balances each elastic collision, including collisions at zero relative speed.

## i. Overview

The density uses velocity coordinates in three dimensions, with particle mass and Boltzmann's
constant set to one. For a Maxwellian the gain and loss products agree before multiplication
by the collision rate. Absolute convergence here concerns the combined integrand, not two
separate integrals of gains and losses.

## ii. Key results

* `Boltzmann.balance_and_stationarity` gives product balance, absolute convergence, a zero
  collision operator at every velocity and zero entropy dissipation.

## iii. Table of contents

* A. Maxwellian density
* B. Balance and stationarity

## iv. References

* `PhyslibExt.StatisticalMechanics.ElasticBoltzmann` for the collision law, cutoff and operator.
* [M. Kardar, *Statistical Mechanics I: Statistical Mechanics of Particles, Lecture 9*
  (§III.F, pp. 59–60, equations (III.50)–(III.52) and (III.56))][kardar2013lecture9]
  (not read; unverified), for balance and the Gaussian in momentum coordinates.
* [C. Villani, *A review of mathematical topics in collisional kinetic theory*
  (Chapter 1, §2.3, equation (43) and the following statement)][villani2002collisional]
  (not read; unverified), for collision invariants.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace NNReal

namespace Boltzmann

/-! ## A. Maxwellian density -/

/-- Maxwellian velocity density `ρ (2πT)^(−3/2) exp(−‖v − u‖²/(2T))` with positive mass
density `ρ`, positive temperature `T` and bulk velocity `u`, in units `m = k_B = 1`. -/
def maxwellian (ρ T : Ioi (0 : ℝ)) (u v : Velocity) : ℝ≥0 :=
  NNReal.mk ((ρ : ℝ) * (2 * Real.pi * (T : ℝ)) ^ (-3 / 2 : ℝ) *
    Real.exp (-‖v - u‖ ^ 2 / (2 * (T : ℝ)))) (by
      have hρ : 0 < (ρ : ℝ) := ρ.2
      have hT : 0 < (T : ℝ) := T.2
      positivity)

/-! ## B. Balance and stationarity -/

private lemma stationary_of_balance (B : Kernel) (f : Velocity → ℝ≥0)
    (h : ∀ v w σ, (f v : ℝ) * f w = (f (post v w σ).1 : ℝ) * f (post v w σ).2) :
    (∀ v, ConvergesAt B f v ∧ collisionOperator B f v = 0) ∧
      -(∫ v, collisionOperator B f v * Real.log (f v)) = 0 := by
  have hz (v w : Velocity) (σ : Direction) : collisionIntegrand B f v w σ = 0 := by
    rw [collisionIntegrand, ← h v w σ, sub_self, mul_zero]
  have hQ (v : Velocity) : collisionOperator B f v = 0 := by simp [collisionOperator, hz]
  refine ⟨fun v ↦ ⟨?_, hQ v⟩, by simp [hQ]⟩
  have heq : Function.uncurry (collisionIntegrand B f v) = 0 := funext fun p ↦ hz v p.1 p.2
  rw [ConvergesAt, heq]
  exact integrable_zero _ _ _

/-- For a measurable nonnegative elastic kernel with angular cutoff `γ ∈ [0, 1]`, the
Maxwellian of positive density `ρ`, positive temperature `T` and bulk velocity `u` has equal
incoming and outgoing products for every velocity pair and unit direction. Its collision
integral converges absolutely and vanishes at every velocity, and its entropy dissipation
is zero. No strict positivity of the kernel is needed. The cutoff specifies the physical
regime but is not needed for convergence when the integrand vanishes pointwise.

Source: the ATLAS page *Maxwellian product balance and stationarity*. This direction is
derived here. -/
lemma balance_and_stationarity (B : Kernel) {γ : ℝ} (_hB : HasCutoff B γ)
    (ρ T : Ioi (0 : ℝ)) (u : Velocity) :
    let M := maxwellian ρ T u
    (∀ v w σ, (M v : ℝ) * M w = (M (post v w σ).1 : ℝ) * M (post v w σ).2) ∧
    (∀ v, ConvergesAt B M v ∧ collisionOperator B M v = 0) ∧
    -(∫ v, collisionOperator B M v * Real.log (M v)) = 0 := by
  intro M
  have balance (v w : Velocity) (σ : Direction) :
      (M v : ℝ) * M w = (M (post v w σ).1 : ℝ) * M (post v w σ).2 := by
    have hsum := congrArg (fun z : Velocity ↦ ⟪z, u⟫) (post_add v w σ)
    simp only [inner_add_left] at hsum
    have henergy : ‖(post v w σ).1 - u‖ ^ 2 + ‖(post v w σ).2 - u‖ ^ 2 =
        ‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 := by
      simp only [norm_sub_sq_real]
      linarith only [hsum, post_energy v w σ]
    simp only [M, maxwellian, NNReal.coe_mk]
    conv_lhs => rw [mul_mul_mul_comm]
    conv_rhs => rw [mul_mul_mul_comm]
    simp only [← Real.exp_add, ← add_div, ← neg_add, henergy]
  exact ⟨balance, stationary_of_balance B M balance⟩

end Boltzmann
