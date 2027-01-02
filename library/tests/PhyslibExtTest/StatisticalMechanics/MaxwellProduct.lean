/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.MaxwellProduct

/-!
# Maxwellian collision checks

Test the normalized density and the two ends of the cutoff exponent interval.

## i. Overview

The hard-sphere rate vanishes at equal velocities. The zero kernel vanishes everywhere.

## ii. Key results

The examples cover normalization at the bulk velocity, product balance, absolute convergence,
stationarity and zero dissipation.

## iii. Table of contents

* A. Density and collision checks

## iv. References

* `PhyslibExt.StatisticalMechanics.MaxwellProduct`
-/

open Boltzmann MeasureTheory Set

/-! ## A. Density and collision checks -/

variable (ρ T : Ioi (0 : ℝ)) (u v : Velocity)

example : (maxwellian ρ T u u : ℝ) = (ρ : ℝ) * (2 * Real.pi * (T : ℝ)) ^ (-3 / 2 : ℝ) := by
  simp [maxwellian]

example (σ : Direction) :
    let M := maxwellian ρ T u
    (M v : ℝ) * M v = (M (post v v σ).1 : ℝ) * M (post v v σ).2 :=
  (balance_and_stationarity hardSpheres hardSpheres_hasCutoff ρ T u).1 v v σ

example : ConvergesAt hardSpheres (maxwellian ρ T u) v ∧
    collisionOperator hardSpheres (maxwellian ρ T u) v = 0 :=
  (balance_and_stationarity hardSpheres hardSpheres_hasCutoff ρ T u).2.1 v

example :
    let B : Kernel := ⟨fun _ ↦ 0, measurable_const⟩
    let M := maxwellian ρ T u
    (-(∫ x, collisionOperator B M x * Real.log (M x))) = 0 := by
  intro B M
  exact (balance_and_stationarity B (hasCutoff_of_bounded B 0 (fun _ ↦ le_rfl)) ρ T u).2.2
