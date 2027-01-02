/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.ConservativeFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Tests for conservative momentum balance

A forced Euler flow and a static variable-density flow test the two stress signs.
-/

open ControlVolumes (momentumFlux)
open Elasticity (IsSymmetricStress)
open Elasticity.WeakAndVirtualWork (stressDivergence)
open FluidDynamics.ConservativeFlux
open MathlibExt.Probability.FokkerPlanck (divergence pderiv)

local notation "X" => Fin 3 → ℝ
local notation "Stress" => Matrix (Fin 3) (Fin 3) ℝ

-- Uniform acceleration gives a nonzero source. Pressure need not be differentiable in time.
example (t : ℝ) (x : X) (i : Fin 3) :
    let J := momentumFlux (fun _ => 2) (fun _ _ => t) (fun _ => -(|t| + 3) • (1 : Stress)) i
    deriv (fun s : ℝ => 2 * s) t + divergence J x = 2 ∧ J x i = 2 * t * t + (|t| + 3) := by
  have h := component_momentum_current (I := Set.univ) (U := Set.univ) isOpen_univ
    Set.ordConnected_univ isOpen_univ (fun _ _ => 2) (fun s _ => |s| + 3) (fun s _ _ => s)
    (fun _ _ _ => 1) (fun _ _ => 0) (by norm_num) contDiffOn_const
    (contDiffOn_pi.mpr fun _ => contDiffOn_fst) continuousOn_const
    (fun _ _ => contDiffOn_const) (fun _ _ _ _ => contDiffOn_const)
    (by simp [divergence, pderiv]) (by simp [IsSymmetricStress])
    (by simp [stressDivergence, divergence, pderiv]) t trivial x trivial i
  simpa only [add_zero, mul_one, ite_true] using And.intro h.1 ((h.2 i).2.2.2 rfl)

-- On the open half-space x₀ > 0 the density is x₀. Off the diagonal pressure contributes
-- nothing, and a positive shear traction contributes a negative outward current.
example (x : X) (hx : 0 < x 0) :
    let τ : Stress := Matrix.of fun _ _ => 5
    momentumFlux (fun y => y 0) (fun _ _ => 0) (fun _ => (-7 : ℝ) • (1 : Stress) + τ) 0 x 1 =
      -5 := by
  intro τ
  have h := component_momentum_current (I := Set.univ) (U := {y | 0 < y 0}) isOpen_univ
    Set.ordConnected_univ (isOpen_lt continuous_const (continuous_apply 0))
    (fun _ y => y 0) (fun _ _ => 7) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => τ)
    (fun _ _ _ hy => hy) (by unfold Function.uncurry; fun_prop) contDiffOn_const
    continuousOn_const (fun _ _ => contDiffOn_const) (fun _ _ _ _ => contDiffOn_const)
    (by simp [divergence, pderiv]) (by simp [IsSymmetricStress, τ])
    (by simp [stressDivergence, divergence, pderiv]) 0 trivial x hx 0
  simpa [τ] using (h.2 1).2.2.1
