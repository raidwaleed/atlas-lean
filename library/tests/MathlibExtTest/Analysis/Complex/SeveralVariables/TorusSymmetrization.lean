/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.TorusSymmetrization

open Set TorusSymmetrization
open MathlibExt.AlgebraicGeometry.HermitianLocalChernModels (Space IsPlurisubharmonic)

-- The punctured plane is invariant under rotations but not under contractions to zero.
example (u : Space 1 → ℝ) (hu : ContinuousOn u {z | z 0 ≠ 0}) :
    ContinuousOn (orbitMax u) {z | z 0 ≠ 0} := by
  refine (orbitMax_continuous_invariant_exhausts _ _ ?_ hu).2.1
  intro w hw z hz
  exact mul_ne_zero (norm_ne_zero_iff.mp ((hw 0).trans_ne one_ne_zero)) hz

-- A coordinate norm is constant along each orbit, including when that coordinate is zero.
example (z : Space 1) : orbitMax (fun x : Space 1 => ‖x 0‖) z = ‖z 0‖ := by
  have hU : IsRotationInvariant (univ : Set (Space 1)) := fun _ _ _ _ => mem_univ _
  obtain ⟨w, hw, h⟩ := (orbitMax_of_reinhardt univ (fun x : Space 1 => ‖x 0‖) le_rfl
    isOpen_univ isConnected_univ hU (by fun_prop)).1 z (mem_univ _)
  rw [h, Pi.mul_apply, norm_mul, hw 0, one_mul]

-- The line test also applies with zero direction and an arbitrary choice of maximizer.
example (z : Space 1) (r : ℝ) (hr : 0 < r) :
    CircleIntegrable (fun t : ℂ => orbitMax (fun _ => 0) (z + t • (0 : Space 1))) 0 r := by
  have hU : IsRotationInvariant (univ : Set (Space 1)) := fun _ _ _ _ => mem_univ _
  have hu : IsPlurisubharmonic (fun _ : Space 1 => 0) univ :=
    ⟨continuousOn_const, fun _ _ r _ _ => ⟨circleIntegrable_const 0 0 r, by simp⟩⟩
  have h := (orbitMax_lineSubmean_of_reinhardt univ _ le_rfl isOpen_univ isConnected_univ hU hu).1
  exact (h.2 z 0 r hr (fun _ _ => mem_univ _)).1
