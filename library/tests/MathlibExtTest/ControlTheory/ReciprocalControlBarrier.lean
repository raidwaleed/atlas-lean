/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.ReciprocalControlBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reciprocal control barrier function check

A concrete consumer of `MathlibExt.ControlTheory.ReciprocalControlBarrier`: on the open set
$D = \{x \in \mathbb R^1 : x_0 > 0\}$ with $h(x) = x_0$, the function $B(x) = 1/x_0$ is a
reciprocal control barrier function for the integrator $\dot x = u$, with all three comparison
functions the identity, while $h = B = 0$ is not one.

## i. Overview

These are elaboration and non-vacuity checks, not new results.
-/

open ControlTheory Set WantedExt.Physics

namespace MathlibExtTest.ControlTheory.ReciprocalControlBarrier

local notation "X" => EuclideanSpace ℝ (Fin 1)
local notation "coord" => (EuclideanSpace.proj (0 : Fin 1) : X →L[ℝ] ℝ)

/-- The identity is a class-$\mathcal K$ function. -/
private theorem isClassK_id : IsClassK id :=
  ⟨continuousOn_id, strictMonoOn_id, rfl, fun _ hr => hr⟩

/-- The half-space $\{x_0 > 0\}$ is open. -/
private theorem isOpen_pos : IsOpen {x : X | 0 < coord x} :=
  isOpen_lt continuous_const (coord).continuous

/-- On $\{x_0 > 0\}$ the safe set is the whole domain, so its interior is the domain. -/
private theorem interior_safe :
    interior {y ∈ {x : X | 0 < coord x} | 0 ≤ coord y} = {x : X | 0 < coord x} := by
  have h : {y ∈ {x : X | 0 < coord x} | 0 ≤ coord y} = {x : X | 0 < coord x} := by
    ext y
    exact ⟨fun hy => hy.1, fun hy => ⟨hy, hy.le⟩⟩
  rw [h, isOpen_pos.interior_eq]

-- `B(x) = 1/x₀` is a reciprocal control barrier function for `ẋ = u` on `{x₀ > 0}`.
example : IsReciprocalCBF isOpen_pos (fun _ => 0) (fun _ => ContinuousLinearMap.id ℝ X)
    (h := fun x => coord x) (coord).contDiff.contDiffOn (fun x => (coord x)⁻¹) := by
  refine ⟨id, id, id, isClassK_id, isClassK_id, isClassK_id, ?_, ?_⟩
  · rw [interior_safe]
    exact (coord).contDiff.contDiffOn.inv fun x hx => ne_of_gt hx
  · intro x hx
    rw [interior_safe] at hx
    refine ⟨hx, by simp [one_div], by simp [one_div], (iInf_le _ (0 : X)).trans ?_⟩
    have hx' : 0 < coord x := hx
    simp only [map_zero, add_zero, id_eq, zero_sub]
    exact_mod_cast (neg_nonpos.mpr hx'.le)

-- With `h = B = 0` on all of `ℝ¹` the positivity of `h` at interior points fails, so this
-- degenerate pair is not a reciprocal control barrier function.
example : ¬ IsReciprocalCBF isOpen_univ (fun _ : X => 0) (fun _ => ContinuousLinearMap.id ℝ X)
    (h := fun _ => (0 : ℝ)) contDiffOn_const (fun _ => 0) := by
  intro hR
  unfold IsReciprocalCBF at hR
  obtain ⟨α₁, α₂, α₃, -, -, -, -, hB⟩ := hR
  have h0 : (0 : X) ∈ interior {y ∈ (univ : Set X) | (0 : ℝ) ≤ 0} := by simp
  exact lt_irrefl _ (hB 0 h0).1

end MathlibExtTest.ControlTheory.ReciprocalControlBarrier
