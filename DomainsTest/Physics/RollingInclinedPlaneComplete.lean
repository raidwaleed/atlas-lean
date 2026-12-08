/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.RollingInclinedPlaneComplete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Tests for `rolling_gravity_work` and `rolling_without_slipping_inclined_plane`

Positive nonzero tests for a uniform solid cylinder (`I = (1/2) m R^2`, `k = 1/2`) rolling
without slipping down a `π/6` incline from rest, plus a genuine negative boundary test showing
that dropping the no-slip constraint `hRolling` (frictionless sliding) breaks the stated
acceleration formula `a = g sin α / (1 + k)`.
-/

@[expose] public section

namespace DomainsTest.Physics.RollingInclinedPlaneComplete

open WantedExt.Physics

/-- Positive nonzero test for `rolling_gravity_work`: constant velocity `v = 4` over `[0, 3]`
on a `π/6` incline with `m = 2, g = 10` does gravitational work `2 * 10 * (12 * 1/2) = 120`. -/
example :
    (∫ _ in (0 : ℝ)..3, (2 : ℝ) * 10 * Real.sin (Real.pi / 6) * 4) = 120 := by
  have hw := rolling_gravity_work 2 10 (Real.pi / 6) 3 (fun u => 4 * u) (fun _ => 4)
    (fun u _ => by simpa using (hasDerivAt_id' u).const_mul (4 : ℝ))
    (intervalIntegrable_const)
  rw [hw, Real.sin_pi_div_six]
  norm_num

/-- Positive nonzero test for `rolling_without_slipping_inclined_plane`: a uniform solid cylinder
(`m = 2, R = 1, I = 1`, so `k = 1/2`) rolling without slipping from rest down a `π/6` incline
with `g = 10` has constant acceleration `10/3`, upslope friction `10/3`, and at `t = 3` reaches
height drop `h = 15/2` and speed `v = 10 = √(2 * 10 * (15/2) / (3/2))`. -/
example :
    let a₀ : ℝ := 10 / 3
    let s : ℝ → ℝ := fun t => (1 / 2) * a₀ * t ^ 2
    let v : ℝ → ℝ := fun t => a₀ * t
    let a : ℝ → ℝ := fun _ => a₀
    let f : ℝ → ℝ := fun _ => 10 / 3
    a 3 = 10 * Real.sin (Real.pi / 6) / (1 + 1 / (2 * 1 ^ 2)) ∧
    f 3 = (1 / (2 * 1 ^ 2)) * 2 * 10 * Real.sin (Real.pi / 6) / (1 + 1 / (2 * 1 ^ 2)) ∧
    v 3 = Real.sqrt (2 * 10 * ((s 3 - s 0) * Real.sin (Real.pi / 6)) / (1 + 1 / (2 * 1 ^ 2))) ∧
    (1 : ℝ) / (2 * 1 ^ 2) = 1 / 2 := by
  intro a₀ s v a f
  let ω : ℝ → ℝ := fun t => a₀ * t
  let β : ℝ → ℝ := fun _ => a₀
  have hres := rolling_without_slipping_inclined_plane 2 1 1 10 (Real.pi / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by linarith [Real.pi_pos])
    s v ω a β f
    (fun t _ => by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
        · ext u; simp [sq]
        · ring
      convert hsq.const_mul ((1 / 2) * a₀) using 1
      dsimp only [v]; ring)
    (fun t _ => by simpa [v, a] using (hasDerivAt_id' t).const_mul a₀)
    (fun t _ => by simpa [ω, β] using (hasDerivAt_id' t).const_mul a₀)
    (fun t _ => by dsimp only [v, ω]; ring)
    (fun t _ => by dsimp only [a, f, a₀]; rw [Real.sin_pi_div_six]; norm_num)
    (fun t _ => by dsimp only [β, f, a₀])
  obtain ⟨ha, hf, _, hv, _, hcyl, _⟩ := hres
  have h3 := (hv (by simp [v]) 3 (by norm_num)).2 ((s 3 - s 0) * Real.sin (Real.pi / 6))
    (by dsimp only [s, a₀]; rw [Real.sin_pi_div_six]; norm_num) rfl
  exact ⟨(ha 3 (by norm_num)).1, (hf 3 (by norm_num)).1, h3.2, hcyl (by norm_num)⟩

/-- Genuine negative boundary test: dropping ONLY `hRolling` (frictionless sliding down a `π/6`
incline with `f = 0, ω = 0, β = 0` on the same uniform solid cylinder `m = 2, R = 1, I = 1, g = 10`)
satisfies `hm, hR, hI, hg, hα, hα_lt, hs, hv, hω, hForce, hTorque`, yet its acceleration `5` does
not equal the rolling-without-slipping value `g * sin α / (1 + k) = 10 / 3`. -/
example :
    let m : ℝ := 2
    let R : ℝ := 1
    let I : ℝ := 1
    let g : ℝ := 10
    let α : ℝ := Real.pi / 6
    let k : ℝ := I / (m * R ^ 2)
    let a : ℝ → ℝ := fun _ => g * Real.sin α
    let v : ℝ → ℝ := fun t => g * Real.sin α * t
    let s : ℝ → ℝ := fun t => (1 / 2) * (g * Real.sin α) * t ^ 2
    let ω : ℝ → ℝ := fun _ => 0
    let β : ℝ → ℝ := fun _ => 0
    let f : ℝ → ℝ := fun _ => 0
    (∀ t : ℝ, 0 ≤ t → HasDerivAt s (v t) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt ω (β t) t) ∧
    (∀ t : ℝ, 0 ≤ t → m * a t = m * g * Real.sin α - f t) ∧
    (∀ t : ℝ, 0 ≤ t → I * β t = R * f t) ∧
    a 0 ≠ g * Real.sin α / (1 + k) := by
  intro m R I g α k a v s ω β f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
      · ext u; simp [sq]
      · ring
    convert hsq.const_mul ((1 / 2) * (g * Real.sin α)) using 1
    dsimp only [v]; ring
  · intro t _
    simpa [v, a] using (hasDerivAt_id' t).const_mul (g * Real.sin α)
  · intro t _
    exact hasDerivAt_const t (0 : ℝ)
  · intro t _
    dsimp only [a, f]; ring
  · intro t _
    dsimp only [β, f]
  · dsimp only [a, k, m, R, I, g, α]
    rw [Real.sin_pi_div_six]
    norm_num

end DomainsTest.Physics.RollingInclinedPlaneComplete
