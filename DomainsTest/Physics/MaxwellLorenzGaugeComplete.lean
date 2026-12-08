/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.MaxwellLorenzGaugeComplete
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Physics.MaxwellLorenzGaugeComplete`

1. Positive nonzero test (`c = 2, ε₀ = 1`, nonzero quadratic potentials
   `φ t x = (x 0)^2 + 4 t^2`, `A t x = (-2 t x_0, 0, 0)` satisfying the Lorenz gauge
   everywhere): verifies `div B = 0` and `curl E = -∂ₜ B`.
2. Genuine negative boundary test: dropping ONLY the Lorenz gauge condition
   (`c = 1, ε₀ = 1, φ t x = t^2, A = 0, ρ = 0`) gives `E = 0` so `div E = 0 = ρ / ε₀`
   while `Δφ - c⁻² ∂ₜ²φ = -2 ≠ 0 = -(ρ / ε₀)`, refuting the equivalence without Lorenz gauge.
-/

namespace DomainsTest.Physics.MaxwellLorenzGaugeComplete

open WantedExt.Physics

private lemma time_deriv_sq (t : Time) :
    Time.deriv (fun s : Time => s.val ^ 2) t = 2 * t.val := by
  have h1 := (hasDerivAt_pow 2 t.val).comp_hasFDerivAt t Time.toRealCLE.hasFDerivAt
  change fderiv ℝ ((fun x : ℝ => x ^ 2) ∘ Time.val) t 1 = 2 * t.val
  rw [h1.fderiv]
  simp [Time.toRealCLE]

/-- Positive nonzero test: nonzero quadratic potentials in the Lorenz gauge (`c = 2, ε₀ = 1`,
`φ t x = (x 0)^2 + 4 t^2`, `A t x = (-2 t x_0, 0, 0)`) satisfy `maxwell_lorenzGauge_waveEquations`,
including `div B = 0` and `curl E = -∂ₜ B`. -/
example :
    let φ : Time → Space 3 → ℝ := fun t x => (x 0) ^ 2 + 4 * t.val ^ 2
    let A : Time → Space 3 → EuclideanSpace ℝ (Fin 3) :=
      fun t x => WithLp.toLp 2 ![-2 * t.val * (x 0), 0, 0]
    let E : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
      -Space.grad (φ t) x - Time.deriv (fun s => A s x) t
    let B : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x => Space.curl (A t) x
    (∀ t x, Space.div (B t) x = 0) ∧
    (∀ t x, Space.curl (E t) x = -Time.deriv (fun s => B s x) t) := by
  intro φ A E B
  have hval : ContDiff ℝ 3 (fun p : Time × Space 3 => p.1.val) :=
    Time.toRealCLE.contDiff.comp contDiff_fst
  have hx0 : ContDiff ℝ 3 (fun p : Time × Space 3 => p.2 0) := by
    have h := (Space.coordCLM (d := 3) 0).contDiff.comp
      (contDiff_snd : ContDiff ℝ 3 (fun p : Time × Space 3 => p.2))
    simpa [Function.comp_def, Space.coordCLM, Space.coord_apply] using h
  have hφ3 : ContDiff ℝ 3 (fun p : Time × Space 3 => φ p.1 p.2) :=
    (hx0.pow 2).add (contDiff_const.mul (hval.pow 2))
  have hA2 : ContDiff ℝ 2 (fun p : Time × Space 3 => A p.1 p.2) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((contDiff_const.mul (hval.of_le (by decide))).mul (hx0.of_le (by decide)))
    · exact contDiff_const
    · exact contDiff_const
  have h := maxwell_lorenzGauge_waveEquations 2 1 (by norm_num) (by norm_num)
    φ A (hφ3.of_le (by decide)) hA2 (fun _ _ => 0) (fun _ _ => 0)
  exact ⟨h.1, h.2.1⟩

/-- Genuine negative boundary test: dropping ONLY the Lorenz gauge condition
(`c = 1, ε₀ = 1, φ t x = t^2, A = 0, ρ = 0`) makes `E = 0` so `div E = 0 = ρ / ε₀` while
`Δφ - c⁻² ∂ₜ²φ = -2 ≠ 0 = -(ρ / ε₀)`, refuting the equivalence without Lorenz gauge. -/
example :
    let c : ℝ := 1
    let ε₀ : ℝ := 1
    let φ : Time → Space 3 → ℝ := fun t _ => t.val ^ 2
    let A : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun _ _ => 0
    let E : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
      -Space.grad (φ t) x - Time.deriv (fun s => A s x) t
    let ρ : Time → Space 3 → ℝ := fun _ _ => 0
    ¬ (Space.div (E 0) 0 = ρ 0 0 / ε₀ ↔
        Space.laplacian (φ 0) 0 - (c ^ 2)⁻¹ *
          Time.deriv (Time.deriv (fun s => φ s 0)) 0 = -(ρ 0 0 / ε₀)) := by
  intro c ε₀ φ A E ρ hiff
  have hE0 : E 0 = fun _ => 0 := by
    funext x
    dsimp [E, φ, A]
    rw [Space.grad_const, Time.deriv_const]
    simp
  have hdivE : Space.div (E 0) 0 = ρ 0 0 / ε₀ := by
    rw [hE0, Space.div_const]
    simp [ρ]
  have hwave := hiff.mp hdivE
  have hlap : Space.laplacian (φ 0) 0 = 0 := by
    unfold Space.laplacian
    dsimp [φ]
    rw [Space.grad_const, Space.div_zero]
    rfl
  have hdt1 : Time.deriv (fun s => φ s 0) = fun s => 2 * s.val := by
    funext s; exact time_deriv_sq s
  have hdt2 : Time.deriv (Time.deriv (fun s => φ s 0)) 0 = 2 := by
    rw [hdt1]
    change fderiv ℝ ((2 : ℝ) • fun s : Time => Time.toRealCLE s) 0 1 = 2
    rw [fderiv_const_smul Time.toRealCLE.differentiable.differentiableAt,
      Time.toRealCLE.hasFDerivAt.fderiv]
    simp [Time.toRealCLE]
  rw [hlap, hdt2] at hwave
  norm_num [c, ε₀, ρ] at hwave

end DomainsTest.Physics.MaxwellLorenzGaugeComplete
