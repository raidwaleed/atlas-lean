/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Temperature of a gray atmosphere in the Eddington approximation -/

open Set

namespace WantedExt.Physics

open Real

/-- Let `τ ≥ 0` be the gray optical depth measured inward from the surface, and let `J, H, K` (the
mean intensity and its first and second angular moments) be continuously differentiable on `[0, ∞)`
and `S` (the source function) continuous on `[0, ∞)`. Suppose that, for `τ ≥ 0`, they satisfy the
moment equations `dH/dτ = J - S` and `dK/dτ = H` of the gray transfer equation, radiative
equilibrium `J = S`, the Eddington closure `K = J / 3`, and the surface condition `J 0 = 2 * H 0`
(the two-stream Eddington field with no incident radiation), with derivatives on `[0, ∞)`. Then
`H` is a constant `H₀` and `J τ = 3 * H₀ * (τ + 2 / 3)` for `τ ≥ 0`. If moreover the atmosphere is
in local thermodynamic equilibrium, `S τ = σ * T τ ^ 4 / π` with `σ > 0` the Stefan–Boltzmann
constant and `T τ > 0`, and `Teff > 0` is defined by the flux `4 * π * H₀ = σ * Teff ^ 4`, then
`T τ ^ 4 = (3 / 4) * Teff ^ 4 * (τ + 2 / 3)` for `τ ≥ 0`, so `T (2 / 3) = Teff` and the surface
temperature is `T 0 = 2 ^ (-1 / 4 : ℝ) * Teff`.

Source: S. Srinivasan, [*Stellar Atmospheres*][srinivasan], lecture notes, Instituto de
Radioastronomía y Astrofísica, Universidad Nacional Autónoma de México (2020), Lecture 05, slides
"Grey atmospheres" and "The Eddington approximation(s)".

[srinivasan]: https://www.irya.unam.mx/gente/s.srinivasan/Teaching/Stellar_Atmospheres2020/Lecture05.pdf -/
public theorem grayAtmosphere_eddington (J H K S : ℝ → ℝ) (hJ : ContDiffOn ℝ 1 J (Ici 0))
    (hH : ContDiffOn ℝ 1 H (Ici 0)) (hK : ContDiffOn ℝ 1 K (Ici 0)) (hS : ContinuousOn S (Ici 0))
    (hdH : ∀ τ ∈ Ici (0 : ℝ), derivWithin H (Ici 0) τ = J τ - S τ)
    (hdK : ∀ τ ∈ Ici (0 : ℝ), derivWithin K (Ici 0) τ = H τ)
    (hEq : ∀ τ ∈ Ici (0 : ℝ), J τ = S τ) (hClosure : ∀ τ ∈ Ici (0 : ℝ), K τ = J τ / 3)
    (hSurface : J 0 = 2 * H 0) :
    ∃ H₀ : ℝ, (∀ τ ∈ Ici (0 : ℝ), H τ = H₀) ∧ (∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H₀ * (τ + 2 / 3)) ∧
      ∀ (σ : ℝ) (T : ℝ → ℝ) (Teff : ℝ), 0 < σ → (∀ τ ∈ Ici (0 : ℝ), 0 < T τ) →
        (∀ τ ∈ Ici (0 : ℝ), S τ = σ * T τ ^ 4 / π) → 0 < Teff → 4 * π * H₀ = σ * Teff ^ 4 →
        (∀ τ ∈ Ici (0 : ℝ), T τ ^ 4 = 3 / 4 * Teff ^ 4 * (τ + 2 / 3)) ∧ T (2 / 3) = Teff ∧
          T 0 = (2 : ℝ) ^ (-1 / 4 : ℝ) * Teff := by
  have _ := hJ
  have _ := hS
  have hconst : ∀ (f : ℝ → ℝ), DifferentiableOn ℝ f (Ici 0) →
      (∀ x ∈ Ici (0 : ℝ), derivWithin f (Ici 0) x = 0) →
      ∀ τ ∈ Ici (0 : ℝ), f τ = f 0 := by
    intro f hf hdf τ hτ
    exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hf
      (fun x hx => by
        ext
        simp only [zero_apply]
        exact hdf x hx)
      hτ self_mem_Ici
  have hH_diff : DifferentiableOn ℝ H (Ici 0) := hH.differentiableOn (by simp)
  have hH_const : ∀ τ ∈ Ici (0 : ℝ), H τ = H 0 :=
    hconst H hH_diff (fun x hx => by rw [hdH x hx, hEq x hx, sub_self])
  have hK_diff : DifferentiableOn ℝ K (Ici 0) := hK.differentiableOn (by simp)
  let g : ℝ → ℝ := fun τ => K τ - H 0 * τ
  have hg_diff : DifferentiableOn ℝ g (Ici 0) :=
    hK_diff.sub ((differentiableOn_const (H 0)).mul differentiableOn_id)
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ), derivWithin g (Ici 0) τ = 0 := by
    intro τ hτ
    have hlin : HasDerivWithinAt (fun x : ℝ => H 0 * x) (H 0) (Ici 0) τ := by
      simpa using (hasDerivWithinAt_id τ (Ici 0)).const_mul (H 0)
    have hK_at : HasDerivWithinAt K (H τ) (Ici 0) τ := by
      rw [← hdK τ hτ]
      exact (hK_diff τ hτ).hasDerivWithinAt
    have hg_at : HasDerivWithinAt g (H τ - H 0) (Ici 0) τ := hK_at.sub hlin
    rw [hg_at.derivWithin (uniqueDiffOn_Ici 0 τ hτ), hH_const τ hτ, sub_self]
  have hJ_eq : ∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H 0 * (τ + 2 / 3) := by
    intro τ hτ
    have h := hconst g hg_diff hg_deriv τ hτ
    simp only [g, mul_zero, sub_zero] at h
    have hK0 : K 0 = 2 * H 0 / 3 := by rw [hClosure 0 self_mem_Ici, hSurface]
    have hKτ : K τ = J τ / 3 := hClosure τ hτ
    linarith
  refine ⟨H 0, hH_const, hJ_eq, ?_⟩
  intro σ T Teff hσ hT_pos hLTE hTeff_pos hFlux
  have hT4 : ∀ τ ∈ Ici (0 : ℝ), T τ ^ 4 = 3 / 4 * Teff ^ 4 * (τ + 2 / 3) := by
    intro τ hτ
    have hSτ : σ * T τ ^ 4 / π = 3 * H 0 * (τ + 2 / 3) := by
      rw [← hLTE τ hτ, ← hEq τ hτ, hJ_eq τ hτ]
    have hmul : 4 * σ * T τ ^ 4 = 3 * (4 * π * H 0) * (τ + 2 / 3) := by
      have h1 : σ * T τ ^ 4 = 3 * H 0 * (τ + 2 / 3) * π := (div_eq_iff pi_pos.ne').mp hSτ
      linarith
    rw [hFlux] at hmul
    apply mul_left_cancel₀ (by positivity : (4 : ℝ) * σ ≠ 0)
    linarith
  have hT23 : T (2 / 3) = Teff := by
    have hmem : (2 / 3 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
    have hpow : T (2 / 3) ^ 4 = Teff ^ 4 := by
      rw [hT4 (2 / 3) hmem]
      ring
    exact (pow_left_inj₀ (hT_pos (2 / 3) hmem).le hTeff_pos.le (by norm_num)).mp hpow
  have hT0 : T 0 = (2 : ℝ) ^ (-1 / 4 : ℝ) * Teff := by
    have hrhs_pos : 0 ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) * Teff := by positivity
    have hpow : T 0 ^ 4 = ((2 : ℝ) ^ (-1 / 4 : ℝ) * Teff) ^ 4 := by
      rw [hT4 0 self_mem_Ici, mul_pow]
      have h2pow : ((2 : ℝ) ^ (-1 / 4 : ℝ)) ^ 4 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h2pow]
      ring
    exact (pow_left_inj₀ (hT_pos 0 self_mem_Ici).le hrhs_pos (by norm_num)).mp hpow
  exact ⟨hT4, hT23, hT0⟩

end WantedExt.Physics
