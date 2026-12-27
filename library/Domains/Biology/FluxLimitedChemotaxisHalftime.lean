/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.ReactionEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Half-time of a reaction driven by flux-limited chemotaxis

At short times the travel and mixing times give the three spatial scales.
At longer times a test built from the remaining stationary density gives
a uniform bound in terms of the reaction coefficient and initial mobile
mass. The proof uses the mobile mass on the closed initial disk, without
needing the smaller disk condition.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

private lemma travel_scales {v γ L R : ℝ} (hv : 0 < v) (hg : 512 ≤ γ)
    (hl : 0 < L) (hr : R = γ / (2 * v) - 1) :
    let t := 2 * (travelTime v γ L + 4 * FluxLimitedChemotaxis.halfAge v)
    (L ≤ v⁻¹ → t ≤ 256 * (1 / v ^ 2)) ∧
    (v⁻¹ ≤ L ∧ L ≤ R → t ≤ 256 * (L / v)) ∧
    t ≤ 256 * (L ^ 2 / γ + γ / v ^ 2) := by
  intro t
  have hγ : 0 < γ := by linarith
  have hs : √(1 + (v * L) ^ 2) ≤ 1 + v * L := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [mul_pos hv hl]⟩
  have ht : t ≤ 68 * (1 / v ^ 2) + 64 * (L / v) + 64 * (L ^ 2 / γ) := by
    unfold t travelTime FluxLimitedChemotaxis.halfAge
    calc
      _ ≤ 2 * (32 * (1 + v * L) / v ^ 2 + 32 * L ^ 2 / γ + 4 * (1 / (2 * v ^ 2))) := by
        gcongr
      _ = _ := by field_simp; ring
  have hp : 0 < 1 / v ^ 2 := by positivity
  have hq : 0 < L / v := by positivity
  have h₁ (h : L * v ≤ γ) : L ^ 2 / γ ≤ L / v := by
    field_simp
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm : L * v ≤ 1 := (le_div_iff₀ hv).mp (by simpa using h)
    have hn : L / v ≤ 1 / v ^ 2 := by field_simp; linarith
    linarith [h₁ (by linarith)]
  · rintro ⟨h, h'⟩
    have hm : 1 ≤ L * v := (div_le_iff₀ hv).mp (by simpa using h)
    have hn : 1 / v ^ 2 ≤ L / v := by field_simp; linarith
    have hk := (le_div_iff₀ (by positivity : 0 < 2 * v)).mp
      (show L + 1 ≤ γ / (2 * v) by linarith)
    linarith [h₁ (by linarith)]
  have hm : 1 / v ^ 2 ≤ γ / v ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hn : 2 * (L / v) ≤ L ^ 2 / γ + γ / v ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (L * v - γ)]
  linarith [show 0 < L ^ 2 / γ by positivity]

/-- **Half-time of a reaction driven by flux-limited chemotaxis** (An-Kiselev-Yao, Theorem 1.1).
With `γ = θχ/σ` and `R0 = γ/(2v0) - 1`, under `v0 ≤ 1`, `γ` sufficiently large (source:
`γ ≫ 1`) and `M0 v0^2` sufficiently large compared to `θ` (source: `M0 v0^2 ≫ θ`), there
are universal thresholds `γ0, K, κ` (with `0 < κ`) and a universal constant `C > 0`,
independent of all parameters and solutions, such that whenever the mass `∫ ρ2(·,t)` is
still at least `πθ` at time `t ≥ 0`, `t ≤ C(1/v0^2 + 1/(εv0^2M0))` for `L ≤ v0^{-1}`,
`t ≤ C(L/v0 + 1/(εv0^2M0))` for `v0^{-1} ≤ L ≤ R0`, and
`t ≤ C(L^2/γ + γ/v0^2 + 1/(εv0^2M0))` for `R0 ≤ L`; in particular the half-time
`τ = sup{t ≥ 0 : ∫ ρ2(x,t) dx ≥ πθ}` is finite and satisfies these bounds. The hypotheses
are that the physical parameters are positive, `Ψ` is a flux limiter (`IsFluxLimiter`),
`(ρ1, ρ2, c)` is a classical solution (`IsChemotaxisSolution`), and the initial data satisfy
`IsInitialRho2` and `IsInitialRho1`; the source states no regularity class, and classical
regularity is assumed here. The comparison with the diffusion-only
half-time `τ_D` (Remarks after Theorem 1.1, citing prior work) is context and is not
formalized here.

Sources: J. An, A. Kiselev, Y. Yao, "Reaction enhancement by flux-limited chemotaxis",
arXiv:2508.13704 (2025), Section 1.2 (rescaling, initial conditions (1.5), rescaled system) and
Section 1.3 (half-time, Theorem 1.1 and remarks),
https://doi.org/10.48550/arXiv.2508.13704. Published version: Journal of Mathematical Biology
92(4) (2026), article 57, https://doi.org/10.1007/s00285-026-02383-5. -/
public theorem halfTime_le :
    ∃ (γ0 K κ C : ℝ), 0 < C ∧ 0 < κ ∧
    ∀ (v0 χ σ θ ε β M0 L γ R0 δ0 : ℝ) (Ψ : ℝ → ℝ)
      (ρ1 ρ2 c : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < v0 → v0 ≤ 1 → 0 < χ → 0 < σ → 0 < θ → 0 < ε → 0 < β → 0 < M0 → 0 < L →
      γ = θ * χ / σ → R0 = γ / (2 * v0) - 1 →
      γ0 ≤ γ → K * θ ≤ M0 * v0 ^ 2 →
      IsFluxLimiter Ψ χ v0 β → IsChemotaxisSolution ε σ Ψ ρ1 ρ2 c →
      IsInitialRho2 ρ2 θ δ0 → IsInitialRho1 ρ1 M0 L κ →
      (L ≤ v0⁻¹ → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (1 / v0 ^ 2 + 1 / (ε * v0 ^ 2 * M0))) ∧
      ((v0⁻¹ ≤ L ∧ L ≤ R0) → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (L / v0 + 1 / (ε * v0 ^ 2 * M0))) ∧
      (R0 ≤ L → ∀ t, 0 ≤ t →
        ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (ρ2 t x) →
        t ≤ C * (L ^ 2 / γ + γ / v0 ^ 2 + 1 / (ε * v0 ^ 2 * M0))) := by
  have ha := transportGain_mem.1
  let A := 8 * Real.pi / transportGain
  have hA : 0 < A := by unfold A; positivity
  refine ⟨512, 24 * Real.pi / transportGain, 1, 256 + A, by positivity, zero_lt_one, ?_⟩
  intro v χ σ θ ε β M L γ R η Ψ u f c hv hv' hχ hσ hθ he hβ hM hL hγ hR hg hlarge hΨ h hf hu
  have hγ' : 0 < γ := by linarith
  have bound (X : ℝ) (hx : 0 ≤ X)
      (hshort : 2 * (travelTime v γ L + 4 * FluxLimitedChemotaxis.halfAge v) ≤ 256 * X)
      (t : ℝ) (ht : 0 ≤ t) (hm : ENNReal.ofReal (Real.pi * θ) ≤ ∫⁻ x, ENNReal.ofReal (f t x)) :
      t ≤ (256 + A) * (X + 1 / (ε * v ^ 2 * M)) := by
    have hp : 0 < 1 / (ε * v ^ 2 * M) := by positivity
    rcases le_total t (2 * (travelTime v γ L + 4 * FluxLimitedChemotaxis.halfAge v)) with hs | hs
    · exact (hs.trans hshort).trans
        (mul_le_mul (le_add_of_nonneg_right hA.le) (le_add_of_nonneg_right hp.le)
          hx (by positivity))
    have hr := h.reaction_estimate he hσ hθ hχ hv hv' hβ hΨ hf hu hL.le hγ hg ht hm hs
    exact (absorb_reaction he hθ hv hM ht hlarge hr).trans
      (mul_le_mul (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 256))
        (le_add_of_nonneg_left hx) hp.le (by positivity))
  obtain ⟨h₁, h₂, h₃⟩ := travel_scales hv hg hL hR
  exact ⟨fun hl ↦ bound _ (by positivity) (h₁ hl),
    fun hl ↦ bound _ (by positivity) (h₂ hl), fun _ ↦ bound _ (by positivity) h₃⟩

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
