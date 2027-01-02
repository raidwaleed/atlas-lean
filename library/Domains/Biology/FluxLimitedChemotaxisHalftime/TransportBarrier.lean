/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.RadialTransport
public import Domains.Biology.FluxLimitedChemotaxisHalftime.GaussianConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Transport part of the adjoint weight

Apply the twice continuously differentiable deficit to the time left
after travel and one mixing interval.
Convexity controls the drift cost by the first derivative of the deficit.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

local notation "a₀" => FluxLimitedChemotaxis.halfAge
local notation "H₀" => FluxLimitedChemotaxis.deficit
local notation "H₁" => FluxLimitedChemotaxis.deficitSlope

/-- Fraction of the mixing lower bound allocated to each unit of transport cost. -/
@[expose] public noncomputable def transportGain : ℝ :=
  FluxLimitedChemotaxis.mixingGain / 128

/-- The universal transport factor is positive and at most one. -/
public lemma transportGain_mem : transportGain ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h, h'⟩ := FluxLimitedChemotaxis.mixingGain_mem
  unfold transportGain
  constructor <;> linarith

/-- Transport weight at time `s` with terminal time `T`. -/
@[expose] public noncomputable def transport (v γ θ T s : ℝ) (x : E) : ℝ :=
  transportGain * θ * v ^ 2 * H₀ (a₀ v) (T - s - a₀ v - travelTime v γ ‖x‖)

/-- Time derivative of the transport weight for positive speed. -/
@[expose] public noncomputable def transportRate (v γ θ T s : ℝ) (x : E) : ℝ :=
  -(transportGain * θ * v ^ 2) * H₁ (a₀ v) (T - s - a₀ v - travelTime v γ ‖x‖)

variable {v γ θ T s L : ℝ}

private lemma factor_bounds (hv : 0 < v) (hv' : v ≤ 1) (hθ : 0 ≤ θ) :
    transportGain * θ * v ^ 2 ∈ Icc (0 : ℝ) θ := by
  obtain ⟨hp, hq⟩ := transportGain_mem
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 1 * θ * 1 ^ 2 := by gcongr
    _ = _ := by ring

/-- Each spatial slice of the transport weight is twice continuously
differentiable for positive speed. -/
public lemma transport_smooth (hv : 0 < v) (γ θ T s : ℝ) :
    ContDiff ℝ 2 (transport v γ θ T s) :=
  contDiff_const.mul ((FluxLimitedChemotaxis.deficit_smooth
    (FluxLimitedChemotaxis.halfAge_pos hv)).comp (contDiff_const.sub (travelTime_smooth v γ)))

/-- For positive speed the time derivative exists everywhere. -/
public lemma transport_deriv (hv : 0 < v) (γ θ T s : ℝ) (x : E) :
    HasDerivAt (fun t ↦ transport v γ θ T t x) (transportRate v γ θ T s x) s := by
  have h := (((hasDerivAt_id' s).const_sub T).sub_const (a₀ v)).sub_const (travelTime v γ ‖x‖)
  simpa [transport, transportRate, Function.comp_def] using
    ((FluxLimitedChemotaxis.deficit_deriv (FluxLimitedChemotaxis.halfAge_pos hv)
      _).comp s h).const_mul (transportGain * θ * v ^ 2)

/-- For positive speed the rate is continuous in space. -/
public lemma transportRate_continuous (hv : 0 < v) (γ θ T s : ℝ) :
    Continuous (transportRate v γ θ T s) :=
  continuous_const.mul ((FluxLimitedChemotaxis.continuous_deficitSlope
    (FluxLimitedChemotaxis.halfAge_pos hv)).comp
      (continuous_const.sub (travelTime_smooth v γ).continuous))

/-- At speeds in `(0,1]` and nonnegative `θ` the rate is at least `-θ`. -/
public lemma transportRate_lower (hv : 0 < v) (hv' : v ≤ 1) (hθ : 0 ≤ θ)
    (γ T s : ℝ) (x : E) : -θ ≤ transportRate v γ θ T s x := by
  unfold transportRate
  rw [neg_mul, neg_le_neg_iff]
  exact (mul_le_of_le_one_right (factor_bounds hv hv' hθ).1
    (FluxLimitedChemotaxis.deficitSlope_mem (FluxLimitedChemotaxis.halfAge_pos hv) _).2).trans
    (factor_bounds hv hv' hθ).2

/-- For speeds in `(0,1]`, positive `γ`, nonnegative `θ` and `s ∈ [0,T]`,
the transport weight is between zero and `θ T`. -/
public lemma transport_bounds (hv : 0 < v) (hv' : v ≤ 1) (hγ : 0 < γ) (hθ : 0 ≤ θ)
    (hs : s ∈ Icc (0 : ℝ) T) (x : E) : transport v γ θ T s x ∈ Icc (0 : ℝ) (θ * T) := by
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  obtain ⟨h₁, h₂, _⟩ := FluxLimitedChemotaxis.deficit_bounds ha
    (T - s - a₀ v - travelTime v γ ‖x‖)
  obtain ⟨hp, hq⟩ := factor_bounds hv hv' hθ
  exact ⟨mul_nonneg hp h₁, mul_le_mul hq
    (h₂.trans (max_le (by linarith [hs.1, travelTime_nonneg hv hγ ‖x‖]) (hs.1.trans hs.2))) h₁ hθ⟩

/-- For speed in `(0,1]` and positive `γ`, travel time dominates nonnegative distance. -/
public lemma le_travelTime (hv : 0 < v) (hv' : v ≤ 1) (hγ : 0 < γ) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ travelTime v γ r := by
  have h : v * r ≤ √(1 + (v * r) ^ 2) := by
    simpa [Real.sqrt_sq (mul_nonneg hv.le hr)] using
      Real.sqrt_le_sqrt (show (v * r) ^ 2 ≤ 1 + (v * r) ^ 2 by linarith)
  unfold travelTime
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hv' (mul_nonneg hv.le hr), mul_nonneg hv.le hr]

/-- With speed in `(0,1]`, positive `γ` and `s ≥ 0`, the weight vanishes
at distances at least `T`. -/
public lemma transport_zero (hv : 0 < v) (hv' : v ≤ 1) (hγ : 0 < γ) (θ : ℝ)
    (hs : 0 ≤ s) {x : E} (hx : T ≤ ‖x‖) : transport v γ θ T s x = 0 := by
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  have hl := le_travelTime hv hv' hγ (norm_nonneg x)
  simp [transport, FluxLimitedChemotaxis.deficit,
    show T - s - a₀ v - travelTime v γ ‖x‖ ≤ a₀ v by linarith]

/-- With positive speed and `γ`, the weight and rate vanish when at most
one mixing interval remains. -/
public lemma transport_late (hv : 0 < v) (hγ : 0 < γ) (θ : ℝ) (hs : T - s ≤ a₀ v) :
    transport v γ θ T s = 0 ∧ transportRate v γ θ T s = 0 := by
  have h (x : E) : T - s - a₀ v - travelTime v γ ‖x‖ ≤ a₀ v := by
    linarith [travelTime_nonneg hv hγ ‖x‖, FluxLimitedChemotaxis.halfAge_pos hv]
  constructor <;> funext x
  · simp [transport, FluxLimitedChemotaxis.deficit, h]
  · simp [transportRate, FluxLimitedChemotaxis.deficitSlope, h]

/-- With positive speed and `γ` and nonnegative `θ`, if `T` covers twice
the travel time from `L` plus eight mixing intervals, the initial transport
weight on the closed disk of radius `L` is at least half the scaled time. -/
public lemma transport_lower (hv : 0 < v) (hγ : 0 < γ) (hθ : 0 ≤ θ)
    (ht : 2 * (travelTime v γ L + 4 * a₀ v) ≤ T) {x : E} (hx : ‖x‖ ≤ L) :
    transportGain * θ * v ^ 2 * (T / 2) ≤ transport v γ θ T 0 x := by
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  have hp := transportGain_mem.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := travelTime_mono hv hγ (norm_nonneg x) hx
  have h := (FluxLimitedChemotaxis.deficit_bounds ha
    (T - 0 - a₀ v - travelTime v γ ‖x‖)).2.2
  linarith [le_trans (le_max_left _ _) h]

private lemma time_left_gradient (v γ b : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ b - travelTime v γ ‖y‖)
      (-gradient (fun y : E ↦ travelTime v γ ‖y‖) x) x := by
  have h : HasGradientAt (fun _ : E ↦ b) 0 x := hasGradientAt_const _ _
  simpa only [zero_sub] using h.sub
    (((travelTime_smooth v γ).differentiable (by norm_num) x).hasGradientAt)

/-- On a compact spatial set the gradient of the transport weight is
bounded uniformly in time for positive speed. -/
public lemma transport_gradient_bound (hv : 0 < v) (γ θ T : ℝ) {D : Set E} (hD : IsCompact D) :
    ∃ B : ℝ, ∀ s, ∀ x ∈ D, ‖gradient (transport v γ θ T s) x‖ ≤ B := by
  obtain ⟨B, hb⟩ := hD.exists_bound_of_continuousOn
    (FluxLimitedChemotaxis.plane_gradient (travelTime_smooth v γ)).continuous.continuousOn
  refine ⟨‖transportGain * θ * v ^ 2‖ * B, fun s x hx ↦ ?_⟩
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  have hg := HasDerivAt.comp_hasGradientAt (time_left_gradient v γ (T - s - a₀ v) x)
    (FluxLimitedChemotaxis.deficit_deriv ha _)
  unfold transport
  rw [gradient_const_mul _ hg.differentiableAt, hg.gradient, norm_smul, norm_smul, norm_neg]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨hp, hq⟩ := FluxLimitedChemotaxis.deficitSlope_mem ha
    (T - s - a₀ v - travelTime v γ ‖x‖)
  rw [Real.norm_of_nonneg hp]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans (hb x hx)

private lemma transport_residual (hv : 0 < v) (hθ : 0 ≤ θ) (γ T s : ℝ) (x V : E) :
    let D := fun y : E ↦ travelTime v γ ‖y‖
    let z := T - s - a₀ v - D x
    (-(transportGain * θ * v ^ 2)) * (H₁ (a₀ v) z * (1 + Δ D x + inner ℝ (gradient D x) V)) ≤
      transportRate v γ θ T s x + Δ (transport v γ θ T s) x +
        inner ℝ (gradient (transport v γ θ T s) x) V := by
  intro D z
  let u := fun y : E ↦ T - s - a₀ v - D y
  have hu : ContDiff ℝ 2 u := contDiff_const.sub (travelTime_smooth v γ)
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  have hw : ContDiff ℝ 2 (fun y ↦ H₀ (a₀ v) (u y)) :=
    (FluxLimitedChemotaxis.deficit_smooth ha).comp hu
  have h := FluxLimitedChemotaxis.deficit_drift ha hu x V
  have he : Δ u x = -Δ D x := by
    have hl := (contDiffAt_const (c := T - s - a₀ v)).laplacian_sub
      ((travelTime_smooth v γ).contDiffAt (x := x))
    change Δ u x = _ at hl
    rw [hl]
    simp [D]
  rw [he, show gradient u x = -gradient D x from (time_left_gradient _ _ _ _).gradient,
    inner_neg_left] at h
  let A := transportGain * θ * v ^ 2
  have hp : 0 ≤ A := by
    have := transportGain_mem.1
    unfold A
    positivity
  have hl : Δ (transport v γ θ T s) x = A * Δ (fun y ↦ H₀ (a₀ v) (u y)) x :=
    InnerProductSpace.laplacian_smul A hw.contDiffAt
  rw [hl]
  unfold transport
  rw [gradient_const_mul _ (hw.differentiable (by norm_num) x), real_inner_smul_left]
  change -A * (H₁ (a₀ v) (u x) * _) ≤ -A * H₁ (a₀ v) (u x) + _ + A * _
  linarith only [mul_le_mul_of_nonneg_left h hp]

/-- For speed in `(0,1]`, `γ ≥ 512` and nonnegative `θ`, assume the velocity
has norm at most the speed and satisfies the inward projection bound at
distances at least two. The negative adjoint residual of the transport
weight is at most the scaled mixing gain everywhere and at most zero
at distances with `v ‖x‖ ≥ 128`. -/
public lemma transport_drift (hv : 0 < v) (hv' : v ≤ 1) (hγ : 512 ≤ γ) (hθ : 0 ≤ θ)
    (T s : ℝ) (x V : E) (hV : ‖V‖ ≤ v)
    (hp : 2 ≤ ‖x‖ → min (v * ‖x‖ / 3) (γ / 9) ≤ inner ℝ (-x) V) :
    let R := transportRate v γ θ T s x + Δ (transport v γ θ T s) x +
      inner ℝ (gradient (transport v γ θ T s) x) V
    (-(FluxLimitedChemotaxis.mixingGain * θ * v ^ 2)) ≤ R ∧ (128 ≤ v * ‖x‖ → 0 ≤ R) := by
  intro R
  obtain ⟨h, he⟩ := travelTime_drift hv hv' hγ x V hV hp
  have hb := transport_residual hv hθ γ T s x V
  obtain ⟨hd, hd'⟩ := FluxLimitedChemotaxis.deficitSlope_mem
    (FluxLimitedChemotaxis.halfAge_pos hv) (T - s - a₀ v - travelTime v γ ‖x‖)
  have hn := neg_nonpos.mpr (factor_bounds hv hv' hθ).1
  constructor
  · apply le_trans _ hb
    have ht := mul_le_mul_of_nonneg_left h hd
    have hu := mul_le_mul_of_nonpos_left
      (ht.trans (mul_le_of_le_one_left (by norm_num) hd')) hn
    apply le_trans _ hu
    unfold transportGain
    exact le_of_eq (by ring)
  intro hx
  exact (mul_nonneg_of_nonpos_of_nonpos hn (mul_nonpos_of_nonneg_of_nonpos hd (he hx))).trans hb

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
