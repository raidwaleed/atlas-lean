/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.FieldBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inward radial drift and the transport cost

Project the gradient integral on the negative position vector. Beyond twice
the source radius, the projection controls both the gradient norm times
distance and the remaining mass. The clipped linear lower bound on the
limiter then gives a radial transport estimate without symmetry of the source.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

variable {χ v β ε σ θ δ γ : ℝ} {Ψ : ℝ → ℝ} {u f c : ℝ → E → ℝ}

private lemma point_projection {x y : E} (hx : 2 ≤ ‖x‖) (hy : ‖y‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) :
    let w := (b / ‖x - y‖ ^ 2) • (y - x)
    ‖x‖ / 3 * ‖w‖ ≤ inner ℝ (-x) w ∧ 2 / 9 * b ≤ inner ℝ (-x) w := by
  intro w
  have hh : 0 < ‖x - y‖ := by linarith only [norm_sub_norm_le x y, hx, hy]
  have h : ‖x‖ * (‖x‖ - 1) ≤ inner ℝ (-x) (y - x) := by
    have hxy := ((le_abs_self _).trans (abs_real_inner_le_norm x y)).trans
      (mul_le_of_le_one_right (norm_nonneg x) hy)
    rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
    linarith only [hxy]
  have h1 : ‖x‖ / 3 * ‖y - x‖ ≤ ‖x‖ * (‖x‖ - 1) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith only [norm_sub_le y x, hx, hy]
  have h2 : 2 / 9 * ‖x - y‖ ^ 2 ≤ ‖x‖ * (‖x‖ - 1) := by
    have ha : ‖x - y‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le x y).trans (by gcongr)) 2
    linarith only [ha, mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 7 * ‖x‖ + 1 by positivity)]
  have hp : 0 ≤ b / ‖x - y‖ ^ 2 := by positivity
  unfold w
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hp]
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h1.trans h) hp
  · apply le_trans _ (mul_le_mul_of_nonneg_left (h2.trans h) hp)
    exact le_of_eq (by field_simp)

private lemma field_projection {g : E} {ρ : E → ℝ}
    (hσ : 0 < σ) (hc : Continuous ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hs : ∀ y ∉ Metric.closedBall (0 : E) 1, ρ y = 0)
    (hm : Real.pi * θ ≤ ∫ y, ρ y) {x : E} (hx : 2 ≤ ‖x‖)
    (he : g = (1 / (2 * Real.pi * σ)) • ∫ y, (ρ y / ‖x - y‖ ^ 2) • (y - x)) :
    ‖x‖ / 3 * ‖g‖ ≤ inner ℝ (-x) g ∧ θ / (9 * σ) ≤ inner ℝ (-x) g := by
  let F := fun y ↦ (ρ y / ‖x - y‖ ^ 2) • (y - x)
  have ht := HasCompactSupport.intro (isCompact_closedBall _ _) hs
  have hi : Integrable F := FluxLimitedChemotaxis.inward_integrable ht hc x
  have hj : Integrable (fun y ↦ inner ℝ (-x) (F y)) := (innerSL ℝ (-x)).integrable_comp hi
  have hk : Integrable ρ := hc.integrable_of_hasCompactSupport ht
  have h (y) : ‖x‖ / 3 * ‖F y‖ ≤ inner ℝ (-x) (F y) ∧
      2 / 9 * ρ y ≤ inner ℝ (-x) (F y) := by
    by_cases hy : y ∈ Metric.closedBall (0 : E) 1
    · exact point_projection hx (by simpa [Metric.mem_closedBall] using hy) (hp y)
    simp [F, hs y hy]
  have h1 := integral_mono (hi.norm.const_mul (‖x‖ / 3)) hj (fun y ↦ (h y).1)
  have h2 := integral_mono (hk.const_mul (2 / 9)) hj (fun y ↦ (h y).2)
  rw [integral_const_mul, integral_inner hi] at h1 h2
  have ha : 0 ≤ 1 / (2 * Real.pi * σ) := by positivity
  rw [he, norm_smul, Real.norm_of_nonneg ha, real_inner_smul_right]
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm F) (by positivity : 0 ≤ ‖x‖ / 3)).trans h1) ha
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2 / 9)).trans h2) ha)
  exact le_of_eq (by field_simp)

private lemma velocity_projection (hχ : 0 < χ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hv : 0 < v) (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β) {x g : E}
    (h₁ : ‖x‖ / 3 * ‖g‖ ≤ inner ℝ (-x) g) (h₂ : θ / (9 * σ) ≤ inner ℝ (-x) g) :
    min (v * ‖x‖ / 3) (θ * χ / σ / 9) ≤ inner ℝ (-x) (chemotaxisVelocity Ψ g) := by
  have hp : 0 < inner ℝ (-x) g := lt_of_lt_of_le (by positivity) h₂
  have hg : 0 < ‖g‖ := norm_pos_iff.mpr (by
    intro hz
    simp [hz] at hp)
  rw [chemotaxisVelocity, ShearFlowSearch.chemotaxisVelocity, ite_eq_right hg.ne',
    real_inner_smul_right]
  rcases min_le_iff.mp (hΨ.bounds hβ hg.le).1 with h | h
  · apply min_le_of_right_le
    calc
      _ = χ * (θ / (9 * σ)) := by ring
      _ ≤ χ * inner ℝ (-x) g := mul_le_mul_of_nonneg_left h₂ hχ.le
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hg).mpr h) hp.le
  · apply min_le_of_left_le
    calc
      _ = v / ‖g‖ * (‖x‖ / 3 * ‖g‖) := by field_simp
      _ ≤ v / ‖g‖ * inner ℝ (-x) g := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hg.le) hp.le

/-- If the remaining stationary mass at time `s ≥ 0` is at least `πθ`, then at
distance at least two the velocity has inward projection on `-x` at least
`min (v ‖x‖ / 3) (γ / 9)`. This uses the solution and stationary initial data,
a flux limiter, nonnegative reaction rate, positive `σ, θ, χ, v, β`, and
`γ = θχ/σ`. -/
public lemma IsChemotaxisSolution.inward (h : IsChemotaxisSolution ε σ Ψ u f c)
    (he : 0 ≤ ε) (hσ : 0 < σ) (hθ : 0 < θ) (hχ : 0 < χ) (hv : 0 < v)
    (hβ : 0 < β) (hΨ : IsFluxLimiter Ψ χ v β) (hf : IsInitialRho2 f θ δ)
    (hγ : γ = θ * χ / σ) {s : ℝ} (hs : 0 ≤ s) (hm : Real.pi * θ ≤ ∫ y, f s y)
    {x : E} (hx : 2 ≤ ‖x‖) :
    min (v * ‖x‖ / 3) (γ / 9) ≤ inner ℝ (-x) (chemotaxisVelocity Ψ (gradient (c s) x)) := by
  obtain ⟨_, hsup⟩ := h.source_bounds he hθ.le hf s hs
  obtain ⟨_, hp, _, hc, _, _, _, _, _, hg⟩ := h
  obtain ⟨h1, h2⟩ := field_projection hσ (hc s hs).continuous (hp s hs) hsup hm hx (hg s hs x)
  rw [hγ]
  exact velocity_projection hχ hσ hθ hv hβ hΨ h1 h2

/-- Time cost at distance `r` for radial transport with parameters `v` and `γ`. -/
@[expose] public noncomputable def travelTime (v γ r : ℝ) : ℝ :=
  32 * √(1 + (v * r) ^ 2) / v ^ 2 + 32 * r ^ 2 / γ

/-- The radial cost is nonnegative for positive `v` and `γ`. -/
public lemma travelTime_nonneg (hv : 0 < v) (hγ : 0 < γ) (r : ℝ) :
    0 ≤ travelTime v γ r := by
  unfold travelTime
  positivity

/-- The radial cost increases weakly with nonnegative distance for positive
`v` and `γ`. -/
public lemma travelTime_mono (hv : 0 < v) (hγ : 0 < γ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    travelTime v γ r ≤ travelTime v γ s := by
  unfold travelTime
  gcongr

private noncomputable def travelProfile (v γ s : ℝ) : ℝ :=
  32 * √(1 + v ^ 2 * s) / v ^ 2 + 32 * s / γ

private noncomputable def travelSlope (v γ s : ℝ) : ℝ :=
  16 / √(1 + v ^ 2 * s) + 32 / γ

private lemma profile_deriv (hv : 0 < v) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (travelProfile v γ) (travelSlope v γ s) s := by
  have hi := hasDerivAt_id' s
  have h := ((hi.const_mul (v ^ 2)).const_add 1).sqrt (by positivity)
  unfold travelProfile travelSlope
  convert ((h.const_mul 32).div_const (v ^ 2)).fun_add ((hi.const_mul 32).div_const γ) using 1
  field_simp
  ring

private lemma slope_deriv (v γ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (travelSlope v γ) (-8 * v ^ 2 / √(1 + v ^ 2 * s) ^ 3) s := by
  have hi := hasDerivAt_id' s
  have h := ((hi.const_mul (v ^ 2)).const_add 1).sqrt (by positivity)
  unfold travelSlope
  convert ((hasDerivAt_const s (16 : ℝ)).fun_div h (by positivity)).add_const (32 / γ) using 1
  field_simp
  ring

private lemma travel_eq (v γ : ℝ) :
    (fun x : E ↦ travelTime v γ ‖x‖) = fun x ↦ travelProfile v γ (‖x‖ ^ 2) := by
  ext
  simp [travelTime, travelProfile, mul_pow]

/-- The time cost composed with the distance to the origin is twice continuously
differentiable on the entire plane. -/
public lemma travelTime_smooth (v γ : ℝ) : ContDiff ℝ 2 (fun x : E ↦ travelTime v γ ‖x‖) := by
  rw [travel_eq]
  have h : ContDiff ℝ 2 (fun x : E ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  unfold travelProfile
  fun_prop (disch := intro x; positivity)

private lemma travel_derivatives (hv : 0 < v) (γ : ℝ) (x : E) :
    let H := √(1 + (v * ‖x‖) ^ 2)
    let D := fun y : E ↦ travelTime v γ ‖y‖
    gradient D x = (32 / H + 64 / γ) • x ∧
      Δ D x = 32 * (2 + (v * ‖x‖) ^ 2) / H ^ 3 + 128 / γ := by
  intro H D
  have hs := travelTime_smooth v γ
  rw [travel_eq] at hs
  have h : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa only [real_inner_self_eq_norm_sq] using hasGradientAt_inner_self x
  have hg := (HasDerivAt.comp_hasGradientAt h (profile_deriv hv γ (sq_nonneg _))).gradient
  have hl := FluxLimitedChemotaxis.plane_laplacian_comp (H := travelProfile v γ)
    (H' := travelSlope v γ) (H'' := fun s ↦ -8 * v ^ 2 / √(1 + v ^ 2 * s) ^ 3)
    (contDiff_norm_sq ℝ) hs (fun _ ↦ profile_deriv hv γ (sq_nonneg _))
    (fun _ ↦ slope_deriv v γ (sq_nonneg _)) x
  unfold D H
  rw [travel_eq, hg, hl, MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple.laplacian_norm_sq,
    h.gradient, smul_smul, norm_smul, mul_pow v]
  constructor
  · congr 1
    unfold travelSlope
    ring
  norm_num [travelSlope]
  have he : √(1 + v ^ 2 * ‖x‖ ^ 2) ^ 2 = 1 + v ^ 2 * ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  rw [he, pow_succ _ 2, he]
  ring

private lemma exterior_gain {w H p : ℝ} (hw : 128 ≤ w) (hh : H ≤ 2 * w)
    (hH : 0 < H) (hγ : 0 < γ) (hp : min (w / 3) (γ / 9) ≤ p) :
    5 ≤ (32 / H + 64 / γ) * p := by
  rcases min_le_iff.mp hp with h | h
  · have hi : 5 ≤ 32 / H * (w / 3) := by
      field_simp
      linarith
    apply hi.trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hi : 5 ≤ 64 / γ * (γ / 9) := by field_simp; linarith
    apply hi.trans
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- For `0 < v ≤ 1`, `512 ≤ γ`, and velocity `V` of norm at most `v` satisfying
the inward projection bound at distances at least two, the radial cost obeys
`1 + Δ D + ⟪∇D, V⟫ ≤ 128`, with upper bound zero when `128 ≤ v ‖x‖`. -/
public theorem travelTime_drift (hv : 0 < v) (hv' : v ≤ 1) (hγ : 512 ≤ γ) (x V : E)
    (hV : ‖V‖ ≤ v) (hp : 2 ≤ ‖x‖ → min (v * ‖x‖ / 3) (γ / 9) ≤ inner ℝ (-x) V) :
    let D := fun y : E ↦ travelTime v γ ‖y‖
    let R := 1 + Δ D x + inner ℝ (gradient D x) V
    R ≤ 128 ∧ (128 ≤ v * ‖x‖ → R ≤ 0) := by
  let w := v * ‖x‖
  let H := √(1 + w ^ 2)
  have hw : 0 ≤ w := mul_nonneg hv.le (norm_nonneg _)
  have hH : 0 < H := by unfold H; positivity
  have hg : 0 < γ := by linarith
  have h1 : 1 ≤ H := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg w])
  have h2 : w ≤ H := Real.le_sqrt_of_sq_le (by linarith)
  have he : H ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
  have ha : 32 * (2 + w ^ 2) / H ^ 3 ≤ 64 / H := by
    field_simp
    nlinarith only [he, sq_nonneg w]
  have hb : 128 / γ ≤ 1 / 4 := by field_simp; linarith
  obtain ⟨hgrad, hlap⟩ := travel_derivatives hv γ x
  dsimp only
  rw [hgrad, hlap, real_inner_smul_left]
  change 1 + (32 * (2 + w ^ 2) / H ^ 3 + 128 / γ) + (32 / H + 64 / γ) * inner ℝ x V ≤ 128 ∧
    (128 ≤ w → 1 + (32 * (2 + w ^ 2) / H ^ 3 + 128 / γ) +
      (32 / H + 64 / γ) * inner ℝ x V ≤ 0)
  have hext (h : 128 ≤ w) :
      1 + (32 * (2 + w ^ 2) / H ^ 3 + 128 / γ) + (32 / H + 64 / γ) * inner ℝ x V ≤ 0 := by
    have hx : 2 ≤ ‖x‖ := by linarith only [h, mul_le_of_le_one_left (norm_nonneg x) hv']
    have hh : H ≤ 2 * w := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have ht := exterior_gain h hh hH hg (hp hx)
    rw [inner_neg_left] at ht
    have hi : 64 / H ≤ 1 / 2 := by field_simp; linarith
    linarith only [ha, hi, hb, ht]
  refine ⟨?_, hext⟩
  rcases le_total 128 w with h | h
  · exact (hext h).trans (by norm_num)
  have hi : 64 / H ≤ 64 := div_le_self (by norm_num) h1
  have hx : inner ℝ x V ≤ w := ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left hV (norm_nonneg _)).trans (mul_comm _ _).le)
  have hc : 32 / H * w ≤ 32 := by field_simp; linarith
  have hd : 64 / γ * w ≤ 16 := by field_simp; linarith
  linarith only [ha, hi, hb, hc, hd, mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 32 / H + 64 / γ)]

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
