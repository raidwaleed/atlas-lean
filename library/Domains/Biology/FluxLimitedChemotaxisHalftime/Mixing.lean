/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.AgeIntegral
public import Domains.Biology.FluxLimitedChemotaxisHalftime.TransportBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cancellation between the mixing and transport terms

Cap the upper age so that the age integral is constant in time during
transport. The contribution from the upper age then pays the drift cost
of transport. When the upper age starts moving, transport has vanished.
-/

namespace WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

local notation "a₀" => FluxLimitedChemotaxis.halfAge
local notation "P₀" => FluxLimitedChemotaxis.mixed
local notation "A₀" => FluxLimitedChemotaxis.ageIntegral

/-- Upper age for a regularization parameter `δ` and remaining time `T - s`. -/
@[expose] public noncomputable def endAge (v δ T s : ℝ) : ℝ := δ + min (T - s) (a₀ v)

/-- Adjoint weight with terminal density `f` and lower age `δ`. -/
@[expose] public noncomputable def weight (v γ θ T δ : ℝ) (f : E → ℝ) (s : ℝ) : E → ℝ :=
  A₀ v f δ (endAge v δ T s) + transport v γ θ T s

/-- Candidate time derivative away from the joining time. -/
@[expose] public noncomputable def weightRate (v γ θ T δ : ℝ) (f : E → ℝ) (s : ℝ) (x : E) : ℝ :=
  (if T - s < a₀ v then -P₀ v f (endAge v δ T s) x else 0) + transportRate v γ θ T s x

variable {v γ θ T δ s L : ℝ} {f : E → ℝ}

/-- For positive speed and nonnegative remaining time, the age lies
between `δ` and `δ + halfAge v`. -/
public lemma endAge_mem (hv : 0 < v) (δ : ℝ) (hs : s ≤ T) :
    endAge v δ T s ∈ Icc δ (δ + a₀ v) :=
  ⟨le_add_of_nonneg_right (le_min (sub_nonneg.mpr hs)
    (FluxLimitedChemotaxis.halfAge_pos hv).le), add_le_add_right (min_le_right _ _) _⟩

/-- At positive speed and lower age, with twice continuously differentiable
terminal density, the weight is continuous in time on `[0,T]` at every point. -/
public lemma weight_time (hv : 0 < v) (hd : 0 < δ) (hf : ContDiff ℝ 2 f) (γ θ T : ℝ) (x : E) :
    ContinuousOn (fun s ↦ weight v γ θ T δ f s x) (Icc 0 T) := by
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  exact ((FluxLimitedChemotaxis.ageIntegral_continuous hv hf hd
    (le_add_of_nonneg_right ha.le) x).comp (f := endAge v δ T)
      (by unfold endAge; fun_prop) fun t (hs : t ∈ Icc 0 T) ↦ endAge_mem hv δ hs.2).add
        (fun s _ ↦ (transport_deriv hv γ θ T s x).continuousAt.continuousWithinAt)

/-- At positive speed and lower age, with twice continuously differentiable
terminal density, the spatial slices are twice continuously differentiable. -/
public lemma weight_space (hv : 0 < v) (hd : 0 < δ) (hf : ContDiff ℝ 2 f) (γ θ T s : ℝ) :
    ContDiff ℝ 2 (weight v γ θ T δ f s) :=
  (FluxLimitedChemotaxis.ageIntegral_smooth hv hf hd _).add (transport_smooth hv γ θ T s)

/-- At positive speed and lower age with twice continuously differentiable
terminal density, the time derivative is `weightRate` before `T` except
possibly at the joining time. -/
public lemma weight_deriv (hv : 0 < v) (hd : 0 < δ) (hf : ContDiff ℝ 2 f) (γ θ : ℝ)
    (hs : s < T) (hj : T - s ≠ a₀ v) (x : E) :
    HasDerivAt (fun t ↦ weight v γ θ T δ f t x) (weightRate v γ θ T δ f s x) s := by
  unfold weight weightRate
  simp only [Pi.add_apply]
  apply HasDerivAt.add _ (transport_deriv hv _ _ _ _ _)
  have hc : Continuous (fun t : ℝ ↦ T - t) := by fun_prop
  rcases lt_or_gt_of_ne hj with h | h
  · rw [ite_eq_left h]
    have he : δ < endAge v δ T s :=
      lt_add_of_pos_right δ (lt_min (sub_pos.mpr hs) (FluxLimitedChemotaxis.halfAge_pos hv))
    have hg : HasDerivAt (endAge v δ T) (-1) s := by
      apply (((hasDerivAt_id' s).const_sub T).const_add δ).congr_of_eventuallyEq
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with t ht
      exact congrArg (δ + ·) (min_eq_left (le_of_lt ht))
    simpa [Function.comp_def] using
      (FluxLimitedChemotaxis.ageIntegral_deriv hv hf hd he x).comp s hg
  rw [ite_eq_right h.not_gt]
  apply (hasDerivAt_const s (A₀ v f δ (δ + a₀ v) x)).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with t ht
  simp only [endAge, min_eq_right (le_of_lt ht)]

/-- With positive speed and `γ` the terminal weight is zero. -/
public lemma weight_terminal (hv : 0 < v) (hγ : 0 < γ) (θ T δ : ℝ) (f : E → ℝ) :
    weight v γ θ T δ f T = 0 := by
  have ha := FluxLimitedChemotaxis.halfAge_pos hv
  rw [weight, (transport_late hv hγ θ (show T - T ≤ a₀ v by simpa using ha.le)).1, add_zero]
  funext x
  simp [endAge, min_eq_left ha.le, FluxLimitedChemotaxis.ageIntegral]

/-- For speed in `(0,1]`, positive `γ` and lower age, nonnegative `θ`, and a
continuous terminal density in `[0,2θ]` supported in the closed unit disk,
the weight lies in `[0,3θT]` at all times in `[0,T]`. -/
public lemma weight_bounds (hv : 0 < v) (hv' : v ≤ 1) (hγ : 0 < γ) (hθ : 0 ≤ θ)
    (hd : 0 < δ) (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hsupp : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (hs : s ∈ Icc 0 T) (x : E) :
    weight v γ θ T δ f s x ∈ Icc (0 : ℝ) (3 * θ * T) := by
  obtain ⟨hp, hq⟩ := FluxLimitedChemotaxis.ageIntegral_bounds hv hf hb hsupp hd
    (endAge_mem hv δ hs.2).1 x
  obtain ⟨hi, hj⟩ := transport_bounds hv hv' hγ hθ hs x
  refine ⟨add_nonneg hp hi, ?_⟩
  have he : endAge v δ T s - δ ≤ T := by
    unfold endAge
    linarith [min_le_left (T - s) (a₀ v), hs.1]
  rw [weight, Pi.add_apply]
  linarith [mul_le_mul_of_nonneg_left he hθ]

/-- With positive speed, `γ` and lower age, nonnegative `θ,T`, and a continuous
terminal density in `[0,2θ]` supported in the closed unit disk, the initial
weight on the closed disk of radius `L` dominates half the scaled time
when `T` covers twice the travel time from `L` plus eight mixing intervals. -/
public lemma weight_lower (hv : 0 < v) (hγ : 0 < γ) (hθ : 0 ≤ θ) (hd : 0 < δ)
    (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hsupp : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (ht : 0 ≤ T)
    (hl : 2 * (travelTime v γ L + 4 * a₀ v) ≤ T) {x : E} (hx : ‖x‖ ≤ L) :
    transportGain * θ * v ^ 2 * (T / 2) ≤ weight v γ θ T δ f 0 x :=
  le_add_of_nonneg_of_le (FluxLimitedChemotaxis.ageIntegral_bounds hv hf hb hsupp hd
    (endAge_mem hv δ ht).1 x).1 (transport_lower hv hγ hθ hl hx)

/-- The spatial gradient splits into the age integral and transport contributions
for positive speed and lower age with twice continuously differentiable density. -/
public lemma weight_gradient (hv : 0 < v) (hd : 0 < δ) (hf : ContDiff ℝ 2 f)
    (γ θ T s : ℝ) (x : E) :
    gradient (weight v γ θ T δ f s) x = gradient (A₀ v f δ (endAge v δ T s)) x +
      gradient (transport v γ θ T s) x :=
  ((((FluxLimitedChemotaxis.ageIntegral_smooth hv hf hd _).differentiable
    (by norm_num) x).hasGradientAt).add
      (((transport_smooth hv γ θ T s).differentiable (by norm_num) x).hasGradientAt)).gradient

/-- For speed in `(0,1]`, `γ ≥ 512`, nonnegative `θ` and a positive lower age
at most one mixing interval, take a twice continuously differentiable density
in `[0,2θ]` supported in the closed unit disk, of mass at least `πθ`. For
`s ≤ T`, any velocity with norm at most the speed and the inward projection
bound at distances at least two gives an adjoint expression bounded below
by minus the mixed density at the lower age. -/
public theorem weight_drift (hv : 0 < v) (hv' : v ≤ 1) (hγ : 512 ≤ γ) (hθ : 0 ≤ θ)
    (hd : 0 < δ) (hd' : δ ≤ a₀ v) (hf : ContDiff ℝ 2 f)
    (hb : ∀ y, f y ∈ Icc (0 : ℝ) (2 * θ))
    (hsupp : ∀ y ∉ Metric.closedBall (0 : E) 1, f y = 0) (hm : Real.pi * θ ≤ ∫ y, f y)
    (hs : s ≤ T) (x V : E) (hV : ‖V‖ ≤ v)
    (hp : 2 ≤ ‖x‖ → min (v * ‖x‖ / 3) (γ / 9) ≤ inner ℝ (-x) V) :
    -P₀ v f δ x ≤ weightRate v γ θ T δ f s x + Δ (weight v γ θ T δ f s) x +
      inner ℝ (gradient (weight v γ θ T δ f s) x) V := by
  obtain ⟨h₁, h₂⟩ := endAge_mem hv δ hs
  have ht : endAge v δ T s ≤ 2 * a₀ v := by linarith
  have h := FluxLimitedChemotaxis.ageIntegral_drift hv hf (fun y ↦ (hb y).1)
    hd h₁ ht x V hV
  by_cases he : T - s < a₀ v
  · obtain ⟨hz, hz'⟩ := transport_late hv (by linarith : 0 < γ) θ he.le
    rw [weight, weightRate, ite_eq_left he, hz, hz', Pi.zero_apply, add_zero, add_zero]
    linarith only [h]
  have ht' : a₀ v ≤ endAge v δ T s := by
    rw [endAge, min_eq_right (not_lt.mp he)]
    exact le_add_of_nonneg_left hd.le
  have hw := transport_drift hv hv' hγ hθ T s x V hV hp
  have hl : -P₀ v f (endAge v δ T s) x ≤ transportRate v γ θ T s x +
      Δ (transport v γ θ T s) x + inner ℝ (gradient (transport v γ θ T s) x) V := by
    rcases le_total (‖x‖ * v) 128 with hi | hi
    · exact (neg_le_neg (FluxLimitedChemotaxis.mixed_lower hv hv' ht' ht hf.continuous
        (fun y ↦ (hb y).1) hsupp hm ((le_div_iff₀ hv).mpr hi))).trans hw.1
    rw [mul_comm] at hi
    exact (neg_nonpos.mpr (FluxLimitedChemotaxis.mixed_bounds hv (hd.trans_le h₁)
      hf.continuous hb hsupp x).1).trans (hw.2 hi)
  rw [weightRate, ite_eq_right he, zero_add, weight_gradient hv hd hf, inner_add_left, weight,
    (FluxLimitedChemotaxis.ageIntegral_smooth hv hf hd _).contDiffAt.laplacian_add
      (transport_smooth hv γ θ T s).contDiffAt]
  linarith only [h, hl]

end WantedExt.Biology.FluxLimitedChemotaxisHalftimeWanted
