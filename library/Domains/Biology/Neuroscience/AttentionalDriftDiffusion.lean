/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# The attentional drift diffusion model

In a binary choice between a left and a right item with subjective values `r_L` and `r_R`, a
relative decision value starts at `0` and moves in discrete steps of length `Δt`. Each step adds
a drift times `Δt` and an independent centred Gaussian noise of variance `σ²`. The drift depends
on the item fixated at that step: `d (r_L - θ r_R)` when the left item is fixated and
`-d (r_R - θ r_L)` when the right item is fixated, with integration speed `d > 0` and attentional
discount `θ ∈ [0, 1]`. The process stops when the decision value reaches `±1`; the left item is
chosen at `+1` and the right item at `-1`.

## Main definitions

* `Parameters`, `Parameters.drift`, `Parameters.decisionValue`, `Parameters.stopTime`,
  `Parameters.choice` and `Parameters.noiseLaw`.

## Main results

* `Parameters.drift_of_theta_one`: without attentional discount the drift does not depend on the
  fixation, as in the standard drift diffusion model.
* `Parameters.drift_left_sub_drift_right`: the left-fixated drift exceeds the right-fixated drift by
  `d (1 - θ) (r_L + r_R)`; `Parameters.drift_compare` gives the three sign cases.

## References

* I. Krajbich, C. Armel and A. Rangel, *Visual fixations and the computation and comparison of
  value in simple choice*, Nature Neuroscience 13 (2010), 1292–1298.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Neuroscience.AttentionalDriftDiffusion

open MeasureTheory ProbabilityTheory

/-- **Parameters of the attentional drift diffusion model**: integration speed `d > 0`, noise
scale `σ > 0`, attentional discount `θ ∈ [0, 1]` and step length `Δt > 0`. -/
structure Parameters where
  /-- The integration speed. -/
  d : ℝ
  /-- The noise scale: each step adds a Gaussian noise of variance `σ²`. -/
  σ : ℝ
  /-- The attentional discount of the item that is not fixated. -/
  θ : ℝ
  /-- The step length. -/
  Δt : ℝ
  d_pos : 0 < d
  σ_pos : 0 < σ
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1
  Δt_pos : 0 < Δt

namespace Parameters

variable (P : Parameters) (rL rR : ℝ)

/-- The **drift** at a step at which the left item is fixated (`left = true`), namely
`d (r_L - θ r_R)`, or the right item is fixated (`left = false`), namely `-d (r_R - θ r_L)`. -/
def drift (left : Bool) : ℝ :=
  if left then P.d * (rL - P.θ * rR) else -(P.d * (rR - P.θ * rL))

/-- The **relative decision value** after `n` steps, for the fixation sequence `fix` (`fix n` is
`true` when the left item is fixated at step `n`) and the noise sequence `ε`: it starts at `0`, and
step `n + 1` adds `μ Δt + ε (n + 1)`, where `μ` is the drift of the item fixated at that step.
The value `ε 0` is not used. -/
def decisionValue (fix : ℕ → Bool) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => decisionValue fix ε n + P.drift rL rR (fix (n + 1)) * P.Δt + ε (n + 1)

/-- The **stopping step**: the first step at which the decision value reaches `±1`, that is
`1 ≤ |V n|`, or `⊤` if it never does. The response time is this number of steps times `Δt`. -/
def stopTime (fix : ℕ → Bool) (ε : ℕ → ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ |P.decisionValue rL rR fix ε n|), (n : ℕ∞)

open Classical in
/-- The **choice**: `some true` (left) if the decision value is positive at the stopping step,
`some false` (right) if it is negative there, and `none` if the process never stops. -/
def choice (fix : ℕ → Bool) (ε : ℕ → ℝ) : Option Bool :=
  if h : ∃ n, 1 ≤ |P.decisionValue rL rR fix ε n| then
    some (decide (0 < P.decisionValue rL rR fix ε (Nat.find h)))
  else none

/-- The **law of the noise sequence**: independent centred Gaussian variables of variance `σ²`. -/
def noiseLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 ⟨P.σ ^ 2, sq_nonneg _⟩

/-- **No attentional discount.** If `θ = 1`, the drift is `d (r_L - r_R)` whichever item is
fixated, so the model is the standard drift diffusion model. -/
theorem drift_of_theta_one (hθ : P.θ = 1) (left : Bool) :
    P.drift rL rR left = P.d * (rL - rR) := by
  cases left
  · simp only [drift, hθ, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [drift, hθ, ↓reduceIte]
    ring

/-- **Gaze dependence of the drift.** The drift when the left item is fixated exceeds the drift
when the right item is fixated by `d (1 - θ) (r_L + r_R)`. -/
theorem drift_left_sub_drift_right :
    P.drift rL rR true - P.drift rL rR false = P.d * (1 - P.θ) * (rL + rR) := by
  simp only [drift, Bool.false_eq_true, ↓reduceIte]
  ring

/-- **Sign of the gaze dependence.** If `θ < 1` and `r_L + r_R > 0`, the drift is larger when the
left item is fixated than when the right item is fixated; if `r_L + r_R = 0`, fixation does not
change the drift; if `θ < 1` and `r_L + r_R < 0`, the drift is larger when the right item is
fixated. -/
theorem drift_compare :
    (P.θ < 1 → 0 < rL + rR → P.drift rL rR false < P.drift rL rR true) ∧
    (rL + rR = 0 → P.drift rL rR true = P.drift rL rR false) ∧
    (P.θ < 1 → rL + rR < 0 → P.drift rL rR true < P.drift rL rR false) := by
  have h := P.drift_left_sub_drift_right rL rR
  have hd := P.d_pos
  refine ⟨fun hθ hs => ?_, fun hs => ?_, fun hθ hs => ?_⟩
  · have : 0 < P.d * (1 - P.θ) * (rL + rR) :=
      mul_pos (mul_pos hd (sub_pos.mpr hθ)) hs
    linarith
  · rw [hs, mul_zero] at h
    linarith
  · have : P.d * (1 - P.θ) * (rL + rR) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hd (sub_pos.mpr hθ)) hs
    linarith

end Parameters

end Domains.Biology.Neuroscience.AttentionalDriftDiffusion
