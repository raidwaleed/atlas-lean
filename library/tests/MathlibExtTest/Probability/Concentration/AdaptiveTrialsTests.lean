/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.AdaptiveTrials
import Mathlib.Tactic

/-!
# Tests for adaptive trials along a trajectory

* When every history is a candidate and the window has $3$ steps, the trials start at the times
  $0$ and $3$ and not at the times $1$, $2$ and $4$. This example assumes a trajectory.
* Every candidate time lies in a window of $3$ steps that starts at a trial start. This example
  assumes a trajectory and a candidate time.
* With $\lambda = 1$, $\zeta = 2$ and $n = 10$, the trajectories with at least $10$ trials and at
  most $2$ successes have outer measure at most $e^{2 - 10 (1 - e^{-1}) p}$. This example assumes
  Markov kernels, a probability measure on the first coordinate, measurable candidate and success
  sets with the dependence and the probability bound of the theorem, and $p \ge 0$.
-/

namespace MathlibExtTest.AdaptiveTrials

open MeasureTheory ProbabilityTheory Finset Preorder MathlibExt.Probability.AdaptiveTrials

/-- When every history is a candidate and the window has $3$ steps, the trials start at the times
$0$ and $3$ and not at the times $1$, $2$ and $4$. -/
example {X : ℕ → Type} (ω : Π n, X n) :
    IsTrialStart (fun _ => Set.univ) 3 0 ω ∧ ¬ IsTrialStart (fun _ => Set.univ) 3 1 ω ∧
      ¬ IsTrialStart (fun _ => Set.univ) 3 2 ω ∧ IsTrialStart (fun _ => Set.univ) 3 3 ω ∧
      ¬ IsTrialStart (fun _ => Set.univ) 3 4 ω := by
  simp [IsTrialStart, trialGap]

/-- Every candidate time lies in a window of $3$ steps that starts at a trial start. -/
example {X : ℕ → Type} (C : ∀ t : ℕ, Set (Π i : Iic t, X i)) (ω : Π n, X n) {t : ℕ}
    (ht : frestrictLe t ω ∈ C t) : ∃ s ≤ t, t < s + 3 ∧ IsTrialStart C 3 s ω :=
  exists_isTrialStart_of_mem (by norm_num) ht

/-- With $\lambda = 1$, $\zeta = 2$ and $n = 10$, the trajectories with at least $10$ trials and at
most $2$ successes have outer measure at most $e^{2 - 10 (1 - e^{-1}) p}$. -/
example {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))} [∀ n, IsMarkovKernel (κ n)]
    {μ₀ : Measure (X 0)} [IsProbabilityMeasure μ₀] {C : ∀ t : ℕ, Set (Π i : Iic t, X i)}
    {H : ℕ} {W : ℕ → Set (Π n, X n)} (hC : ∀ t, MeasurableSet (C t))
    (hW : ∀ t, MeasurableSet (W t))
    (hWdep : ∀ t ω ω', frestrictLe (t + H) ω = frestrictLe (t + H) ω' → (ω ∈ W t ↔ ω' ∈ W t))
    {p : ℝ} (hp0 : 0 ≤ p) (hp : ∀ t, ∀ h ∈ C t, ENNReal.ofReal p ≤ Kernel.traj κ t h (W t)) :
    Kernel.trajMeasure μ₀ κ {ω | ((10 : ℕ) : ℕ∞) ≤ {t | IsTrialStart C H t ω}.encard ∧
      (({t | IsTrialStart C H t ω ∧ ω ∈ W t}.encard : ℕ∞) : ENNReal) ≤ ENNReal.ofReal 2} ≤
      ENNReal.ofReal (Real.exp (2 - 10 * (1 - Real.exp (-1)) * p)) := by
  have h := trajMeasure_trials_le (μ₀ := μ₀) hC hW hWdep hp0 hp zero_le_one 10 (ζ := 2)
    (by norm_num)
  have e : (1 : ℝ) * 2 - (1 - Real.exp (-1)) * p * ((10 : ℕ) : ℝ) =
      2 - 10 * (1 - Real.exp (-1)) * p := by push_cast; ring
  rwa [e] at h

end MathlibExtTest.AdaptiveTrials
