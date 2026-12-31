/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.HypercubeLowerBound
import Mathlib.Tactic

/-!
# Lower bounds over a hypercube of bandits: tests

With one informative arm and $\delta = 1/4$, two bandits that differ only at that arm, with
relative entropy at most $\kappa$ between its two laws, and a method that stops almost surely and
is right with probability at least $3/4$ under each bandit, the expected stopping times satisfy
$\kappa (\mathbb{E}_0[\tau] + \mathbb{E}_1[\tau]) \ge \log 2$, as
$2 ((3/4) \log 4 - \log 2) = \log 2$.

The example assumes the bandits, the stopping time and the events, with the hypotheses named
above; the value of the bound is proved.
-/

open MeasureTheory ProbabilityTheory InformationTheory Cslib.MachineLearning.Bandit

example {N : ℕ} [NeZero N] {κ : ℝ} (hκ : 0 ≤ κ) (ν : (Fin 1 → Bool) → StochasticBandit N)
    {ι : Fin 1 → Fin N} (hι : Function.Injective ι)
    (hsame : ∀ c z, ∀ b ≠ ι z, (ν (Function.update c z (!c z))).law b = (ν c).law b)
    (hkl : ∀ c z, klDiv ((ν c).law (ι z)) ((ν (Function.update c z (!c z))).law (ι z)) ≤
      ENNReal.ofReal κ)
    (π : Policy N) {τ : Trajectory N → WithTop ℕ} (hτ : IsStoppingTime (observationFiltration N) τ)
    (hfin : ∀ c, ∀ᵐ ω ∂trajectoryLaw (ν c) π, τ ω ≠ ⊤) (E : (Fin 1 → Bool) → Set (Trajectory N))
    (hE : ∀ c, MeasurableSet[hτ.measurableSpace] (E c))
    (hdisj : ∀ c c', c ≠ c' → Disjoint (E c) (E c'))
    (hcorr : ∀ c, 1 - 1 / 4 ≤ (trajectoryLaw (ν c) π).real (E c)) :
    ENNReal.ofReal (Real.log 2) ≤
      (∑ c, ∫⁻ ω, ENat.toENNReal (τ ω) ∂trajectoryLaw (ν c) π) * ENNReal.ofReal κ := by
  have h := ofReal_le_sum_lintegral_stop_mul (by norm_num) (by norm_num) hκ ν hι hsame hkl π hτ
    hfin E hE hdisj hcorr
  have e : (2 : ℝ) ^ Fintype.card (Fin 1) * (Fintype.card (Fin 1) : ℕ) *
      ((1 - 1 / 4) * Real.log ((Fintype.card (Fin 1) : ℕ) / (1 / 4)) - Real.log 2) =
      Real.log 2 := by
    have h4 : Real.log ((1 : ℕ) / (1 / 4 : ℝ)) = 2 * Real.log 2 := by
      rw [show ((1 : ℕ) : ℝ) / (1 / 4) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    simp only [Fintype.card_fin]
    rw [h4]
    ring
  rwa [e] at h
