/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ScaledChiSquare
import MathlibExt.Probability.Distributions.ChiSquareCriticalValue

/-! # Scaling, degrees of freedom, and limiting rejection probabilities -/

open MathlibExt MeasureTheory ProbabilityTheory Filter Topology

-- One degree of freedom and a scale below one.
example {c : ℝ} (hc : 0 < c) :
    (chiSquareMeasure 1).real {z | c < 1 / 2 * z} < (chiSquareMeasure 1).real (Set.Ioi c) := by
  have := isProbabilityMeasure_chiSquareMeasure (p := 1) one_pos
  have h := scaled_chi_square_tail_strict.{0, 0} (HasLaw.id (μ := chiSquareMeasure 1)) le_rfl hc
  exact (h.2 (1 / 2) (by norm_num)).2.2.1 (by norm_num)

-- With two degrees of freedom and scale two, the exponent is -c/4, not -c/2.
example {c : ℝ} (hc : 0 < c) :
    (chiSquareMeasure 2).real {z | c < 2 * z} = Real.exp (-(c / 4)) := by
  have := isProbabilityMeasure_chiSquareMeasure (p := 2) (by decide)
  have h := scaled_chi_square_tail_strict.{0, 0} (HasLaw.id (μ := chiSquareMeasure 2))
    (by decide) hc
  refine (h.2 2 (by norm_num)).1.trans ?_
  change (chiSquareSurvival 2 (c / 2)).toReal = _
  rw [chiSquareSurvival_two (by positivity), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring_nf

-- A limit with scale greater than one gives rejection above the unscaled level.
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Ω → ℝ} {W : ℕ → Ω' → ℝ}
    {k : ℕ} {a c : ℝ} (hZ : HasLaw Z (chiSquareMeasure k) μ) (hk : 1 ≤ k) (hc : 0 < c)
    (ha : 1 < a) (hW : TendstoInDistribution W atTop (fun ω ↦ a * Z ω) (fun _ ↦ ν) μ) :
    ∀ᶠ n in atTop, μ.real {ω | c < Z ω} < ν.real {ω | c < W n ω} := by
  obtain ⟨heq, hgt, _, hlim⟩ := (scaled_chi_square_tail_strict hZ hk hc).2 a (one_pos.trans ha)
  exact (hlim hW).eventually_const_lt ((hgt ha).trans_eq heq)
