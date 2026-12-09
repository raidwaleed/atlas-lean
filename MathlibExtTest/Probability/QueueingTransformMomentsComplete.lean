/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QueueingTransformMomentsComplete
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open Filter MathlibExt.Probability MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MathlibExtTest.Probability.QueueingTransformMomentsComplete

/-- Positive nonzero test: for deterministic nonzero `X ≡ 2` under `Measure.dirac ()`,
the 2nd PGF derivative tends to `2.descFactorial 2 = 2`, the 2nd LST derivative tends to
`2 ^ 2 = 4`, and a `(1/3, 2/3)` mixture of `dirac 1` and `dirac 2` at `z = 1/2` gives
`pgf = (1/3) * (1/2) + (2/3) * (1/4) = 1/3`. -/
theorem test_queueing_transform_moment_limits_positive :
    let μ : Measure Unit := Measure.dirac ()
    (Tendsto (fun s => ((iteratedDeriv 2 (pgf (fun _ : Unit => (2 : ℕ)) μ) s : ℝ) : EReal))
      (𝓝[<] (1 : ℝ)) (𝓝 (2 : EReal))) ∧
    (Tendsto
      (fun s => (((-1 : ℝ) ^ 2 *
        iteratedDeriv 2 (fun u => mgf (fun _ : Unit => (2 : ℝ)) μ (-u)) s : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (4 : EReal))) ∧
    (pgf (id : ℕ → ℕ)
      (((1 / 3 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 +
        (((1 - (1 / 3 : ℝ≥0) : ℝ≥0)) : ℝ≥0∞) • Measure.dirac 2) (1 / 2 : ℝ) = 1 / 3) := by
  intro μ
  obtain ⟨hpgf, hlst, _⟩ :=
    WantedExt.Probability.QueueingTransformMomentsWanted.queueing_transform_moment_limits
      (Ω := Unit)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hpgf μ (fun _ => 2) measurable_const 2).2
    have hval : (∫⁻ _ : Unit, ((2 : ℕ).descFactorial 2 : ℝ≥0∞) ∂μ) = (2 : ℝ≥0∞) := by
      simp [μ, Nat.descFactorial]
    rw [hval] at h1
    exact h1
  · have h2 := (hlst μ (fun _ => (2 : ℝ)) measurable_const
      (Eventually.of_forall fun _ => by norm_num) 2).2
    have hval : (∫⁻ _ : Unit, (ENNReal.ofReal (2 : ℝ)) ^ 2 ∂μ) = (4 : ℝ≥0∞) := by
      simp [μ]
      norm_num
    rw [hval] at h2
    exact h2
  · obtain ⟨_, _, hmix_nat⟩ :=
      WantedExt.Probability.QueueingTransformMomentsWanted.queueing_transform_moment_limits
        (Ω := ℕ)
    have hq : (1 / 3 : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]; norm_num
    have h3 := hmix_nat (Measure.dirac 1) (Measure.dirac 2) id measurable_id
      (1 / 3 : ℝ≥0) (1 / 2 : ℝ) hq (by norm_num)
    dsimp only at h3
    rw [h3]
    simp only [pgf, integral_dirac, id_eq, pow_one, NNReal.coe_sub hq, NNReal.coe_one,
      NNReal.coe_div, NNReal.coe_ofNat]
    norm_num

/-- Genuine negative boundary test: dropping ONLY the nonnegativity hypothesis `0 ≤ X`
in the Laplace–Stieltjes moment limit (taking `X ≡ -1` under `Measure.dirac ()` and `k = 1`)
yields `(-1)^1 * (d/ds) E[e^{-s X}] = -e^s → -1` as `s → 0⁺`, which disagrees with
`∫⁻ ω, (ENNReal.ofReal (-1))^1 dμ = 0`. -/
theorem test_queueing_transform_negative_signed_rv :
    let μ : Measure Unit := Measure.dirac ()
    let X : Unit → ℝ := fun _ => -1
    let lst : ℝ → ℝ := fun s => mgf X μ (-s)
    ¬ Tendsto (fun s => (((-1 : ℝ) ^ 1 * iteratedDeriv 1 lst s : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫⁻ ω, (ENNReal.ofReal (X ω)) ^ 1 ∂μ) : EReal)) := by
  intro μ X lst htend
  have hlst_eq : lst = Real.exp := by
    ext s
    simp [lst, mgf, μ, X]
  have hderiv : ∀ s : ℝ, (-1 : ℝ) ^ 1 * iteratedDeriv 1 lst s = -Real.exp s := fun s => by
    rw [hlst_eq, iteratedDeriv_one, Real.deriv_exp]
    ring
  have htend_neg1 : Tendsto (fun s => (((-1 : ℝ) ^ 1 * iteratedDeriv 1 lst s : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-1 : ℝ) : EReal)) := by
    simp_rw [hderiv]
    have hreal : Tendsto (fun s : ℝ => -Real.exp s) (𝓝[>] (0 : ℝ)) (𝓝 (-1 : ℝ)) := by
      simpa using ((Real.continuous_exp.tendsto 0).neg).mono_left nhdsWithin_le_nhds
    exact (continuous_coe_real_ereal.tendsto (-1 : ℝ)).comp hreal
  have hlint : (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ 1 ∂μ) = 0 := by
    simp [μ, X]
  rw [hlint] at htend
  have heq : ((-1 : ℝ) : EReal) = ((0 : ℝ≥0∞) : EReal) :=
    tendsto_nhds_unique htend_neg1 htend
  simp at heq

end MathlibExtTest.Probability.QueueingTransformMomentsComplete
