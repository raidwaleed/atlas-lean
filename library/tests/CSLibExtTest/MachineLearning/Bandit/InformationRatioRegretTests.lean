/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.InformationRatioRegret
import Mathlib.Tactic

/-!
# Tests for the regret bound through the information ratio

* A fair coin decides which of two actions is optimal, paying $1$, the other paying $0$, and the
  same action is played, whose outcome reveals the coin: the regret of one round is $1/2$, and so is
  the bound, with information ratio $1/(4 \log 2)$ and entropy $\log 2$. This example assumes
  nothing: its model is given explicitly.
* For any policy with information ratios at most $\Gamma$, the regret of $T$ rounds is at most
  $\sqrt{\Gamma T \log |\mathcal A|}$. This example assumes a probability measure, a finite set of
  actions with measurable singletons, a measurable optimal action, measurable actions, outcomes and
  reward, $|R| \le 1$, a real $\Gamma \ge 0$ and $\Gamma_t \le \Gamma$ almost surely for every
  round $t < T$.
-/

namespace CSLibExtTest.InformationRatioRegret

open MeasureTheory Real
open scoped ENNReal
open Cslib.MachineLearning.PosteriorInformationRatio CSLibExt.MachineLearning.OnlineToBatch

-- A fair coin decides which of two actions is optimal.
private noncomputable def P2 : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

-- The optimal action pays 1 and the other 0.
private def Y2 : ℕ → Bool → Bool → ℝ := fun _ ω a => if a = ω then 1 else 0

-- The first action is played in every round, and its outcome reveals the coin.
private def A2 : ℕ → Bool → Bool := fun _ _ => false

-- The mean under the coin.
private lemma integral_P2 (f : Bool → ℝ) : ∫ ω, f ω ∂P2 = (f true + f false) / 2 := by
  rw [P2, integral_smul_measure, integral_add_measure (Integrable.of_finite)
    (Integrable.of_finite), integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- Before any round the history is trivial.
private lemma pastSigma_zero : pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 0 = ⊥ := by
  simp [pastSigma]

-- After one round the history is the whole σ-algebra.
private lemma pastSigma_one :
    pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1 =
      (inferInstance : MeasurableSpace Bool) := by
  refine le_antisymm (fun s _ => trivial) fun s _ => ?_
  have htrue : MeasurableSet[pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1] {true} := by
    have h : MeasurableSet[MeasurableSpace.comap (fun ω => (A2 0 ω, Y2 0 ω (A2 0 ω)))
        inferInstance] {true} := by
      refine ⟨{(false, 0)}, measurableSet_singleton _, ?_⟩
      ext ω
      cases ω <;> simp [A2, Y2]
    exact (le_iSup₂ (f := fun k (_ : k ∈ Set.Iio 1) =>
      MeasurableSpace.comap (fun ω => (A2 k ω, Y2 k ω (A2 k ω))) inferInstance) 0
      (Set.mem_Iio.2 zero_lt_one)) _ h
  have hfalse : MeasurableSet[pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1] {false} := by
    have : ({false} : Set Bool) = {true}ᶜ := by
      ext ω
      cases ω <;> simp
    rw [this]
    exact htrue.compl
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have : s = Set.univ := Set.eq_univ_of_forall fun ω => by cases ω <;> assumption
    rw [this]
    exact @MeasurableSet.univ Bool (pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1)
  · have : s = {true} := by
      ext ω
      cases ω <;> simp [ht, hf]
    rw [this]
    exact htrue
  · have : s = {false} := by
      ext ω
      cases ω <;> simp [ht, hf]
    rw [this]
    exact hfalse
  · have : s = ∅ := by
      ext ω
      cases ω <;> simp [ht, hf]
    rw [this]
    exact @MeasurableSet.empty Bool (pastSigma (fun s ω => (A2 s ω, Y2 s ω (A2 s ω))) 1)

private instance : IsProbabilityMeasure P2 := by
  constructor
  simp only [P2, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- The gain of round 0 is log 2.
private lemma infoGain_P2 (ω : Bool) : posteriorInfoGain P2 id A2 Y2 0 ω = log 2 := by
  unfold posteriorInfoGain posteriorOptimal
  rw [pastSigma_zero, zero_add, pastSigma_one]
  -- after round 0 the posterior is the indicator of the coin
  have h1 : ∀ a : Bool, P2[(id ⁻¹' {a}).indicator (1 : Bool → ℝ) | inferInstance] =
      (id ⁻¹' {a}).indicator 1 := fun a =>
    condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator
      (measurableSet_singleton a)) ((integrable_const 1).indicator (measurableSet_singleton a))
  simp only [h1, condExp_bot, integral_P2]
  have h0 : ∀ ω' : Bool, ∑ a, negMulLog ((id ⁻¹' {a}).indicator (1 : Bool → ℝ) ω') = 0 := by
    intro ω'
    cases ω' <;> simp [Set.indicator]
  simp only [h0]
  simp [Set.indicator, negMulLog]
  ring

-- The gap of round 0 is 1/2.
private lemma gap_P2 (ω : Bool) : posteriorGap P2 id A2 Y2 id 0 ω = 1 / 2 := by
  unfold posteriorGap
  rw [pastSigma_zero, condExp_bot, integral_P2]
  norm_num [Y2, A2]

-- The information ratio of round 0 is 1/(4 log 2).
private lemma ratio_P2 (ω : Bool) :
    posteriorInfoRatio P2 id A2 Y2 id 0 ω = ENNReal.ofReal (1 / (4 * log 2)) := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  simp only [posteriorInfoRatio, infoGain_P2 ω, gap_P2 ω, hlog, ↓reduceIte]
  congr 1
  field_simp
  ring

-- A bounded reward, the identity on the outcomes 0 and 1.
private noncomputable def R2 : ℝ → ℝ := fun y => max 0 (min 1 y)

-- The reward of each outcome is the outcome.
private lemma R2_Y2 (t : ℕ) (ω a : Bool) : R2 (Y2 t ω a) = Y2 t ω a := by
  unfold R2 Y2
  split_ifs <;> norm_num

/-- On the probability space of a fair coin, the coin decides which of two actions is optimal,
paying $1$, the other paying $0$, and the fixed action false is always played, whose outcome reveals
the coin. With information ratio $1/(4 \log 2)$ in round $0$ and entropy $\log 2$ of the optimal
action, the regret of one round is at most $\sqrt{1/4} = 1/2$, and it is $1/2$: the bound is
attained. -/
example : ∫ ω, ∑ t ∈ Finset.range 1, (R2 (Y2 t ω (id ω)) - R2 (Y2 t ω (A2 t ω))) ∂P2 ≤
      √(1 / (4 * log 2) * (1 : ℕ) * optimalEntropy P2 (id : Bool → Bool)) ∧
    ∫ ω, ∑ t ∈ Finset.range 1, (R2 (Y2 t ω (id ω)) - R2 (Y2 t ω (A2 t ω))) ∂P2 = 1 / 2 ∧
    √(1 / (4 * log 2) * (1 : ℕ) * optimalEntropy P2 (id : Bool → Bool)) = 1 / 2 := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hratio : ∀ ω, posteriorInfoRatio P2 id A2 Y2 R2 0 ω = ENNReal.ofReal (1 / (4 * log 2)) := by
    intro ω
    have : posteriorInfoRatio P2 id A2 Y2 R2 0 ω = posteriorInfoRatio P2 id A2 Y2 id 0 ω := by
      unfold posteriorInfoRatio posteriorGap
      simp only [R2_Y2, id]
    rw [this, ratio_P2]
  have hH : optimalEntropy P2 (id : Bool → Bool) = log 2 := by
    have h : ∀ a : Bool, P2.real (id ⁻¹' {a}) = 1 / 2 := by
      intro a
      simp only [measureReal_def, P2, smul_apply, add_apply, smul_eq_mul]
      cases a <;> simp [ENNReal.toReal_inv]
    simp only [optimalEntropy, h, Fintype.sum_bool, negMulLog, one_div, log_inv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine integral_sum_regret_le measurable_id (fun _ => measurable_of_finite _)
      (fun _ => measurable_of_finite _) (by unfold R2; fun_prop) (C := 1)
      (fun y => by unfold R2; rw [abs_le]; constructor <;> simp) (by positivity) ?_
    intro t ht
    obtain rfl : t = 0 := by omega
    exact Filter.Eventually.of_forall fun ω => (hratio ω).le
  · simp only [Finset.sum_range_one, R2_Y2]
    rw [integral_P2]
    norm_num [Y2, A2]
  · rw [hH, Nat.cast_one, mul_one]
    have h4 : 1 / (4 * log 2) * log 2 = (1 / 2) ^ 2 := by
      field_simp
      ring
    rw [h4, Real.sqrt_sq (by norm_num)]

/-- On a probability space with a finite set $\mathcal A$ of actions with measurable singletons and
a measurable space of outcomes, for measurable optimal action, actions and outcomes, a measurable
reward $R$ with $|R| \le 1$, a real $\Gamma \ge 0$ and any policy whose posterior information ratios
$\Gamma_t$ are at most $\Gamma$ almost surely for every round $t < T$, the Bayesian regret of the
$T$ rounds is at most $\sqrt{\Gamma T \log |\mathcal A|}$. -/
example {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P] {Astar : Ω → 𝒜}
    {A : ℕ → Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒴} {R : 𝒴 → ℝ} (hAstar : Measurable Astar)
    (hA : ∀ s, Measurable (A s)) (hY : ∀ s, Measurable (Y s)) (hR : Measurable R)
    (hRC : ∀ y, |R y| ≤ 1) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (T : ℕ)
    (hΓ : ∀ t < T, ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal Γ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω (Astar ω)) - R (Y t ω (A t ω))) ∂P ≤
      √(Γ * T * log (Fintype.card 𝒜)) :=
  integral_sum_regret_le_log_card hAstar hA hY hR hRC hΓ0 hΓ

end CSLibExtTest.InformationRatioRegret
