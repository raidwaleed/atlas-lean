/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.BayesianDecisionModelBounds
import Mathlib.Tactic

/-!
# Tests for the finite Bayesian decision model of Thompson sampling

* The model is satisfiable, with a nonconstant optimal action: two actions and two outcome laws, a
  uniform prior on the laws, outcome vectors that reveal the law, and the first action of a round
  drawn by a fair coin independent of the model; the model is built from the conditional
  independence of the outcomes given the model and the independence of the randomizations.
  Thompson sampling plays the coin in the first round and the optimal action, read from the first
  observation, afterwards.
* In that model the Bayesian regret of $T$ rounds is at most $\sqrt{T \log 2}$.
* In the model with two actions and any outcome laws, Thompson sampling has $\Gamma_t \le 1$ almost
  surely in every round.
* In the model with full information, Thompson sampling has $\Gamma_t \le 1/2$ almost surely in
  every round.

Every hypothesis of the first two examples is proved; the last two assume the model, Thompson
sampling and, for the last one, full information.
-/

namespace CSLibExtTest.BayesianDecisionModel

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.PosteriorInformationRatio
  CSLibExt.MachineLearning.OnlineToBatch
open scoped ENNReal

/-- The uniform law on the two Boolean values. -/
noncomputable def coin : Measure Bool :=
  (PMF.ofFintype (fun _ => (2⁻¹ : ℝ≥0∞))
    (by simpa using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)).toMeasure

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

/-- The probability space: the model and the coin of the first round, independent and uniform. -/
noncomputable def P : Measure (Bool × Bool) := coin.prod coin

/-- The outcome vector of the model $p$: action $a$ has outcome true if and only if $a = p$. -/
def outcomeOf (p : Bool) : Bool → Bool := fun a => decide (a = p)

/-- The two outcome laws, point masses at the outcome vectors of the two models. -/
noncomputable def κ : Kernel Bool (Bool → Bool) :=
  Kernel.deterministic outcomeOf (measurable_of_countable _)

instance : IsMarkovKernel κ := by
  unfold κ
  infer_instance

/-- The reward of an outcome: $1$ for true and $0$ for false. -/
def R (y : Bool) : ℝ := if y then 1 else 0

/-- The outcome vectors: in every round the outcome vector of the model. -/
def Y (_ : ℕ) (ω : Bool × Bool) : Bool → Bool := outcomeOf ω.1

/-- The randomizations: the coin in the first round and a constant afterwards. -/
def U : ℕ → Bool × Bool → Bool
  | 0, ω => ω.2
  | _ + 1, _ => false

/-- The rules of Thompson sampling: the coin in the first round, then the optimal action read from
the first observation. -/
def φ : (t : ℕ) → (Fin t → Bool × Bool) × Bool → Bool
  | 0, p => p.2
  | _ + 1, p => if (p.1 0).2 then (p.1 0).1 else !(p.1 0).1

/-- The actions played. -/
def A : ℕ → Bool × Bool → Bool
  | 0, ω => ω.2
  | _ + 1, ω => ω.1

instance : IsProbabilityMeasure P := by
  unfold P
  infer_instance

-- The coin of the first round is independent of every function of the model.
theorem indepFun_snd {β : Type*} [MeasurableSpace β] (g : Bool → β) :
    IndepFun (fun ω : Bool × Bool => ω.2) (fun ω => g ω.1) P := by
  have h : IndepFun (fun ω : Bool × Bool => ω.2) (fun ω => ω.1) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    have hswap : P.map (fun ω : Bool × Bool => (ω.2, ω.1)) = coin.prod coin := by
      have := Measure.prod_swap (μ := coin) (ν := coin)
      exact this
    rw [hswap]
    unfold P
    rw [Measure.map_snd_prod, Measure.map_fst_prod, measure_univ, one_smul]
  exact h.comp measurable_id (measurable_of_countable g)

-- The mean reward of action `a` under the model `p` is `1` if `a = p` and `0` otherwise.
theorem meanReward_eq (p a : Bool) : meanReward κ R p a = if a = p then 1 else 0 := by
  simp only [meanReward, κ, Kernel.deterministic_apply]
  rw [integral_dirac]
  cases a <;> cases p <;> simp [outcomeOf, R]

/-- The model is satisfiable: two actions, two outcome laws with a uniform prior, outcome vectors
that reveal the law and a fair coin independent of the model, built from the conditional
independence of the outcomes given the model and the independence of the randomizations. -/
theorem isBayesianDecisionModel :
    IsBayesianDecisionModel P κ R (fun ω => ω.1) (fun ω => ω.1) Y U := by
  refine IsBayesianDecisionModel.of_conditionallyIID (measurable_of_countable _)
    (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _)
    (measurable_of_countable _) ⟨0, fun y => by cases y <;> simp [R]⟩ (fun ω => ?_)
    (fun n B C _ _ => ?_) (fun t => ?_)
  · refine (firstMaximizer_eq_of_lt _ _ fun b hb => ?_).symm
    rw [meanReward_eq, meanReward_eq]
    simp [hb]
  · have hk : ∀ p, ∏ s, κ p (C s) = {p | ∀ s, outcomeOf p ∈ C s}.indicator 1 p := by
      intro p
      by_cases h : ∀ s, outcomeOf p ∈ C s
      · rw [Set.indicator_of_mem h]
        exact Finset.prod_eq_one fun s _ => by
          simp [κ, Kernel.deterministic_apply, h s]
      · rw [Set.indicator_of_notMem h]
        push Not at h
        obtain ⟨s, hs⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ s) (by
          simp [κ, Kernel.deterministic_apply, Measure.dirac_apply, hs])
    simp_rw [hk]
    rw [lintegral_indicator_one (Set.to_countable _).measurableSet,
      Measure.restrict_apply (Set.to_countable _).measurableSet,
      Measure.map_apply measurable_fst (Set.to_countable _).measurableSet]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Y]
    tauto
  · cases t with
    | zero =>
      have h := indepFun_snd (β := Bool × (ℕ → Bool → Bool) × ({s : ℕ // s ≠ 0} → Bool))
        (fun p => (p, fun _ => outcomeOf p, fun _ => false))
      have e : (fun ω : Bool × Bool => (ω.1, (fun s => Y s ω), fun s : {s : ℕ // s ≠ 0} => U s ω)) =
          fun ω => (fun p => (p, fun _ => outcomeOf p,
            fun _ : {s : ℕ // s ≠ 0} => false)) ω.1 := by
        funext ω
        simp only [Prod.mk.injEq, true_and]
        refine ⟨rfl, funext fun s => ?_⟩
        obtain ⟨n, hn⟩ := s
        cases n with
        | zero => exact absurd rfl hn
        | succ n => rfl
      have eU : U 0 = fun ω => ω.2 := rfl
      rw [eU, e]
      exact h
    | succ n => exact indepFun_const_left _ _

/-- The optimal action of the model is not constant: it is the model, and the two models have
different optimal actions. -/
example : firstMaximizer (meanReward κ R true) ≠ firstMaximizer (meanReward κ R false) := by
  rw [← isBayesianDecisionModel.optimal_eq (true, false),
    ← isBayesianDecisionModel.optimal_eq (false, false)]
  decide

-- Before the first round the history generates the trivial σ-algebra.
theorem pastSigma_zero :
    pastSigma (fun s ω => (A s ω, Y s ω (A s ω))) 0 = (⊥ : MeasurableSpace (Bool × Bool)) := by
  change (⨆ i ∈ Set.Iio 0, _) = _
  simp

/-- Thompson sampling in that model: the coin in the first round, the optimal action afterwards. -/
theorem isThompsonSampling : IsThompsonSampling P (fun ω => ω.1) A Y U φ := by
  refine ⟨{ measurable_rule := fun _ => measurable_of_countable _
            action_eq := fun t ω => ?_
            indepFun := fun t => isBayesianDecisionModel.fresh t }, fun t a => ?_⟩
  · cases t with
    | zero => rfl
    | succ n =>
      obtain ⟨p, u⟩ := ω
      cases p <;> cases u <;> rfl
  · cases t with
    | zero =>
      simp only [posteriorOptimal, pastSigma_zero, condExp_bot']
      have h1 : ∫ ω, (A 0 ⁻¹' {a}).indicator 1 ω ∂P = P.real {ω | ω.2 = a} := by
        rw [integral_indicator_one (measurable_of_countable _ (measurableSet_singleton a))]
        rfl
      have h2 : ∫ ω, ((fun ω : Bool × Bool => ω.1) ⁻¹' {a}).indicator 1 ω ∂P =
          P.real {ω | ω.1 = a} := by
        rw [integral_indicator_one (measurable_of_countable _ (measurableSet_singleton a))]
        rfl
      have h3 : P.real {ω : Bool × Bool | ω.2 = a} = P.real {ω : Bool × Bool | ω.1 = a} := by
        have e1 : {ω : Bool × Bool | ω.2 = a} = Set.univ ×ˢ {a} := by ext ω; simp
        have e2 : {ω : Bool × Bool | ω.1 = a} = {a} ×ˢ Set.univ := by ext ω; simp
        rw [e1, e2]
        unfold P
        rw [measureReal_prod_prod, measureReal_prod_prod, mul_comm]
      rw [h1, h2, h3]
    | succ n => rfl

/-- In that model the Bayesian regret of Thompson sampling over $T$ rounds is at most
$\sqrt{T \log 2}$. -/
example (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.range T, (R (Y t ω ω.1) - R (Y t ω (A t ω))) ∂P ≤
      √(2 * T * Real.log 2 / 2) := by
  have h := (isBayesianDecisionModel.integral_sum_regret_le_card isThompsonSampling T).2
  simpa using h

/-- In the model with two actions, Thompson sampling has $\Gamma_t \le 1$ almost surely in every
round. -/
example {Ω 𝔐 𝒴 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔐] [MeasurableSpace 𝒴]
    [MeasurableSpace 𝒰] [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel 𝔐 (Bool → 𝒴)} [IsMarkovKernel κ] {R : 𝒴 → ℝ}
    {pstar : Ω → 𝔐} {Astar : Ω → Bool} {Y : ℕ → Ω → Bool → 𝒴} {U : ℕ → Ω → 𝒰}
    {A : ℕ → Ω → Bool} {φ : (t : ℕ) → (Fin t → Bool × 𝒴) × 𝒰 → Bool}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal 1 := by
  have h := hM.posteriorInfoRatio_le_card_div_two hTS t
  simpa using h

/-- In the model with full information, $Y_{t,a} = (a, W_t)$, Thompson sampling has
$\Gamma_t \le 1/2$ almost surely in every round. -/
example {Ω 𝔐 𝒜 𝒲 𝒰 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝔐] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] [MeasurableSpace 𝒰] [Fintype 𝒜] [LinearOrder 𝒜] [Nonempty 𝒜]
    [MeasurableSingletonClass 𝒜] [StandardBorelSpace 𝒲] [Nonempty 𝒲] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Kernel 𝔐 (𝒜 → 𝒜 × 𝒲)} [IsMarkovKernel κ] {R : 𝒜 × 𝒲 → ℝ}
    {pstar : Ω → 𝔐} {Astar : Ω → 𝒜} {Y : ℕ → Ω → 𝒜 → 𝒜 × 𝒲} {U : ℕ → Ω → 𝒰}
    {A : ℕ → Ω → 𝒜} {φ : (t : ℕ) → (Fin t → 𝒜 × (𝒜 × 𝒲)) × 𝒰 → 𝒜}
    (hM : IsBayesianDecisionModel P κ R pstar Astar Y U)
    (hTS : IsThompsonSampling P Astar A Y U φ) {W : ℕ → Ω → 𝒲}
    (hfull : ∀ s ω a, Y s ω a = (a, W s ω)) (t : ℕ) :
    ∀ᵐ ω ∂P, posteriorInfoRatio P Astar A Y R t ω ≤ ENNReal.ofReal (1 / 2) :=
  hM.posteriorInfoRatio_le_half_of_fullInfo hTS hfull t

end CSLibExtTest.BayesianDecisionModel
