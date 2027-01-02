/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkovMLEConsistency
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Tactic.FinCases

/-!
# Bernoulli examples of hidden Markov MLE consistency

The singleton hidden state emits a biased binary observation.

* In the first family the two parameters exchange the biases. The true law is constructed as an
  independent product; the estimator picks the higher of the two finite-sample likelihoods,
  including a specified tie rule.
* In the coin family the symbols `0` and `1` have probabilities `θ 0` and `1 - θ 0`, for the
  parameters `θ ∈ ℝ¹` with `θ 0 ∈ [1/4, 3/4]` and `‖θ‖ ≤ 1`. The family is regular, and its
  observation law at `θ*` is the infinite product of coin flips with bias `θ* 0`. Two parameters
  of the family are equivalent only when they are equal, so every maximum likelihood estimator is
  strongly consistent, for every true parameter and every observation law of it.

The last examples check the block estimate for the affinity: its hypothesis on the transition
probabilities holds for all long gaps in a regular family, and for the coin family without a gap.
-/

namespace CSLibExtTest.MachineLearning.Sequence.HiddenMarkovMLEConsistency

open WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted
open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw (Normalized extend pathProb_congr)
open MathlibExt.Probability.FiniteMarkovChainConvergence (stationary_pos tendsto_pow_apply)
open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal

/-- The parameter space `ℝ¹` of both examples. -/
public abbrev Param := EuclideanSpace ℝ (Fin 1)

private def alt : Param := WithLp.toLp 2 (fun _ => 1)
private noncomputable def b (θ : Param) (y : Fin 2) : ℝ :=
  if y = 0 then (1 + θ 0) / 3 else (2 - θ 0) / 3

private noncomputable def B : HMMFamily 1 1 2 :=
  ⟨{0, alt}, fun _ _ _ => 1, fun θ _ y => b θ y, fun _ _ => 1⟩

private theorem B_regular : B.Regular := by
  refine ⟨⟨0, by simp [B]⟩, ((Set.finite_singleton alt).insert 0).isCompact,
    fun _ _ => continuousOn_const, ?_, fun _ => continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y
    change ContinuousOn (fun θ : Param => b θ y) B.Θ
    have hc : Continuous (fun θ : Param => θ 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
    by_cases h : y = 0
    · simp only [b, ite_eq_left h]
      exact ((continuous_const.add hc).div_const 3).continuousOn
    · simp only [b, ite_eq_right h]
      exact ((continuous_const.sub hc).div_const 3).continuousOn
  · intro θ hθ i j
    norm_num [B]
  · intro θ hθ i y
    have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
    rcases hθ' with rfl | rfl <;> fin_cases y <;> norm_num [B, b, alt]
  · intro θ hθ i
    simp [B]
  · intro θ hθ i
    change (∑ y : Fin 2, b θ y) = 1
    rw [Fin.sum_univ_two, b, b, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · intro θ hθ i
    norm_num [B]
  · intro θ hθ
    simp [B]
  · intro θ hθ i
    simp [B]

private theorem likelihood_binary (θ : Param) (x : ℕ → Fin 2) (n : ℕ) :
    likelihood (B.toHMM θ) x n = ∏ i ∈ Finset.range (n + 1), b θ (x i) := by
  simp only [likelihood_eq_sum_forward, Fin.sum_univ_one]
  induction n with
  | zero => simp [forward, HMMFamily.toHMM, B]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    simp only [forward, Fin.sum_univ_one, HMMFamily.toHMM, B, mul_one] at ih ⊢
    rw [ih]

private theorem b_zero_nonneg (y : Fin 2) : 0 ≤ b 0 y :=
  (B_regular.e_pos 0 (by simp [B]) 0 y).le

private noncomputable def bit : PMF (Fin 2) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (b 0 y)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (b_zero_nonneg 0) (b_zero_nonneg 1)]
    norm_num [b])

private noncomputable def Q : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ => bit.toMeasure)

private theorem Q_obs : B.IsObsLaw 0 Q := by
  intro n x
  have he : {ω : ℕ → Fin 2 | ∀ i : Fin (n + 1), ω i = x i} =
      (Finset.range (n + 1) : Set ℕ).pi (fun i => {x i}) := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  have hb (j : Fin 2) : (bit.toMeasure {j}).toReal = b 0 j := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
    simp only [bit, PMF.ofFintype_apply, ENNReal.toReal_ofReal (b_zero_nonneg j)]
  rw [he, measureReal_def, Q, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod, likelihood_binary]
  exact Finset.prod_congr rfl fun i _ => hb (x i)

private theorem prefix_logLik (θ : Param) (x y : ℕ → Fin 2) (n : ℕ)
    (h : ∀ i ≤ n, x i = y i) : B.logLik θ n x = B.logLik θ n y := by
  simp_rw [HMMFamily.logLik, likelihood,
    pathProb_congr (Fin 1) (Fin 2) (B.toHMM θ) x y n h]

private noncomputable def fit (n : ℕ) (x : ℕ → Fin 2) : Param :=
  if B.logLik alt n x ≤ B.logLik 0 n x then 0 else alt

private theorem fit_spec : B.IsMLE fit := by
  intro n
  have hfit (x y : ℕ → Fin 2) (h : ∀ i ≤ n, x i = y i) : fit n x = fit n y := by
    simp only [fit, prefix_logLik _ x y n h]
  refine ⟨hfit, ?_, ?_⟩
  · have hm : Measurable (fun x : ℕ → Fin 2 => fun i : Fin (n + 1) => x i) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    have he : fit n = (fun v : Fin (n + 1) → Fin 2 => fit n (extend n v)) ∘
        (fun x : ℕ → Fin 2 => fun i : Fin (n + 1) => x i) := by
      funext x
      apply hfit
      intro i hi
      change x i = extend n (fun j => x j) i
      simp [Cslib.MachineLearning.Sequence.HiddenMarkovLaw.extend, hi]
    rw [he]
    exact (measurable_of_countable _).comp hm
  · intro x
    by_cases h : B.logLik alt n x ≤ B.logLik 0 n x
    · rw [fit, ite_eq_left h]
      refine ⟨by simp [B], fun θ hθ => ?_⟩
      have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
      rcases hθ' with rfl | rfl
      · exact le_rfl
      · exact h
    · rw [fit, ite_eq_right h]
      refine ⟨by simp [B], fun θ hθ => ?_⟩
      have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
      rcases hθ' with rfl | rfl
      · exact (lt_of_not_ge h).le
      · exact le_rfl

-- Without assuming identifiability, the estimator almost surely approaches the parameters
-- equivalent to the true one.
example : ∀ᵐ x ∂Q, Tendsto (fun n => Metric.infDist (fit n x) {θ ∈ B.Θ | B.Equiv θ 0}) atTop
    (𝓝 0) := by
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  exact tendsto_infDist_equivClass B B_regular 0 (by simp [B]) Q Q_obs fit fit_spec

example : ∀ᵐ x ∂Q, Tendsto (fun n => fit n x) atTop (𝓝 0) := by
  have : IsProbabilityMeasure Q := by unfold Q; infer_instance
  apply tendsto_mle_of_identifiable B B_regular 0 (by simp [B]) _ Q Q_obs fit fit_spec
  intro θ hθ he
  have hθ' : θ = 0 ∨ θ = alt := by simpa [B] using hθ
  rcases hθ' with rfl | rfl
  · rfl
  · have hn := he 0 (fun _ => (0 : Fin 2))
    rw [likelihood_binary, likelihood_binary] at hn
    norm_num [b, alt] at hn

/-! ### An interval of biases -/

@[expose] public section

/-- The coin family: one hidden state, two symbols, emission probabilities `θ 0` and `1 - θ 0`. -/
noncomputable def coin : HMMFamily 1 1 2 where
  Θ := Metric.closedBall 0 1 ∩ {θ | θ 0 ∈ Set.Icc (1 / 4) (3 / 4)}
  P := fun _ _ _ => 1
  e := fun θ _ y => if y = 0 then θ 0 else 1 - θ 0
  π := fun _ _ => 1

private theorem coin_bounds {θ : Param} (hθ : θ ∈ coin.Θ) : 1 / 4 ≤ θ 0 ∧ θ 0 ≤ 3 / 4 :=
  hθ.2

private theorem continuous_coord : Continuous fun θ : Param => θ 0 :=
  (EuclideanSpace.proj (0 : Fin 1)).continuous

/-- The coin family satisfies the standing assumptions. -/
theorem coin_regular : coin.Regular where
  nonempty := ⟨EuclideanSpace.single 0 (1 / 2), by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, PiLp.norm_single]
      norm_num
    · simp only [Set.mem_ofPred_eq, PiLp.single_apply]
      norm_num⟩
  compact := (isCompact_closedBall 0 1).inter_right (isClosed_Icc.preimage continuous_coord)
  contP := fun _ _ => continuousOn_const
  conte := fun x y => by
    fin_cases y
    · exact continuous_coord.continuousOn.congr fun θ _ => by simp [coin]
    · exact ((continuous_const : Continuous fun _ : Param => (1 : ℝ)).sub
        continuous_coord).continuousOn.congr fun θ _ => by simp [coin]
  contπ := fun _ => continuousOn_const
  P_pos := fun _ _ _ _ => one_pos
  e_pos := fun θ hθ x y => by
    obtain ⟨h1, h2⟩ := coin_bounds hθ
    change 0 < if y = 0 then θ 0 else 1 - θ 0
    split_ifs <;> linarith
  P_sum := fun _ _ _ => by simp [coin]
  e_sum := fun θ _ x => by simp [coin, Fin.sum_univ_two]
  π_nonneg := fun _ _ _ => zero_le_one
  π_sum := fun _ _ => by simp [coin]
  π_stationary := fun _ _ _ => by simp [coin]

/-- The likelihood of the coin family is the product of the emission probabilities. -/
theorem coin_likelihood (θ : Param) (y : ℕ → Fin 2) (n : ℕ) :
    likelihood (coin.toHMM θ) y n = ∏ i ∈ Finset.range (n + 1), coin.e θ 0 (y i) := by
  rw [likelihood, Fintype.sum_unique, pathProb_eq_prod,
    ← Fin.prod_univ_eq_prod_range (fun i => coin.e θ 0 (y i))]
  simp [HMMFamily.toHMM, coin, Subsingleton.elim _ (0 : Fin 1)]

/-- Equivalent parameters of the coin family are equal. -/
theorem coin_eq_of_equiv {θ θ' : Param} (h : coin.Equiv θ θ') : θ = θ' := by
  have h0 := h 0 fun _ => 0
  simp only [coin_likelihood] at h0
  ext i
  fin_cases i
  simpa [coin] using h0

/-- The coin law on `Fin 2` with bias `θ 0`. -/
noncomputable def coinPMF {θ : Param} (hθ : θ ∈ coin.Θ) : PMF (Fin 2) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (coin.e θ 0 y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (coin_regular.e_pos θ hθ 0 y).le,
      coin_regular.e_sum θ hθ 0, ENNReal.ofReal_one])

/-- The observation law of the coin family: independent coin flips with bias `θ 0`. -/
noncomputable def coinLaw {θ : Param} (hθ : θ ∈ coin.Θ) : Measure (ℕ → Fin 2) :=
  Measure.infinitePi fun _ : ℕ => (coinPMF hθ).toMeasure

instance {θ : Param} (hθ : θ ∈ coin.Θ) : IsProbabilityMeasure (coinLaw hθ) := by
  unfold coinLaw
  infer_instance

/-- The product of coin flips is the stationary observation law of the coin family. -/
theorem coin_isObsLaw {θ : Param} (hθ : θ ∈ coin.Θ) : coin.IsObsLaw θ (coinLaw hθ) := by
  intro n y
  have hset : {ω : ℕ → Fin 2 | ∀ i : Fin (n + 1), ω i = y i} =
      Set.pi (↑(Finset.range (n + 1))) fun i => {y i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio,
      Set.mem_singleton_iff]
    exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩
  rw [measureReal_def, hset, coinLaw,
    Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _, coin_likelihood,
    ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), coinPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (coin_regular.e_pos θ hθ 0 (y i)).le]

/-- **Consistency up to equivalence for the coin family**: for independent coin flips with bias
`θ* 0`, every maximum likelihood estimator approaches the equivalence class of `θ*` almost
surely. -/
theorem coin_tendsto_infDist {θstar : Param} (hθ : θstar ∈ coin.Θ)
    (θhat : ℕ → (ℕ → Fin 2) → Param) (hθhat : coin.IsMLE θhat) :
    ∀ᵐ ω ∂coinLaw hθ, Tendsto (fun n => Metric.infDist (θhat n ω)
      {θ ∈ coin.Θ | coin.Equiv θ θstar}) atTop (𝓝 0) :=
  tendsto_infDist_equivClass coin coin_regular θstar hθ (coinLaw hθ) (coin_isObsLaw hθ) θhat
    hθhat

/-- **Strong consistency for the coin family**: the equivalence classes are singletons, so every
maximum likelihood estimator converges to `θ*` almost surely, for every observation law of `θ*`
(in particular for `coinLaw`). -/
theorem coin_tendsto_mle {θstar : Param} (hθ : θstar ∈ coin.Θ) (Q : Measure (ℕ → Fin 2))
    [IsProbabilityMeasure Q] (hQ : coin.IsObsLaw θstar Q) (θhat : ℕ → (ℕ → Fin 2) → Param)
    (hθhat : coin.IsMLE θhat) : ∀ᵐ ω ∂Q, Tendsto (fun n => θhat n ω) atTop (𝓝 θstar) :=
  tendsto_mle_of_identifiable coin coin_regular θstar hθ (fun _ _ h => coin_eq_of_equiv h) Q hQ
    θhat hθhat

end

-- Strong consistency for independent coin flips.
example {θstar : Param} (hθ : θstar ∈ coin.Θ) (θhat : ℕ → (ℕ → Fin 2) → Param)
    (hθhat : coin.IsMLE θhat) :
    ∀ᵐ ω ∂coinLaw hθ, Tendsto (fun n => θhat n ω) atTop (𝓝 θstar) :=
  coin_tendsto_mle hθ _ (coin_isObsLaw hθ) θhat hθhat

/-! ### The block estimate -/

private theorem normalized {p r K : ℕ} {M : HMMFamily p r K} (hM : M.Regular)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) : Normalized (M.toHMM θ) :=
  ⟨hM.π_nonneg θ hθ, hM.π_sum θ hθ, fun i j => (hM.P_pos θ hθ i j).le, hM.P_sum θ hθ,
    fun i y => (hM.e_pos θ hθ i y).le, hM.e_sum θ hθ⟩

-- In a regular family every gap that is long enough satisfies the hypothesis.
example {p r K : ℕ} {M : HMMFamily p r K} (hM : M.Regular) {θ : EuclideanSpace ℝ (Fin p)}
    (hθ : θ ∈ M.Θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i j, (Matrix.of (M.P θ) ^ m) i j ≤ (1 + ε) * M.π θ j := by
  have hP : Matrix.of (M.P θ) ∈ Matrix.rowStochastic ℝ (Fin r) :=
    Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j => (hM.P_pos θ hθ i j).le, hM.P_sum θ hθ⟩
  have hprim : (Matrix.of (M.P θ)).IsPrimitive :=
    ⟨fun i j => (hM.P_pos θ hθ i j).le, 1, one_pos, fun i j => by simpa using hM.P_pos θ hθ i j⟩
  have hstat : Matrix.vecMul (M.π θ) (Matrix.of (M.P θ)) = M.π θ :=
    funext fun j => by simpa [Matrix.vecMul, dotProduct] using hM.π_stationary θ hθ j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hpos := stationary_pos hprim (hM.π_nonneg θ hθ) (hM.π_sum θ hθ) hstat j
  exact ((tendsto_pow_apply hP hprim (hM.π_nonneg θ hθ) (hM.π_sum θ hθ) hstat i j).eventually
    (gt_mem_nhds (lt_mul_left hpos (by linarith)))).mono fun _ h => h.le

-- The coin family needs no gap: with one hidden state the bound holds with `m = 0` and `ε = 0`.
example {θ θ' : Param} (hθ : θ ∈ coin.Θ) (hθ' : θ' ∈ coin.Θ) (L N : ℕ) :
    ∑ w : Fin (N + 1) → Fin 2, √(likelihood (coin.toHMM θ) (extend N w) N *
        likelihood (coin.toHMM θ') (extend N w) N) ≤
      (∑ w : Fin (L + 1) → Fin 2, √(likelihood (coin.toHMM θ) (extend L w) L *
        likelihood (coin.toHMM θ') (extend L w) L)) ^ ((N + 1) / (L + 1)) := by
  simpa using sum_sqrt_likelihood_mul_le_pow (coin.toHMM θ) (coin.toHMM θ')
    (normalized coin_regular hθ) (normalized coin_regular hθ')
    (coin_regular.π_stationary θ hθ) (coin_regular.π_stationary θ' hθ') le_rfl (m := 0)
    (fun i j => by simp [Subsingleton.elim i j, HMMFamily.toHMM, coin])
    (fun i j => by simp [Subsingleton.elim i j, HMMFamily.toHMM, coin]) L N

end CSLibExtTest.MachineLearning.Sequence.HiddenMarkovMLEConsistency
