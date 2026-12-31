/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import CSLibExt.Algorithms.Lean.MDP.SimulationLemma

/-!
# The simulation lemma for action values

Two finite MDPs `M` and `M̂` on the same states and actions, with the same rewards but different
transition probabilities, give a stationary stochastic policy `π` two action-value functions
`Q^π` and `Q̂^π` (`stochQValue`). For a discount `0 ≤ γ < 1`, view action values as vectors
indexed by state-action pairs and let `P^π((s, a), (s', a')) = P(s' | s, a) π(a' | s')` be the
matrix on state-action pairs (`stateActionKernel`). This file proves:

* `stochQValue_sub_stochQValue_eq`: **the simulation lemma** in the form of Agarwal, Brantley,
  Jiang, Kakade and Sun, *Reinforcement Learning: Theory and Algorithms*, Lemma 2.2:
  `Q^π - Q̂^π = γ (I - γ P̂^π)⁻¹ (P - P̂) V^π`, where `(I - γ P̂^π)⁻¹ c` is the value `mrpValue` of
  the reward `c` in the Markov chain on state-action pairs with transition matrix `P̂^π`.
* `abs_stochQValue_sub_stochQValue_le`: with rewards in `[0, 1]` and transition rows within `ε`
  in `ℓ¹`, `|Q^π(s, a) - Q̂^π(s, a)| ≤ γ ε / (1 - γ)²` (the uniform value accuracy step in the
  proof of AJKS Proposition 2.1).

The state-value form is in `SimulationLemma`. Source: AJKS, June 27, 2026 draft, Section 1.1.2
(the matrix `P^π`), Lemmas 2.2 and 2.3 and the proof of Proposition 2.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- The matrix with entries `P^π((s, a), (s', a')) = P(s' | s, a) π(a' | s')` on state-action
pairs induced by the stationary stochastic policy `π` (AJKS Section 1.1.2). When
`M.Stochastic` holds, `stateActionKernel_mem` proves it is the transition matrix for the induced
chain. -/
def stateActionKernel (M : MDP S A ℝ) (π : StochasticPolicy S A) : Matrix (S × A) (S × A) ℝ :=
  fun p q => M.prob p.1 p.2 q.1 * π.prob q.1 q.2

/-- A stochastic policy on a stochastic MDP induces a row-stochastic matrix on state-action
pairs. -/
theorem stateActionKernel_mem [DecidableEq A] {M : MDP S A ℝ} (hM : M.Stochastic)
    (π : StochasticPolicy S A) : stateActionKernel M π ∈ rowStochastic ℝ (S × A) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun p q => mul_nonneg (hM.1 _ _ _) (π.prob_nonneg _ _), fun p => ?_⟩
  simp only [stateActionKernel, Fintype.sum_prod_type, ← Finset.mul_sum,
    StochasticPolicy.sum_prob, mul_one]
  exact hM.2 _ _

variable {M M' : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1)

/-- **The simulation lemma** (AJKS Lemma 2.2): if the MDPs `M` and `M'` have the same rewards,
then for every stationary stochastic policy `π`, as vectors on state-action pairs,
`Q^π_M - Q^π_{M'} = γ (I - γ P^π_{M'})⁻¹ (P_M - P_{M'}) V^π_M`. -/
theorem stochQValue_sub_stochQValue_eq [DecidableEq A] (hr : M.reward = M'.reward)
    (π : StochasticPolicy S A) :
    Function.uncurry (stochQValue hM hγ0 hγ1 π) - Function.uncurry (stochQValue hM' hγ0 hγ1 π) =
      γ • mrpValue (stateActionKernel M' π) (stateActionKernel_mem hM' π) hγ0 hγ1 (fun p =>
        ∑ s', (M.prob p.1 p.2 s' - M'.prob p.1 p.2 s') * stochValue M γ hM hγ0 hγ1 π s') := by
  rw [← mrpValue_smul]
  refine eq_mrpValue (stateActionKernel_mem hM' π) hγ0 hγ1 ?_
  rintro ⟨s, a⟩
  have hsum : ∀ s', ∑ a', π.prob s' a' *
      (stochQValue hM hγ0 hγ1 π s' a' - stochQValue hM' hγ0 hγ1 π s' a') =
      stochValue M γ hM hγ0 hγ1 π s' - stochValue M' γ hM' hγ0 hγ1 π s' := fun s' => by
    rw [stochValue_eq hM hγ0 hγ1 π s', stochValue_eq hM' hγ0 hγ1 π s', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_sub ..
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_def, stateActionKernel,
    Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, hsum]
  simp only [stochQValue, qValue, hr, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Model accuracy gives action-value accuracy** (AJKS Lemmas 2.2 and 2.3, as in the proof of
Proposition 2.1): if `M` and `M'` have the same rewards, all in `[0, 1]`, and
`∑ s', |P(s, a, s') - P'(s, a, s')| ≤ ε` for all `s, a`, then for every stationary stochastic
policy `π`, state `s` and action `a`, `|Q^π_M(s, a) - Q^π_{M'}(s, a)| ≤ γ ε / (1 - γ)²`. -/
theorem abs_stochQValue_sub_stochQValue_le (hr : M.reward = M'.reward)
    (hr01 : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1) {ε : ℝ}
    (hε : ∀ s a, ∑ s', |M.prob s a s' - M'.prob s a s'| ≤ ε) (π : StochasticPolicy S A) (s : S)
    (a : A) :
    |stochQValue hM hγ0 hγ1 π s a - stochQValue hM' hγ0 hγ1 π s a| ≤ γ * ε / (1 - γ) ^ 2 := by
  classical
  have h1γ : 0 < 1 - γ := by linarith
  -- the reward `(P - P') V^π` of the simulation lemma is at most `ε / (1 - γ)` in absolute value
  have hrow (p : S × A) : |∑ s', (M.prob p.1 p.2 s' - M'.prob p.1 p.2 s') *
      stochValue M γ hM hγ0 hγ1 π s'| ≤ ε / (1 - γ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s' _ => ?_).trans
      ((Finset.sum_mul ..).symm.trans_le ((mul_le_mul_of_nonneg_right (hε p.1 p.2)
        (one_div_nonneg.mpr h1γ.le)).trans_eq (mul_one_div ..))))
    have hV := stochValue_mem_Icc hM hγ0 hγ1 hr01 π s'
    rw [abs_mul]
    gcongr
    exact (abs_of_nonneg hV.1).trans_le hV.2
  have e := congrFun (stochQValue_sub_stochQValue_eq hM hM' hγ0 hγ1 hr π) (s, a)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_apply_pair] at e
  rw [e, abs_mul, abs_of_nonneg hγ0]
  refine (mul_le_mul_of_nonneg_left (abs_mrpValue_le _ hγ0 hγ1 hrow (s, a)) hγ0).trans_eq ?_
  field_simp

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
