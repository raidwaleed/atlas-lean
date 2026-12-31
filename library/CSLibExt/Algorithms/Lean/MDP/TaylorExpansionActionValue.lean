/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellmanFixedPoint

/-!
# Taylor expansion of action values in the policy

For a finite stochastic Markov decision process, a discount `0 ≤ γ < 1` and two stochastic
policies `π` (the target) and `μ` (the behaviour), the action value of `π` expands in powers of the
operator

`B c = γ (I - γ P^μ)⁻¹ (P^π - P^μ) c`

applied to the action value of `μ`, where `P^ν` is the state-action transition matrix of `ν`:
for every order `K`, `Q^π = ∑_{k ≤ K} B^k Q^μ + B^{K+1} Q^π`. The operator `B` shrinks the sup
norm by the factor `γ ε / (1 - γ)`, where `ε` bounds the `ℓ¹` distance between the action
distributions of `π` and `μ` in every state, so the remainder `B^{K+1} Q^π` is at most
`(γ ε / (1 - γ))^{K+1} ‖Q^π‖`.

No matrix is inverted: `B c` is the value `mrpValue (stateActionKernel M μ) …` of the Markov reward
process on state-action pairs with transitions `P^μ` and reward `γ (P^π - P^μ) c`.

## Main statements

* `stochQValue_taylor_expansion`: the expansion of every order and the bound on its remainder.

## Implementation notes

The expansion of order `0`, `Q^π - Q^μ = B Q^π`, follows from the Bellman equations
`Q^ν = r + γ P^ν Q^ν` of the two action values (`stochQValue_unique_fixedPoint`) and the
uniqueness of the value of a Markov reward process (`eq_mrpValue`); the higher orders follow by
induction, as `B` is additive.

## References

* Y. Tang, M. Valko and R. Munos, *Taylor Expansion Policy Optimization*, Proceedings of the 37th
  International Conference on Machine Learning (ICML), 2020 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

/- The correction operator `B c = γ (I - γ P^μ)⁻¹ (P^π - P^μ) c` on functions of state-action
pairs: the value of the Markov reward process with transitions `P^μ` and reward
`γ (P^π - P^μ) c`. -/
@[nolint docBlame]
noncomputable def taylorCorrection (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy S A) (c : S × A → ℝ) : S × A → ℝ :=
  mrpValue (stateActionKernel M μ) (stateActionKernel_mem hM μ) hγ0 hγ1
    (γ • ((stateActionKernel M π - stateActionKernel M μ) *ᵥ c))

-- The correction operator is additive, and so are its iterates.
private theorem iterate_taylorCorrection_add (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy S A) (n : ℕ) (c d : S × A → ℝ) :
    (taylorCorrection hM hγ0 hγ1 π μ)^[n] (c + d) =
      (taylorCorrection hM hγ0 hγ1 π μ)^[n] c + (taylorCorrection hM hγ0 hγ1 π μ)^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, taylorCorrection, taylorCorrection, taylorCorrection,
      mulVec_add, smul_add, mrpValue_add]

-- The expansion of order `0`: `Q^π = Q^μ + B Q^π`.
private theorem stochQValue_eq_add_taylorCorrection (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π μ : StochasticPolicy S A) :
    Function.uncurry (stochQValue hM hγ0 hγ1 π) = Function.uncurry (stochQValue hM hγ0 hγ1 μ) +
      taylorCorrection hM hγ0 hγ1 π μ (Function.uncurry (stochQValue hM hγ0 hγ1 π)) := by
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π)
  set Qμ := Function.uncurry (stochQValue hM hγ0 hγ1 μ)
  refine (add_eq_of_eq_sub' (eq_mrpValue _ hγ0 hγ1 fun p => ?_).symm).symm
  have h1 := congrFun (stochQValue_unique_fixedPoint hM hγ0 hγ1 π).1 p
  have h2 := congrFun (stochQValue_unique_fixedPoint hM hγ0 hγ1 μ).1 p
  have h3 := congrFun (mulVec_sub (stateActionKernel M μ) Qπ Qμ) p
  simp only [stochQBellman, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mulVec, Pi.sub_apply]
  change _ = _ + γ * (stateActionKernel M μ *ᵥ (Qπ - Qμ)) p
  rw [h3]
  linarith

-- One step of the correction shrinks the sup norm by `γ ε / (1 - γ)`.
private theorem norm_taylorCorrection_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π μ : StochasticPolicy S A} {ε : ℝ} (hε : ∀ x, ∑ b, |π.prob x b - μ.prob x b| ≤ ε)
    (hε0 : 0 ≤ ε) (c : S × A → ℝ) :
    ‖taylorCorrection hM hγ0 hγ1 π μ c‖ ≤ γ * ε / (1 - γ) * ‖c‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  -- the two policy averages of `c` differ by at most `ε ‖c‖` in every state
  have hexp : ∀ y, |π.expect c y - μ.expect c y| ≤ ε * ‖c‖ := fun y => by
    simp only [StochasticPolicy.expect, ← sum_sub_distrib, ← sub_mul]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun b _ => ?_)
      ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hε y) (norm_nonneg c))))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c _) (abs_nonneg _)
  -- so the reward `γ (P^π - P^μ) c` is at most `γ ε ‖c‖` in absolute value
  have hd : ∀ p, |(γ • ((stateActionKernel M π - stateActionKernel M μ) *ᵥ c)) p| ≤
      γ * (ε * ‖c‖) := by
    rintro ⟨x, a⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hγ0, sub_mulVec, Pi.sub_apply,
      (stateActionKernel_mulVec_apply M π c x a).2, (stateActionKernel_mulVec_apply M μ c x a).2,
      ← sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun y _ => ?_).trans_eq (by rw [← sum_mul, hM.2 x a, one_mul]))) hγ0
    rw [← mul_sub, abs_mul, abs_of_nonneg (hM.1 x a y)]
    exact mul_le_mul_of_nonneg_left (hexp y) (hM.1 x a y)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  exact (abs_mrpValue_le (stateActionKernel_mem hM μ) hγ0 hγ1 hd p).trans_eq (by ring)

/-- **Taylor expansion of action values in the policy.** Let $M$ be a Markov decision process
with finite sets of states $S$ and actions $A$, real rewards $r(x, a)$ and transition probabilities
$P(y \mid x, a)$ that are nonnegative and sum to $1$ over $y$, and let $0 \le \gamma < 1$. For a
stochastic policy $\nu$, let $V^\nu$ be its state value,
$Q^\nu(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a)\, V^\nu(y)$ its action value, and $P^\nu$ the
matrix on state–action pairs with entries $P^\nu((x, a), (y, b)) = P(y \mid x, a)\, \nu(b \mid y)$.
Let $\pi$ and $\mu$ be stochastic policies. For a function $c$ on state–action pairs, let $Bc$ be
the unique function $X$ with $X = \gamma (P^\pi - P^\mu) c + \gamma P^\mu X$. Since this equation
has exactly one solution for every $c$, the matrix $I - \gamma P^\mu$ is invertible and
$Bc = \gamma (I - \gamma P^\mu)^{-1} (P^\pi - P^\mu) c$. Write $B^k$ for the $k$-th power of $B$,
and $\lVert f \rVert = \max_{(x, a)} \lvert f(x, a) \rvert$, which is $0$ when there are no
states. Let $\varepsilon$ be a real number with
$\sum_{b \in A} \lvert \pi(b \mid x) - \mu(b \mid x) \rvert \le \varepsilon$ for every state $x$.
Then, for every $K \ge 0$:

1. $Q^\pi = \sum_{k=0}^{K} B^k Q^\mu + B^{K+1} Q^\pi$;
2. $\lVert B^{K+1} Q^\pi \rVert \le \bigl(\gamma\varepsilon / (1 - \gamma)\bigr)^{K+1}
   \lVert Q^\pi \rVert$.

Source: derived here. Background: Y. Tang, M. Valko and R. Munos, *Taylor Expansion Policy
Optimization*, Proceedings of the 37th International Conference on Machine Learning (ICML),
2020 (not read; unverified). -/
theorem stochQValue_taylor_expansion (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy S A) {ε : ℝ} (hε : ∀ x, ∑ b, |π.prob x b - μ.prob x b| ≤ ε)
    (K : ℕ) :
    Function.uncurry (stochQValue hM hγ0 hγ1 π) =
        ∑ k ∈ range (K + 1),
          (taylorCorrection hM hγ0 hγ1 π μ)^[k] (Function.uncurry (stochQValue hM hγ0 hγ1 μ)) +
        (taylorCorrection hM hγ0 hγ1 π μ)^[K + 1] (Function.uncurry (stochQValue hM hγ0 hγ1 π)) ∧
      ‖(taylorCorrection hM hγ0 hγ1 π μ)^[K + 1] (Function.uncurry (stochQValue hM hγ0 hγ1 π))‖ ≤
        (γ * ε / (1 - γ)) ^ (K + 1) * ‖Function.uncurry (stochQValue hM hγ0 hγ1 π)‖ := by
  set B := taylorCorrection hM hγ0 hγ1 π μ
  set Qπ := Function.uncurry (stochQValue hM hγ0 hγ1 π)
  set Qμ := Function.uncurry (stochQValue hM hγ0 hγ1 μ)
  have hbase : Qπ = Qμ + B Qπ := stochQValue_eq_add_taylorCorrection hM hγ0 hγ1 π μ
  refine ⟨?_, ?_⟩
  · induction K with
    | zero => simpa using hbase
    | succ K ih =>
      have h2 : B^[K + 1] Qπ = B^[K + 1] Qμ + B^[K + 1 + 1] Qπ := by
        conv_lhs => rw [hbase]
        exact iterate_taylorCorrection_add hM hγ0 hγ1 π μ _ _ _
      rwa [sum_range_succ, add_assoc, ← h2]
  · rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
    · simp [Subsingleton.elim _ (0 : S × A → ℝ)]
    · have hε0 : 0 ≤ ε := (sum_nonneg fun b _ => abs_nonneg _).trans (hε x₀)
      have hk0 : 0 ≤ γ * ε / (1 - γ) := div_nonneg (mul_nonneg hγ0 hε0) (sub_nonneg.2 hγ1.le)
      induction K + 1 with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (norm_taylorCorrection_le hM hγ0 hγ1 hε hε0 _).trans
          (mul_le_mul_of_nonneg_left ih hk0)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
