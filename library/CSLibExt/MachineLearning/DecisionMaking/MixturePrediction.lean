/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic

/-!
# The mixture prediction of a finite class along a run

A learner holding finitely many candidate models can predict the next outcome with the mixture of
the candidates, weighted by how well each has predicted so far. How much likelihood does that
mixture lose against the best candidate?

Write $x_i(t)$ for the density that candidate $i$ gives to the outcome of round $t$, at the
decision of that round.

* `prefixLikelihood`: the likelihood $\prod_{s < t} x_i(s)$ that candidate $i$ gives to the first
  $t$ rounds.
* `mixtureWeight`, `mixturePrediction`: the weight of a candidate, its likelihood over the total
  likelihood of the round, and the density the mixture gives to the outcome of the round.
* `prod_mixturePrediction`: along a run in which every total likelihood is positive and finite,
  the product of the densities of the mixture is the mean, over the candidates, of their
  likelihoods of the whole run.
* `le_prod_mixturePrediction`: in particular that product is at least the likelihood of any one
  candidate divided by their number, so the logarithmic loss of the mixture exceeds that of the
  best candidate by at most the logarithm of their number.

**Reading.** The mixture is a probability over the candidates that is updated by Bayes's rule, so
its predictions telescope: what it loses against one candidate over a whole run is only the prior
weight of that candidate.

## Conventions

Rounds are numbered from $0$. The densities are extended nonnegative reals; a weight is a
quotient, which is $0$ when the total likelihood of the round is $0$ or infinite, and the
statements assume the total likelihoods positive and finite along the run.

## References

* D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning and interactive decision
  making*, lecture notes, arXiv:2312.16730v2, Section 7.4, the estimation oracle for a finite
  class.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace Cslib.MachineLearning.DecisionMaking

variable {ι : Type*} [Fintype ι]

/-- **Likelihood of the first rounds.** For densities $x_i(s)$, the likelihood that candidate $i$
gives to the first $t$ rounds of a run is $\prod_{s < t} x_i(s)$, the product of the densities it
gives to the outcomes of those rounds. It is $1$ before the first round.

Source: introduced here as notation. -/
noncomputable def prefixLikelihood (x : ι → ℕ → ℝ≥0∞) (i : ι) (t : ℕ) : ℝ≥0∞ :=
  ∏ s ∈ range t, x i s

omit [Fintype ι] in
/-- **Likelihood of no round.** The likelihood of the first $0$ rounds of a run under a candidate is
$1$, the empty product.

Source: derived here. -/
@[simp]
theorem prefixLikelihood_zero (x : ι → ℕ → ℝ≥0∞) (i : ι) : prefixLikelihood x i 0 = 1 := by
  simp [prefixLikelihood]

omit [Fintype ι] in
/-- **Likelihood of one more round.** The likelihood of the first $t + 1$ rounds of a run under a
candidate $i$ is that of the first $t$ rounds times the density $x_i(t)$ of round $t$.

Source: derived here. -/
theorem prefixLikelihood_succ (x : ι → ℕ → ℝ≥0∞) (i : ι) (t : ℕ) :
    prefixLikelihood x i (t + 1) = prefixLikelihood x i t * x i t := by
  simp [prefixLikelihood, prod_range_succ]

/-- **Weight of a candidate at a round.** The weight of candidate $i$ at round $t$ is its
likelihood of the first $t$ rounds divided by the total of those likelihoods over the candidates:
the posterior of a uniform prior after the first $t$ rounds. It is $0$ when that total is $0$ or
infinite.

Source: introduced here as notation. -/
noncomputable def mixtureWeight (x : ι → ℕ → ℝ≥0∞) (t : ℕ) (i : ι) : ℝ≥0∞ :=
  prefixLikelihood x i t / ∑ j, prefixLikelihood x j t

/-- **Density of the mixture at a round.** The density that the mixture gives to the outcome of
round $t$ is $\sum_i w_t(i)\, x_i(t)$, the densities of the candidates weighted by their weights
at that round.

Source: introduced here as notation. -/
noncomputable def mixturePrediction (x : ι → ℕ → ℝ≥0∞) (t : ℕ) : ℝ≥0∞ :=
  ∑ i, mixtureWeight x t i * x i t

-- The density of the mixture at a round is the ratio of the total likelihoods of the next round
-- and of this one.
private theorem mixturePrediction_eq (x : ι → ℕ → ℝ≥0∞) (t : ℕ) :
    mixturePrediction x t =
      (∑ j, prefixLikelihood x j (t + 1)) / ∑ j, prefixLikelihood x j t := by
  rw [mixturePrediction, ENNReal.sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mixtureWeight, prefixLikelihood_succ, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- **The weights of a round sum to one.** At a round whose total likelihood is positive and
finite, the weights of the candidates sum to $1$: they are a probability over the candidates.

Source: derived here. -/
theorem sum_mixtureWeight (x : ι → ℕ → ℝ≥0∞) {t : ℕ}
    (h0 : ∑ j, prefixLikelihood x j t ≠ 0) (htop : ∑ j, prefixLikelihood x j t ≠ ⊤) :
    ∑ i, mixtureWeight x t i = 1 := by
  simp only [mixtureWeight]
  rw [← ENNReal.sum_div, ENNReal.div_self h0 htop]

/-- **The predictions of the mixture telescope.** Let $x_i(t)$ be the densities of finitely many
candidates along a run, and suppose that the total likelihood $\sum_i \prod_{s < t} x_i(s)$ is
positive and finite at every round $t < T$. Then

$$
\prod_{t < T} \hat x(t) = \frac{1}{N} \sum_i \prod_{t < T} x_i(t) ,
$$

with $\hat x(t)$ the density of the mixture at round $t$ and $N$ the number of candidates: the
likelihood the mixture gives to the whole run is the mean of the likelihoods of the candidates.

Source: derived here, the telescoping of Bayes's rule; the same identity underlies the estimation
oracle for a finite class of D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning
and interactive decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4. -/
theorem prod_mixturePrediction [Nonempty ι] (x : ι → ℕ → ℝ≥0∞) (T : ℕ)
    (h0 : ∀ t < T, ∑ j, prefixLikelihood x j t ≠ 0)
    (htop : ∀ t < T, ∑ j, prefixLikelihood x j t ≠ ⊤) :
    ∏ t ∈ range T, mixturePrediction x t =
      (∑ i, prefixLikelihood x i T) / Fintype.card ι := by
  induction T with
  | zero =>
    rw [range_zero, prod_empty]
    have hcard : ∑ _i : ι, (1 : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    simp only [prefixLikelihood_zero, hcard]
    rw [ENNReal.div_self (by exact_mod_cast (Fintype.card_pos_iff.2 ‹Nonempty ι›).ne')
      (by simp)]
  | succ T ih =>
    have hih := ih (fun t ht ↦ h0 t (ht.trans (Nat.lt_succ_self T)))
      (fun t ht ↦ htop t (ht.trans (Nat.lt_succ_self T)))
    have hA0 := h0 T (Nat.lt_succ_self T)
    have hAtop := htop T (Nat.lt_succ_self T)
    rw [prod_range_succ, hih, mixturePrediction_eq x T, div_eq_mul_inv, div_eq_mul_inv,
      div_eq_mul_inv]
    calc (∑ i, prefixLikelihood x i T) * ((Fintype.card ι : ℝ≥0∞))⁻¹ *
          ((∑ j, prefixLikelihood x j (T + 1)) * (∑ j, prefixLikelihood x j T)⁻¹)
        = (∑ i, prefixLikelihood x i T) * (∑ j, prefixLikelihood x j T)⁻¹ *
            ((∑ j, prefixLikelihood x j (T + 1)) * ((Fintype.card ι : ℝ≥0∞))⁻¹) := by ring
      _ = (∑ j, prefixLikelihood x j (T + 1)) * ((Fintype.card ι : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.mul_inv_cancel hA0 hAtop, one_mul]

/-- **The mixture loses only the prior weight of a candidate.** Let $x_i(t)$ be the densities of
finitely many candidates along a run, with every total likelihood positive and finite at the
rounds $t < T$. Then for every candidate $i_0$

$$
\frac{1}{N} \prod_{t < T} x_{i_0}(t) \le \prod_{t < T} \hat x(t) ,
$$

with $\hat x(t)$ the density of the mixture at round $t$ and $N$ the number of candidates: the
likelihood the mixture gives to the run is at least that of any candidate divided by their
number, which is the logarithmic-loss regret bound $\log N$ in multiplicative form.

Source: derived here, from the telescoping identity; the same bound underlies the estimation
oracle for a finite class of D. J. Foster and A. Rakhlin, *Foundations of reinforcement learning
and interactive decision making*, lecture notes, arXiv:2312.16730v2, Section 7.4. -/
theorem le_prod_mixturePrediction [Nonempty ι] (x : ι → ℕ → ℝ≥0∞) (T : ℕ)
    (h0 : ∀ t < T, ∑ j, prefixLikelihood x j t ≠ 0)
    (htop : ∀ t < T, ∑ j, prefixLikelihood x j t ≠ ⊤) (i₀ : ι) :
    prefixLikelihood x i₀ T / Fintype.card ι ≤ ∏ t ∈ range T, mixturePrediction x t := by
  rw [prod_mixturePrediction x T h0 htop]
  refine ENNReal.div_le_div_right ?_ _
  exact single_le_sum (f := fun i ↦ prefixLikelihood x i T) (fun i _ ↦ zero_le) (mem_univ i₀)

end Cslib.MachineLearning.DecisionMaking
