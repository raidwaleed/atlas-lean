/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.MultiplicativeChernoff

/-!
# The multiplicative Chernoff bounds in one statement

`multiplicative_chernoff_bounds` states, as one conjunction, the bound on the moment-generating
function of a sum $S$ of independent variables with values in $[0, 1]$ and the multiplicative
Chernoff tail bounds that follow from it. It collects six theorems of
`MathlibExt.Probability.Concentration.MultiplicativeChernoff`.

**Setting.** $Y_1, \dots, Y_m$ are independent measurable real random variables on a
probability space, with values in $[0, 1]$ almost surely, and $S = \sum_i Y_i$.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University Press, 2017
  (not read; unverified).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, 2016
  (not read; unverified).
* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Annals of Mathematical Statistics 23 (1952) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Concentration.MultiplicativeChernoff

open MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ} {Y : Fin m → Ω → ℝ}

/-- **Multiplicative Chernoff bounds for independent variables with values in [0, 1].**
Let $Y_1, \dots, Y_m$ be independent measurable real random variables on a probability space,
with values in $[0, 1]$ almost surely, and $S = \sum_i Y_i$. Then:

* for every real $t$, $\mathbb{E} e^{tS} \le \exp(\mathbb{E}[S](e^t - 1))$;
* if $\mathbb{E}[S] \le \mu$ and $\delta \ge 0$, then
  $P(S \ge (1 + \delta)\mu) \le (e^\delta/(1 + \delta)^{1+\delta})^\mu
  \le \exp(-\delta^2\mu/(2 + \delta))$, the power being a real power;
* if $\mathbb{E}[S] \le \mu$ and $0 \le \delta \le 1$, then
  $P(S \ge (1 + \delta)\mu) \le \exp(-\delta^2\mu/3)$;
* if $\mu \le \mathbb{E}[S]$ and $\delta \ge 0$, then
  $P(S \le (1 - \delta)\mu) \le \exp(-\delta^2\mu/2)$;
* if $0 \le \delta \le 1$, then
  $P(|S - \mathbb{E}[S]| \ge \delta\,\mathbb{E}[S]) \le 2\exp(-\delta^2\mathbb{E}[S]/3)$.

The parts are, in order, `mgf_sum_le`, `measureReal_sum_ge_le_rpow` with `rpow_le_exp_neg`,
`measureReal_sum_ge_le_exp_div_three`, `measureReal_sum_le_le` and `measureReal_abs_sub_ge_le`;
the second inequality of the second part uses $\mu \ge \mathbb{E}[S] \ge 0$.

Source: in substance, M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization
and Probabilistic Techniques in Algorithms and Data Analysis*, 2nd ed., Cambridge University
Press, 2017 (not read; unverified); N. Alon and J. H. Spencer, *The Probabilistic Method*,
4th ed., Wiley, 2016 (not read; unverified); H. Chernoff, *A measure of asymptotic efficiency
for tests of a hypothesis based on the sum of observations*, Annals of Mathematical
Statistics 23 (1952) (not read; unverified). -/
theorem multiplicative_chernoff_bounds (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) :
    (∀ t : ℝ,
      mgf (fun ω => ∑ i, Y i ω) P t ≤ exp ((∫ ω, ∑ i, Y i ω ∂P) * (exp t - 1))) ∧
    (∀ μ δ : ℝ, ∫ ω, ∑ i, Y i ω ∂P ≤ μ → 0 ≤ δ →
      P.real {ω | (1 + δ) * μ ≤ ∑ i, Y i ω} ≤ (exp δ / (1 + δ) ^ (1 + δ)) ^ μ ∧
        (exp δ / (1 + δ) ^ (1 + δ)) ^ μ ≤ exp (-(δ ^ 2 * μ / (2 + δ)))) ∧
    (∀ μ δ : ℝ, ∫ ω, ∑ i, Y i ω ∂P ≤ μ → 0 ≤ δ → δ ≤ 1 →
      P.real {ω | (1 + δ) * μ ≤ ∑ i, Y i ω} ≤ exp (-(δ ^ 2 * μ / 3))) ∧
    (∀ μ δ : ℝ, μ ≤ ∫ ω, ∑ i, Y i ω ∂P → 0 ≤ δ →
      P.real {ω | ∑ i, Y i ω ≤ (1 - δ) * μ} ≤ exp (-(δ ^ 2 * μ / 2))) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      P.real {ω | δ * ∫ ω, ∑ i, Y i ω ∂P ≤ |∑ i, Y i ω - ∫ ω, ∑ i, Y i ω ∂P|} ≤
        2 * exp (-(δ ^ 2 * (∫ ω, ∑ i, Y i ω ∂P) / 3))) := by
  have hE0 : 0 ≤ ∫ ω, ∑ i, Y i ω ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_all_iff.2 h01] with ω hω
    exact Finset.sum_nonneg fun i _ => (hω i).1
  exact ⟨mgf_sum_le hY hind h01,
    fun μ δ hμ hδ => ⟨measureReal_sum_ge_le_rpow hY hind h01 hμ hδ,
      rpow_le_exp_neg hδ (hE0.trans hμ)⟩,
    fun μ δ hμ hδ0 hδ1 => measureReal_sum_ge_le_exp_div_three hY hind h01 hμ hδ0 hδ1,
    fun μ δ hμ hδ => measureReal_sum_le_le hY hind h01 hμ hδ,
    fun δ hδ0 hδ1 => measureReal_abs_sub_ge_le hY hind h01 hδ0 hδ1⟩

end MathlibExt.Probability.Concentration.MultiplicativeChernoff
