/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.POMDPFreeEnergyFreeenergyDecomposition
public import MathlibExt.InformationTheory.FiniteEntropy

@[expose] public section

namespace WantedExt.Biology.POMDPFreeEnergyWanted

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Probability.FiniteDist (IsDist)
open scoped BigOperators ENNReal

/-! ## Expected free energy -/

/-- **Predictive approximate posterior.** A predictive approximate posterior at a future time
`τ > t`, on the hidden states `Fin (m + 1)`, outcomes `Fin (n + 1)`, policies `Fin (k + 1)` and
likelihood matrices `Likelihood m n` of `Model`: policy probabilities `Q(π)` and, for each policy,
a probability measure `Q(s_τ, A | π)` on final hidden states and likelihood matrices, under which
the column `A s_τ` of the final state is almost surely a probability vector. Outcomes are predicted
by that column, `Q(o_τ | s_τ, A, π) = P(o_τ | s_τ, A) = A s_τ o_τ`, so policies and outcomes are
conditionally independent given `(s_τ, A)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1 and Appendix C, https://doi.org/10.1016/j.jmp.2020.102447. -/
structure PredictivePosterior (m n k : ℕ) where
  policy : Fin (k + 1) → ℝ
  stateMatrix : Fin (k + 1) → Measure (Fin (m + 1) × Likelihood m n)
  hPolicy : IsDist policy
  hStateMatrix : ∀ π, IsProbabilityMeasure (stateMatrix π)
  hColumn : ∀ π, ∀ᵐ x ∂stateMatrix π, IsDist (x.2 x.1)

namespace PredictivePosterior

variable {m n k : ℕ}

/-- **Predicted final states and matrices.** The marginal `Q(s_τ, A) = ∑_π Q(π) Q(s_τ, A | π)` of
a predictive approximate posterior on final hidden states and likelihood matrices.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def marginal (q : PredictivePosterior m n k) :
    Measure (Fin (m + 1) × Likelihood m n) :=
  ∑ π, ENNReal.ofReal (q.policy π) • q.stateMatrix π

/-- **Policy posterior given the final state and matrix.** `Q(π | s_τ, A)`, by Bayes' rule the
policy probability `Q(π)` times the Radon–Nikodym derivative of `Q(s_τ, A | π)` with respect to
the marginal `Q(s_τ, A)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, Lemma 1, https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def policyGiven (q : PredictivePosterior m n k) (π : Fin (k + 1))
    (x : Fin (m + 1) × Likelihood m n) : ℝ :=
  q.policy π * ((q.stateMatrix π).rnDeriv q.marginal x).toReal

/-- **Risk of a policy.** The divergence `D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)]` of the predicted final
states and matrices under policy `π` from the target distribution `P`, as a real number
(`toReal`, so an infinite divergence reads as `0`).

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def risk (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) (π : Fin (k + 1)) : ℝ :=
  (klDiv (q.stateMatrix π) P).toReal

/-- **Expected log-likelihood of predicted outcomes.**
`E_{Q(s_τ, A | π) P(o_τ | s_τ, A)}[log P(o_τ | s_τ, A)]`, that is,
`∫ ∑_o A s_τ o log (A s_τ o) dQ(s_τ, A | π)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def expectedLogLikelihood (q : PredictivePosterior m n k) (π : Fin (k + 1)) : ℝ :=
  ∫ x, ∑ o, x.2 x.1 o * Real.log (x.2 x.1 o) ∂q.stateMatrix π

/-- **Ambiguity of a policy.** The expected entropy `E_{Q(s_τ, A | π)} H[P(o_τ | s_τ, A)]` of
outcomes given the final state and matrix, `∫ ∑_o -A s_τ o log (A s_τ o) dQ(s_τ, A | π)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 7, Equation (13), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def ambiguity (q : PredictivePosterior m n k) (π : Fin (k + 1)) : ℝ :=
  ∫ x, ∑ o, Real.negMulLog (x.2 x.1 o) ∂q.stateMatrix π

/-- **Expected free energy of a policy.** `G(π)`, the risk minus the expected log-likelihood of
predicted outcomes:
`G(π) = D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)] - E_{Q(s_τ, A | π) P(o_τ | s_τ, A)}[log P(o_τ | s_τ, A)]`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def expectedFreeEnergy (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) (π : Fin (k + 1)) : ℝ :=
  q.risk P π - q.expectedLogLikelihood π

/-- **Gibbs energy of a policy.** For a weight `β`,
`G(π; β) = D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)] - E_{Q(o_τ, s_τ, A | π)}[β log P(o_τ | s_τ, A)]`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, Equation (C.2), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def gibbsEnergy (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) (β : ℝ) (π : Fin (k + 1)) : ℝ :=
  q.risk P π - β * q.expectedLogLikelihood π

/-- **Relative precision of policies and outcomes.**
`β = E_Q[log Q(π | s_τ, A)] / E_Q[log P(o_τ | s_τ, A)]`, both expectations taken under the full
predictive approximate posterior `Q(o_τ, s_τ, A, π)`. When the denominator is `0`, `β` is `0`
(`x / 0 = 0`); the source leaves `β` undefined there.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, Lemma 1, https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def relativePrecision (q : PredictivePosterior m n k) : ℝ :=
  (∑ π, q.policy π * ∫ x, Real.log (q.policyGiven π x) ∂q.stateMatrix π) /
    ∑ π, q.policy π * q.expectedLogLikelihood π

/-- **Expected free energy as risk plus ambiguity.** Let `q` be a predictive approximate
posterior at a future time and `P` a target probability distribution on final hidden states and
likelihood matrices.

1. For every policy, the expected free energy `G(π)` is the risk plus the ambiguity, the expected
   entropy `E_{Q(s_τ, A | π)} H[P(o_τ | s_τ, A)]` of outcomes given the final state and matrix.
2. The relative precision `β = E_Q[log Q(π | s_τ, A)] / E_Q[log P(o_τ | s_τ, A)]` is nonnegative
   (it is `0` when the denominator is `0`, where the source leaves it undefined).
3. (Steady state.) If `E_Q[log P(o_τ | s_τ, A)] ≠ 0` and `D_KL[Q(s_τ, A) ‖ P(s_τ, A)]` is finite,
   then the expected surprisal of policies equals the expected Gibbs energy,
   `E_Q[-log Q(π)] = E_Q[G(π; β)]`, if and only if `Q(s_τ, A) = P(s_τ, A)`.
4. The Gibbs energy with `β = 1` is the expected free energy, and with `β = 0` it is the risk
   alone, `G(π; 0) = D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)]` (KL control).

The source divides by `E_Q[log P(o_τ | s_τ, A)]` to define `β`, so the steady-state clause
assumes that it is nonzero. Divergences enter `G` as real numbers (`toReal`).

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), Section 7, Equation (13), and Appendix C,
Lemma 1, Equations (C.1)–(C.2) and Corollary 2, https://doi.org/10.1016/j.jmp.2020.102447. -/
theorem_wanted expectedFreeEnergy_risk_ambiguity (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) [IsProbabilityMeasure P] :
  (∀ π, q.expectedFreeEnergy P π = q.risk P π + q.ambiguity π) ∧
  0 ≤ q.relativePrecision ∧
  (∑ π, q.policy π * q.expectedLogLikelihood π ≠ 0 → klDiv q.marginal P ≠ ∞ →
    (∑ π, q.policy π * -Real.log (q.policy π) =
        ∑ π, q.policy π * q.gibbsEnergy P q.relativePrecision π ↔
      q.marginal = P)) ∧
  q.gibbsEnergy P 1 = q.expectedFreeEnergy P ∧
  q.gibbsEnergy P 0 = q.risk P

end PredictivePosterior

end WantedExt.Biology.POMDPFreeEnergyWanted
