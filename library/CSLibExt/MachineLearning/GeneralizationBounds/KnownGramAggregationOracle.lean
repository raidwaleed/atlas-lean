/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.Aggregation
public import CSLibExt.MachineLearning.GeneralizationBounds.KnownGramAggregation

/-!
# Linear aggregation with a known Gram matrix as an aggregation problem

The aggregation problem over a set of weights asks for an estimator whose expected squared risk
is close to the smallest risk of a combination of a dictionary with these weights. For the
dictionary of the coordinate functions of $\mathbb R^d$ and the weights $\mathbb R^d$ of linear
aggregation, suppose the coordinates of $X$ are square integrable, $\Sigma=\mathbb E[XX^\top]$ is
known and invertible, and $\mathbb E[Y^2\mid X]\le m^2$ almost surely. The projection estimate
from $n\ge1$ independent copies of $(X,Y)$ has expected excess risk at most $m^2d/n$.

* `CSLibExt.MachineLearning.GeneralizationBounds.excessRiskOverOracle_knownGramEstimate_le`: the
  bound on the excess risk over the oracle.

The aggregation problems come from `CSLibExt.MachineLearning.GeneralizationBounds.Aggregation`,
and the bound from `CSLibExt.MachineLearning.GeneralizationBounds.KnownGramAggregation`.

## References

* J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, *Distribution-free robust linear regression*,
  Mathematical Statistics and Learning 4 (2021), <https://doi.org/10.4171/MSL/27>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Probability.Statistics.LinearModel (popGram)
open scoped ENNReal

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {d : ℕ} {ν : Measure ((Fin d → ℝ) × ℝ)} {m : ℝ}

/-- **Linear aggregation with a known Gram matrix as an aggregation problem. Let $d \ge 0$ and
$n \ge 1$ be integers and let $\nu$ be a probability measure on $\mathbb R^d \times \mathbb R$, the
law of a pair $(X, Y)$, such that every coordinate of $X$ is square integrable, the Gram matrix
$\Sigma = \mathbb E[XX^\top]$ is invertible and, for a real $m$,
$\mathbb E[Y^2 g(X)] \le m^2\,\mathbb E[g(X)]$ for every measurable $g \ge 0$. For the dictionary
of the $d$ coordinate functions $x \mapsto x_k$ and the weights $\mathbb R^d$ of linear
aggregation, the excess risk over the oracle of the predictor
$x \mapsto \langle \widehat w, x\rangle$, with
$\widehat w = \Sigma^{-1} \frac1n \sum_{i \le n} Y_i X_i$ computed from $n$ independent
observations $(X_i, Y_i)$ of law $\nu$, is at most $m^2 d / n$.**

Source: J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, *Distribution-free robust linear
regression*, Mathematical Statistics and Learning 4 (2021), <https://doi.org/10.4171/MSL/27>,
Section 2, (2.4); derived here from the bound on the expected excess risk. -/
theorem excessRiskOverOracle_knownGramEstimate_le [IsProbabilityMeasure ν] {n : ℕ} [NeZero n]
    (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν) (hG : IsUnit (popGram Prod.fst ν).det)
    (hY : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂ν ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, g p.1 ∂ν) :
    excessRiskOverOracle ν (fun k (x : Fin d → ℝ) ↦ x k) (linearWeights d)
      (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ fun x ↦ knownGramEstimate (popGram Prod.fst ν) S ⬝ᵥ x) ≤
      m ^ 2 * d / n := by
  have h := integral_risk_knownGramEstimate_sub_iInf_le (P := Measure.pi fun _ : Fin n ↦ ν)
    (Z := fun i S ↦ S i) (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ ↦ ν) i).map_eq) hX hG hY
  have hO : oracleRisk ν (fun k (x : Fin d → ℝ) ↦ x k) (linearWeights d) =
      ⨅ w : Fin d → ℝ, risk squaredLoss ν (fun x ↦ w ⬝ᵥ x) := by
    refine (Equiv.Set.univ (Fin d → ℝ)).iInf_congr fun θ ↦ ?_
    congr 1
    funext x
    simp [dictionaryCombination, Fintype.linearCombination_apply, dotProduct, mul_comm]
  rw [excessRiskOverOracle, hO]
  exact h

end CSLibExt.MachineLearning.GeneralizationBounds
