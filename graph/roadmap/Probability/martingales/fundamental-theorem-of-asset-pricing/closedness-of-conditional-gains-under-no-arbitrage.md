# Closedness of conditional one-period gains under no arbitrage

Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space, $\mathcal G\subseteq\mathcal F$ a sub-$\sigma$-field and $\Delta S$ an $\mathcal F$-measurable random vector in $\mathbb R^d$. Assume *no arbitrage given $\mathcal G$*: every $\mathcal G$-measurable $\xi$ with values in $\mathbb R^d$ and $\xi\cdot\Delta S\ge0$ almost surely satisfies $\xi\cdot\Delta S=0$ almost surely. Let $L^0$ be the space of real random variables modulo null sets, with convergence in probability. Then the set

$$
K=\{\xi\cdot\Delta S-\eta:\ \xi\ \mathcal G\text{-measurable with values in }\mathbb R^d,\ \eta\ \mathcal F\text{-measurable},\ \eta\ge0\}
$$

is a closed convex cone in $L^0$, and $K\cap L^0_+=\{0\}$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Convergence in measure in the textbook ε-formulation](../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)

## Proof depends on

- [An almost everywhere convergent subsequence from convergence in measure](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md)
- [A lower limit of claims on the event of bounded subsequences](a-lower-limit-of-claims-on-the-event-of-bounded-subsequences.md)
- [A null portfolio direction from diverging positions](a-null-portfolio-direction-from-diverging-positions.md)
- [Measurable orthogonal reduction of one-period gains](measurable-orthogonal-reduction-of-one-period-gains.md)
- [Continuous maps are Borel measurable](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Pointwise sum of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/sum.md)
- [Pointwise difference of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/difference.md)

## Expansion

Take an almost surely convergent subsequence of claims $X_n=\xi_n\cdot\Delta S-\eta_n$ and argue by induction on $d$. With no assets, only nonpositive claims occur. On the event of finite lower limit of the position norms, the [lower-limit lemma](a-lower-limit-of-claims-on-the-event-of-bounded-subsequences.md) gives a hedge of the limit. On its complement the gains are eventually bounded below by the converging claims. The null direction and the orthogonal reduction give one market with $d-1$ assets on the original probability space. Apply induction to the claims set to zero outside this complement. Lift the resulting position, add the two local hedges and take the surplus over the limit as the nonnegative remainder.

The exact locator for the closedness argument in the reference below remains to be checked.

## Related results

- [Closedness of superhedgeable claims under quasi-sure convergence](../../../Economics/asset-pricing-and-financial-risk/portfolio-arbitrage-and-execution/robust-pricing-and-arbitrage/one-period-nondominated-arbitrage-and-superhedging/closedness-of-superhedgeable-claims.md): the multi-period formulation for a family of measures, with quasi-sure convergence.

## Sources

The lemma is derived here. The reference is for this method of proof.

- Y. M. Kabanov and C. Stricker, "A teachers' note on no-arbitrage criteria", *Séminaire de Probabilités XXXV*, Lecture Notes in Mathematics 1755, Springer, 2001, pp. 149–152 (not read; unverified).
