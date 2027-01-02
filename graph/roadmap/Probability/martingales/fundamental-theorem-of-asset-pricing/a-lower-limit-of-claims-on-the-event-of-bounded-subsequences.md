# A lower limit of claims on the event of bounded subsequences

On a probability space $(\Omega,\mathcal F,P)$ let $\mathcal G\subseteq\mathcal F$ be a sub-$\sigma$-field, $D\in\mathcal G$ and $R$ an $\mathcal F$-measurable vector in $\mathbb R^d$ with $d\ge1$. Let $h_n$ be $\mathcal G$-measurable positions in $\mathbb R^d$ and $X_n$ real $\mathcal F$-measurable claims with $X_n\le h_n\cdot R$ almost surely on $D$. Suppose $\liminf_n\|h_n\|<\infty$ almost surely on $D$. Then there is a $\mathcal G$-measurable position $h$ vanishing off $D$ such that

$$
\liminf_n X_n\le h\cdot R\qquad\text{almost surely on }D.
$$

The assertion requires neither integrability nor a restriction on arbitrage.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Measurable random subsequences of random vectors with a finite lower limit](random-subsequences-of-bounded-random-vectors.md)
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Set all positions to zero off $D$ before selecting a convergent random subsequence. Work on one event of full probability for all the inequalities. The lower limit of the original claims cannot exceed the limit of the selected gains, even if the claims themselves do not converge.

## Sources

- The statement and argument are derived here.
