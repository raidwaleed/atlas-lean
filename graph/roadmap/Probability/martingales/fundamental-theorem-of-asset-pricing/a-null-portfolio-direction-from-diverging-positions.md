# A null portfolio direction from diverging positions

On a probability space $(\Omega,\mathcal F,P)$ let $\mathcal G\subseteq\mathcal F$ be a sub-$\sigma$-field, $D\in\mathcal G$ and $R$ an $\mathcal F$-measurable vector in $\mathbb R^d$ with $d\ge1$. Assume every $\mathcal G$-measurable position $h$ with $h\cdot R\ge0$ almost surely has $h\cdot R=0$ almost surely. Suppose $\mathcal G$-measurable positions $h_n$ satisfy

$$
\|h_n\|\longrightarrow\infty,\qquad \liminf_n h_n\cdot R>-\infty
\qquad\text{almost surely on }D.
$$

Then there is a $\mathcal G$-measurable $z$ vanishing off $D$ with $\|z\|=1$ almost surely on $D$ and $z\cdot R=0$ almost surely on $\Omega$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Measurable normalize](../../high-dimensional-probability/noiseless-gaussian-regression/measurable-normalize.md)
- [Composition of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Pasting two measurable maps on a measurable set](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/small-ball-derivatives-of-radon-measures/measurable-piecewise-function.md)
- [Measurable random subsequences of random vectors with a finite lower limit](random-subsequences-of-bounded-random-vectors.md)

## Expansion

Normalize with value zero at zero, set the result to zero off $D$ and select a converging random subsequence. The lower bound for the gains need only be eventual and may depend on the outcome. After division by the diverging norms, the limiting gain is nonnegative on $D$. Apply no arbitrage to the position extended by zero.

## Sources

- The statement and argument are derived here.
