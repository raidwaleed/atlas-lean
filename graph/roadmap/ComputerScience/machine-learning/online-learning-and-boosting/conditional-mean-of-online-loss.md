# Conditional mean of the online loss

Use the protocol of [Online learning on i.i.d. examples](online-learning-on-independent-examples.md).
For an integer $T\ge 1$, let $z_1,\ldots,z_T$ be independent measurable maps from a measure space
$(\Omega,\mathcal A,\mu)$ to a measurable space $Z$, all with the same probability law $D$.
Let $E$ be a set of hypotheses, $K\subseteq E$ the set of allowed choices and $\ell:E\times Z\to\mathbb R$ a loss.
For each $w\in K$, assume that $\ell(w,\cdot)$ is measurable and integrable under $D$ and write
$L_D(w)=\int_Z\ell(w,x)\,dD(x)$ for the risk of $w$ (see [Expected risk](../generalization-bounds-and-concentration/risk.md)).

In each round $1\le s\le T$, the learner chooses $w_s=A_s(z_1,\ldots,z_{s-1})$ before seeing $z_s$.
Here $A_s:Z^{s-1}\to K$ assigns a choice to every history. The incurred loss as a function of the
history and the current example, $(h,x)\mapsto\ell(A_s(h),x)$, must be measurable for the product
$\sigma$-algebra on $Z^{s-1}\times Z$.

Fix $1\le t\le T$ and assume $\ell(w_t,z_t)$ is integrable under $\mu$.
Given the history before round $t$, its conditional mean is the risk $L_D(w_t)$:

$$
\mathbb E[\ell(w_t,z_t)\mid\mathcal F_{t-1}]=L_D(w_t)\quad\text{almost surely},
\qquad \mathcal F_{t-1}=\sigma(z_1,\ldots,z_{t-1}).
$$

At $t=1$ the history is empty and $\mathcal F_0$ is trivial. For the notation, see
[Past Sigma](online-learning/past-sigma.md),
[Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
and [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md).

The proof uses the [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
and the [Change of variables formula for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md).

For background, see [Indep Fun of measurable past](online-learning/indep-fun-of-measurable-past.md)
and [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md).

## Sources

- Shai Shalev-Shwartz, [*Online Learning and Online Convex Optimization*](https://www.cs.huji.ac.il/~shais/papers/OLsurvey.pdf), Foundations and Trends in Machine Learning 4(2) (2011), §5, proof of Theorem 5.1, conditioning step after (5.2), p. 188.
- Rick Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), author’s version 5 (11 January 2019), Example 4.1.7, pp. 209–210, with the history and the next example as the independent pair.
