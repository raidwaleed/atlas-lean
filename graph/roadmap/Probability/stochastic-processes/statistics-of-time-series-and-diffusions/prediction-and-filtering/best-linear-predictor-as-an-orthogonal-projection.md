# The best linear predictor as an orthogonal projection in the space of square-integrable random variables

Let $(\Omega, \mathcal F, \mathbb P)$ be a probability space, let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and let $L^2$ be the space of the $\mathbb K$-valued random variables $U$ with $\mathbb E|U|^2 < \infty$, where random variables that are equal almost surely are identified. Its inner product is $\langle U, V\rangle = \mathbb E[\overline U\,V]$.

Let $X \in L^2$, let $T$ be a set, possibly empty and possibly infinite, and let $Y_t \in L^2$ for $t \in T$. Let $M$ be the closure in $L^2$ of the set of the finite linear combinations

$$a + a_1 Y_{t_1} + \cdots + a_n Y_{t_n}, \qquad n \ge 0,\quad a, a_1, \dots, a_n \in \mathbb K,\quad t_1, \dots, t_n \in T.$$

Then there is exactly one $\widehat X \in M$ with

$$\mathbb E|X - \widehat X|^2 = \inf_{Z \in M} \mathbb E|X - Z|^2,$$

and $\widehat X$ is the [orthogonal projection](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md) of $X$ onto the closed linear subspace $M$ of $L^2$. An element $Z$ of $M$ is equal to $\widehat X$ if and only if

$$\mathbb E[X - Z] = 0 \qquad\text{and}\qquad \mathbb E\big[\overline{Y_t}\,(X - Z)\big] = 0 \quad \text{for every } t \in T.$$

The random variable $\widehat X$ is called the *best linear predictor* of $X$ from $(Y_t)_{t \in T}$.

## Remarks

If $\mathbb E X = 0$ and $\mathbb E Y_t = 0$ for every $t \in T$, then $\widehat X$ is also the orthogonal projection of $X$ onto the closed linear span $M_0$ of the $Y_t$, without the constants. Indeed the elements of $M_0$ then have mean $0$, so this projection satisfies the two conditions above. This is not part of the formal statement.

See [Affine minimum mean-square-error estimator](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation-as-the-best-predictor/affine-minimum-mean-square-error-estimator.md) for a formula with finitely many real observations whose covariance matrix is positive definite, and [Conditional expectation as an orthogonal projection](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-as-an-orthogonal-projection.md) for predictors that need not be linear.

## Expansion

The space $L^2$ is complete, so it is a Hilbert space. Write $\|U\| = (\mathbb E|U|^2)^{1/2}$, and let $S$ be the set of the finite linear combinations in the statement. The constants are square integrable because $\mathbb P$ has total mass $1$, so $S$ is contained in $L^2$, and it is a linear subspace. Addition and multiplication by scalars are continuous, so the closure $M$ of $S$ is a closed linear subspace. A closed subset of a complete space is complete, and therefore $X$ has an orthogonal projection $P$ onto $M$: $P \in M$ and $\langle V, X - P\rangle = 0$ for every $V \in M$.

*Minimality and uniqueness.* Let $Z \in M$. Then $P - Z \in M$ is orthogonal to $X - P$, so

$$\mathbb E|X - Z|^2 = \mathbb E|X - P|^2 + \mathbb E|P - Z|^2.$$

Hence $\mathbb E|X - Z|^2 \ge \mathbb E|X - P|^2$, with equality if and only if $\mathbb E|P - Z|^2 = 0$, that is, $Z = P$ almost surely. So $\widehat X = P$ is the one minimizer in $M$.

*The two conditions.* The constant $1$ and the $Y_t$ belong to $M$, so $X - P$ is orthogonal to them. This gives the two conditions for $Z = P$. Conversely, let $Z \in M$ satisfy them. By conjugate-linearity in the first argument $\langle V, X - Z\rangle = 0$ for every $V \in S$. For $V \in M$ choose $V_n \in S$ with $\|V - V_n\| \to 0$. The Cauchy–Schwarz inequality gives

$$|\langle V, X - Z\rangle| = |\langle V - V_n, X - Z\rangle| \le \|V - V_n\|\,\|X - Z\| \to 0 \qquad (n \to \infty),$$

so $X - Z$ is orthogonal to $M$. The vector $P - Z = (X - Z) - (X - P)$ is then orthogonal to $M$ and belongs to $M$. So it is orthogonal to itself, and $Z = P$ almost surely. This proof is not part of the statement.

- Source-check: look in Brockwell and Davis's book for the best linear predictor as a projection in the space of square-integrable random variables, compare the statement with it, the constant term included, and give the place.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for expectations of real or complex random variables.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Integrating the pointwise inner product](../../../../MeasureTheory/lp-spaces/the-inner-product-of-square-integrable-functions/integrating-the-pointwise-inner-product.md): the inner product of $L^2$.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Closed submodule of a module equipped with a topology](../../../../Topology/topological-modules/closed-linear-subspace.md): closed linear subspaces.
- [Closed subspaces as ranges of orthogonal projections](../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)

## Proof depends on

- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md): for $p = 2$.
- [The closure of a subset of a topological space is closed](../../../../Topology/topological-spaces/closure-is-closed.md)
- [Completeness of a closed subset](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/regularity-and-divergence-of-fourier-sums/completeness-of-a-closed-subset.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Related topics

- [Normal equations for the best linear predictor](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/normal-equations-for-the-best-linear-predictor.md): one real observation of positive variance.
- [Past spaces and the backward shift of a weakly stationary process](../../../markov-chains/autoregressive-processes/arma-models-and-autoregressive-inference/stationary-past-spaces-and-backward-shift.md): closed linear spans of the past values of a centred process.

## Sources

- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, <https://doi.org/10.1007/978-1-4419-0320-4> (not read; unverified).
