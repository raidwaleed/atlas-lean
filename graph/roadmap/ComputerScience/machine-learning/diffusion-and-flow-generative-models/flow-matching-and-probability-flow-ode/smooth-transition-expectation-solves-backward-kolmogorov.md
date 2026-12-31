# Transition expectations of a smooth diffusion solve the backward Kolmogorov equation

Let $d,\ell\ge1$, and let the drift $b$ and the columns $\sigma^1,\ldots,\sigma^\ell$ of the diffusion matrix satisfy (H1) of [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md). Assume in addition that $b$ and every $\sigma^i$ are continuous on $[0,1]\times\mathbb R^d$ and twice continuously differentiable in $x$, with all their first and second partial derivatives in $x$ continuous and bounded on $[0,1]\times\mathbb R^d$. Set $a=\sigma\sigma^{\mathsf T}$, with entries $a_{jr}$. For $0\le u\le1$ and $x\in\mathbb R^d$ let $X^{u,x}$ be the diffusion started at $x$ at time $u$: the solution on $[u,1]$ of the Itô equation of that page with initial value $X^{u,x}_u=x$ at time $u$.

Fix $t\in(0,1]$ and a twice continuously differentiable $g:\mathbb R^d\to\mathbb R$ that is bounded together with its first and second partial derivatives. For $0\le u\le t$ and $x\in\mathbb R^d$ let

$$
v(u,x)=\mathbb E\big[g(X^{u,x}_t)\big].
$$

Then $v$ is continuous on $[0,t]\times\mathbb R^d$, the partial derivatives $\partial_uv$, $\partial_{x_j}v$ and $\partial_{x_j}\partial_{x_r}v$ exist and are continuous on $[0,t)\times\mathbb R^d$, the first and second partial derivatives in $x$ are bounded there, and

$$
\partial_uv+\sum_{j=1}^db_j\,\partial_{x_j}v+\frac12\sum_{j,r=1}^da_{jr}\,\partial_{x_j}\partial_{x_r}v=0\quad\text{on }[0,t)\times\mathbb R^d,\qquad v(t,x)=g(x).
$$

## Depends on

- [Diffusion hypotheses and backward filtration for time reversal](pardoux-diffusion-hypotheses.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô isometry for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../../Probability/martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A source check compares the hypotheses with the cited theorem. A good expansion then gives pages for the first and second derivative processes of $X^{u,x}$ in $x$, which solve linear equations with bounded coefficients, for the resulting spatial derivatives of $v$, and for the time derivative through the Markov property and Itô's formula.

## Sources

- A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press, 1975, Chapter 5, Theorem 6.1 (not read; unverified).
- Étienne Pardoux, [*Grossissement d’une filtration et retournement du temps d’une diffusion*](https://www.numdam.org/item/SPS_1986__20__48_0.pdf), Séminaire de Probabilités XX (1986), §4, Lemma 4.1, pp. 53–54 (not read; unverified), for its use with smooth approximating coefficients.
