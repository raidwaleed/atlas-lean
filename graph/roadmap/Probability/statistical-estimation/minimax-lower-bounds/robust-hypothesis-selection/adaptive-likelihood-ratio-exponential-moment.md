# Exponential moment of half the log-likelihood ratio under adaptive sampling

Let $\mathcal X$ and $\mathcal Y$ be measurable spaces and let $\nu$ be a $\sigma$-finite measure on $\mathcal Y$. Let $f$ and $f^\star$ be conditional densities: measurable functions $(x,y)\mapsto f(y\mid x)\ge0$ on $\mathcal X\times\mathcal Y$ with $\int f(y\mid x)\,d\nu(y)=1$ for every $x\in\mathcal X$, and likewise for $f^\star$. For $x\in\mathcal X$ let

$$
\rho(x)=\int\sqrt{f(y\mid x)\,f^\star(y\mid x)}\,d\nu(y)\in[0,1].
$$

Let $n\ge1$. The pairs $(x_1,y_1),\dots,(x_n,y_n)$ are drawn one after the other: given the first $i-1$ pairs, $x_i$ has the law $D_i$, given by a Markov kernel from the first $i-1$ pairs to $\mathcal X$ (a fixed probability measure for $i=1$), and given the first $i-1$ pairs and $x_i$, the law of $y_i$ has the density $f^\star(\cdot\mid x_i)$ with respect to $\nu$. Let $\beta_i=\int\rho\,dD_i\in[0,1]$, a function of the first $i-1$ pairs.

Then, almost surely, $f^\star(y_i\mid x_i)>0$ for every $i$, and $f(y_i\mid x_i)=0$ for some $i$ whenever $\beta_j=0$ for some $j$. On the event that every $f^\star(y_i\mid x_i)$ and every $\beta_i$ is positive let

$$
\Lambda_n=\prod_{i=1}^n\frac1{\beta_i}\sqrt{\frac{f(y_i\mid x_i)}{f^\star(y_i\mid x_i)}}=\exp\Bigl(\sum_{i=1}^n\Bigl(\frac12\log\frac{f(y_i\mid x_i)}{f^\star(y_i\mid x_i)}-\log\beta_i\Bigr)\Bigr),
$$

with $\exp(-\infty)=0$ when some $f(y_i\mid x_i)$ is $0$, and let $\Lambda_n=0$ elsewhere. Then

$$
\mathbb E[\Lambda_n]\le1.
$$

The density $f$ is fixed in advance and need not be close to $f^\star$; no lower bound on the densities is assumed.

## Depends on

- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [A probability law at every input](../../../kernels/markov-kernels/a-probability-law-at-every-input.md), for the laws $D_i$ of the covariates given the earlier pairs

## Proof depends on

- [Tower property of conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Expansion

Condition on the first $n-1$ pairs and on $x_n$: on $\{\beta_n>0\}$ the last factor has conditional mean $\rho(x_n)/\beta_n$, whose mean over $x_n\sim D_n$ is $1$. Then induct on $n$.

## Related topics

- [Likelihood-ratio Chernoff bound in Bhattacharyya and Hellinger form](likelihood-ratio-chernoff-bound.md): the same exponential moment for independent data from one law on a countable set, where $\beta_i$ is the Bhattacharyya coefficient.

## Sources

The statement and its proof are derived here.

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), numbers from arXiv:2006.10814v2, <https://arxiv.org/abs/2006.10814v2>, Appendix E, Theorem 21 and its proof (not read; unverified), for the setting of maximum likelihood with adaptively drawn covariates.
