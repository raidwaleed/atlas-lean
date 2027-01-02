# Likelihood-ratio Chernoff bound in Bhattacharyya and Hellinger form

Let $p, q$ be probability distributions on a countable set $X$, with Bhattacharyya coefficient $\mathrm{BC}(p,q) = \sum_x \sqrt{p(x)q(x)}$, and let $h(p,q)$ be their [Hellinger distance](../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md). Then $h^2(p,q) = 1 - \mathrm{BC}(p,q)$ (so $0 \le h \le 1$). If $n \ge 0$ is an integer and $x_1, \dots, x_n$ are i.i.d. from $p$, then

$$
\Pr\Bigl[\prod_{i=1}^n p(x_i) \le \prod_{i=1}^n q(x_i)\Bigr] \le \mathrm{BC}(p,q)^n \le \exp\bigl(-n\,h^2(p,q)\bigr).
$$

For $n = 0$ the two products are empty, and each of the three terms equals $1$.

## Proof sketch

Almost surely every $p(x_i)$ is positive. On the event, $\prod_i \sqrt{q(x_i)/p(x_i)} \ge 1$ almost surely, so by Markov's inequality its probability is at most $\mathbb{E}\prod_i \sqrt{q(x_i)/p(x_i)}$. By independence this expectation is $\mathrm{BC}(p,q)^n$. Finally $0 \le \mathrm{BC}(p,q) = 1 - h^2(p,q) \le e^{-h^2(p,q)}$.

## Sources

- Clément L. Canonne, "Topics and Techniques in Distribution Testing: A Biased but Representative Sample", Foundations and Trends in Communications and Information Theory, 2022.
- Alexandre B. Tsybakov, "Introduction to Nonparametric Estimation", Springer, 2009.
