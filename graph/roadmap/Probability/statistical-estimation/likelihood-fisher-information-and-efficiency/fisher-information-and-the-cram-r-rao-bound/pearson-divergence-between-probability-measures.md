# Pearson divergence between probability measures

Let $P$ and $Q$ be probability measures on a measurable space. The Pearson divergence, or $\chi^2$-divergence, of $Q$ from $P$ is

$$
\chi^2(Q\,\|\,P)=\begin{cases}\operatorname{Var}_P\!\left(\dfrac{dQ}{dP}\right)&\text{if }Q\text{ is absolutely continuous with respect to }P,\\[2mm]\infty&\text{otherwise,}\end{cases}
$$

where $dQ/dP$ is the Radon–Nikodym derivative and the variance takes values in $[0,\infty]$.

See [Pearson chi-square divergence](../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/chi-square-divergence.md) for the sum that gives it for distributions on a countable set, and [Hammersley–Chapman–Robbins inequality](hammersley-chapman-robbins-inequality.md) for a lower bound on the variance of an estimator in which it appears.

## Remarks

If $Q$ is absolutely continuous with respect to $P$, then $dQ/dP$ has mean $1$ under $P$, so

$$
\chi^2(Q\,\|\,P)=\int\left(\frac{dQ}{dP}-1\right)^2dP\in[0,\infty].
$$

This is not part of the definition.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, (7.2) and (7.4), p. 116.
