# Vapnik-Chervonenkis inequality for a countable class on a measurable space

Let $(Z,\mathcal A)$ be a measurable space, $G$ a countable class of measurable functions $Z\to\{0,1\}$ and $\mu$ a probability measure on $Z$. For $k\ge1$ let $K_G(k)$ be the largest number of distinct restrictions $g|_s$, $g\in G$, over the sets $s\subseteq Z$ with at most $k$ points. Then for every $m\ge1$ and $\varepsilon>0$,

$$
\mu^m\Big(\Big\{S : \exists g \in G,\ \Big|\tfrac{1}{m}\#\{i : g(S_i) = 1\} - \mu(g = 1)\Big| \ge \varepsilon\Big\}\Big) \le 4\,K_G(2m)\, e^{-m\varepsilon^2/8}.
$$

If $Z$ has at least $k$ points, $K_G(k)$ is the value $\Pi_G(k)$ of the [growth function](../growth-function-and-sauer-closed-form/growth-function.md).

## Depends on

- [Growth function](../growth-function-and-sauer-closed-form/growth-function.md)
- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Vapnik-Chervonenkis inequality: uniform convergence from the growth function](vapnik-chervonenkis-inequality.md), applied only to a countably infinite set: for a finite part $F$ of $G$, the product of the finite set of the vectors $(g(z))_{g\in F}$ with $\mathbb N$

## Expansion

The statement with its constants and its proof are derived here; no further steps need pages.

## Sources

The passage from a countable set to a measurable space is derived here. The sources of the inequality itself are on the page on [a countable set](vapnik-chervonenkis-inequality.md).
